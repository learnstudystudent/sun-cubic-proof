"""Generate the finite, nonnegative coefficient formulas as Lean expressions.
Lean checks the identities by ring normalization without trusting this generator.
"""
from pathlib import Path
from verify import certificates

ROOT = Path(__file__).parent
if (ROOT / "direct_lean").is_dir():
    ROOT = ROOT / "direct_lean"

def horner(coeff, params):
    if not coeff:
        return '0'
    if not params:
        return str(coeff[()])
    axis = params[0]
    groups = {}
    for e, a in coeff.items():
        groups.setdefault(e[0], {})[e[1:]] = a
    expr = None
    for j in range(max(groups), -1, -1):
        if expr is not None:
            expr = '(' + axis + ' * ' + expr + ')'
        if j in groups:
            c = horner(groups[j], params[1:])
            expr = c if expr is None else '(' + c + ' + ' + expr + ')'
    return expr

def expand(name, terms):
    dim = 3 if name == 'far' else 2
    xs = 'xyz'[:dim]
    reduced = {e[:dim]:a for e,a in terms.items()}
    prefix = dict(near="Near",far="Far",edge="Edge")[name]
    header = 'import SunCore\n\nnamespace SunCubic\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\n'
    goal = ' '.join(xs)
    name = prefix.lower()
    prologue = ''
    if name == 'edge':
        prologue = '268959744*x^3 + 77856768*y^3 + '
        del reduced[3,0]
        del reduced[0,3]
    expr = horner(reduced, xs)
    header += 'def '+name+'Table ('+goal+' : ℚ) : ℚ :=\n  '+ prologue + expr + '\n\n'
    arg = ' '.join(f'(h{x} : 0 ≤ {x})' for x in xs)
    header += 'theorem '+name+'Table_pos {'+goal+' : ℚ} '+ arg
    if name=='edge':
        header += ' (hp : 0 < x ∨ 0 < y)'
    header += ' :\n    0 < '+name+'Table '+goal+' := by\n  unfold '+name+'Table\n'
    if name == 'edge':
        header += '  rcases hp with h | h <;> positivity\n\n'
    else:
        header += '  positivity\n\n'
    subs = {
        'near': ('x+1/2', 'x+y+1', '1/2'),
        'far': ('x+z+1', 'x+y+2*z+2', 'z+1'),
        'edge': ('x+y+1/2', 'x+2*y+1', None),
    }
    h,n,d = subs[name]
    header += 'theorem '+name+'_identity ('+goal+' : ℚ) :\n'
    if d:
        header += f'    8192 * (remTerm ({h}) ({n}) ({d}) - sqTerm ({h}) ({n}) ({d})) =\n      ({d})^2 * {name}Table {goal} := by\n'
        header += f'  unfold remTerm symmTerm scale flow sqTerm tri {name}Table\n'
    else:
        header += f'    4096 * endTerm ({h}) ({n}) =\n      ({h})^3 * ({n})^2 * edgeTable {goal} := by\n'
        header += '  unfold endTerm scale flow tri edgeTable\n'
    header += '  ring\n\nend SunCubic\n'
    (ROOT / ('Sun'+prefix+'.lean')).write_text(header,encoding='utf-8')

if __name__ == '__main__':
    for name, poly in certificates().items():
        expand(name, poly)
