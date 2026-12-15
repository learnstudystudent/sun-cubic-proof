"""Build the optional low-memory alternate interior proof in a subfolder.
Uses only the standard library and the included verify, compact, generate modules.
"""
from pathlib import Path
from generate import horner
from compact import terms

out=Path(__file__).resolve().parent/'compact_lean'
out.mkdir(exist_ok=True)
def poly(p, order, vars):
    t={tuple(e[i] for i in order):c for e,c in p.items()}
    if len(t)!=len(p): raise ArithmeticError("duplicate monomial")
    return horner(t, vars)
def write(name,imports,parts):
    prologue=''.join('import '+i+'\n' for i in imports)
    prologue+='\nnamespace SunCubic\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\n'
    (out/(name+'.lean')).write_text(prologue+parts+'\nend SunCubic\n', encoding='utf-8')
q,M,H,t=terms()
core='def residual (h n d : ℚ) : ℚ :=\n  '+poly(q,[2,0,1],'dhn')+'\n'
core+="""
theorem residual_eq (h n d : ℚ) :
    remTerm h n d = sqTerm h n d + 4*d^2*residual h n d := by
  unfold remTerm symmTerm scale flow sqTerm tri residual
  ring
"""
write("CompactCore",["SunCore"],core)
parts=""
for i,m in enumerate(M):
    parts+='def degree'+str(i+11)+' (h n : ℚ) : ℚ :=\n  '+poly(m,[0,1],'hn')+'\n\n'
parts+="""
theorem homog (h n d : ℚ) :
    residual (d*h) (d*n) d = d^11 * (
      degree11 h n + d * degree12 h n + d^2 * (
        degree13 h n + d * degree14 h n + d^2 * degree15 h n)) := by
  unfold residual degree11 degree12 degree13 degree14 degree15
  ring
"""
write("CompactHom",["CompactCore"],parts)
for i in range(5):
    subset = [('L',),('M',),('A','U','V'),('B',),('C',)][i]
    src=""
    for letter in subset:
        p=t[letter]
        op=" < " if letter=="L" else " ≤ "
        src+=f"def tab{letter} (x y : ℚ) : ℚ :=\n  "+poly(p,[0,1],"xy")+'\n\n'
        src+=f"theorem tab{letter}_sign "+ "{x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :\n"
        src+=f"    0{op}tab{letter} x y := by\n  unfold tab{letter}\n  positivity\n\n"
    def deg(r):return f"degree{r} (x+1) (x+y+2)"
    rhs=[f"2*{deg(11)} + {deg(12)}",deg(12),f"58*{deg(13)} - 29*tabU x y - 24*tabV x y",
         f"{deg(14)} + tabU x y + tabV x y",f"48*{deg(15)} - 24*tabU x y - 29*tabV x y"][i]
    expr=[f"tab{subset[0]} x y",rhs]
    src+=f"theorem tab{subset[0]}_id (x y : ℚ) :\n    {expr[0]} = {expr[1]} := by\n"
    names=[f"tab{j}" for j in t if f"tab{j} " in ' '.join(expr)]
    names+=[f"degree{j}" for j in range(11,16) if f"degree{j}" in rhs]
    src+="  unfold "+" ".join(names)+"\n  ring\n"
    src=src.replace('def tabV (x y : ℚ)', 'def tabV (_x y : ℚ)').replace(
        'theorem tabV_sign {x y : ℚ} (hx :', 'theorem tabV_sign {x y : ℚ} (_hx :')
    write("Compact"+subset[0],["CompactHom"] if i<3 else ["CompactA"],src)
combine="""
def joined (x y d : ℚ) : ℚ :=
    696*tabL x y + 696*(2*d-1)*tabM x y + d^2*(
      24*tabA x y + 1392*d*tabB x y + 29*d^2*tabC x y +
      696*tabU x y*(d-1)^2 + tabV x y*(29*d-24)^2)

theorem joined_identity (x y d : ℚ) :
    1392*residual (d*(x+1)) (d*(x+y+2)) d = d^11 * joined x y d := by
  rw [homog]
  unfold joined
  rw [tabL_id,tabM_id,tabA_id,tabB_id,tabC_id]
  ring

theorem joined_positive {x y d : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 1/2 ≤ d) :
    0 < residual (d*(x+1)) (d*(x+y+2)) d := by
  have hD : 0 < d := by linarith
  have h1 : 0 ≤ 2*d-1 := by linarith
  have pL := tabL_sign hx hy
  have pM := tabM_sign hx hy
  have pA := tabA_sign hx hy
  have pB := tabB_sign hx hy
  have pC := tabC_sign hx hy
  have pU := tabU_sign hx hy
  have pV := tabV_sign hx hy
  have pos : 0 < joined x y d := by
    unfold joined
    positivity
  have ht := mul_pos (show 0 < d^11 by positivity) pos
  rw [← joined_identity] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

theorem all_distinct {h n d : ℚ} (hd : 1/2 ≤ d) (hk : d ≤ h) (hl : h+d ≤ n) :
    0 < remTerm h n d := by
  have hp : 0 < d := by linarith
  have hr := joined_positive (div_nonneg (sub_nonneg.mpr hk) hp.le)
    (div_nonneg (sub_nonneg.mpr hl) hp.le) hd
  rw [show d*((h-d)/d+1) = h by field_simp; ring,
      show d*((h-d)/d+(n-(h+d))/d+2) = n by field_simp; ring] at hr
  rw [residual_eq]
  exact add_pos_of_nonneg_of_pos
    (sq_nonneg (by linarith) (by linarith) _) (by positivity)
"""
write("CompactAlt",["CompactL","CompactM","CompactB","CompactC"],combine)
direct = out.parent / "direct_lean" if (out.parent / "direct_lean").is_dir() else out.parent
pos=(direct/'SunPositive.lean').read_text(encoding="utf-8")
pos='import CompactAlt\nimport SunEdge\n\nnamespace SunCubic\n\n'+pos[pos.index("theorem edge_pos"):]
left=pos.index("  by_cases e")
right=pos.index("\ntheorem inside_pos",left)
pos=pos[:left]+"""  have hv : (l:ℚ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
  exact all_distinct (by linarith) (by linarith) (by linarith)
""" +pos[right:]
(out/'SunPositive.lean').write_text(pos,encoding="utf-8")

