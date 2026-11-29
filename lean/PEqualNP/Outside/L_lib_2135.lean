import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2135

noncomputable section

abbrev Mat := Fin 4 × Fin 5 → ℂ
abbrev Four := ℂ × ℂ × ℂ × ℂ

def Supported (X : Mat) : Prop :=
  (∀ i, (∑ j, X (i,j)) = 0) ∧ (∀ j, (∑ i, X (i,j)) = 0) ∧
    (∀ i j, (i.val = 0 ∨ 3 ≤ j.val) → X (i,j) = 0)

def level (X : Mat) : ℂ := ∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1+X (i,f i))

def block (a b c d : ℂ) (ij : Fin 4 × Fin 5) : ℂ :=
  match ij.1.val, ij.2.val with
  | 1, 0 => a
  | 1, 1 => b
  | 1, 2 => -a-b
  | 2, 0 => c
  | 2, 1 => d
  | 2, 2 => -c-d
  | 3, 0 => -a-c
  | 3, 1 => -b-d
  | 3, 2 => a+b+c+d
  | _, _ => 0

lemma sum_five {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  simp [add_assoc]

lemma block_supported (a b c d : ℂ) : Supported (block a b c d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [sum_five, block] <;> ring
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_four, block] <;> ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; revert h; decide

lemma supported_ext {X Y : Mat} (hx : Supported X) (hy : Supported Y)
    (a : X (1,0) = Y (1,0)) (b : X (1,1) = Y (1,1))
    (c : X (2,0) = Y (2,0)) (d : X (2,1) = Y (2,1)) : X = Y := by
  have edge (i : Fin 4) (j : Fin 5) (h : i.val = 0 ∨ 3 ≤ j.val) :
      X (i,j) = Y (i,j) := by rw [hx.2.2 i j h, hy.2.2 i j h]
  have row (i : Fin 4) (e₀ : X (i,0) = Y (i,0)) (e₁ : X (i,1) = Y (i,1)) :
      X (i,2) = Y (i,2) := by
    have h := hx.1 i
    have k := hy.1 i
    rw [sum_five, e₀, e₁, edge i 3 (Or.inr (by decide)), edge i 4 (Or.inr (by decide))] at h
    rw [sum_five] at k
    linear_combination h - k
  have col (j : Fin 5) (e₁ : X (1,j) = Y (1,j)) (e₂ : X (2,j) = Y (2,j)) :
      X (3,j) = Y (3,j) := by
    have h := hx.2.1 j
    have k := hy.2.1 j
    rw [Fin.sum_univ_four, edge 0 j (Or.inl rfl), e₁, e₂] at h
    rw [Fin.sum_univ_four] at k
    linear_combination h - k
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact edge _ _ (by decide)
    | assumption
    | exact row 1 a b
    | exact row 2 c d
    | exact col 0 a c
    | exact col 1 b d
    | exact col 2 (row 1 a b) (row 2 c d)

def tupleEquiv : Fin 5 × Fin 5 × Fin 5 × Fin 5 ≃ (Fin 4 → Fin 5) where
  toFun u := ![u.1,u.2.1,u.2.2.1,u.2.2.2]
  invFun z := (z 0,z 1,z 2,z 3)
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

lemma injective_tuple (a b c d : Fin 5) :
    Function.Injective (tupleEquiv (a,b,c,d)) ↔
      ¬(a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d) := by
  let z := tupleEquiv (a,b,c,d)
  change Function.Injective z ↔ _
  have h₀ : z 0 = a := rfl
  have h₁ : z 1 = b := rfl
  have h₂ : z 2 = c := rfl
  have h₃ : z 3 = d := rfl
  constructor
  · intro h
    have n (i j : Fin 4) (e : i ≠ j) : z i ≠ z j := fun he => e (h he)
    exact not_or_intro (n 0 1 (by decide)) (not_or_intro (n 0 2 (by decide))
      (not_or_intro (n 0 3 (by decide)) (not_or_intro (n 1 2 (by decide))
        (not_or_intro (n 1 3 (by decide)) (n 2 3 (by decide))))))
  · intro h i j e
    simp only [not_or] at h
    fin_cases i <;> fin_cases j <;> first | rfl | grind

lemma level_sum (X : Mat) :
    level X = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then 0 else
      (1+X (0,a))*(1+X (1,b))*(1+X (2,c))*(1+X (3,d)) := by
  classical
  let u (z : Fin 4 → Fin 5) := ∏ i : Fin 4, (1+X (i,z i))
  have h : level X = ∑ z : Fin 4 → Fin 5, if Function.Injective z then u z else 0 := by
    let E := Equiv.subtypeInjectiveEquivEmbedding (Fin 4) (Fin 5)
    change (∑ e : Fin 4 ↪ Fin 5, u e) = _
    rw [← E.sum_comp (fun e : Fin 4 ↪ Fin 5 => u e), ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) u).symm
  rw [h, ← tupleEquiv.sum_comp (fun z => if Function.Injective z then u z else 0)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases bad : a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d
  · rw [if_pos bad, if_neg (fun h => (injective_tuple a b c d).mp h bad)]
  rw [if_neg bad, if_pos ((injective_tuple a b c d).mpr bad)]
  change (∏ i : Fin 4, (1+X (i,tupleEquiv (a,b,c,d) i))) = _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.prod_univ_zero, mul_one]
  change (1+X (0,a))*((1+X (1,b))*((1+X (2,c))*(1+X (3,d)))) = _
  simp only [mul_assoc]

def quadratic (a b c d : ℂ) : ℂ :=
  6*(2*a^2 + 2*a*b + 2*a*c + a*d + 2*b^2 + b*c + 2*b*d +
    2*c^2 + 2*c*d + 2*d^2)

def cubic (a b c d : ℂ) : ℂ :=
  4*(a^2*d + 2*a*b*c + 2*a*b*d + 2*a*c*d + a*d^2 +
    b^2*c + b*c^2 + 2*b*c*d)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma level_block (a b c d : ℂ) :
    level (block a b c d) = 120 + quadratic a b c d + cubic a b c d := by
  rw [level_sum]
  simp (config := {decide := true}) only [sum_five, ite_true, ite_false, block,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl, show (3 : Fin 5).val = 3 by rfl,
    show (4 : Fin 5).val = 4 by rfl,
    zero_add, add_zero, one_mul, mul_one]
  unfold quadratic cubic
  ring

def encode (w : ℂ) : Four →ₗ[ℂ] Mat where
  toFun x :=
    let (p,q,r,t) := x
    block (p+q+r+t) (w*(p+r)+(-1-w)*(q+t))
      (w*(p+q)+(-1-w)*(r+t)) ((-1-w)*p+q+r+w*t)
  map_add' x y := by
    rcases x with ⟨p,q,r,t⟩
    rcases y with ⟨P,Q,R,T⟩
    funext ij
    rcases ij with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> change _ = _ <;>
      simp [block, Prod.mk_add_mk, Pi.add_apply] <;> ring
  map_smul' k x := by
    rcases x with ⟨p,q,r,t⟩
    funext ij
    rcases ij with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> change _ = _ <;>
      simp [block, Prod.smul_mk, Pi.smul_apply, smul_eq_mul] <;> ring

lemma encode_supported (w : ℂ) (x : Four) : Supported (encode w x) := by
  rcases x with ⟨p,q,r,t⟩
  exact block_supported _ _ _ _

lemma pair_coordinates {w v : ℂ} (hne : w ≠ v) (a b : ℂ) :
    ∃ p q : ℂ, p+q = a ∧ w*p+v*q = b := by
  have h : w-v ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨(b-v*a)/(w-v), a-(b-v*a)/(w-v), by ring, ?_⟩
  field_simp [h]
  <;> ring

lemma encode_surj_supported {w : ℂ} (hw : w^2+w+1=0) {X : Mat}
    (hX : Supported X) : ∃ x : Four, encode w x = X := by
  let v := -1-w
  have hne : w ≠ v := by
    intro he
    have hlin : 2*w+1=0 := by dsimp [v] at he; linear_combination he
    have hh : (3 : ℂ) = 0 := by linear_combination 4*hw - (2*w+1)*hlin
    norm_num at hh
  obtain ⟨u,z,ha,hc⟩ := pair_coordinates hne (X (1,0)) (X (2,0))
  obtain ⟨U,Z,hb,hd⟩ := pair_coordinates hne (X (1,1)) (X (2,1))
  obtain ⟨p,q,hpq,hP⟩ := pair_coordinates hne u U
  obtain ⟨r,t,hrt,hR⟩ := pair_coordinates hne z Z
  refine ⟨(p,q,r,t), supported_ext (encode_supported _ _) hX ?_ ?_ ?_ ?_⟩
  · change p+q+r+t = _
    linear_combination hpq + hrt + ha
  · change w*(p+r)+v*(q+t) = _
    linear_combination hP + hR + hb
  · change w*(p+q)+v*(r+t) = _
    linear_combination w*hpq + v*hrt + hc
  · change v*p+q+r+w*t = _
    dsimp [v] at *
    linear_combination w*hP + (-1-w)*hR + hd - (p - q - r + t)*hw

def quad (x : Four) : ℂ := x.1*x.2.2.2 + x.2.1*x.2.2.1
def cube (x : Four) : ℂ := x.1^3 + x.2.1^3 + x.2.2.1^3 + x.2.2.2^3

lemma level_encode {w : ℂ} (hw : w^2+w+1=0) (x : Four) :
    level (encode w x) = 120 + 54*quad x + 12*cube x := by
  rcases x with ⟨p,q,r,t⟩
  let a := p+q+r+t
  let b := w*(p+r)+(-1-w)*(q+t)
  let c := w*(p+q)+(-1-w)*(r+t)
  let d := (-1-w)*p+q+r+w*t
  change level (block a b c d) = 120 + 54*(p*t+q*r) + 12*(p^3+q^3+r^3+t^3)
  rw [level_block]
  have hq : quadratic a b c d = 54*(p*t+q*r) := by
    dsimp [quadratic, a, b, c, d]
    linear_combination 18*(p^2-2*p*t+q^2-2*q*r+r^2+t^2)*hw
  have hc : cubic a b c d = 12*(p^3+q^3+r^3+t^3) := by
    dsimp [cubic, a, b, c, d]
    linear_combination -12*(p^3-p^2*t-p*t^2+q^3-q^2*r-q*r^2+r^3+t^3)*hw
  rw [hq,hc]

lemma level_equations {w : ℂ} (hw : w^2+w+1=0) (x : Four)
    (h : level (encode w x) = 120) (hn : level (encode w (-x)) = 120) :
    quad x = 0 ∧ cube x = 0 := by
  rw [level_encode hw] at h hn
  rcases x with ⟨p,q,r,t⟩
  change 120 + 54*(p*t+q*r) + 12*(p^3+q^3+r^3+t^3) = 120 at h
  change 120 + 54*((-p)*(-t)+(-q)*(-r)) + 12*((-p)^3+(-q)^3+(-r)^3+(-t)^3) = 120 at hn
  change p*t+q*r = 0 ∧ p^3+q^3+r^3+t^3 = 0
  constructor
  · linear_combination (h+hn)/108
  · linear_combination (h-hn)/24

lemma root : ∃ w : ℂ, w^2+w+1=0 := by
  let z := (↑(Real.sqrt 3) : ℂ) * Complex.I
  have hreal : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hcomplex : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by exact_mod_cast hreal
  have hz : z^2 = -3 := by
    dsimp [z]
    rw [mul_pow, hcomplex, Complex.I_sq]
    ring
  refine ⟨(z-1)/2, ?_⟩
  linear_combination hz/4

lemma cube_pair_zero {a b : ℂ} (h₁ : a*b=0) (h₂ : a^3+b^3=0) :
    a=0 ∧ b=0 := by
  rcases mul_eq_zero.mp h₁ with h | h
  · subst a
    exact ⟨rfl, by simpa using h₂⟩
  · subst b
    exact ⟨by simpa using h₂, rfl⟩

lemma axis_obstruction {p q c d : ℂ} (hp : p ≠ 0)
    (hy : c^3+d^3=0) (hcross : p*d+q*c=0)
    (haxis : (c*p)^3+(c*q)^3=0) : c=0 ∧ d=0 := by
  have h : 2*(p*d)^3=0 := by
    linear_combination p^3*hy - haxis +
      ((q*c)^2-(q*c)*(p*d)+(p*d)^2)*hcross
  have hd : d=0 := by
    by_contra hn
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero hp hn))) h
  have hc : c=0 := by simpa [hd] using hy
  exact ⟨hc,hd⟩

lemma first_kernel (M : Submodule ℂ Four)
    (hM : ∀ x ∈ M, quad x = 0 ∧ cube x = 0)
    {x : Four} (hx : x ∈ M) (hp : x.1 ≠ 0)
    {y : Four} (hy : y ∈ M) (ha : y.1 = 0) : y = 0 := by
  rcases x with ⟨p,q,r,t⟩
  rcases y with ⟨a,b,c,d⟩
  change p ≠ 0 at hp
  change a = 0 at ha
  subst a
  have hxq := (hM _ hx).1
  have ⟨hyq,hyc⟩ := hM _ hy
  have hsum := (hM _ (M.add_mem hx hy)).1
  change p*t+q*r=0 at hxq
  change 0*d+b*c=0 at hyq
  change (0 : ℂ)^3+b^3+c^3+d^3=0 at hyc
  change (p+0)*(t+d)+(q+b)*(r+c)=0 at hsum
  have hcross : p*d+q*c+b*r=0 := by
    linear_combination hsum - hxq - hyq
  have hbc : b*c=0 := by simpa using hyq
  rcases mul_eq_zero.mp hbc with hb | hc
  · subst b
    have hcross' : p*d+q*c=0 := by simpa using hcross
    have hz := (hM _ (M.sub_mem (M.smul_mem c hx) (M.smul_mem r hy))).2
    change (c*p-r*0)^3+(c*q-r*0)^3+(c*r-r*c)^3+(c*t-r*d)^3=0 at hz
    have hlast : c*t-r*d=0 := by
      apply (mul_eq_zero.mp (show p*(c*t-r*d)=0 by
        linear_combination c*hxq - r*hcross')).resolve_left hp
    have haxis : (c*p)^3+(c*q)^3=0 := by
      simpa [hlast, mul_comm c r] using hz
    obtain ⟨hc,hd⟩ := axis_obstruction hp (by simpa using hyc) hcross' haxis
    subst c
    subst d
    rfl
  · subst c
    have hcross' : p*d+r*b=0 := by simpa [mul_comm r b] using hcross
    have hz := (hM _ (M.sub_mem (M.smul_mem b hx) (M.smul_mem q hy))).2
    change (b*p-q*0)^3+(b*q-q*b)^3+(b*r-q*0)^3+(b*t-q*d)^3=0 at hz
    have hlast : b*t-q*d=0 := by
      apply (mul_eq_zero.mp (show p*(b*t-q*d)=0 by
        linear_combination b*hxq - q*hcross')).resolve_left hp
    have haxis : (b*p)^3+(b*r)^3=0 := by
      simpa [hlast, mul_comm b q] using hz
    obtain ⟨hb,hd⟩ := axis_obstruction hp (by simpa using hyc) hcross' haxis
    subst b
    subst d
    rfl

lemma rank_of_coordinate (M : Submodule ℂ Four) (f : Four →ₗ[ℂ] ℂ)
    (hf : ∀ x ∈ M, f x = 0 → x = 0) : Module.finrank ℂ M ≤ 1 := by
  have hi : Function.Injective (f.comp M.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have hzero : x = 0 := Subtype.ext (hf x x.property (LinearMap.mem_ker.mp hx))
    rw [hzero]
    exact zero_mem _
  simpa using LinearMap.finrank_le_finrank_of_injective hi

lemma rank_bound (M : Submodule ℂ Four)
    (hM : ∀ x ∈ M, quad x = 0 ∧ cube x = 0) : Module.finrank ℂ M ≤ 1 := by
  by_cases hp : ∃ x ∈ M, (x : Four).1 ≠ 0
  · obtain ⟨x,hx,hxp⟩ := hp
    let f : Four →ₗ[ℂ] ℂ := ⟨⟨Prod.fst, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact rank_of_coordinate M f (fun _ hy ha => first_kernel M hM hx hxp hy ha)
  · let f : Four →ₗ[ℂ] ℂ := ⟨⟨fun x => x.2.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    apply rank_of_coordinate M f
    rintro ⟨p,q,r,t⟩ hx ht
    change t=0 at ht
    have hz : p=0 := by
      by_contra hn
      exact hp ⟨(p,q,r,t),hx,hn⟩
    subst p
    subst t
    obtain ⟨hq,hc⟩ := hM _ hx
    change 0*0+q*r=0 at hq
    change (0 : ℂ)^3+q^3+r^3+0^3=0 at hc
    obtain ⟨rfl,rfl⟩ := cube_pair_zero (by simpa using hq) (by simpa using hc)
    rfl

lemma supported_level_rank :
    let good := fun L : Submodule ℂ Mat => ∀ X ∈ L, Supported X ∧ level X = 120
    (∀ L, good L → Module.finrank ℂ L ≤ 1) ∧
      ∃ L, good L ∧ Module.finrank ℂ L = 1 := by
  obtain ⟨w,hw⟩ := root
  dsimp only
  constructor
  · intro L hL
    let M := L.comap (encode w)
    have hM (x : Four) (hx : x ∈ M) : quad x = 0 ∧ cube x = 0 :=
      level_equations hw x (hL _ hx).2 (hL _ (M.neg_mem hx)).2
    let f : M →ₗ[ℂ] L :=
      ((encode w).comp M.subtype).codRestrict L (fun x => x.property)
    have hf : Function.Surjective f := by
      intro X
      obtain ⟨x,hx⟩ := encode_surj_supported hw (hL X X.property).1
      exact ⟨⟨x, by change encode w x ∈ L; rw [hx]; exact X.property⟩, Subtype.ext hx⟩
    exact (LinearMap.finrank_le_finrank_of_surjective hf).trans (rank_bound M hM)
  · let x : Four := (1,-1,0,0)
    let X := encode w x
    have hX : X ≠ 0 := by
      intro h
      have hv := congrFun h (1,1)
      change w*(1+0)+(-1-w)*(-1+0) = 0 at hv
      have hlin : 2*w+1=0 := by linear_combination hv
      have hh : (3 : ℂ) = 0 := by linear_combination 4*hw - (2*w+1)*hlin
      norm_num at hh
    refine ⟨ℂ ∙ X, ?_, finrank_span_singleton hX⟩
    intro Y hY
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hY
    change Supported (k • encode w x) ∧ level (k • encode w x) = 120
    rw [← map_smul]
    refine ⟨encode_supported _ _, ?_⟩
    rw [level_encode hw]
    change 120 + 54*((k*1)*(k*0)+(k*(-1))*(k*0)) +
      12*((k*1)^3+(k*(-1))^3+(k*0)^3+(k*0)^3)=120
    ring

end

end PEqualNP.Outside.L_lib_2135

theorem PEqualNP.Outside.L_lib_2135 : let good := fun L : Submodule ℂ (Fin 4 × Fin 5 → ℂ) =>
  ∀ X ∈ L, (∀ i, (∑ j, X (i,j)) = 0) ∧ (∀ j, (∑ i, X (i,j)) = 0) ∧
    (∀ i j, (i.val = 0 ∨ 3 ≤ j.val) → X (i,j) = 0) ∧
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1+X (i,f i))) = 120
(∀ L, good L → Module.finrank ℂ L ≤ 1) ∧
  ∃ L, good L ∧ Module.finrank ℂ L = 1 := by
  simpa only [PEqualNP.Outside.L_lib_2135.Supported, PEqualNP.Outside.L_lib_2135.level, and_assoc]
    using PEqualNP.Outside.L_lib_2135.supported_level_rank
