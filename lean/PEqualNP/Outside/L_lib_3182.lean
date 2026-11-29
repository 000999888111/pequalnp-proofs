import Mathlib
import PEqualNP.Defs
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.AdjoinRoot

namespace PEqualNP.Outside.L_lib_3182_aux

namespace CyclicMessages3182

open scoped BigOperators
noncomputable section

abbrev F := ZMod 2
abbrev Vec (k : ℕ) := Fin k → F

def differences {k : ℕ} {A : Type} (L : Vec k → A) : Set (Vec k) :=
  {z | ∃ x x', L x = L x' ∧ z = x-x'}

def hidden {k : ℕ} {A : Type} (L : Vec k → A) : Submodule F (Vec k) :=
  Submodule.span F (differences L)

theorem sub_mem {k : ℕ} {A : Type} (L : Vec k → A) (x y : Vec k) (h : L x = L y) :
    x-y ∈ hidden L := Submodule.subset_span ⟨x,y,h,rfl⟩

def FieldExact {k : ℕ} {A B : Type} (L : Vec k → A) (R : Vec k → B)
    (f : Vec k →ₗ[F] Vec k →ₗ[F] F) : Prop :=
  ∃ (p : Vec k → B → F) (q : Vec k → A → F), ∀ x y, p x (R y) + q y (L x) = f x y

/-- Exact local outputs on message fibres are equivalent to joint annihilation
    of their two difference spans. The bilinear form may be chosen after messaging. -/
theorem field_exact_iff {k : ℕ} {A B : Type} (L : Vec k → A) (R : Vec k → B)
    (f : Vec k →ₗ[F] Vec k →ₗ[F] F) :
    FieldExact L R f ↔ ∀ x ∈ hidden L, ∀ y ∈ hidden R, f x y = 0 := by
  classical
  constructor
  · rintro ⟨p,q,eq⟩
    have corners {x x' y y' : Vec k} (hl : L x = L x') (hr : R y = R y') :
        f (x-x') (y-y') = 0 := by
      simp only [map_sub,LinearMap.sub_apply,←eq,hl,hr]
      ring
    have one {y : Vec k} (hy : y ∈ differences R) :
        hidden L ≤ LinearMap.ker (f.flip y) := by
      apply Submodule.span_le.mpr
      rintro z ⟨x,x',hl,rfl⟩
      obtain ⟨v,v',hr,rfl⟩ := hy
      exact corners hl hr
    intro x hx
    have two : hidden R ≤ LinearMap.ker (f x) := by
      apply Submodule.span_le.mpr
      intro y hy
      exact one hy hx
    exact fun y hy => two hy
  · intro ortho
    let l := Function.invFun L
    let r := Function.invFun R
    have ll (x : Vec k) : L x = L (l (L x)) := Function.apply_invFun_apply.symm
    have rr (y : Vec k) : R y = R (r (R y)) := Function.apply_invFun_apply.symm
    refine ⟨fun x m => f x (r m),fun y m => f (l m) y - f (l m) (r (R y)),?_⟩
    intro x y
    have zero := ortho (x-l (L x)) (sub_mem L _ _ (ll x)) (y-r (R y)) (sub_mem R _ _ (rr y))
    simp only [map_sub,LinearMap.sub_apply] at zero
    linear_combination -zero

private theorem quot_card {k : ℕ} (U : Submodule F (Vec k)) [Fintype (Vec k ⧸ U)] :
    Fintype.card (Vec k ⧸ U) = 2^Module.finrank F (Vec k ⧸ U) := by
  simpa [F,ZMod.card] using (Module.card_eq_pow_finrank (K := F) (V := Vec k ⧸ U))

theorem dim_hidden {k a : ℕ} (L : Vec k → Fin (2^a)) : k ≤ a + Module.finrank F (hidden L) := by
  classical
  let U := hidden L
  let _ := Fintype.ofFinite (Vec k ⧸ U)
  let g (m : Fin (2^a)) := U.mkQ (Function.invFun L m)
  have surj : Function.Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := U.mkQ_surjective z
    refine ⟨L x,?_⟩
    exact (Submodule.Quotient.eq U).mpr (sub_mem L _ _ Function.apply_invFun_apply)
  have card := Fintype.card_le_of_surjective g surj
  rw [quot_card,Fintype.card_fin] at card
  have le : Module.finrank F (Vec k ⧸ U) ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card
  have dim := U.finrank_quotient_add_finrank
  have dk : Module.finrank F (Vec k) = k := by simp [Vec]
  change k ≤ a + Module.finrank F U
  omega

theorem labels {k a : ℕ} (U : Submodule F (Vec k)) (h : k ≤ a + Module.finrank F U) :
    ∃ L : Vec k → Fin (2^a), hidden L = U := by
  classical
  let _ := Fintype.ofFinite (Vec k ⧸ U)
  have dk : Module.finrank F (Vec k) = k := by simp [Vec]
  have dim := U.finrank_quotient_add_finrank
  have small : Fintype.card (Vec k ⧸ U) ≤ 2^a := by
    rw [quot_card]
    apply Nat.pow_le_pow_right (by decide)
    omega
  let enc := (Fintype.equivFin (Vec k ⧸ U)).toEmbedding.trans (Fin.castLEEmb small)
  let L (x : Vec k) := enc (U.mkQ x)
  refine ⟨L,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨x,y,eq,rfl⟩
    exact (Submodule.Quotient.eq U).mp (enc.injective eq)
  · intro x hx
    have eq : L x = L 0 := by
      apply congrArg enc
      exact (Submodule.Quotient.eq U).mpr (by simpa using hx)
    simpa using sub_mem L x 0 eq

end
end CyclicMessages3182

namespace CyclicCoord3182
open scoped Classical
noncomputable section

abbrev Word (k : ℕ) := Fin k → Bool

def hits {k : ℕ} (t : ℕ) (x y : Word k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i = true ∧ y ((finRotate k ^ t) i) = true)

def target {k : ℕ} (t : ℕ) (x y : Word k) := decide ((hits t x y).card % 2 = 1)

def Exact {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)) (t : ℕ) :=
  ∃ (p : Word k → Fin (2^b) → Bool) (q : Word k → Fin (2^a) → Bool),
    ∀ x y, xor (p x (R y)) (q y (L x)) = target t x y

def pack (a : ℕ) : Word a ≃ Fin (2^a) := Fintype.equivOfCardEq (by simp [Word])

def sendL (k a : ℕ) (x : Word k) := pack a (fun j =>
  if h : k-a+j.val < k then x ⟨k-a+j.val,h⟩ else false)

def sendR (k b : ℕ) (y : Word k) := pack b (fun j =>
  if h : j.val < k then y ⟨j.val,h⟩ else false)

def readL {k a : ℕ} (m : Fin (2^a)) (i : Fin k) : Bool :=
  if h : i.val-(k-a) < a then (pack a).symm m ⟨i.val-(k-a),h⟩ else false
def readR {k b : ℕ} (m : Fin (2^b)) (i : Fin k) : Bool :=
  if h : i.val < b then (pack b).symm m ⟨i.val,h⟩ else false

theorem read_left {k a : ℕ} (x : Word k) (i : Fin k) (hi : k-a ≤ i.val) :
    readL (sendL k a x) i = x i := by
  have ht : i.val-(k-a) < a := by have := i.isLt; omega
  have he : k-a+(i.val-(k-a)) = i.val := by omega
  simp [readL,sendL,ht,he,i.isLt]

theorem read_right {k b : ℕ} (y : Word k) (i : Fin k) (hi : i.val < b) :
    readR (sendR k b y) i = y i := by simp [readR,sendR,hi,i.isLt]

theorem rot_val {k : ℕ} (i : Fin k) (t : ℕ) (small : i.val+t < k) :
    ((finRotate k ^ t) i).val = i.val+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have old := ih (by omega)
    have ne : ((finRotate k ^ t) i).val + 1 < k := by omega
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add_one_of_lt' ne,old]
    omega

def testSide {k : ℕ} (S : Finset (Fin k)) (t : ℕ) (x y : Word k) :=
  decide (((hits t x y) ∩ S).card % 2 = 1)

theorem parity {k : ℕ} (d : Finset (Fin k)) (t : ℕ) (x y : Word k) :
    xor (testSide d t x y) (testSide dᶜ t x y) = target t x y := by
  let H := hits t x y
  have ea : H ∩ d = H.filter (· ∈ d) := by ext i; simp
  have eb : H ∩ dᶜ = H.filter (· ∉ d) := by ext i; simp
  change xor (decide ((H ∩ d).card % 2 = 1)) (decide ((H ∩ dᶜ).card % 2 = 1)) = decide (H.card % 2 = 1)
  rw [ea,eb,←Finset.card_filter_add_card_filter_not (s:=H) (fun i => i ∈ d)]
  generalize (H.filter (· ∈ d)).card = u
  generalize (H.filter (· ∉ d)).card = v
  by_cases hu : u % 2 = 1 <;> by_cases hv : v % 2 = 1 <;> simp [hu,hv] <;> omega

theorem safe {k a b t : ℕ}
    (covered : ∀ i : Fin k, i.val < k-a → ((finRotate k ^ t) i).val < b) :
    Exact (sendL k a) (sendR k b) t := by
  let D := Finset.univ.filter (fun i : Fin k => i.val < k-a)
  refine ⟨fun x v => testSide D t x (readR v),fun y u => testSide Dᶜ t (readL u) y,?_⟩
  intro x y
  have left : hits t x (readR (sendR k b y)) ∩ D = hits t x y ∩ D := by
    ext i
    by_cases hi : i.val < k-a
    · simp [hits,D,hi,read_right y _ (covered i hi)]
    · simp [D,hi]
  have right : hits t (readL (sendL k a x)) y ∩ Dᶜ = hits t x y ∩ Dᶜ := by
    ext i
    by_cases hi : i.val < k-a
    · have hn : ¬ k ≤ i.val + a := by omega
      simp [D,hn]
    · simp [hits,D,read_left (a:=a) x i (by omega)]
  simpa only [testSide,left,right] using parity D t x y

theorem exact_prefix {k a b h : ℕ} (budget : k+h ≤ a+b+1) :
    ∀ t < h, Exact (sendL k a) (sendR k b) t := by
  intro t ht
  apply safe
  intro i hi
  by_cases big : k ≤ b
  · exact lt_of_lt_of_le ((finRotate k ^ t) i).isLt big
  have small : i.val+t < k := by omega
  rw [rot_val i t small]
  omega

def spike {k : ℕ} (i : Fin k) : Word k := fun l => decide (l=i)

theorem sharp {k a b : ℕ} (ha : a<k) (hb : b<k) (hab : k≤a+b) :
    let h := a+b+1-k
    (∀ t<h, Exact (sendL k a) (sendR k b) t) ∧ ¬Exact (sendL k a) (sendR k b) h := by
  let h := a+b+1-k
  let i : Fin k := ⟨k-a-1,by omega⟩
  let j : Fin k := ⟨b,hb⟩
  have hi : i.val = k-a-1 := rfl
  have hj : j.val = b := rfl
  have eqj : i.val+h = j.val := by dsimp [h,i,j]; omega
  have turn : (finRotate k ^ h) i = j := Fin.ext ((rot_val i h (by omega)).trans eqj)
  let z : Word k := fun _ => false
  have hl : sendL k a (spike i) = sendL k a z := by
    apply (pack a).congr_arg
    funext l
    split
    · rename_i hh
      have hn : (⟨k-a+l.val,hh⟩ : Fin k) ≠ i := by
        intro he
        have := congrArg Fin.val he
        dsimp at this
        omega
      simp [spike,z,hn]
    · rfl
  have hr : sendR k b (spike j) = sendR k b z := by
    apply (pack b).congr_arg
    funext l
    split
    · rename_i hh
      have hn : (⟨l.val,hh⟩ : Fin k) ≠ j := by
        intro he
        have := congrArg Fin.val he
        dsimp at this
        have := l.isLt
        omega
      simp [spike,z,hn]
    · rfl
  have single : hits h (spike i) (spike j) = {i} := by
    ext l
    by_cases e : l=i <;> simp [hits,spike,e,turn]
  refine ⟨exact_prefix (by omega),?_⟩
  intro ⟨p,q,good⟩
  have e00 := good z z
  have e01 := good z (spike j)
  have e10 := good (spike i) z
  have e11 := good (spike i) (spike j)
  rw [hl,hr] at e11
  rw [hl] at e10
  rw [hr] at e01
  change _ = target h (spike i) (spike j) at e11
  rw [target,single] at e11
  rw [Finset.card_singleton] at e11
  simp [target,hits,z] at e00 e01 e10
  revert e00 e01 e10 e11
  cases p z (sendR k b z) <;> cases p (spike i) (sendR k b z) <;>
    cases q z (sendL k a z) <;> cases q (spike j) (sendL k a z) <;> decide

end
end CyclicCoord3182

namespace CyclicMessages3182
open scoped BigOperators
noncomputable section

def bit : Bool ≃ F where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def word {k : ℕ} : (Fin k → Bool) ≃ Vec k := Equiv.piCongrRight (fun _ => bit)

theorem xor_bit (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide +kernel

def twist {k : ℕ} (π : Equiv.Perm (Fin k)) : Vec k →ₗ[F] Vec k →ₗ[F] F where
  toFun x :=
    { toFun := fun y => ∑ i, x i * y (π i)
      map_add' := fun y z => by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c y => by
        change (∑ i, x i * (c * y (π i))) = c * ∑ i, x i * y (π i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change (∑ i, (x i+z i)*y (π i)) = (∑ i, x i * y (π i)) + ∑ i, z i*y (π i)
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change (∑ i, (c*x i)*y (π i)) = c * ∑ i, x i*y (π i)
    simp [Finset.mul_sum,mul_assoc]

theorem bit_target {k : ℕ} (t : ℕ) (x y : Fin k → Bool) :
    bit (CyclicCoord3182.target t x y) = twist (finRotate k ^ t) (word x) (word y) := by
  let H := CyclicCoord3182.hits t x y
  have count (n : ℕ) : bit (decide (n % 2=1)) = (n : F) := by
    rw [← ZMod.natCast_mod n 2]
    rcases (show n % 2=0 ∨ n % 2=1 by omega) with h|h <;> simp [h,bit]
  change bit (decide (H.card % 2=1)) = ∑ i, bit (x i)*bit (y ((finRotate k ^ t) i))
  rw [count]
  change ((Finset.univ.filter (fun i => x i = true ∧ y ((finRotate k ^ t) i) = true)).card : F) = _
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y ((finRotate k ^ t) i) <;> simp [bit]

/-- The exact public-rotation condition on Boolean words is precisely
    perpendicularity for the hidden spans in binary vector space. -/
theorem bits_exact_iff {k a b : ℕ} (L : (Fin k → Bool) → Fin (2^a)) (R : (Fin k → Bool) → Fin (2^b)) (t : ℕ) :
    CyclicCoord3182.Exact L R t ↔
      ∀ u ∈ hidden (L ∘ word.symm), ∀ v ∈ hidden (R ∘ word.symm),
        (∑ i, u i * v ((finRotate k ^ t) i)) = 0 := by
  let π := finRotate k ^ t
  change _ ↔ ∀ u ∈ hidden (L ∘ word.symm), ∀ v ∈ hidden (R ∘ word.symm), twist π u v = 0
  rw [← field_exact_iff]
  constructor
  · rintro ⟨p,q,correct⟩
    refine ⟨fun x m => bit (p (word.symm x) m),fun y m => bit (q (word.symm y) m),?_⟩
    intro x y
    have h := congrArg bit (correct (word.symm x) (word.symm y))
    simpa only [xor_bit,bit_target,Equiv.apply_symm_apply,Function.comp_apply,π] using h
  · rintro ⟨p,q,correct⟩
    refine ⟨fun x m => bit.symm (p (word x) m),fun y m => bit.symm (q (word y) m),?_⟩
    intro x y
    apply bit.injective
    rw [xor_bit,bit_target,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,π] using correct (word x) (word y)

theorem bool_labels {k a : ℕ} (U : Submodule F (Vec k)) (h : k ≤ a + Module.finrank F U) :
    ∃ L : (Fin k → Bool) → Fin (2^a), hidden (L ∘ word.symm) = U := by
  obtain ⟨f,eq⟩ := labels U h
  refine ⟨f ∘ word,?_⟩
  have same : (f ∘ word) ∘ word.symm = f := by funext x; simp
  rw [same,eq]

end
end CyclicMessages3182

namespace CyclicIdeals3182

abbrev K := ZMod 2
abbrev Vec (k : ℕ) := Fin k → K

def rot (k : ℕ) : Vec k ≃ₗ[K] Vec k where
  toFun v i := v (finRotate k i)
  invFun v i := v ((finRotate k).symm i)
  left_inv v := by funext i; exact congrArg v ((finRotate k).apply_symm_apply i)
  right_inv v := by funext i; exact congrArg v ((finRotate k).symm_apply_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rot_apply (k : ℕ) (v : Vec k) (i : Fin k) :
    rot k v i = v (finRotate k i) := rfl

@[simp] theorem rot_pow_apply (k t : ℕ) (v : Vec k) (i : Fin k) :
    (rot k ^ t) v i = v ((finRotate k ^ t) i) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,rot_apply,pow_succ',Equiv.Perm.mul_apply]

end CyclicIdeals3182

namespace CyclicOrth3182
noncomputable section
abbrev K := ZMod 2
abbrev Vec (k : ℕ) := Fin k → K
abbrev Space (k : ℕ) := Submodule K (Vec k)

def perp {k : ℕ} (S : Space k) : Space k :=
  S.dualAnnihilator.comap (Pi.basisFun K (Fin k)).toDualEquiv.toLinearMap

theorem pair {k : ℕ} (x y : Vec k) :
    (Pi.basisFun K (Fin k)).toDualEquiv x y = ∑ i, x i * y i := by
  let b := Pi.basisFun K (Fin k)
  change (b.toDual x) y = _
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum,map_smul,b.toDual_apply_left,smul_eq_mul]
  simp [b,mul_comm]

theorem mem_perp {k : ℕ} (S : Space k) (x : Vec k) :
    x ∈ perp S ↔ ∀ y ∈ S, ∑ i, x i * y i = 0 := by
  change (Pi.basisFun K (Fin k)).toDualEquiv x ∈ S.dualAnnihilator ↔ _
  simp only [Submodule.mem_dualAnnihilator,pair]

theorem dim_perp {k : ℕ} (S : Space k) :
    Module.finrank K S + Module.finrank K (perp S) = k := by
  let e := (Pi.basisFun K (Fin k)).toDualEquiv
  have hd := (e.submoduleMap (perp S)).finrank_eq
  have he : (perp S).map e.toLinearMap = S.dualAnnihilator := by
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  rw [he] at hd
  rw [hd]
  simpa [Vec] using Subspace.finrank_add_finrank_dualAnnihilator_eq S

end
end CyclicOrth3182

namespace CyclicGrowth3182

open Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def window (T : Module.End K M) (V : Submodule K M) : ℕ → Submodule K M
  | 0 => ⊥
  | h+1 => V ⊔ (window T V h).map T

variable (T : Module.End K M) (V : Submodule K M)

theorem map_orbit (t : ℕ) : (V.map (T^t)).map T = V.map (T^(t+1)) := by
  rw [pow_succ', ←Submodule.map_comp]
  rfl

theorem window_succ_last (h : ℕ) :
    window T V (h+1) = window T V h ⊔ V.map (T^h) := by
  induction h with
  | zero => simp [window, Module.End.one_eq_id]
  | succ h ih =>
    change V ⊔ (window T V (h+1)).map T = (V ⊔ (window T V h).map T) ⊔ V.map (T^(h+1))
    rw [ih,Submodule.map_sup,map_orbit, sup_assoc]

theorem window_mono : Monotone (window T V) :=
  monotone_nat_of_le_succ fun h => (window_succ_last T V h).symm ▸ le_sup_left

theorem window_le_iff {h : ℕ} {U : Submodule K M} :
    window T V h ≤ U ↔ ∀ t < h, V.map (T^t) ≤ U := by
  induction h with
  | zero => simp [window]
  | succ h ih =>
    rw [window_succ_last,sup_le_iff,ih]
    constructor
    · rintro ⟨prev,last⟩ t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with a|rfl
      · exact prev t a
      · exact last
    · intro all
      exact ⟨fun t ht => all t (by omega),all h (by omega)⟩

theorem base_le {h : ℕ} (hh : 0<h) : V ≤ window T V h := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact le_sup_left

theorem closed_of_equal {h : ℕ} (eq : window T V h = window T V (h+1)) :
    (window T V h).map T ≤ window T V h := by
  conv_rhs => rw [eq]
  exact le_sup_right

theorem orbit_le_of_closed {h : ℕ} (hh : 0<h)
    (hc : (window T V h).map T ≤ window T V h) (t : ℕ) : V.map (T^t) ≤ window T V h := by
  induction t with
  | zero => simpa [Module.End.one_eq_id] using base_le T V hh
  | succ t ih => exact (map_orbit T V t) ▸ (Submodule.map_mono ih).trans hc

variable [FiniteDimensional K M]

theorem closed_of_dim_eq {h : ℕ}
    (hi : finrank K (window T V h) = finrank K (window T V (h+1))) :
    (window T V h).map T ≤ window T V h :=
  closed_of_equal T V (Submodule.eq_of_le_of_finrank_eq (window_mono T V (Nat.le_succ h)) hi)

theorem eq_later_of_dim_eq {h j : ℕ} (hh : 0<h) (hj : h≤j)
    (hi : finrank K (window T V h) = finrank K (window T V (h+1))) :
    window T V j = window T V h :=
  le_antisymm ((window_le_iff T V).2 fun t _ =>
    orbit_le_of_closed T V hh (closed_of_dim_eq T V hi) t) (window_mono T V hj)

theorem growth_or_closed (h : ℕ) :
    finrank K V + h ≤ finrank K (window T V (h+1)) ∨
      (window T V (h+1)).map T ≤ window T V (h+1) := by
  induction h with
  | zero => exact Or.inl (Submodule.finrank_mono (base_le T V (Nat.zero_lt_succ 0)))
  | succ h ih =>
    have inc := window_mono T V (Nat.le_succ (h+1))
    by_cases eq : window T V (h+1) = window T V (h+2)
    · right
      have prev := closed_of_equal T V eq
      rwa [eq] at prev
    · have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inc eq)
      rcases ih with grow | shut
      · exact Or.inl (Nat.succ_le_of_lt (lt_of_le_of_lt grow strict))
      · exact (eq (le_antisymm inc (sup_le (base_le T V (Nat.succ_pos h)) shut))).elim

theorem growth_or_stable {h : ℕ} (hh : 0<h) :
    finrank K V + h - 1 ≤ finrank K (window T V h) ∨
      ∀ t, V.map (T^t) ≤ window T V h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rcases growth_or_closed T V j with grow | shut
  · left
    change (finrank K V+j)+1-1 ≤ finrank K (window T V (j+1))
    simpa only [Nat.add_sub_cancel] using grow
  · exact Or.inr (orbit_le_of_closed T V hh shut)

theorem invariant_of_short (e : M ≃ₗ[K] M) (V : Submodule K M) {h : ℕ} (hh : 0<h)
    (small : finrank K (window e.toLinearMap V h) < finrank K V + h - 1) :
    (window e.toLinearMap V h).map e.toLinearMap = window e.toLinearMap V h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rcases growth_or_closed e.toLinearMap V j with grow | shut
  · change finrank K (window e.toLinearMap V (j+1)) < (finrank K V+j)+1-1 at small
    rw [Nat.add_sub_cancel] at small
    exact (not_lt_of_ge grow small).elim
  · exact Submodule.eq_of_le_of_finrank_eq shut (e.finrank_map_eq _)

theorem increments (e : M ≃ₗ[K] M) (V : Submodule K M) (h : ℕ) :
    let W := window e.toLinearMap V
    finrank K (W (h+2)) - finrank K (W (h+1)) ≤
      finrank K (W (h+1)) - finrank K (W h) := by
  let W := window e.toLinearMap V
  change finrank K (W (h+2)) - finrank K (W (h+1)) ≤ finrank K (W (h+1)) - finrank K (W h)
  have step (j : ℕ) : finrank K (W (j+1)) + finrank K (V ⊓ (W j).map e.toLinearMap : Submodule K M) =
      finrank K V + finrank K (W j) := by
    change finrank K (V ⊔ (W j).map e.toLinearMap : Submodule K M) + _ = _
    rw [Submodule.finrank_sup_add_finrank_inf_eq,e.finrank_map_eq]
  have sub := Submodule.map_mono (f:=e.toLinearMap) (window_mono e.toLinearMap V (Nat.le_succ h))
  have rank := Submodule.finrank_mono (inf_le_inf_left V sub)
  change finrank K (V ⊓ (W h).map e.toLinearMap : Submodule K M) ≤ finrank K (V ⊓ (W (h+1)).map e.toLinearMap : Submodule K M) at rank
  have prev := step h
  have next := step (h+1)
  change finrank K (W (h+2)) + finrank K (V ⊓ (W (h+1)).map e.toLinearMap : Submodule K M) =
    finrank K V + finrank K (W (h+1)) at next
  omega

end CyclicGrowth3182

namespace CyclicAssembly3182
open CyclicCoord3182 CyclicMessages3182 CyclicOrth3182 CyclicGrowth3182
open CyclicIdeals3182 (rot)
noncomputable section

abbrev T (k : ℕ) := (rot k).toLinearMap
abbrev Mask {k a : ℕ} (L : Word k → Fin (2^a)) := hidden (L ∘ word.symm)
abbrev P (k : ℕ) : Polynomial F := Polynomial.X ^ k - 1

theorem shift_at {k : ℕ} (t : ℕ) (v : CyclicMessages3182.Vec k) (i : Fin k) :
    (T k ^ t) v i = v ((finRotate k ^ t) i) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,pow_succ',Equiv.Perm.mul_apply]
    rfl

theorem exact_map {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)) (t : ℕ) :
    Exact L R t ↔ (Mask R).map (T k ^ t) ≤ perp (Mask L) := by
  rw [bits_exact_iff]
  constructor
  · intro ortho z hz
    obtain ⟨v,hv,rfl⟩ := hz
    apply (mem_perp _ _).2
    intro u hu
    simpa only [shift_at,mul_comm] using ortho u hu v hv
  · intro ortho u hu v hv
    have h := (mem_perp _ _).1 (ortho (Submodule.mem_map_of_mem hv)) u hu
    simpa only [shift_at,mul_comm] using h

theorem short_window {k a b h : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (hh : 0<h) (small : a+b+1 < k+h) (tests : ∀ t<h, Exact L R t) :
    let W := window (T k) (Mask R) h
    W.map (T k) = W ∧ k ≤ b + Module.finrank F W ∧ Module.finrank F W ≤ a ∧
      (∀ t, Exact L R t) := by
  let U := Mask L
  let V := Mask R
  let W := window (T k) V h
  have hw : W ≤ perp U := (window_le_iff _ _).2 fun t ht => (exact_map _ _ _).1 (tests t ht)
  have hdim : Module.finrank F W ≤ Module.finrank F (perp U) := Submodule.finrank_mono hw
  have du := dim_hidden (L ∘ word.symm)
  have dv := dim_hidden (R ∘ word.symm)
  change k ≤ a + Module.finrank F U at du
  change k ≤ b + Module.finrank F V at dv
  have dperp : Module.finrank F U + Module.finrank F (perp U) = k := dim_perp U
  have low : Module.finrank F W ≤ a := by omega
  have high : k ≤ b + Module.finrank F W := by
    have hv : Module.finrank F V ≤ Module.finrank F W := Submodule.finrank_mono (base_le _ _ hh)
    omega
  have gap : Module.finrank F W < Module.finrank F V + h - 1 := by omega
  have stable : W.map (T k) = W := invariant_of_short (rot k) V hh gap
  refine ⟨stable,high,low,fun t => (exact_map _ _ _).2 ?_⟩
  exact (orbit_le_of_closed _ _ hh stable.le t).trans hw

theorem from_space {k a b : ℕ} (W : Space k) (closed : W.map (T k) ≤ W)
    (hi : k ≤ b + Module.finrank F W) (lo : Module.finrank F W ≤ a) :
    ∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)), ∀ t, Exact L R t := by
  have dims : Module.finrank F W + Module.finrank F (perp W) = k := dim_perp W
  obtain ⟨L,hl⟩ := bool_labels (a:=a) (perp W) (dims.symm.le.trans (Nat.add_le_add_right lo _))
  obtain ⟨R,hr⟩ := bool_labels (a:=b) W hi
  have orbit (t : ℕ) : W.map (T k ^ t) ≤ W := by
    induction t with
    | zero => simp [Module.End.one_eq_id]
    | succ t ih => exact (map_orbit (T k) W t) ▸ (Submodule.map_mono ih).trans closed
  refine ⟨L,R,fun t => (exact_map _ _ _).2 ?_⟩
  change (hidden _).map _ ≤ perp (hidden _)
  rw [hl,hr]
  intro z hz
  apply (mem_perp _ _).2
  intro u hu
  simpa only [mul_comm] using (mem_perp _ _).1 hu z (orbit t hz)

theorem solve {k : ℕ}
    (forward : ∀ W : Space k, W.map (T k) = W →
      ∃ f : Polynomial F, f.Monic ∧ f ∣ P k ∧ f.natDegree = Module.finrank F W)
    (backward : ∀ f : Polynomial F, f.Monic → f ∣ P k →
      ∃ W : Space k, W.map (T k) ≤ W ∧ Module.finrank F W = f.natDegree)
    (a b : ℕ) :
    (∀ h : ℕ, 0<h →
      ((∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)), ∀ t<h, Exact L R t) ↔
       k+h ≤ a+b+1 ∨ ∃ f : Polynomial F, f.Monic ∧ f ∣ P k ∧ k≤b+f.natDegree ∧ f.natDegree≤a)) ∧
    (∀ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)) (h : ℕ), 0<h → a+b+1<k+h →
        (∀ t<h, Exact L R t) → ∀ t, Exact L R t) ∧
    (a<k → b<k → k≤a+b → ∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)),
      let h := a+b+1-k
      (∀ t<h, Exact L R t) ∧ ¬Exact L R h) := by
  refine ⟨?_,fun L R h hh sm pre => (short_window L R hh sm pre).2.2.2,?_⟩
  · intro h hh
    constructor
    · rintro ⟨L,R,pre⟩
      by_cases budget : k+h≤a+b+1
      · exact Or.inl budget
      · obtain ⟨stable,hi,lo,_⟩ := short_window L R hh (by omega) pre
        obtain ⟨f,hm,hd,deg⟩ := forward _ stable
        exact Or.inr ⟨f,hm,hd,deg ▸ hi,deg ▸ lo⟩
    · rintro (budget | ⟨f,hm,hd,hi,lo⟩)
      · exact ⟨sendL k a,sendR k b,exact_prefix budget⟩
      · obtain ⟨W,closed,deg⟩ := backward f hm hd
        obtain ⟨L,R,all⟩ := from_space W closed (deg ▸ hi) (deg ▸ lo)
        exact ⟨L,R,fun t _ => all t⟩
  · exact fun ha hb hab => ⟨sendL k a,sendR k b,sharp ha hb hab⟩

end
end CyclicAssembly3182

namespace CyclicIdeals3182

open Polynomial Module
open scoped Polynomial Classical
noncomputable section

def modulus (k : ℕ) : K[X] := X^k-1

theorem monic_modulus {k : ℕ} (hk : 0 < k) : (modulus k).Monic :=
  monic_X_pow_sub_one (Nat.ne_of_gt hk)

@[simp] theorem degree_modulus (k : ℕ) : (modulus k).natDegree = k := by
  simpa [modulus] using (natDegree_X_pow_sub_C (n:=k) (1 : K))

def basis {k : ℕ} (hk : 0 < k) : Basis (Fin k) K (AdjoinRoot (modulus k)) :=
  (AdjoinRoot.powerBasis' (monic_modulus hk)).basis.reindex (finCongr (degree_modulus k))

theorem basis_eq {k : ℕ} (hk : 0 < k) (i : Fin k) : basis hk i = (AdjoinRoot.root (modulus k))^i.val := by
  unfold basis
  rw [Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def toRing {k : ℕ} (hk : 0 < k) : Vec k ≃ₗ[K] AdjoinRoot (modulus k) := (basis hk).equivFun.symm

theorem toRing_eq {k : ℕ} (hk : 0 < k) (v : Vec k) :
    toRing hk v = ∑ i, v i • (AdjoinRoot.root (modulus k))^i.val := by
  simp [toRing,Basis.equivFun_symm_apply,basis_eq]

theorem root_pow (k : ℕ) : (AdjoinRoot.root (modulus k))^k=1 := by
  have e := AdjoinRoot.mk_self (f := modulus k)
  change AdjoinRoot.mk (modulus k) (X^k-1) = 0 at e
  rw [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] at e
  exact e

private theorem rotate_power {k : ℕ} (i : Fin k) :
    (AdjoinRoot.root (modulus k))^(finRotate k i).val =
      AdjoinRoot.root (modulus k) * (AdjoinRoot.root (modulus k))^i.val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    by_cases eq : i = Fin.last k
    · subst i
      rw [finRotate_last,Fin.val_zero,pow_zero,←pow_succ']
      exact (root_pow (k+1)).symm
    · rw [coe_finRotate_of_ne_last eq,pow_succ']

theorem mult_rotate {k : ℕ} (hk : 0 < k) (v : Vec k) :
    AdjoinRoot.root (modulus k) * toRing hk (rot k v) = toRing hk v := by
  rw [toRing_eq,toRing_eq,Finset.mul_sum]
  simp_rw [rot_apply,mul_smul_comm,←rotate_power]
  exact Fintype.sum_equiv (finRotate k) _ _ (fun _ => rfl)

theorem mult_inverse {k : ℕ} (hk : 0 < k) (v : Vec k) :
    AdjoinRoot.root (modulus k) * toRing hk v = toRing hk ((rot k).symm v) := by
  simpa only [LinearEquiv.apply_symm_apply] using mult_rotate hk ((rot k).symm v)

def coefficients {k : ℕ} (hk : 0 < k) : K[X] →ₗ[K] Vec k :=
  (toRing hk).symm.toLinearMap.comp (AdjoinRoot.mkₐ (modulus k)).toLinearMap

@[simp] theorem toRing_coefficients {k : ℕ} (hk : 0 < k) (p : K[X]) :
    toRing hk (coefficients hk p) = AdjoinRoot.mk (modulus k) p :=
  (toRing hk).apply_symm_apply _

theorem coefficients_surjective {k : ℕ} (hk : 0 < k) : Function.Surjective (coefficients hk) := by
  intro v
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (toRing hk v)
  exact ⟨p,(toRing hk).injective (by simpa using hp)⟩

theorem coeff_X {k : ℕ} (hk : 0 < k) (p : K[X]) :
    coefficients hk (X*p) = (rot k).symm (coefficients hk p) := by
  apply (toRing hk).injective
  rw [toRing_coefficients,map_mul,AdjoinRoot.mk_X,←mult_inverse,toRing_coefficients]

def projection {p f : K[X]} (hp : p ∣ f) : AdjoinRoot f →ₐ[K] AdjoinRoot p where
  __ := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hp)
  commutes' _ := rfl

@[simp] theorem projection_mk {p f : K[X]} (hp : p ∣ f) (t : K[X]) :
    projection hp (AdjoinRoot.mk f t) = AdjoinRoot.mk p t := rfl

theorem projection_surjective {p f : K[X]} (hp : p ∣ f) : Function.Surjective (projection hp) := by
  intro x
  obtain ⟨t,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk f t,rfl⟩

def project {k : ℕ} (hk : 0 < k) {p : K[X]} (hp : p ∣ modulus k) : Vec k →ₗ[K] AdjoinRoot p :=
  (projection hp).toLinearMap.comp (toRing hk).toLinearMap

theorem project_surjective {k : ℕ} (hk : 0 < k) {p : K[X]} (hp : p ∣ modulus k) :
    Function.Surjective (project hk hp) := (projection_surjective hp).comp (toRing hk).surjective

@[simp] theorem proj_coeff {k : ℕ} (hk : 0 < k) {p : K[X]} (hp : p ∣ modulus k) (t : K[X]) :
    project hk hp (coefficients hk t) = AdjoinRoot.mk p t := by
  change projection hp (toRing hk (coefficients hk t)) = _
  rw [toRing_coefficients,projection_mk]

theorem project_dim {k : ℕ} (hk : 0 < k) {p : K[X]} (hp : p ∣ modulus k) :
    p.natDegree + finrank K (LinearMap.ker (project hk hp)) = k := by
  have rank := LinearMap.finrank_range_add_finrank_ker (project hk hp)
  rw [LinearMap.range_eq_top.mpr (project_surjective hk hp),finrank_top] at rank
  change finrank K (K[X] ⧸ Ideal.span {p}) + _ = _ at rank
  simpa only [finrank_quotient_span_eq_natDegree,Module.finrank_pi, Fintype.card_fin] using rank

end
end CyclicIdeals3182

namespace CyclicIdeals3182

open Polynomial Module
open scoped Polynomial Classical
noncomputable section

private theorem multiple_mem {k : ℕ} (hk : 0 < k) (S : Submodule K (Vec k))
    (closed : ∀ v ∈ S, (rot k).symm v ∈ S) (q : K[X])
    (hq : coefficients hk q ∈ S) (a : K[X]) : coefficients hk (a*q) ∈ S := by
  induction a using Polynomial.induction_on with
  | C c =>
    rw [←Polynomial.smul_eq_C_mul,map_smul]
    exact S.smul_mem c hq
  | add u v hu hv =>
    rw [add_mul,map_add]
    exact S.add_mem hu hv
  | monomial i c hi =>
    have eq : C c * X^(i+1)*q = X*(C c * X^i*q) := by rw [pow_succ]; ring
    rw [eq,coeff_X]
    exact closed _ hi

private def inverseIdeal {k : ℕ} (hk : 0 < k) (S : Submodule K (Vec k))
    (closed : ∀ v ∈ S, (rot k).symm v ∈ S) : Ideal K[X] where
  __ := (S.comap (coefficients hk)).toAddSubmonoid
  smul_mem' := fun a q hq => multiple_mem hk S closed q hq a

theorem divisor_of_closed {k : ℕ} (hk : 0 < k) (S : Submodule K (Vec k))
    (closed : ∀ v ∈ S, (rot k).symm v ∈ S) :
    ∃ p : K[X], p.Monic ∧ p ∣ modulus k ∧ p.natDegree + finrank K S = k := by
  let I := inverseIdeal hk S closed
  have mem_mod : modulus k ∈ I := by
    change coefficients hk (modulus k) ∈ S
    have zero : coefficients hk (modulus k) = 0 := by
      apply (toRing hk).injective
      rw [toRing_coefficients,AdjoinRoot.mk_self,map_zero]
    rw [zero]
    exact S.zero_mem
  have ne : I ≠ ⊥ := by
    intro e
    exact (monic_modulus hk).ne_zero ((Ideal.mem_bot).mp (e ▸ mem_mod))
  obtain ⟨p,mon,span⟩ := Polynomial.exists_monic_span I ne
  have member (a : K[X]) : coefficients hk a ∈ S ↔ p ∣ a := by
    change a ∈ I ↔ _
    rw [span,Ideal.mem_span_singleton]
  have dv : p ∣ modulus k := (member _).1 mem_mod
  have eq : LinearMap.ker (project hk dv) = S := by
    ext v
    obtain ⟨a,rfl⟩ := coefficients_surjective hk v
    rw [LinearMap.mem_ker,proj_coeff,AdjoinRoot.mk_eq_zero,member]
  exact ⟨p,mon,dv,eq ▸ project_dim hk dv⟩

theorem divisor_of_invariant {k : ℕ} (hk : 0 < k) (S : Submodule K (Vec k))
    (eq : S.map (rot k).toLinearMap = S) :
    ∃ f : K[X], f.Monic ∧ f ∣ modulus k ∧ f.natDegree = finrank K S := by
  have closed (v : Vec k) (hv : v ∈ S) : (rot k).symm v ∈ S := by
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp (eq.symm ▸ hv)
    rw [←he]
    simpa using hu
  obtain ⟨p,hp,⟨f,eqf⟩,dim⟩ := divisor_of_closed hk S closed
  have mf : f.Monic := hp.of_mul_monic_left (eqf ▸ monic_modulus hk)
  have degree : k = p.natDegree + f.natDegree := by
    rw [←degree_modulus k,eqf,Polynomial.natDegree_mul hp.ne_zero mf.ne_zero]
  exact ⟨f,mf,⟨p,eqf.trans (mul_comm _ _)⟩,by omega⟩

end
end CyclicIdeals3182

namespace CyclicIdeals3182

open Polynomial Module
open scoped Polynomial Classical
noncomputable section

/-- Complementary monic factors exchange dimension and codimension. -/
theorem complement_factor {k : ℕ} (hk : 0 < k) {f : K[X]} (fm : f.Monic)
    (fd : f ∣ modulus k) :
    ∃ g : K[X], g.Monic ∧ g ∣ modulus k ∧ f.natDegree + g.natDegree = k := by
  obtain ⟨g,eq⟩ := fd
  have gm : g.Monic := fm.of_mul_monic_left (by rw [←eq]; exact monic_modulus hk)
  refine ⟨g,gm,⟨f,eq.trans (mul_comm f g)⟩,?_⟩
  rw [←Polynomial.natDegree_mul fm.ne_zero gm.ne_zero,←eq,degree_modulus]

theorem kernel_invariant {k : ℕ} (hk : 0 < k) {p : K[X]} (hp : p ∣ modulus k) :
    (LinearMap.ker (project hk hp)).map (rot k).toLinearMap = LinearMap.ker (project hk hp) := by
  let S := LinearMap.ker (project hk hp)
  have inverse_closed (v : Vec k) (hv : v ∈ S) : (rot k).symm v ∈ S := by
    change project hk hp v = 0 at hv
    change projection hp (toRing hk ((rot k).symm v)) = 0
    rw [←mult_inverse,map_mul]
    change _ * project hk hp v = 0
    rw [hv,mul_zero]
  have le : S ≤ S.map (rot k).toLinearMap := by
    intro v hv
    exact ⟨(rot k).symm v,inverse_closed v hv,(rot k).apply_symm_apply v⟩
  exact (Submodule.eq_of_le_of_finrank_le le ((rot k).finrank_map_eq S).le).symm

theorem invariant_of_divisor {k : ℕ} (hk : 0 < k) {f : K[X]} (fm : f.Monic)
    (fd : f ∣ modulus k) :
    ∃ S : Submodule K (Vec k), S.map (rot k).toLinearMap = S ∧ finrank K S = f.natDegree := by
  obtain ⟨g,_,gd,degrees⟩ := complement_factor hk fm fd
  refine ⟨LinearMap.ker (project hk gd),kernel_invariant hk gd,?_⟩
  have dims := project_dim hk gd
  omega

end
end CyclicIdeals3182

namespace CyclicFinal3182
open CyclicCoord3182 CyclicMessages3182 CyclicAssembly3182
noncomputable section

theorem result {k : ℕ} (hk : 0<k) (a b : ℕ) :
    (∀ h : ℕ, 0<h →
      ((∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)), ∀ t<h, Exact L R t) ↔
       k+h ≤ a+b+1 ∨ ∃ f : Polynomial F, f.Monic ∧ f ∣ P k ∧ k≤b+f.natDegree ∧ f.natDegree≤a)) ∧
    (∀ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)) (h : ℕ), 0<h → a+b+1<k+h →
        (∀ t<h, Exact L R t) → ∀ t, Exact L R t) ∧
    (a<k → b<k → k≤a+b → ∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)),
      let h := a+b+1-k
      (∀ t<h, Exact L R t) ∧ ¬Exact L R h) := by
  apply solve (fun W hW => CyclicIdeals3182.divisor_of_invariant hk W hW)
  intro f fm fd
  obtain ⟨W,eq,dim⟩ := CyclicIdeals3182.invariant_of_divisor hk fm fd
  exact ⟨W,eq.le,dim⟩

end
end CyclicFinal3182

end PEqualNP.Outside.L_lib_3182_aux

open PEqualNP.Outside.L_lib_3182_aux in
theorem PEqualNP.Outside.L_lib_3182 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : ℕ, 0 < k →
  let I := Fin k
  let W := I → Bool
  let shift := finRotate k
  let target := fun (t : ℕ) (x y : W) => decide
    (((Finset.univ.filter (fun i : I => x i = true ∧ y ((shift^t) i) = true)).card % 2) = 1)
  ∀ a b : ℕ,
    let exact := fun (L : W → Fin (2^a)) (R : W → Fin (2^b)) (t : ℕ) =>
      ∃ (p : W → Fin (2^b) → Bool) (q : W → Fin (2^a) → Bool),
        ∀ x y, Bool.xor (p x (R y)) (q y (L x)) = target t x y
    let modPoly : Polynomial (ZMod 2) := Polynomial.X^k - 1
    (∀ h : ℕ, 0 < h →
      ((∃ L R, ∀ t < h, exact L R t) ↔
        k+h ≤ a+b+1 ∨ ∃ f : Polynomial (ZMod 2),
          f.Monic ∧ f ∣ modPoly ∧ k ≤ b+f.natDegree ∧ f.natDegree ≤ a)) ∧
    (∀ (L : W → Fin (2^a)) (R : W → Fin (2^b)) (h : ℕ),
      0 < h → a+b+1 < k+h → (∀ t < h, exact L R t) → ∀ t, exact L R t) ∧
    (a < k → b < k → k ≤ a+b →
       ∃ L R, let h := a+b+1-k
              (∀ t < h, exact L R t) ∧ ¬ exact L R h) := by
  dsimp only
  intro k hk a b
  have result := CyclicFinal3182.result hk a b
  unfold CyclicCoord3182.Exact CyclicCoord3182.target CyclicCoord3182.hits at result
  convert! result using 1 <;> congr! (config := .unfoldSameFun)
