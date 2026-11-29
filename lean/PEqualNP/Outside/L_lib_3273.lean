import Mathlib
import PEqualNP.Defs
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_3273_aux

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

namespace CyclicBudget3273
open CyclicCoord3182 CyclicMessages3182 CyclicAssembly3182
open Polynomial
noncomputable section

def wordWorks (k h w : ℕ) :=
  ∃ L R : Word k → Fin (2^w), ∀ t<h, Exact L R t

theorem criterion {k h : ℕ} (hk : 0<k) (hh : 0<h) (w : ℕ) :
    wordWorks k h w ↔ k+h ≤ w+w+1 ∨ ∃ f : Polynomial F,
      f.Monic ∧ f ∣ P k ∧ k ≤ w + f.natDegree ∧ f.natDegree ≤ w :=
  (CyclicFinal3182.result hk w w).1 h hh

theorem even_budget {k h : ℕ} (hk : 0<k) (hh : 0<h) (even : 2 ∣ k) (w : ℕ) :
    wordWorks k h w ↔ k/2 ≤ w := by
  rw [criterion hk hh]
  obtain ⟨d,rfl⟩ := even
  constructor
  · rintro (grow|⟨f,_,_,hi,lo⟩) <;> omega
  · intro enough
    right
    have nd : d ≠ 0 := by omega
    have mon : (P d).Monic := monic_X_pow_sub_one nd
    have deg : (P d).natDegree = d := CyclicIdeals3182.degree_modulus _
    have div : P d ∣ P (2*d) := by
      change (X : Polynomial F)^d-1 ∣ X^(2*d)-1
      rw [Nat.mul_comm 2 d,pow_mul]
      exact sub_one_dvd_pow_sub_one _ _
    exact ⟨P d,mon,div,by omega,by omega⟩

theorem third_budget {k h d : ℕ} (hk : 0<k) (hh : 0<h) (size : k=3*d)
    {q : Polynomial F} (prime : Irreducible q) (mon : q.Monic) (div : q ∣ P k)
    (deg : q.natDegree = 2*d) (w : ℕ) :
    wordWorks k h w ↔ min (2*d) ((k+h)/2) ≤ w := by
  rw [criterion hk hh,min_le_iff]
  constructor
  · rintro (grow | ⟨f,fm,⟨g,eq⟩,hi,lo⟩)
    · right; omega
    · left
      have gm : g.Monic := fm.of_mul_monic_left (eq ▸ CyclicIdeals3182.monic_modulus hk)
      have splitdeg : k = f.natDegree + g.natDegree := by
        calc
          k = (P k).natDegree := (CyclicIdeals3182.degree_modulus k).symm
          _ = _ := by rw [eq,natDegree_mul fm.ne_zero gm.ne_zero]
      rcases prime.prime.dvd_mul.mp (eq ▸ div) with lf|rt
      · have := Polynomial.natDegree_le_of_dvd lf fm.ne_zero
        omega
      · have := Polynomial.natDegree_le_of_dvd rt gm.ne_zero
        omega
  · rintro (plateau | grow)
    · right
      exact ⟨q,mon,div,by omega,by omega⟩
    · left; omega

end
end CyclicBudget3273

namespace CyclicTransfer3273
open CyclicCoord3182 CyclicBudget3273
noncomputable section

variable {k : ℕ} {A : Type*}

def graphWorks (X Y : Word k → A) (test : ℕ → Word k → Word k → Prop) (h w : ℕ) :=
  ∃ (L R : A → Fin (2^w)) (outL outR : ℕ → A → Fin (2^w) → Bool),
    ∀ j<h, ∀ x y, (xor (outL j (X x) (R (Y y))) (outR j (Y y) (L (X x))) = true ↔ test j x y)

theorem transfer (X Y : Word k → A) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : ℕ → Word k → Word k → Prop)
    (meaning : ∀ j x y, test j x y ↔ target j x y = true) (h w : ℕ) :
    graphWorks X Y test h w ↔ wordWorks k h w := by
  classical
  constructor
  · rintro ⟨L,R,p,q,ok⟩
    refine ⟨L ∘ X,R ∘ Y,fun j hj => ⟨fun x c => p j (X x) c,fun y c => q j (Y y) c,?_⟩⟩
    intro x y
    exact Bool.eq_iff_iff.mpr ((ok j hj x y).trans (meaning j x y))
  · rintro ⟨L,R,ok⟩
    have menus (j : ℕ) : ∃ (p q : Word k → Fin (2^w) → Bool),
        ∀ x y, j<h → xor (p x (R y)) (q y (L x)) = target j x y := by
      by_cases hh : j<h
      · obtain ⟨p,q,correct⟩ := ok j hh
        exact ⟨p,q,fun x y _ => correct x y⟩
      · exact ⟨fun _ _ => false,fun _ _ => false,fun _ _ hlt => (hh hlt).elim⟩
    choose p q correct using menus
    let unX := Function.invFun X
    let unY := Function.invFun Y
    have left (x) : unX (X x) = x := Function.leftInverse_invFun hx x
    have right (y) : unY (Y y) = y := Function.leftInverse_invFun hy y
    refine ⟨L ∘ unX,R ∘ unY,fun j z => p j (unX z),fun j z => q j (unY z),?_⟩
    intro j hj x y
    simp only [Function.comp_apply,left,right,correct j x y hj]
    exact (meaning j x y).symm

end
end CyclicTransfer3273

namespace CyclicOrder3273

theorem order_two (e : ℕ) : orderOf (2 : ZMod (3^(e+1))) = 2*3^e := by
  have three : orderOf (2 : ZMod 3) = 2 := by
    apply (orderOf_eq_iff (by decide : 0<2)).2
    refine ⟨by decide, ?_⟩
    intro m hm pos
    have : m=1 := by omega
    subst m
    decide
  let red := ZMod.castHom (show 3 ∣ 3^(e+1) by exact dvd_pow_self _ (by omega)) (ZMod 3)
  have even : 2 ∣ orderOf (2 : ZMod (3^(e+1))) := by
    have hd := orderOf_map_dvd red.toMonoidHom (2 : ZMod (3^(e+1)))
    change orderOf (red (2 : ZMod (3^(e+1)))) ∣ _ at hd
    rw [map_ofNat,three] at hd
    exact hd
  have sq : orderOf ((2 : ZMod (3^(e+1)))^2) = 3^e := by
    simpa only [Nat.cast_ofNat,show (2 : ZMod (3^(e+1)))^2 = 1+3 by ring] using
      ZMod.orderOf_one_add_prime Nat.prime_three (by decide) e
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) even] at sq
  rw [←sq,Nat.mul_div_cancel' even]

theorem order_two_unit (e : ℕ) (hc : (2:ℕ).Coprime (3^(e+1))) :
    orderOf (ZMod.unitOfCoprime 2 hc) = 2*3^e := by
  rw [←orderOf_units,ZMod.coe_unitOfCoprime]
  exact order_two e

end CyclicOrder3273

namespace CyclicCyclotomic3273

open Polynomial
open scoped Polynomial

theorem degree_top (e : ℕ) :
    (cyclotomic (3^(e+1)) (ZMod 2)).natDegree = 2*3^e := by
  rw [natDegree_cyclotomic,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  omega

theorem irreducible_of_order (e : ℕ) (hc : (2:ℕ).Coprime (3^(e+1)))
    (ho : orderOf (ZMod.unitOfCoprime 2 hc) = 2*3^e) :
    Irreducible (cyclotomic (3^(e+1)) (ZMod 2)) := by
  have card : Fintype.card (ZMod 2) = 2^1 := by simp
  apply irreducible_of_dvd_cyclotomic_of_natDegree card hc (dvd_refl _)
  simpa only [pow_one] using (degree_top e).trans ho.symm

theorem exists_large_factor_of_order (e : ℕ) (hc : (2:ℕ).Coprime (3^(e+1)))
    (ho : orderOf (ZMod.unitOfCoprime 2 hc) = 2*3^e) :
    ∃ q : (ZMod 2)[X], q.Monic ∧ Irreducible q ∧ q ∣ X^(3^(e+1))-1 ∧ q.natDegree=2*3^e :=
  ⟨cyclotomic (3^(e+1)) (ZMod 2),cyclotomic.monic _ _,irreducible_of_order e hc ho,
    cyclotomic.dvd_X_pow_sub_one _ _,degree_top e⟩

theorem exists_large_factor (e : ℕ) :
    ∃ q : (ZMod 2)[X], q.Monic ∧ Irreducible q ∧ q ∣ X^(3^(e+1))-1 ∧ q.natDegree=2*3^e := by
  have hc : (2:ℕ).Coprime (3^(e+1)) := (by decide : (2:ℕ).Coprime 3).pow_right _
  exact exists_large_factor_of_order e hc (CyclicOrder3273.order_two_unit e hc)

end CyclicCyclotomic3273

namespace CyclicPlateau3273
open CyclicCoord3182 CyclicBudget3273 CyclicTransfer3273
noncomputable section

theorem budget {k : ℕ} (hk : 0<k) {A : Type*} (X Y : Word k → A)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : ℕ → Word k → Word k → Prop)
    (meaning : ∀ j x y, test j x y ↔ target j x y = true) (h : ℕ) (hh : 0<h) :
    (2 ∣ k → ∀ w, graphWorks X Y test h w ↔ k/2 ≤ w) ∧
    (∀ e : ℕ, k = 3^(e+1) → ∀ w, graphWorks X Y test h w ↔ min (2*3^e) ((k+h)/2) ≤ w) := by
  constructor
  · intro even w
    exact (transfer X Y hx hy test meaning h w).trans (even_budget hk hh even w)
  · intro e eq w
    obtain ⟨q,mon,prime,dv,deg⟩ := CyclicCyclotomic3273.exists_large_factor e
    have size : k=3*(3^e) := eq.trans (pow_succ' _ _)
    have divides : q ∣ CyclicAssembly3182.P k := by simpa only [CyclicAssembly3182.P,eq] using dv
    exact (transfer X Y hx hy test meaning h w).trans (third_budget hk hh size prime mon divides deg w)

end
end CyclicPlateau3273

-- Graph construction adapted from 0xbaylo, open-goat/pequalnp-proofs PR #67825.
-- https://github.com/open-goat/pequalnp-proofs/pull/67825
-- Source commit 1a8966ba4c00899ea558bc1c7f8745920fe10f99. Apache License 2.0.
-- This adaptation extracts the path construction and packages its Boolean dot-product interface.

namespace GraphFamily3273.Layout

abbrev Lane := Fin 4

def a : Lane → Lane := ![0, 3, 2, 1]
def b : Lane → Lane := ![1, 0, 3, 2]
def j : Lane → Lane := ![2, 3, 0, 1]

def select (pick : Bool) (perm : Lane → Lane) (i : Lane) : Lane :=
  if pick then perm i else i

def block (x y : Bool) (i : Lane) : Lane :=
  select y b (select x a (select y b (select x a i)))

theorem block_eq : ∀ x y i, block x y i = select (x && y) j i := by decide

theorem j_inv : ∀ i, j (j i) = i := by decide

def shift (count : ℕ) (i : Lane) : Lane := if count % 2 = 0 then i else j i

theorem shift_add (m n : ℕ) (i : Lane) : shift m (shift n i) = shift (m+n) i := by
  unfold shift
  split <;> split <;> split <;> first | omega | rfl | exact j_inv i

theorem select_eq_shift (pick : Bool) (i : Lane) : select pick j i = shift pick.toNat i := by
  cases pick <;> rfl

def edge {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, u = .inl e.1 ∧ v = .inr e.2

abbrev Connected {V : Type*} (D : Finset (V × V)) := Relation.EqvGen (edge D)

def Good {V : Type*} (D : Finset (V × V)) (s t : V) : Prop :=
  ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

private theorem opposite : ∀ (c p u v : Fin 3), c ≠ p → u ≠ c → v ≠ c →
    u ≠ v → (u = p ↔ v ≠ p) := by decide

theorem good_iff {V : Type*} (D : Finset (V × V)) (s t : V) :
    Good D s t ↔ ¬Connected D (.inl s) (.inr t) := by
  classical
  constructor
  · rintro ⟨c,p,l,r,hcp,hs,ht,hc,hd⟩ h
    let phase : V ⊕ V → Prop := Sum.elim (fun u => l u = p) (fun v => r v ≠ p)
    have preserves {u v} (hv : Connected D u v) : phase u ↔ phase v := by
      induction hv with
      | rel u v e =>
        obtain ⟨⟨i,j⟩, he, rfl, rfl⟩ := e
        exact opposite c p (l i) (r j) hcp (hc i).1 (hc j).2 (hd _ he)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact hs ((preserves h).mpr ht)
  · intro disconnected
    let reach := Connected D (.inl s)
    let l : V → Fin 3 := fun u => if reach (.inl u) then 2 else 1
    let r : V → Fin 3 := fun v => if reach (.inr v) then 1 else 2
    have here : reach (.inl s) := .refl _
    refine ⟨0, 1, l, r, by decide, by simp [l,here], by simp [r,reach,disconnected], ?_, ?_⟩
    · intro u
      constructor <;> simp [l,r] <;> split <;> decide
    · rintro ⟨i,j⟩ he
      have link : Connected D (.inl i) (.inr j) := .rel _ _ ⟨(i,j),he,rfl,rfl⟩
      have iff : reach (.inl i) ↔ reach (.inr j) :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      unfold l r
      by_cases h : reach (.inl i) <;> simp_all

section Paths

variable {V : Type*} {L : ℕ}

def Along (u v : V ⊕ V) (e : V × V) : Prop :=
  (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1)

structure Paths (V : Type*) (L : ℕ) where
  walk : Fin 2 × Fin (L+1) → V ⊕ V
  unique : Function.Injective walk
  step : Fin 2 × Fin L → V × V
  joins : ∀ (p : Fin 2) (i : Fin L), Along (walk (p,i.castSucc)) (walk (p,i.succ)) (step (p,i))

namespace Paths

variable (paths : Paths V L)

noncomputable def edges : Finset (V × V) := by
  classical exact Finset.univ.image paths.step

private theorem endpoints {u v u' v' : V ⊕ V} {e : V × V}
    (h : Along u v e) (h' : Along u' v' e) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem step_injective : Function.Injective paths.step := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have h₁ := paths.joins p i
  rw [h] at h₁
  rcases endpoints h₁ (paths.joins q j) with ⟨l,r⟩ | ⟨l,r⟩
  · have eq := paths.unique l
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Fin.ext (congrArg (fun z : Fin (L+1) => z.val) eq.2))
  · have one := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique l)
    have two := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique r)
    simp at one two
    omega

theorem card_edges : paths.edges.card = 2 * L := by
  classical
  simp [edges, Finset.card_image_of_injective _ paths.step_injective]

theorem step_mem (p : Fin 2) (i : Fin L) : paths.step (p,i) ∈ paths.edges := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem adjacent (p : Fin 2) (i : Fin L) :
    Connected paths.edges (paths.walk (p,i.castSucc)) (paths.walk (p,i.succ)) := by
  have link : Connected paths.edges (.inl (paths.step (p,i)).1) (.inr (paths.step (p,i)).2) :=
    .rel _ _ ⟨_,paths.step_mem p i,rfl,rfl⟩
  rcases paths.joins p i with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact link
  · exact .symm _ _ link

theorem path_connected (p : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (p,j)) := by
  have from_zero (idx : Fin (L+1)) :
      Connected paths.edges (paths.walk (p,0)) (paths.walk (p,idx)) := by
    induction idx using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact .trans _ _ _ ih (paths.adjacent p j)
  exact .trans _ _ _ (.symm _ _ (from_zero i)) (from_zero j)

theorem connected_iff (p q : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (q,j)) ↔ p = q := by
  constructor
  · intro h
    let onPath : V ⊕ V → Prop := fun u => ∃ z : Fin (L+1), paths.walk (p,z) = u
    have edge_preserves {v w} (hvw : edge paths.edges v w) : onPath v ↔ onPath w := by
      classical
      obtain ⟨e,he,rfl,rfl⟩ := hvw
      obtain ⟨⟨r,i⟩,_,rfl⟩ := Finset.mem_image.mp he
      have eqPath (a b : Fin (L+1)) : onPath (paths.walk (r,a)) ↔ onPath (paths.walk (r,b)) := by
        constructor <;> rintro ⟨z,hz⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨b, by rw [eq]⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨a, by rw [eq]⟩
      rcases paths.joins r i with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [← ha, ← hb]
        apply eqPath
      · rw [← ha, ← hb]
        apply eqPath
    have stable {u v} (h : Connected paths.edges u v) : onPath u ↔ onPath v := by
      induction h with
      | rel _ _ he => exact edge_preserves he
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    obtain ⟨z,hz⟩ := (stable h).mp ⟨i,rfl⟩
    exact congrArg Prod.fst (paths.unique hz)
  · rintro rfl
    exact paths.path_connected p i j

theorem good_endpoints (s t : V) (p q : Fin 2) (i j : Fin (L+1))
    (hs : paths.walk (p,i) = .inl s) (ht : paths.walk (q,j) = .inr t) :
    Good paths.edges s t ↔ p ≠ q := by
  rw [good_iff, ← hs, ← ht, paths.connected_iff]

end Paths

end Paths

section Layout

abbrev Venue (D : ℕ) := (Lane × Fin (D+1)) ⊕ (Bool ⊕ Fin (2*D+4))

def position (D : ℕ) (v : Venue D) : Fin 2 × ℕ :=
  match v with
  | .inl (p,r) => if p = 0 then (0,r.val) else if p = 1 then (0,2*D+2-r.val)
      else if p = 2 then (1,r.val) else (0,2*D+4+r.val)
  | .inr (.inl false) => (0,D+1)
  | .inr (.inl true) => (0,2*D+3)
  | .inr (.inr r) => (1,D+1+r.val)

def weave (D : ℕ) (z : Fin 2 × Fin (3*D+5)) : Venue D :=
  let t := z.2.val
  if z.1 = 0 then
    if h : t ≤ D then .inl (0,⟨t,by omega⟩)
    else if heq : t = D+1 then .inr (.inl false)
    else if h : t ≤ 2*D+2 then .inl (1,⟨2*D+2-t,by omega⟩)
    else if heq : t = 2*D+3 then .inr (.inl true)
    else .inl (3,⟨t-(2*D+4),by dsimp [t] at *; omega⟩)
  else if h : t ≤ D then .inl (2,⟨t,by omega⟩)
  else .inr (.inr ⟨t-D-1,by dsimp [t] at *; omega⟩)

theorem position_weave (D : ℕ) (z : Fin 2 × Fin (3*D+5)) :
    position D (weave D z) = (z.1,z.2.val) := by
  rcases z with ⟨q,t⟩
  fin_cases q <;> simp only [weave] <;> split_ifs <;>
    simp_all [position, Fin.isValue] <;> omega

theorem weave_injective (D : ℕ) : Function.Injective (weave D) := by
  intro z z' h
  have same := congrArg (position D) h
  rw [position_weave,position_weave] at same
  exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) same) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) same))

theorem weave_bijective (D : ℕ) : Function.Bijective (weave D) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨weave_injective D, ?_⟩
  simp [Venue, Lane, Fintype.card_sum, Fintype.card_prod]
  omega

theorem weave_long_start (D : ℕ) : weave D (0,0) = .inl (0,0) := by simp [weave]
theorem weave_short_start (D : ℕ) : weave D (1,0) = .inl (2,0) := by simp [weave]

theorem weave_long_end (D : ℕ) :
    weave D (0,Fin.last (3*D+4)) = .inl (3,Fin.last D) := by
  unfold weave
  simp only [Fin.val_last]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem weave_short_end (D : ℕ) :
    weave D (1,Fin.last (3*D+4)) = .inr (.inr (Fin.last (2*D+3))) := by
  unfold weave
  simp only [Fin.val_last]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end Layout

def run (σ : ℕ→Equiv.Perm Lane) : ℕ→Lane→Lane
  | 0,p => p
  | n+1,p => σ n (run σ n p)

structure Input (k : ℕ) where
  perm : ℕ→Equiv.Perm Lane
  count : ℕ
  endAt : ∀ p,run perm (k+1) p=shift count p

def switch {k : ℕ} (x _y : Input k) (n : ℕ) := x.perm n
def travel {k : ℕ} (x _y : Input k) (n : ℕ) := run x.perm n
theorem travel_bijective {k : ℕ} (x y : Input k) (t : ℕ) : Function.Bijective (travel x y t) := by
  induction t with
  | zero => exact Function.bijective_id
  | succ t ih => exact (x.perm t).bijective.comp ih
theorem travel_all {k : ℕ} (x y : Input k) (p : Lane) : travel x y (k+1) p=shift x.count p := x.endAt p
end GraphFamily3273.Layout

namespace GraphFamily3273.Layout

abbrev levels (k : ℕ) := k+1
abbrev dist (k : ℕ) := 2*levels k+1

inductive Port (k : ℕ)
  | wire (t : Fin (levels k)) (p : Lane)
  | terminal (p : Lane)
  | cap
  | tail (i : Fin (dist k+2))
  deriving DecidableEq, Fintype

abbrev Vertex (k : ℕ) := Port k ⊕ Port k
abbrev Cell (k : ℕ) := Port k × Port k

def rank {k : ℕ} : Vertex k → Venue (dist k)
  | .inl (.wire t p) => .inl (p,⟨2*t.val+2,by have := t.isLt; unfold dist; omega⟩)
  | .inr (.wire t p) => .inl (p,⟨2*t.val+1,by have := t.isLt; unfold dist; omega⟩)
  | .inl (.terminal p) => .inl (p,0)
  | .inr (.terminal p) => .inl (p,Fin.last _)
  | .inl .cap => .inr (.inl false)
  | .inr .cap => .inr (.inl true)
  | .inl (.tail i) => .inr (.inr ⟨2*i.val,by have := i.isLt; omega⟩)
  | .inr (.tail i) => .inr (.inr ⟨2*i.val+1,by have := i.isLt; omega⟩)

def unrank {k : ℕ} : Venue (dist k) → Vertex k
  | .inl (p,r) =>
    if h₀ : r.val = 0 then .inl (.terminal p)
    else if hD : r.val = dist k then .inr (.terminal p)
    else if h : r.val % 2=1 then .inr (.wire ⟨r.val/2,by have := r.isLt; unfold dist at *; omega⟩ p)
    else .inl (.wire ⟨(r.val-1)/2,by have := r.isLt; unfold dist at *; omega⟩ p)
  | .inr (.inl false) => .inl .cap
  | .inr (.inl true) => .inr .cap
  | .inr (.inr i) => if i.val % 2=0 then
      .inl (.tail ⟨i.val/2,by have := i.isLt; omega⟩)
    else .inr (.tail ⟨i.val/2,by have := i.isLt; omega⟩)

theorem rank_unrank {k : ℕ} (v : Venue (dist k)) : rank (unrank v) = v := by
  rcases v with ⟨p,r⟩ | (b | r)
  · simp only [unrank]; split_ifs <;> simp_all only [rank, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last, true_and] <;> omega
  · cases b <;> rfl
  · simp only [unrank]; split_ifs <;> simp_all only [rank, Sum.inr.injEq, Fin.ext_iff] <;> omega

theorem unrank_rank {k : ℕ} (v : Vertex k) : unrank (rank v) = v := by
  rcases v with v | v <;> cases v with
  | wire t p => have h := t.isLt; simp only [rank,unrank]; split_ifs <;> simp_all only [dist, Sum.inl.injEq, Sum.inr.injEq, Port.wire.injEq, and_true, Fin.ext_iff] <;> omega
  | terminal p => simp [rank,unrank,dist]
  | cap => rfl
  | tail i => first | (simp [rank,unrank,Fin.ext_iff]; done) | (simp [rank,unrank,Fin.ext_iff]; omega)

def startLane {k : ℕ} (x y : Input k) : Lane → Lane :=
  shift (x.count)

theorem shift_inv (n : ℕ) (p : Lane) : shift n (shift n p) = p := by
  unfold shift
  split <;> simp_all [j_inv]

theorem start_inj {k : ℕ} (x y : Input k) : Function.Injective (startLane x y) :=
  Function.LeftInverse.injective (g := startLane x y) fun p => shift_inv _ p

def moved {k : ℕ} (x y : Input k) : Venue (dist k) → Venue (dist k)
  | .inl (p,r) => .inl (travel x y (r.val/2) (startLane x y p),r)
  | .inr u => .inr u

theorem moved_inj {k : ℕ} (x y : Input k) : Function.Injective (moved x y) := by
  rintro (⟨p,r⟩ | u) (⟨q,z⟩ | v) h <;> simp only [moved,Sum.inl.injEq,Prod.mk.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  · obtain ⟨h,rfl⟩ := h
    exact ⟨start_inj x y ((travel_bijective x y _).1 h),rfl⟩
  assumption

def gridNode {k : ℕ} (x y : Input k) (v : Venue (dist k)) : Vertex k := unrank (moved x y v)

theorem gridNode_inj {k : ℕ} (x y : Input k) : Function.Injective (gridNode x y) :=
  (Function.LeftInverse.injective (fun v => rank_unrank v)).comp (moved_inj x y)

theorem moved_last {k : ℕ} (x y : Input k) (p : Lane) :
    gridNode x y (.inl (p,Fin.last _)) = .inr (.terminal p) := by
  have half : dist k / 2 = levels k := by unfold dist; omega
  simp [gridNode,moved,unrank,half,levels,travel_all,startLane,shift_inv,dist]

theorem moved_first {k : ℕ} (x y : Input k) (p : Lane) :
    gridNode x y (.inl (p,0)) = .inl (.terminal (startLane x y p)) := by
  simp [gridNode,moved,unrank,travel,run]

end GraphFamily3273.Layout

namespace GraphFamily3273.Layout

abbrev FixedIndex (k : ℕ) := Lane ⊕ ((Fin (levels k) × Lane) ⊕ (Lane ⊕ (Unit ⊕ (Fin (dist k+2) ⊕ Fin (dist k+1)))))

def exitPort {k : ℕ} (t : Fin (levels k)) (p : Lane) : Port k :=
  if h : t.val+1 < levels k then .wire ⟨t.val+1,h⟩ p else .terminal p

def fixedEdge {k : ℕ} : FixedIndex k → Cell k
  | .inl p => (.terminal p,.wire 0 p)
  | .inr (.inl (t,p)) => (.wire t p,exitPort t p)
  | .inr (.inr (.inl b)) =>
    ![(.cap,.terminal 0),(.cap,.terminal 1),(.terminal 1,.cap),(.terminal 3,.cap)] b
  | .inr (.inr (.inr (.inl _))) => (.tail 0,.terminal 2)
  | .inr (.inr (.inr (.inr (.inl i)))) => (.tail i,.tail i)
  | .inr (.inr (.inr (.inr (.inr i)))) => (.tail i.succ,.tail i.castSucc)

def fixed (k : ℕ) : Finset (Cell k) := Finset.univ.image fixedEdge

def dynamic {k : ℕ} (x y : Input k) (z : Fin (levels k) × Lane) : Cell k :=
  (.wire z.1 (switch x y z.1.val z.2),.wire z.1 z.2)

def raw {k : ℕ} (x y : Input k) : Finset (Cell k) := fixed k ∪ Finset.univ.image (dynamic x y)
theorem raw_eq {k : ℕ} (x y : Input k) : raw x y=fixed k ∪ Finset.univ.image (dynamic x y) := rfl
theorem raw_card_le {k : ℕ} (x y : Input k) : (raw x y).card ≤ 2*(3*dist k+4) := by
  rw [raw_eq]
  have bound := Finset.card_union_le (fixed k) (Finset.univ.image (dynamic x y))
  have left := Finset.card_image_le (s := (Finset.univ : Finset (FixedIndex k))) (f := fixedEdge)
  have right := Finset.card_image_le (s := Finset.univ) (f := dynamic x y)
  change (fixed k).card ≤ _ at left
  simp only [FixedIndex,Lane,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Finset.card_univ] at left right
  unfold dist at *
  omega

end GraphFamily3273.Layout

namespace GraphFamily3273.Layout

theorem position_inj (D : ℕ) : Function.Injective (position D) := by
  rintro v w eq
  obtain ⟨z,rfl⟩ := (weave_bijective D).2 v
  obtain ⟨u,rfl⟩ := (weave_bijective D).2 w
  rw [position_weave,position_weave] at eq
  congr 1
  exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) eq) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) eq))

set_option maxHeartbeats 1000000 in
theorem weave_adjacent {D : ℕ} (R : Venue D → Venue D → Prop) (sym : ∀ {a b}, R a b → R b a)
    (track : ∀ (p : Lane) (i : Fin D), R (.inl (p,i.castSucc)) (.inl (p,i.succ)))
    (cap0 : R (.inl (0,Fin.last D)) (.inr (.inl false)))
    (cap1 : R (.inl (1,Fin.last D)) (.inr (.inl false)))
    (capA : R (.inl (1,0)) (.inr (.inl true)))
    (capB : R (.inl (3,0)) (.inr (.inl true)))
    (tail0 : R (.inl (2,Fin.last D)) (.inr (.inr 0)))
    (tail : ∀ i : Fin (2*D+3), R (.inr (.inr i.castSucc)) (.inr (.inr i.succ)))
    (p : Fin 2) (i : Fin (3*D+4)) :
    R (weave D (p,i.castSucc)) (weave D (p,i.succ)) := by
  fin_cases p
  · by_cases ha : i.val < D
    · convert track 0 ⟨i.val,ha⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff])
    by_cases hb : i.val = D
    · convert cap0 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hc : i.val = D+1
    · convert sym cap1 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hd : i.val < 2*D+2
    · convert sym (track 1 ⟨2*D+1-i.val,by omega⟩) using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases he : i.val = 2*D+2
    · convert capA using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hf : i.val = 2*D+3
    · convert sym capB using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    convert track 3 ⟨i.val-(2*D+4),by have := i.isLt; omega⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
  · by_cases ha : i.val < D
    · convert track 2 ⟨i.val,ha⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff])
    by_cases hb : i.val = D
    · convert tail0 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    convert tail ⟨i.val-(D+1),by have := i.isLt; omega⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)

end GraphFamily3273.Layout

namespace GraphFamily3273.Layout

def bankDegree {k : ℕ} (v : Vertex k) : ℕ :=
  if v = .inl (.terminal 0) ∨ v = .inl (.terminal 2) ∨ v = .inr (.terminal 3) ∨
     v = .inr (.tail (Fin.last (dist k+1))) then 1 else 2

theorem rank_inj {k : ℕ} : Function.Injective (@rank k) :=
  Function.LeftInverse.injective unrank_rank

theorem node_in {k : ℕ} (x y : Input k) (p : Lane) (r : Fin (dist k+1)) (t : Fin (levels k))
    (h : r.val = 2*t.val+1) :
    gridNode x y (.inl (p,r)) = .inr (.wire t (travel x y t.val (startLane x y p))) := by
  apply rank_inj
  unfold gridNode
  rw [rank_unrank]
  have hr : r.val/2=t.val := by omega
  simp only [moved,rank,hr, Sum.inl.injEq,Prod.mk.injEq, true_and]; exact Fin.ext h

theorem node_out {k : ℕ} (x y : Input k) (p : Lane) (r : Fin (dist k+1)) (t : Fin (levels k))
    (h : r.val = 2*t.val+2) :
    gridNode x y (.inl (p,r)) = .inl (.wire t (travel x y (t.val+1) (startLane x y p))) := by
  apply rank_inj
  unfold gridNode
  rw [rank_unrank]
  have hr : r.val/2=t.val+1 := by omega
  simp only [moved,rank,hr, Sum.inl.injEq,Prod.mk.injEq, true_and]; exact Fin.ext h

theorem tail_left {k : ℕ} (x y : Input k) (r : Fin (2*dist k+4)) (q : Fin (dist k+2))
    (h : r.val = 2*q.val) : gridNode x y (.inr (.inr r)) = .inl (.tail q) := by
  apply rank_inj; unfold gridNode; rw [rank_unrank]
  simp [moved,rank,Fin.ext_iff,h]

theorem tail_right {k : ℕ} (x y : Input k) (r : Fin (2*dist k+4)) (q : Fin (dist k+2))
    (h : r.val = 2*q.val+1) : gridNode x y (.inr (.inr r)) = .inr (.tail q) := by
  apply rank_inj; unfold gridNode; rw [rank_unrank]
  simp [moved,rank,Fin.ext_iff,h]

def touched {k : ℕ} (x y : Input k) (v w : Vertex k) : Prop :=
  ∃ e ∈ raw x y, Along v w e

theorem touch_sym {k : ℕ} {x y : Input k} {v w : Vertex k} (h : touched x y v w) : touched x y w v := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.elim (fun a => Or.inr ⟨a.2,a.1⟩) (fun a => Or.inl ⟨a.2,a.1⟩)⟩

theorem touch_fixed {k : ℕ} (x y : Input k) (z : FixedIndex k) :
    touched x y (.inl (fixedEdge z).1) (.inr (fixedEdge z).2) := by
  refine ⟨_, ?_, Or.inl ⟨rfl,rfl⟩⟩
  rw [raw_eq]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))

theorem touch_switch {k : ℕ} (x y : Input k) (t : Fin (levels k)) (p : Lane) :
    touched x y (.inr (.wire t p)) (.inl (.wire t (switch x y t.val p))) := by
  refine ⟨dynamic x y (t,p),?_,Or.inr ⟨rfl,rfl⟩⟩
  rw [raw_eq]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (t,p)))

theorem touch_track {k : ℕ} (x y : Input k) (p : Lane) (i : Fin (dist k)) :
    touched x y (gridNode x y (.inl (p,i.castSucc))) (gridNode x y (.inl (p,i.succ))) := by
  by_cases zero : i.val=0
  · have hz : i.castSucc = 0 := Fin.ext zero
    rw [hz,moved_first,node_in x y p i.succ 0 (by simp [zero])]
    exact touch_fixed x y (.inl (startLane x y p))
  by_cases odd : i.val % 2=1
  · let t : Fin (levels k) := ⟨i.val/2,by have := i.isLt; unfold dist at *; omega⟩
    have h : i.val=2*t.val+1 := by dsimp [t]; omega
    rw [node_in x y p i.castSucc t h,node_out x y p i.succ t (by simp [h])]
    exact touch_switch x y t (travel x y t.val (startLane x y p))
  · let t : Fin (levels k) := ⟨(i.val-1)/2,by have := i.isLt; unfold dist at *; omega⟩
    have h : i.val=2*t.val+2 := by dsimp [t]; omega
    rw [node_out x y p i.castSucc t h]
    let lane := travel x y (t.val+1) (startLane x y p)
    have fixed := touch_fixed x y (.inr (.inl (t,lane)))
    change touched x y (.inl (.wire t lane)) (.inr (exitPort t lane)) at fixed
    by_cases after : t.val+1 < levels k
    · let n : Fin (levels k) := ⟨t.val+1,after⟩
      rw [node_in x y p i.succ n (by change i.val+1 = 2*(t.val+1)+1; omega)]
      simpa [exitPort,after,lane,n] using fixed
    · have endt : t.val+1=levels k := by have := t.isLt; omega
      have endi : i.succ=Fin.last (dist k) := by ext; simp [dist]; omega
      rw [endi,moved_last]
      have hlane : lane = p := by
        unfold lane; rw [endt,travel_all]; exact shift_inv _ p
      change touched x y (.inl (.wire t lane)) (.inr (.terminal p))
      simpa [exitPort,after,hlane] using fixed

theorem touch_tail {k : ℕ} (x y : Input k) (i : Fin (2*dist k+3)) :
    touched x y (gridNode x y (.inr (.inr i.castSucc))) (gridNode x y (.inr (.inr i.succ))) := by
  by_cases even : i.val % 2=0
  · let u : Fin (dist k+2) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h : i.val=2*u.val := by dsimp [u]; omega
    rw [tail_left x y _ u h,tail_right x y _ u (by simp [h])]
    exact touch_fixed x y (.inr (.inr (.inr (.inr (.inl u)))))
  · let u : Fin (dist k+1) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h : i.val=2*u.val+1 := by dsimp [u]; omega
    rw [tail_right x y _ u.castSucc h,tail_left x y _ u.succ (by simp only [Fin.val_succ]; omega)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inr (.inr u))))))

theorem touch_all {k : ℕ} (x y : Input k) (q : Fin 2) (i : Fin (3*dist k+4)) :
    touched x y (gridNode x y (weave (dist k) (q,i.castSucc))) (gridNode x y (weave (dist k) (q,i.succ))) := by
  apply weave_adjacent (fun u v => touched x y (gridNode x y u) (gridNode x y v)) (fun h => touch_sym h)
  · exact touch_track x y
  · rw [moved_last]; exact touch_sym (touch_fixed x y (.inr (.inr (.inl 0))))
  · rw [moved_last]; exact touch_sym (touch_fixed x y (.inr (.inr (.inl 1))))
  · rw [moved_first]
    by_cases par : (x.count) % 2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
  · rw [moved_first]
    by_cases par : (x.count) % 2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
  · rw [moved_last,tail_left x y _ 0 (by rfl)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inl ())))))
  · exact touch_tail x y

end GraphFamily3273.Layout

namespace GraphFamily3273.Layout

noncomputable def gridPaths {k : ℕ} (x y : Input k) : Paths (Port k) (3*dist k+4) where
  walk z := gridNode x y (weave _ z)
  unique := (gridNode_inj x y).comp (weave_injective _)
  step z := (touch_all x y z.1 z.2).choose
  joins q i := (touch_all x y q i).choose_spec.2

theorem path_mem_edges {V : Type*} {L : ℕ} (p : Paths V L) (e : V × V) :
    e ∈ p.edges ↔ ∃ z, p.step z = e := by
  classical simp [Paths.edges]

theorem grid_edges {k : ℕ} (x y : Input k) : (gridPaths x y).edges = raw x y := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨⟨q,i⟩,rfl⟩ := (path_mem_edges _ _).mp he
    exact (touch_all x y q i).choose_spec.1
  · rw [Paths.card_edges]
    exact raw_card_le x y

theorem grid_surj {k : ℕ} (x y : Input k) : Function.Surjective (gridPaths x y).walk :=
  (Function.RightInverse.surjective unrank_rank).comp
    ((Finite.injective_iff_surjective.mp (moved_inj x y)).comp (weave_bijective _).2)

theorem path_first_long {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (0,0) = .inl (.terminal (startLane x y 0)) := by
  change gridNode x y (weave _ (0,0)) = _
  rw [weave_long_start,moved_first]

theorem path_first_short {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (1,0) = .inl (.terminal (startLane x y 2)) := by
  change gridNode x y (weave _ (1,0)) = _
  rw [weave_short_start,moved_first]

theorem path_last_long {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (0,Fin.last _) = .inr (.terminal 3) := by
  change gridNode x y (weave _ _) = _
  rw [weave_long_end,moved_last]

theorem path_last_short {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (1,Fin.last _) = .inr (.tail (Fin.last _)) := by
  change gridNode x y (weave _ _) = _
  rw [weave_short_end,tail_right x y _ (Fin.last _) (by simp; omega)]

end GraphFamily3273.Layout

namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [DecidableEq V]

abbrev PairPerm (V : Type) := Equiv.Perm V × Equiv.Perm V
def Ports (α : Equiv.Perm V) (t r : V) :=
  (α t=t ∧ α r=r) ∨ (α t=r ∧ α r=t)

def labels (s l t r : V) : Subgroup (PairPerm V) where
  carrier := {p : PairPerm V | p.1 s=s ∧ p.1 l=l ∧ Ports p.2 t r}
  one_mem' := ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  mul_mem' := by
    intro p q hp hq
    obtain ⟨ps,pl,pport⟩ := hp
    obtain ⟨qs,ql,qport⟩ := hq
    refine ⟨?_,?_,?_⟩
    · change p.1 (q.1 s)=s;rw [qs,ps]
    · change p.1 (q.1 l)=l;rw [ql,pl]
    · rcases pport with ⟨a,b⟩|⟨a,b⟩ <;> rcases qport with ⟨c,d⟩|⟨c,d⟩ <;>
        simp [Ports,Equiv.Perm.mul_apply,c,d,a,b]
  inv_mem' := by
    rintro p ⟨ps,pl,pport⟩
    refine ⟨p.1.symm_apply_eq.mpr ps.symm,p.1.symm_apply_eq.mpr pl.symm,?_⟩
    rcases pport with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨p.2.symm_apply_eq.mpr a.symm,p.2.symm_apply_eq.mpr b.symm⟩
    · exact .inr ⟨p.2.symm_apply_eq.mpr b.symm,p.2.symm_apply_eq.mpr a.symm⟩

def rename (p : PairPerm V) (D : Finset (V×V)) := D.map (p.1.prodCongr p.2).toEmbedding

@[simp] theorem rename_one (D : Finset (V×V)) : rename 1 D=D := by
  unfold rename
  exact Finset.map_refl

theorem rename_mul (p q : PairPerm V) (D : Finset (V×V)) : rename (p*q) D=rename p (rename q D) := by
  simp only [rename,Finset.map_map];rfl

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ}

def tag : V⊕V→Bool := Sum.elim (fun _ => true) (fun _ => false)
def data : V⊕V→V := Sum.elim id id
def tagged (b : Bool) (v : V) : V⊕V := if b then Sum.inl v else Sum.inr v
@[simp] theorem tag_tagged (b : Bool) (v : V) : tag (tagged b v)=b := by cases b <;> rfl
@[simp] theorem data_tagged (b : Bool) (v : V) : data (tagged b v)=v := by cases b <;> rfl
@[simp] theorem tagged_data (x : V⊕V) : tagged (tag x) (data x)=x := by cases x <;> rfl

def piece (σ : Equiv.Perm (V⊕V)) (same : ∀ x,tag (σ x)=tag x) (b : Bool) : Equiv.Perm V where
  toFun x := data (σ (tagged b x))
  invFun x := data (σ.symm (tagged b x))
  left_inv x := by
    change data (σ.symm (tagged b (data (σ (tagged b x)))))=x
    have hb : tag (σ (tagged b x))=b := (same _).trans (tag_tagged ..)
    have hz : tagged b (data (σ (tagged b x)))=σ (tagged b x) := by
      conv_lhs => arg 1;rw [←hb]
      rw [tagged_data]
    rw [hz,Equiv.symm_apply_apply,data_tagged]
  right_inv x := by
    change data (σ (tagged b (data (σ.symm (tagged b x)))))=x
    have eq := same (σ.symm (tagged b x))
    rw [Equiv.apply_symm_apply,tag_tagged] at eq
    have hz : tagged b (data (σ.symm (tagged b x)))=σ.symm (tagged b x) := by
      conv_lhs => arg 1;rw [eq]
      rw [tagged_data]
    rw [hz,Equiv.apply_symm_apply,data_tagged]

theorem piece_tag (σ : Equiv.Perm (V⊕V)) (same : ∀ x,tag (σ x)=tag x) (b : Bool) (v : V) :
    tagged b (piece σ same b v) = σ (tagged b v) := by
  change tagged b (data _) = _
  have hb : tag (σ (tagged b v))=b := (same _).trans (tag_tagged ..)
  conv_lhs => arg 1;rw [←hb]
  exact tagged_data _

def Along (a b : V⊕V) (e : V×V) := (a=.inl e.1 ∧ b=.inr e.2) ∨ (a=.inr e.2 ∧ b=.inl e.1)
theorem alternate {a b : V⊕V} {e : V×V} (h : Along a b e) : tag b= !tag a := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

abbrev Slot (L : ℕ) := Fin 2×Fin (L+1)
structure Chart (V : Type) (L : ℕ) (s l t r : V) (D : Finset (V×V)) where
  walk : Slot L ≃ (V⊕V)
  first : walk (0,0)=.inl s ∧ walk (1,0)=.inl l
  last : (walk (0,Fin.last L)=.inr t ∧ walk (1,Fin.last L)=.inr r) ∨
    (walk (0,Fin.last L)=.inr r ∧ walk (1,Fin.last L)=.inr t)
  step : ∀ j (i : Fin L),∃ e∈D,Along (walk (j,i.castSucc)) (walk (j,i.succ)) e
  card : D.card=2*L

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D D' : Finset (V×V)}
variable (f : Chart V L s l t r D) (g : Chart V L s l t r D')
noncomputable def chosen (z : Fin 2×Fin L) := (f.step z.1 z.2).choose
theorem chosen_mem (z : Fin 2×Fin L) : chosen f z∈D := (f.step z.1 z.2).choose_spec.1
theorem chosen_along (z : Fin 2×Fin L) : Along (f.walk (z.1,z.2.castSucc)) (f.walk (z.1,z.2.succ)) (chosen f z) :=
  (f.step z.1 z.2).choose_spec.2

theorem endpoints {u v u' v' : V⊕V} {e : V×V} (h : Along u v e) (h' : Along u' v' e) :
    (u=u' ∧ v=v') ∨ (u=v' ∧ v=u') := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem chosen_inj : Function.Injective (chosen f) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq
  have hp := chosen_along f (p,i)
  rw [eq] at hp
  rcases endpoints hp (chosen_along f (q,j)) with ⟨l,r⟩|⟨l,r⟩
  · have e := f.walk.injective l
    exact Prod.ext (show p=q from congrArg Prod.fst e) (show i=j from Fin.ext (congrArg (fun z : Slot L => z.2.val) e))
  · have a := congrArg (fun z : Slot L => z.2.val) (f.walk.injective l)
    have b := congrArg (fun z : Slot L => z.2.val) (f.walk.injective r)
    simp at a b;omega

theorem all_chosen : univ.image (chosen f)=D := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact chosen_mem f z
  · simp [Finset.card_image_of_injective _ (chosen_inj f),f.card]

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D : Finset (V×V)}
variable (f : Chart V L s l t r D)

def transport (p : labels s l t r) : Chart V L s l t r (rename p.val D) where
  walk := f.walk.trans (p.val.1.sumCongr p.val.2)
  first := by
    obtain ⟨hs,hl,_⟩ := p.property
    constructor
    · simp only [Equiv.trans_apply,f.first.1,Equiv.sumCongr_apply,Sum.map_inl,hs]
    · simp only [Equiv.trans_apply,f.first.2,Equiv.sumCongr_apply,Sum.map_inl,hl]
  last := by
    obtain ⟨_,_,hp⟩ := p.property
    rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> rcases hp with ⟨c,d⟩|⟨c,d⟩ <;>
      simp only [Equiv.trans_apply,a,b,Equiv.sumCongr_apply,Sum.map_inr,c,d,or_true,true_or,and_self]
  step := by
    intro j i
    obtain ⟨e,he,adj⟩ := f.step j i
    refine ⟨(p.val.1 e.1,p.val.2 e.2),Finset.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases adj with ⟨a,b⟩|⟨a,b⟩
    · left;simp [a,b]
    · right;simp [a,b]
  card := by simp [rename,f.card]

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
abbrev Fresh (b : ℕ) := Fin 2×Fin b
abbrev Extended (V : Type) (b : ℕ) := V ⊕ Fresh b

def locate (L b : ℕ) (i : Fin (L+2*b+1)) : Fin (L+1)⊕(Fin b×Bool) :=
  if h : i.val<L+1 then .inl ⟨i.val,h⟩
  else .inr (⟨(i.val-(L+1))/2,by have := i.isLt;omega⟩,decide ((i.val-(L+1)) % 2=1))

def index (L b : ℕ) : (Fin (L+1)⊕(Fin b×Bool))→Fin (L+2*b+1)
  | .inl i => ⟨i.val,by have := i.isLt;omega⟩
  | .inr (j,a) => ⟨L+1+2*j.val+a.toNat,by have := j.isLt;cases a <;> simp <;> omega⟩

theorem index_locate (L b : ℕ) (i : Fin (L+2*b+1)) : index L b (locate L b i)=i := by
  unfold locate
  split
  · rfl
  · apply Fin.ext
    simp only [index]
    by_cases eq : (i.val-(L+1)) % 2=1 <;> simp only [eq,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem locate_index (L b : ℕ) (v : Fin (L+1)⊕(Fin b×Bool)) : locate L b (index L b v)=v := by
  rcases v with i|⟨j,x⟩
  · simp [index,locate,i.isLt]
  · unfold locate
    split
    · rename_i h
      change L+1+2*j.val+x.toNat<L+1 at h
      omega
    · apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change (L+1+2*j.val+x.toNat-(L+1))/2=j.val
        cases x <;> simp <;> omega
      · change decide ((L+1+2*j.val+x.toNat-(L+1)) % 2=1)=x
        cases x <;> simp <;> omega

def expanded (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (z : Slot (L+2*b)) :
    (Extended V b⊕Extended V b) :=
  match locate L b z.2 with
  | .inl i => Sum.map Sum.inl Sum.inl (f (z.1,i))
  | .inr (i,false) => .inl (.inr (dst z.1,i))
  | .inr (i,true) => .inr (.inr (dst z.1,i))

def reverted (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) :
    (Extended V b⊕Extended V b)→Slot (L+2*b)
  | .inl (.inl a) => ((f.symm (.inl a)).1,index L b (.inl (f.symm (.inl a)).2))
  | .inr (.inl a) => ((f.symm (.inr a)).1,index L b (.inl (f.symm (.inr a)).2))
  | .inl (.inr (j,i)) => (dst.symm j,index L b (.inr (i,false)))
  | .inr (.inr (j,i)) => (dst.symm j,index L b (.inr (i,true)))

def expandedEquiv (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) :
    Slot (L+2*b) ≃ (Extended V b⊕Extended V b) where
  toFun := expanded b f dst
  invFun := reverted b f dst
  left_inv := by
    rintro ⟨j,i⟩
    have inv := index_locate L b i
    rcases h : locate L b i with h₀|⟨h₀,c⟩
    · rw [h] at inv
      cases e : f (j,h₀) with
      | inl a =>
        have ef := congrArg f.symm e.symm
        simp only [Equiv.symm_apply_apply] at ef
        simp [expanded,h,e,reverted,ef,inv]
      | inr a =>
        have ef := congrArg f.symm e.symm
        simp only [Equiv.symm_apply_apply] at ef
        simp [expanded,h,e,reverted,ef,inv]
    · rw [h] at inv
      cases c <;> simp [expanded,h,reverted,inv]
  right_inv := by
    rintro ((v|⟨j,i⟩)|(v|⟨j,i⟩)) <;>
      simp [reverted,expanded,locate_index]

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L b : ℕ}

def oldName (b : ℕ) : V↪Extended V b := ⟨Sum.inl,Sum.inl_injective⟩
def baseEdge (b : ℕ) : (V×V)↪(Extended V b×Extended V b) := (oldName b).prodMap (oldName b)

def exitName (target : Fin 2→V) (i : Fin 2) : Extended V b :=
  if h : 0<b then .inr (i,⟨b-1,by omega⟩) else .inl (target i)

def priorName (target : Fin 2→V) (z : Fresh b) : Extended V b :=
  if h : 0<z.2.val then .inr (z.1,⟨z.2.val-1,by have := z.2.isLt;omega⟩) else .inl (target z.1)

def inLink (target : Fin 2→V) (z : Fresh b) : Extended V b×Extended V b := (.inr z,priorName target z)
def outLink (z : Fresh b) : Extended V b×Extended V b := (.inr z,.inr z)

def padGraph (b : ℕ) (target : Fin 2→V) (D : Finset (V×V)) :=
  D.map (baseEdge b) ∪ (univ.image (inLink target : Fresh b→_) ∪ univ.image (outLink : Fresh b→_))

theorem pad_size (target : Fin 2→V) (D : Finset (V×V)) (card : D.card=2*L) :
    (padGraph b target D).card≤2*(L+2*b) := by
  have h := Finset.card_union_le (D.map (baseEdge b)) (univ.image (inLink target : Fresh b→_) ∪ univ.image (outLink : Fresh b→_))
  have f := Finset.card_union_le (univ.image (inLink target : Fresh b→_)) (univ.image (outLink : Fresh b→_))
  have g := Finset.card_image_le (s:=(univ : Finset (Fresh b))) (f:=inLink target)
  have j := Finset.card_image_le (s:=(univ : Finset (Fresh b))) (f:=outLink (V:=V))
  simp only [Finset.card_map,card] at h
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fresh] at g j
  change _ ≤ _
  exact h.trans (by omega)

theorem expanded_orig (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin (L+1)) :
    expandedEquiv b walk dst (q,index L b (.inl i))=Sum.map Sum.inl Sum.inl (walk (q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem expanded_l (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin b) :
    expandedEquiv b walk dst (q,index L b (.inr (i,false)))=.inl (.inr (dst q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem expanded_r (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin b) :
    expandedEquiv b walk dst (q,index L b (.inr (i,true)))=.inr (.inr (dst q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem extend_step {s l t r : V} {D : Finset (V×V)} (f : Chart V L s l t r D)
    (target : Fin 2→V) (dst : Equiv.Perm (Fin 2)) (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q)))
    (q : Fin 2) (i : Fin (L+2*b)) :
    ∃ e∈padGraph b target D,Along (expandedEquiv b f.walk dst (q,i.castSucc))
      (expandedEquiv b f.walk dst (q,i.succ)) e := by
  by_cases base : i.val<L
  · let u : Fin L := ⟨i.val,base⟩
    have bef : i.castSucc=index L b (.inl u.castSucc) := rfl
    have aft : i.succ=index L b (.inl u.succ) := rfl
    obtain ⟨e,he,h⟩ := f.step q u
    refine ⟨baseEdge b e,mem_union_left _ (Finset.mem_map_of_mem _ he),?_⟩
    rw [bef,aft,expanded_orig,expanded_orig]
    rcases h with ⟨a,c⟩|⟨a,c⟩ <;> simp [Along,a,c,baseEdge,oldName]
  · let j : Fin b := ⟨(i.val-L)/2,by have := i.isLt;omega⟩
    let z : Fresh b := (dst q,j)
    by_cases odd : (i.val-L) % 2=1
    · have p : i.castSucc=index L b (.inr (j,false)) := by apply Fin.ext;change i.val=L+1+2*j.val+0;dsimp [j];omega
      have a : i.succ=index L b (.inr (j,true)) := by apply Fin.ext;change i.val+1=L+1+2*j.val+1;dsimp [j];omega
      refine ⟨outLink z,mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ z))),Or.inl ?_⟩
      rw [p,a,expanded_l,expanded_r];exact ⟨rfl,rfl⟩
    · have a : i.succ=index L b (.inr (j,false)) := by apply Fin.ext;change i.val+1=L+1+2*j.val+0;dsimp [j];omega
      refine ⟨inLink target z,mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ z))),Or.inr ⟨?_,?_⟩⟩
      · by_cases pos : 0<j.val
        · let k : Fin b := ⟨j.val-1,by have := j.isLt;omega⟩
          have u : i.castSucc=index L b (.inr (k,true)) := by
            clear a
            apply Fin.ext;change i.val=L+1+2*((i.val-L)/2-1)+1
            change 0<(i.val-L)/2 at pos
            omega
          rw [u,expanded_r]
          simp [inLink,priorName,z,pos,k]
        · have old : i.castSucc=index L b (.inl (Fin.last L)) := by
            apply Fin.ext;change i.val=L;dsimp [j] at pos;omega
          rw [old,expanded_orig,ends]
          simp [inLink,priorName,z,pos]
      · rw [a,expanded_l];rfl

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L b : ℕ} {s l t r : V} {D : Finset (V×V)}

theorem pad_last (f : Chart V L s l t r D) (target : Fin 2→V) (dst : Equiv.Perm (Fin 2))
    (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q))) (q : Fin 2) :
    expandedEquiv b f.walk dst (q,Fin.last (L+2*b))=.inr (exitName target (dst q)) := by
  by_cases pos : 0<b
  · let e : Fin b := ⟨b-1,by omega⟩
    have last : Fin.last (L+2*b)=index L b (.inr (e,true)) := by
      apply Fin.ext;change L+2*b=L+1+2*(b-1)+1;omega
    rw [last,expanded_r]
    simp [exitName,pos,e]
  · have last : Fin.last (L+2*b)=index L b (.inl (Fin.last L)) := by
      apply Fin.ext;change L+2*b=L;omega
    rw [last,expanded_orig,ends];simp [exitName,pos]

theorem permBool (σ : Equiv.Perm (Fin 2)) : (σ 0=0 ∧ σ 1=1) ∨ (σ 0=1 ∧ σ 1=0) := by
  have neq : σ 0≠σ 1 := fun h => (by decide : (0:Fin 2)≠1) (σ.injective h)
  have e₀ := (σ 0).isLt
  have e₁ := (σ 1).isLt
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one] at *
  omega

noncomputable def paddedChart (f : Chart V L s l t r D) (target : Fin 2→V) (dst : Equiv.Perm (Fin 2))
    (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q))) :
    Chart (Extended V b) (L+2*b) (.inl s) (.inl l) (exitName target 0) (exitName target 1) (padGraph b target D) := by
  let walk := expandedEquiv b f.walk dst
  have first (j : Fin 2) : walk (j,0)=Sum.map Sum.inl Sum.inl (f.walk (j,0)) := expanded_orig (b:=b) f.walk dst j (0 : Fin (L+1))
  have step := extend_step (b:=b) f target dst ends
  let paths : Layout.Paths (Extended V b) (L+2*b) :=
    {walk := walk,unique := walk.injective,step := fun z => (step z.1 z.2).choose,
     joins := fun j i => (step j i).choose_spec.2}
  have subset : paths.edges ⊆ padGraph b target D := by
    intro e he
    obtain ⟨⟨q,i⟩,rfl⟩ := (Layout.path_mem_edges paths e).mp he
    exact (step q i).choose_spec.1
  have c := (paths.card_edges ▸ Finset.card_le_card subset)
  refine ⟨walk,⟨?_,?_⟩,?_,step,Nat.le_antisymm (pad_size target D f.card) c⟩
  · rw [first,f.first.1];rfl
  · rw [first,f.first.2];rfl
  · rcases permBool dst with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨by simpa [walk,x] using pad_last (b:=b) f target dst ends 0,by simpa [walk,y] using pad_last (b:=b) f target dst ends 1⟩
    · exact Or.inr ⟨by simpa [walk,x] using pad_last (b:=b) f target dst ends 0,by simpa [walk,y] using pad_last (b:=b) f target dst ends 1⟩

end GraphFamily3273.Orbit
namespace GraphFamily3273.Layout
open Finset Orbit

def baseTarget (k : ℕ) (q : Fin 2) : Port k := if q=0 then .tail (Fin.last _) else .terminal 3
def align (x : Input k) : Equiv.Perm (Fin 2) := if x.count % 2=0 then 1 else Equiv.swap 0 1
def targetRow (x : Input k) : Equiv.Perm (Fin 2) := (align x).trans (Equiv.swap 0 1)

noncomputable def originalOrder (x : Input k) : Slot (3*dist k+4) ≃ Vertex k :=
  Equiv.ofBijective (gridPaths x x).walk ⟨(gridPaths x x).unique,by
    intro v
    have sur := (Finite.injective_iff_bijective.mp (moved_inj x x)).2
    obtain ⟨u,eu⟩ := sur (rank v)
    obtain ⟨z,hz⟩ := (weave_bijective (dist k)).2 u
    refine ⟨z,?_⟩
    change unrank (moved x x (weave _ z))=v
    rw [hz,eu,unrank_rank]⟩

noncomputable def orderedWalk (x : Input k) : Slot (3*dist k+4) ≃ Vertex k :=
  ((align x).prodCongr (Equiv.refl _)).trans (originalOrder x)

theorem ordered_last (x : Input k) (q : Fin 2) :
    orderedWalk x (q,Fin.last _) = Sum.inr (baseTarget k (targetRow x q)) := by
  change (gridPaths x x).walk (align x q,Fin.last _) = Sum.inr _
  by_cases even : x.count % 2=0 <;> fin_cases q <;>
    simp [align,targetRow,baseTarget,even,path_last_long,path_last_short]

noncomputable def graphChart (x : Input k) :
    Chart (Port k) (3*dist k+4) (.terminal 0) (.terminal 2) (baseTarget k 0) (baseTarget k 1) (raw x x) := by
  refine ⟨orderedWalk x,?_,?_,?_,?_⟩
  · change (gridPaths x x).walk (align x 0,0)=_ ∧ (gridPaths x x).walk (align x 1,0)=_
    by_cases even : x.count % 2=0 <;> simp [align,even,path_first_long,path_first_short,startLane,shift,j]
  · rcases Orbit.permBool (targetRow x) with ⟨h,e⟩|⟨h,e⟩
    · exact .inl ⟨by simpa [h] using ordered_last x 0,by simpa [e] using ordered_last x 1⟩
    · exact .inr ⟨by simpa [h] using ordered_last x 0,by simpa [e] using ordered_last x 1⟩
  · intro q i
    exact touch_all x x (align x q) i
  · rw [←grid_edges];exact (gridPaths x x).card_edges

theorem graphChart_last (x : Input k) (q : Fin 2) :
    (graphChart x).walk (q,Fin.last _)=Sum.inr (baseTarget k (targetRow x q)) := ordered_last x q

noncomputable def fullChart (x : Input k) (b : ℕ) :=
  paddedChart (b:=b) (graphChart x) (baseTarget k) (targetRow x) (graphChart_last x)

theorem full_last (x : Input k) (b : ℕ) (q : Fin 2) :
    (fullChart x b).walk (q,Fin.last _)=Sum.inr (exitName (b:=b) (baseTarget k) (targetRow x q)) :=
  pad_last (b:=b) (graphChart x) (baseTarget k) (targetRow x) (graphChart_last x) q

theorem port_card (x : Input k) : Fintype.card (Port k)=3*dist k+5 := by
  have v := Fintype.card_congr (originalOrder x)
  simp only [Slot,Vertex,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] at v
  omega

end GraphFamily3273.Layout

namespace GraphFamily3273.Path
open Finset
theorem setPair {X Y : Type} [DecidableEq Y] (e : X≃Y) {i j : X} (ij : i≠j) {s l : Y} (sl : s≠l) :
    ∃ v : X≃Y,v i=s ∧ v j=l := by
  let a := e.trans (Equiv.swap (e i) s)
  have ai : a i=s := Equiv.swap_apply_left ..
  have neq : a j≠s := fun eq => ij (a.injective (ai.trans eq.symm))
  refine ⟨a.trans (Equiv.swap (a j) l),?_,Equiv.swap_apply_left ..⟩
  change Equiv.swap (a j) l (a i)=s
  rw [ai,Equiv.swap_apply_of_ne_of_ne neq.symm sl]

end GraphFamily3273.Path
namespace GraphFamily3273.Layout
open Finset Orbit
abbrev FullPort (k b : ℕ) := Extended (Port k) b
def firstL (k b : ℕ) : FullPort k b := .inl (.terminal 0)
def secondL (k b : ℕ) : FullPort k b := .inl (.terminal 2)
def firstR (k b : ℕ) : FullPort k b := exitName (baseTarget k) 0
def secondR (k b : ℕ) : FullPort k b := exitName (baseTarget k) 1

theorem distinctTerminals (k b : ℕ) :
    firstL k b≠secondL k b ∧ firstR k b≠secondR k b := by
  constructor
  · simp [firstL,secondL,Port.terminal.injEq]
  · by_cases hb : 0<b <;> simp [firstR,secondR,exitName,baseTarget,hb]

end GraphFamily3273.Layout
namespace GraphFamily3273.Orbit
open Finset
variable {V : Type} {L : ℕ} {s l t r : V} {D : Finset (V×V)}

noncomputable def geometryPath [DecidableEq V] (f : Chart V L s l t r D) : Layout.Paths V L where
  walk := f.walk
  unique := f.walk.injective
  step := chosen f
  joins j i := chosen_along f (j,i)

theorem geometry_edges [DecidableEq V] (f : Chart V L s l t r D) : (geometryPath f).edges=D := by
  calc
    _ = univ.image (chosen f) := by ext e;simp only [Layout.Paths.edges,geometryPath,mem_image]
    _ = _ := all_chosen f

theorem isGood [DecidableEq V] (f : Chart V L s l t r D) (q : Fin 2)
    (dest : f.walk (q,Fin.last L)=.inr t) : Layout.Good D s t ↔ (0 : Fin 2)≠q := by
  have h := Layout.Paths.good_endpoints (geometryPath f) s t 0 q 0 (Fin.last L) f.first.1 dest
  simpa only [geometry_edges] using h

end GraphFamily3273.Orbit
namespace GraphFamily3273.Orbit
open Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W] {L : ℕ} {s l t r : V} {D : Finset (V×V)}

def mapEdges (α β : V≃W) (D : Finset (V×V)) := D.map (α.prodCongr β).toEmbedding

def mappedChart (f : Chart V L s l t r D) (α β : V≃W) :
    Chart W L (α s) (α l) (β t) (β r) (mapEdges α β D) where
  walk := f.walk.trans (α.sumCongr β)
  first := by simp [f.first.1,f.first.2]
  last := by
    rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  step j i := by
    obtain ⟨e,h,edge⟩ := f.step j i
    refine ⟨(α e.1,β e.2),Finset.mem_map.mpr ⟨e,h,rfl⟩,?_⟩
    rcases edge with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [Along,h₁,h₂]
  card := by simp [mapEdges,f.card]

end GraphFamily3273.Orbit

namespace GraphFamily3273.Layout
open Finset Orbit
variable {n k pad : ℕ}
abbrev Graph (n : ℕ) := Finset (Fin n×Fin n)

def graphName (α β : FullPort k pad≃Fin n) (p : PairPerm (Fin n)) (x : Input k) : Graph n :=
  rename p (mapEdges α β (padGraph pad (baseTarget k) (raw x x)))

noncomputable def namedChart (α β : FullPort k pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL k pad)=s) (hl : α (secondL k pad)=l) (ht : β (firstR k pad)=t) (hr : β (secondR k pad)=r)
    (x : Input k) :
    Chart (Fin n) ((3*dist k+4)+2*pad) s l t r (mapEdges α β (padGraph pad (baseTarget k) (raw x x))) := by
  simpa only [firstL,secondL,firstR,secondR] using
    (show Chart (Fin n) ((3*dist k+4)+2*pad) s l t r _ by
      rw [←hs,←hl,←ht,←hr]
      exact mappedChart (fullChart x pad) α β)

theorem correctName (α β : FullPort k pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL k pad)=s) (hl : α (secondL k pad)=l) (ht : β (firstR k pad)=t) (hr : β (secondR k pad)=r)
    (p : labels s l t r) (distinct : t≠r) (x : Input k) :
    Good (graphName α β p.val x) s t ↔
      (x.count+(if p.val.2 t=t then 0 else 1)) % 2=0 := by
  subst s;subst l;subst t;subst r
  let f := mappedChart (fullChart x pad) α β
  let g := transport f p
  have endOf (q : Fin 2) : g.walk (q,Fin.last _)=.inr (p.val.2 (β (exitName (baseTarget k) (targetRow x q)))) := by
    simp only [g,transport,f,mappedChart,Equiv.trans_apply,full_last,Equiv.sumCongr_apply,Sum.map_inr]
  have ne := distinct
  rcases p.property.2.2 with ⟨keep₀,keep₁⟩|⟨swap₀,swap₁⟩
  · rw [if_pos keep₀]
    by_cases even : x.count % 2=0
    · have dest := endOf 1
      simp only [targetRow,align,if_pos even,Equiv.trans_apply,Equiv.Perm.one_apply,
        Equiv.swap_apply_right] at dest
      have eq := Orbit.isGood g 1 (dest.trans (congrArg Sum.inr keep₀))
      simpa [graphName,firstL,firstR,even,g,f] using eq
    · have dest := endOf 0
      simp only [targetRow,align,if_neg even,Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_right] at dest
      have eq := Orbit.isGood g 0 (dest.trans (congrArg Sum.inr keep₀))
      simpa [graphName,firstL,firstR,even,g,f] using eq
  · have switch : p.val.2 (β (firstR k pad))≠β (firstR k pad) := fun h => ne (h.symm.trans swap₀)
    rw [if_neg switch]
    by_cases even : x.count % 2=0
    · have dest := endOf 0
      simp only [targetRow,align,if_pos even,Equiv.trans_apply,Equiv.Perm.one_apply,Equiv.swap_apply_left] at dest
      have eq := Orbit.isGood g 0 (dest.trans (congrArg Sum.inr swap₁))
      simpa [graphName,firstL,firstR,g,f,show (x.count+1) % 2≠0 by omega] using eq
    · have dest := endOf 1
      simp only [targetRow,align,if_neg even,Equiv.trans_apply,Equiv.swap_apply_right,Equiv.swap_apply_left] at dest
      have eq := Orbit.isGood g 1 (dest.trans (congrArg Sum.inr swap₁))
      simpa [graphName,firstL,firstR,g,f,show (x.count+1) % 2=0 by omega] using eq

end GraphFamily3273.Layout

namespace GraphFamily3273.Build
open Finset GraphFamily3273.Layout GraphFamily3273.Orbit

theorem a_inv : Function.Involutive a := fun x => by revert x; decide
theorem b_inv : Function.Involutive b := fun x => by revert x; decide

def aP : Equiv.Perm Lane := Function.Involutive.toPerm a a_inv
def bP : Equiv.Perm Lane := Function.Involutive.toPerm b b_inv
def jP : Equiv.Perm Lane := Function.Involutive.toPerm j j_inv

def bitAt (k : ℕ) (x : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then x ⟨i,h⟩ else false

def stage (k : ℕ) (x y : Fin k → Bool) (t : ℕ) : Equiv.Perm Lane :=
  if t < 4*k then
    (if t % 2 = 0 then (if bitAt k x (t/4) then aP else 1) else (if bitAt k y (t/4) then bP else 1))
  else jP

def cntF (k : ℕ) (x y : Fin k → Bool) (i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range i, (if (bitAt k x t && bitAt k y t) then 1 else 0)

theorem selP (c : Bool) (σ : Equiv.Perm Lane) (f : Lane → Lane) (hf : ∀ q, σ q = f q) (q : Lane) :
    (if c then σ else 1) q = select c f q := by
  cases c <;> simp [select, hf]

theorem run_blocks (k : ℕ) (x y : Fin k → Bool) (i : ℕ) (hi : i ≤ k) (p : Lane) :
    run (stage k x y) (4*i) p = shift (cntF k x y i) p := by
  induction i with
  | zero => simp [run, cntF, shift]
  | succ i ih =>
    have hik : i < k := by omega
    have e4 : 4*(i+1) = 4*i+1+1+1+1 := by ring
    rw [e4]
    simp only [run]
    rw [ih (by omega)]
    have s0 : stage k x y (4*i) = if x ⟨i,hik⟩ then aP else 1 := by
      simp [stage, bitAt, show 4*i < 4*k by omega, show (4*i) % 2 = 0 by omega,
        show 4*i/4 = i by omega, hik]
    have s1 : stage k x y (4*i+1) = if y ⟨i,hik⟩ then bP else 1 := by
      simp [stage, bitAt, show 4*i+1 < 4*k by omega, show (4*i+1) % 2 = 1 by omega,
        show (4*i+1)/4 = i by omega, hik]
    have s2 : stage k x y (4*i+1+1) = if x ⟨i,hik⟩ then aP else 1 := by
      simp [stage, bitAt, show 4*i+1+1 < 4*k by omega, show (4*i+1+1) % 2 = 0 by omega,
        show (4*i+1+1)/4 = i by omega, hik]
    have s3 : stage k x y (4*i+1+1+1) = if y ⟨i,hik⟩ then bP else 1 := by
      simp [stage, bitAt, show 4*i+1+1+1 < 4*k by omega, show (4*i+1+1+1) % 2 = 1 by omega,
        show (4*i+1+1+1)/4 = i by omega, hik]
    rw [s0, s1, s2, s3]
    have ha : ∀ q, aP q = a q := fun q => rfl
    have hb : ∀ q, bP q = b q := fun q => rfl
    rw [selP _ _ _ ha, selP _ _ _ hb, selP _ _ _ ha, selP _ _ _ hb]
    have hblk := block_eq (x ⟨i,hik⟩) (y ⟨i,hik⟩) (shift (cntF k x y i) p)
    unfold block at hblk
    rw [hblk, select_eq_shift, shift_add]
    congr 1
    simp only [cntF, Finset.sum_range_succ, bitAt, dif_pos hik]
    cases x ⟨i,hik⟩ <;> cases y ⟨i,hik⟩ <;> simp <;> omega

theorem run_all (k : ℕ) (x y : Fin k → Bool) (p : Lane) :
    run (stage k x y) (4*k+1) p = shift (cntF k x y k + 1) p := by
  simp only [run]
  rw [run_blocks k x y k le_rfl p]
  have : stage k x y (4*k) = jP := by simp [stage]
  rw [this]
  change j (shift (cntF k x y k) p) = _
  have h1 : j (shift (cntF k x y k) p) = shift 1 (shift (cntF k x y k) p) := rfl
  rw [h1, shift_add, Nat.add_comm]

def inp (k : ℕ) (x y : Fin k → Bool) : Input (4*k) where
  perm := stage k x y
  count := cntF k x y k + 1
  endAt := run_all k x y

def lmF (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) : Fin (levels (4*k)) :=
  if h : t.val < 4*k ∧ t.val % 2 = 1 then
    ⟨4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4, by
      have := (σ ⟨t.val/4, by omega⟩).isLt; unfold levels; omega⟩
  else t

theorem lmF_inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) :
    lmF k σ.symm (lmF k σ t) = t := by
  unfold lmF
  by_cases h : t.val < 4*k ∧ t.val % 2 = 1
  · rw [dif_pos h]
    have hl := (σ ⟨t.val/4, by omega⟩).isLt
    have h2 : (4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4) < 4*k ∧
        (4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4) % 2 = 1 := by omega
    rw [dif_pos h2]
    apply Fin.ext
    simp only
    have h3 : (⟨(4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4)/4, by omega⟩ : Fin k) =
        σ ⟨t.val/4, by omega⟩ := by apply Fin.ext; simp only; omega
    rw [h3, Equiv.symm_apply_apply]
    simp only
    omega
  · rw [dif_neg h, dif_neg h]

def lm (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (levels (4*k))) where
  toFun := lmF k σ
  invFun := lmF k σ.symm
  left_inv := lmF_inv k σ
  right_inv := fun t => by simpa using lmF_inv k σ.symm t

theorem lm_val_lt (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) :
    (t.val < 4*k ∧ t.val % 2 = 1) ↔ ((lm k σ t).val < 4*k ∧ (lm k σ t).val % 2 = 1) := by
  change _ ↔ ((lmF k σ t).val < 4*k ∧ (lmF k σ t).val % 2 = 1)
  unfold lmF
  by_cases h : t.val < 4*k ∧ t.val % 2 = 1
  · rw [dif_pos h]
    have hl := (σ ⟨t.val/4, by omega⟩).isLt
    simp only
    omega
  · rw [dif_neg h]

theorem lm_fix (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k)))
    (h : ¬ (t.val < 4*k ∧ t.val % 2 = 1)) : lm k σ t = t := by
  change lmF k σ t = t
  unfold lmF; rw [dif_neg h]

def aLev (k : ℕ) (i : Fin k) (c : Fin 2) : Fin (levels (4*k)) :=
  ⟨4*i.val + 2*c.val, by have := i.isLt; have := c.isLt; unfold levels; omega⟩
def bLev (k : ℕ) (i : Fin k) (c : Fin 2) : Fin (levels (4*k)) :=
  ⟨4*i.val + 2*c.val + 1, by have := i.isLt; have := c.isLt; unfold levels; omega⟩
def jLev (k : ℕ) : Fin (levels (4*k)) := ⟨4*k, by unfold levels; omega⟩

theorem lm_bLev (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Fin 2) :
    lm k σ (bLev k i c) = bLev k (σ i) c := by
  change lmF k σ _ = _
  unfold lmF bLev
  have hi := i.isLt; have hc := c.isLt
  have h : (4*i.val + 2*c.val + 1) < 4*k ∧ (4*i.val + 2*c.val + 1) % 2 = 1 := by omega
  rw [dif_pos h]
  have h3 : (⟨(4*i.val + 2*c.val + 1)/4, by omega⟩ : Fin k) = i := by apply Fin.ext; simp only; omega
  apply Fin.ext
  simp only [h3]
  omega

theorem lm_aLev (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Fin 2) :
    lm k σ (aLev k i c) = aLev k i c := by
  apply lm_fix; unfold aLev; simp only; omega

theorem lm_jLev (k : ℕ) (σ : Equiv.Perm (Fin k)) : lm k σ (jLev k) = jLev k := by
  apply lm_fix; unfold jLev; simp only; omega

def rhoF (k : ℕ) (σ : Equiv.Perm (Fin k)) : Port (4*k) → Port (4*k)
  | .wire t p => .wire (lm k σ t) p
  | .terminal p => .terminal p
  | .cap => .cap
  | .tail i => .tail i

theorem rhoF_inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (v : Port (4*k)) :
    rhoF k σ.symm (rhoF k σ v) = v := by
  cases v with
  | wire t p =>
    simp only [rhoF]
    have : lm k σ.symm (lm k σ t) = t := lmF_inv k σ t
    rw [this]
  | terminal p => rfl
  | cap => rfl
  | tail i => rfl

def rho (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Port (4*k)) where
  toFun := rhoF k σ
  invFun := rhoF k σ.symm
  left_inv := rhoF_inv k σ
  right_inv := fun v => by simpa using rhoF_inv k σ.symm v

def rhoX (k pad : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (FullPort (4*k) pad) :=
  Equiv.sumCongr (rho k σ) (Equiv.refl _)

def Phi (k pad : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (FullPort (4*k) pad × FullPort (4*k) pad) :=
  (rhoX k pad σ).prodCongr (rhoX k pad σ)

theorem Phi_base (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (u v : Port (4*k)) :
    Phi k pad σ (baseEdge pad (u,v)) = baseEdge pad (rho k σ u, rho k σ v) := rfl

end GraphFamily3273.Build

namespace GraphFamily3273.Build
open Finset GraphFamily3273.Layout GraphFamily3273.Orbit

def aCell (k : ℕ) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) : Cell (4*k) :=
  (.wire (aLev k z.1 z.2.1) ((if x z.1 then aP else 1) z.2.2), .wire (aLev k z.1 z.2.1) z.2.2)
def bCell (k : ℕ) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) : Cell (4*k) :=
  (.wire (bLev k z.1 z.2.1) ((if y z.1 then bP else 1) z.2.2), .wire (bLev k z.1 z.2.1) z.2.2)
def jCell (k : ℕ) (p : Lane) : Cell (4*k) := (.wire (jLev k) (jP p), .wire (jLev k) p)

theorem stage_a (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) :
    stage k x y (aLev k i c).val = if x i then aP else 1 := by
  have hi := i.isLt; have hc := c.isLt
  have h1 : 4*i.val + 2*c.val < 4*k := by omega
  have h2 : (4*i.val + 2*c.val) % 2 = 0 := by omega
  have h3 : (4*i.val + 2*c.val)/4 = i.val := by omega
  simp only [stage, aLev, h1, h2, h3, if_true, bitAt, dif_pos hi]

theorem stage_b (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) :
    stage k x y (bLev k i c).val = if y i then bP else 1 := by
  have hi := i.isLt; have hc := c.isLt
  have h1 : 4*i.val + 2*c.val + 1 < 4*k := by omega
  have h2 : ¬ (4*i.val + 2*c.val + 1) % 2 = 0 := by omega
  have h3 : (4*i.val + 2*c.val + 1)/4 = i.val := by omega
  simp only [stage, bLev, h1, h2, h3, if_true, if_false, bitAt, dif_pos hi]

theorem stage_j (k : ℕ) (x y : Fin k → Bool) : stage k x y (jLev k).val = jP := by
  simp [stage, jLev]

theorem level_cases (k : ℕ) (t : Fin (levels (4*k))) :
    (∃ i c, t = aLev k i c) ∨ (∃ i c, t = bLev k i c) ∨ t = jLev k := by
  have ht := t.isLt
  unfold levels at ht
  by_cases h : t.val < 4*k
  · have hi : t.val/4 < k := by omega
    have hc : (t.val % 4)/2 < 2 := by omega
    by_cases hp : t.val % 2 = 0
    · left
      exact ⟨⟨t.val/4,hi⟩, ⟨(t.val % 4)/2,hc⟩, Fin.ext (by simp only [aLev]; omega)⟩
    · right; left
      exact ⟨⟨t.val/4,hi⟩, ⟨(t.val % 4)/2,hc⟩, Fin.ext (by simp only [bLev]; omega)⟩
  · right; right
    exact Fin.ext (by simp only [jLev]; omega)

theorem dyn_a (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (aLev k i c, p) = aCell k x (i,c,p) := by
  change (Port.wire _ (stage k x y (aLev k i c).val p), _) = _
  rw [stage_a]; rfl

theorem dyn_b (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (bLev k i c, p) = bCell k y (i,c,p) := by
  change (Port.wire _ (stage k x y (bLev k i c).val p), _) = _
  rw [stage_b]; rfl

theorem dyn_j (k : ℕ) (x y : Fin k → Bool) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (jLev k, p) = jCell k p := by
  change (Port.wire _ (stage k x y (jLev k).val p), _) = _
  rw [stage_j]; rfl

theorem dyn_eq (k : ℕ) (x y : Fin k → Bool) :
    univ.image (dynamic (inp k x y) (inp k x y)) =
      univ.image (aCell k x) ∪ univ.image (bCell k y) ∪ univ.image (jCell k) := by
  ext e
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨⟨t,p⟩, rfl⟩
    rcases level_cases k t with ⟨i,c,rfl⟩ | ⟨i,c,rfl⟩ | rfl
    · exact Or.inl (Or.inl ⟨(i,c,p), (dyn_a k x y i c p).symm⟩)
    · exact Or.inl (Or.inr ⟨(i,c,p), (dyn_b k x y i c p).symm⟩)
    · exact Or.inr ⟨p, (dyn_j k x y p).symm⟩
  · rintro ((⟨⟨i,c,p⟩, rfl⟩ | ⟨⟨i,c,p⟩, rfl⟩) | ⟨p, rfl⟩)
    · exact ⟨(aLev k i c, p), dyn_a k x y i c p⟩
    · exact ⟨(bLev k i c, p), dyn_b k x y i c p⟩
    · exact ⟨(jLev k, p), dyn_j k x y p⟩

def SA (k pad : ℕ) (x : Fin k → Bool) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (fun z => baseEdge pad (aCell k x z))
def SB (k pad : ℕ) (y : Fin k → Bool) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (fun z => baseEdge pad (bCell k y z))
def PadX (k pad : ℕ) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (inLink (baseTarget (4*k)) : Fresh pad → _) ∪ univ.image (outLink : Fresh pad → _)
def S0 (k pad : ℕ) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  (fixed (4*k)).map (baseEdge pad) ∪ (univ.image (jCell k)).map (baseEdge pad) ∪ PadX k pad

theorem Phi_a (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    Phi k pad σ (baseEdge pad (aCell k x z)) = baseEdge pad (aCell k x z) := by
  unfold aCell
  rw [Phi_base]
  change baseEdge pad (Port.wire (lm k σ _) _, Port.wire (lm k σ _) _) = _
  rw [lm_aLev]

theorem Phi_b (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    Phi k pad σ (baseEdge pad (bCell k (fun i => y (σ i)) z)) =
      baseEdge pad (bCell k y (σ z.1, z.2)) := by
  unfold bCell
  rw [Phi_base]
  change baseEdge pad (Port.wire (lm k σ _) _, Port.wire (lm k σ _) _) = _
  rw [lm_bLev]

theorem decomp (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    (padGraph pad (baseTarget (4*k)) (raw (inp k x (fun i => y (σ i))) (inp k x (fun i => y (σ i))))).map
      (Phi k pad σ).toEmbedding = SA k pad x ∪ SB k pad y ∪ (S0 k pad).map (Phi k pad σ).toEmbedding := by
  rw [padGraph, raw_eq, dyn_eq]
  ext e
  simp only [mem_map, mem_union, mem_image, mem_univ, true_and, SA, SB, S0, PadX,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases hd with ⟨c, hc, rfl⟩ | hd
    · rcases hc with hc | ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨p, rfl⟩)
      · exact Or.inr ⟨_, Or.inl (Or.inl ⟨c, hc, rfl⟩), rfl⟩
      · exact Or.inl (Or.inl ⟨z, (Phi_a k pad σ x z).symm⟩)
      · exact Or.inl (Or.inr ⟨(σ z.1, z.2), (Phi_b k pad σ y z).symm⟩)
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨jCell k p, ⟨p, rfl⟩, rfl⟩), rfl⟩
    · exact Or.inr ⟨d, Or.inr hd, rfl⟩
  · rintro ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨d, hd, rfl⟩)
    · exact ⟨_, Or.inl ⟨aCell k x z, Or.inr (Or.inl (Or.inl ⟨z, rfl⟩)), rfl⟩, Phi_a k pad σ x z⟩
    · refine ⟨_, Or.inl ⟨bCell k (fun i => y (σ i)) (σ.symm z.1, z.2),
        Or.inr (Or.inl (Or.inr ⟨(σ.symm z.1, z.2), rfl⟩)), rfl⟩, ?_⟩
      rw [Phi_b]; simp
    · rcases hd with (⟨c, hc, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | hd
      · exact ⟨_, Or.inl ⟨c, Or.inl hc, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl ⟨jCell k p, Or.inr (Or.inr ⟨p, rfl⟩), rfl⟩, rfl⟩
      · exact ⟨d, Or.inr hd, rfl⟩

end GraphFamily3273.Build

namespace GraphFamily3273.Build
open Finset GraphFamily3273.Layout GraphFamily3273.Orbit

def lv (k pad : ℕ) : FullPort (4*k) pad → ℕ
  | .inl (.wire t _) => t.val
  | _ => 4*k

theorem lv_aCell (k pad : ℕ) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    lv k pad (baseEdge pad (aCell k x z)).1 = 4*z.1.val + 2*z.2.1.val ∧
    lv k pad (baseEdge pad (aCell k x z)).2 = 4*z.1.val + 2*z.2.1.val := ⟨rfl, rfl⟩

theorem lv_bCell (k pad : ℕ) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    lv k pad (baseEdge pad (bCell k y z)).1 = 4*z.1.val + 2*z.2.1.val + 1 ∧
    lv k pad (baseEdge pad (bCell k y z)).2 = 4*z.1.val + 2*z.2.1.val + 1 := ⟨rfl, rfl⟩

theorem lm_ne (k : ℕ) (σ : Equiv.Perm (Fin k)) {t u : Fin (levels (4*k))} (h : t ≠ u) :
    (lm k σ t).val ≠ (lm k σ u).val := fun e => h ((lm k σ).injective (Fin.ext e))

theorem S0_lv (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (e) (he : e ∈ S0 k pad) :
    lv k pad (Phi k pad σ e).1 = lv k pad (Phi k pad σ e).2 → 4*k ≤ lv k pad (Phi k pad σ e).1 := by
  simp only [S0, PadX, mem_union, mem_map, mem_image, mem_univ, true_and, fixed] at he
  rcases he with (⟨c, ⟨idx, rfl⟩, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · rcases idx with p | (⟨t,p⟩ | (b | (u | (i | i))))
    · intro _; exact Nat.le_refl _
    · simp only [fixedEdge, Phi_base, exitPort]
      split_ifs with h
      · intro e
        exfalso
        exact lm_ne k σ (show t ≠ ⟨t.val+1, h⟩ from fun q => by
          have := congrArg Fin.val q; simp at this) e
      · intro e; exact Nat.le_of_eq e.symm
    · fin_cases b <;> (intro _; exact Nat.le_refl _)
    · intro _; exact Nat.le_refl _
    · intro _; exact Nat.le_refl _
    · intro _; exact Nat.le_refl _
  · intro _
    change 4*k ≤ (lm k σ (jLev k)).val
    rw [lm_jLev]; exact Nat.le_refl _
  · intro _
    change 4*k ≤ lv k pad (Sum.inr z)
    exact Nat.le_refl _
  · intro _
    change 4*k ≤ lv k pad (Sum.inr z)
    exact Nat.le_refl _

theorem disj_AB (k pad : ℕ) (x y : Fin k → Bool) : Disjoint (SA k pad x) (SB k pad y) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SA, SB, mem_image, mem_univ, true_and] at he he'
  obtain ⟨z, rfl⟩ := he
  obtain ⟨z', h⟩ := he'
  have h1 := congrArg (fun e => lv k pad e.2) h
  simp only [(lv_aCell k pad x z).2, (lv_bCell k pad y z').2] at h1
  omega

theorem disj_A0 (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    Disjoint (SA k pad x) ((S0 k pad).map (Phi k pad σ).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SA, mem_image, mem_univ, true_and] at he
  obtain ⟨z, rfl⟩ := he
  rw [mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'
  have key := S0_lv k pad σ d hd
  simp only [Equiv.coe_toEmbedding] at hde
  rw [hde, (lv_aCell k pad x z).1, (lv_aCell k pad x z).2] at key
  have := z.1.isLt; have := z.2.1.isLt
  have := key rfl
  omega

theorem disj_B0 (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → Bool) :
    Disjoint (SB k pad y) ((S0 k pad).map (Phi k pad σ).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SB, mem_image, mem_univ, true_and] at he
  obtain ⟨z, rfl⟩ := he
  rw [mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'
  have key := S0_lv k pad σ d hd
  simp only [Equiv.coe_toEmbedding] at hde
  rw [hde, (lv_bCell k pad y z).1, (lv_bCell k pad y z).2] at key
  have := z.1.isLt; have := z.2.1.isLt
  have := key rfl
  omega

def testA (k pad : ℕ) (i : Fin k) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (.wire (aLev k i 0) 3, .wire (aLev k i 0) 1)
def testB (k pad : ℕ) (i : Fin k) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (.wire (bLev k i 0) 1, .wire (bLev k i 0) 0)

def lane1 (k pad : ℕ) : FullPort (4*k) pad → Lane
  | .inl (.wire _ p) => p
  | _ => 0

theorem memA (k pad : ℕ) (x : Fin k → Bool) (i : Fin k) : testA k pad i ∈ SA k pad x ↔ x i = true := by
  simp only [SA, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i',c,p⟩, h⟩
    have h1 := congrArg (fun e => lv k pad e.2) h
    have h2 := congrArg (fun e => lane1 k pad e.2) h
    have h3 := congrArg (fun e => lane1 k pad e.1) h
    simp only [(lv_aCell k pad x _).2] at h1
    change 4*i'.val + 2*c.val = 4*i.val + 2*0 at h1
    change p = 1 at h2
    have hc := c.isLt
    have ei : i' = i := Fin.ext (by omega)
    subst ei; subst h2
    change (if x i' then aP else 1) 1 = 3 at h3
    cases hx : x i' <;> simp_all [aP] <;> revert h3 <;> decide
  · intro hx
    refine ⟨(i,0,1), ?_⟩
    simp only [aCell, hx, testA, ite_true]
    rfl

theorem memB (k pad : ℕ) (y : Fin k → Bool) (i : Fin k) : testB k pad i ∈ SB k pad y ↔ y i = true := by
  simp only [SB, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i',c,p⟩, h⟩
    have h1 := congrArg (fun e => lv k pad e.2) h
    have h2 := congrArg (fun e => lane1 k pad e.2) h
    have h3 := congrArg (fun e => lane1 k pad e.1) h
    simp only [(lv_bCell k pad y _).2] at h1
    change 4*i'.val + 2*c.val + 1 = 4*i.val + 2*0 + 1 at h1
    change p = 0 at h2
    have hc := c.isLt
    have ei : i' = i := Fin.ext (by omega)
    subst ei; subst h2
    change (if y i' then bP else 1) 0 = 1 at h3
    cases hy : y i' <;> simp_all [bP] <;> revert h3 <;> decide
  · intro hy
    refine ⟨(i,0,0), ?_⟩
    simp only [bCell, hy, testB, ite_true]
    rfl

theorem SA_inj (k pad : ℕ) : Function.Injective (SA k pad) := by
  intro x x' h
  funext i
  have := (memA k pad x i).symm.trans (h ▸ memA k pad x' i)
  cases hx : x i <;> cases hx' : x' i <;> simp_all

theorem SB_inj (k pad : ℕ) : Function.Injective (SB k pad) := by
  intro y y' h
  funext i
  have := (memB k pad y i).symm.trans (h ▸ memB k pad y' i)
  cases hy : y i <;> cases hy' : y' i <;> simp_all

end GraphFamily3273.Build


namespace GraphFamily3273.Build
open Finset GraphFamily3273.Layout GraphFamily3273.Orbit

theorem chart_F {V : Type} {L L0 : ℕ} {s l t r : V} {D : Finset (V × V)}
    (c : Chart V L s l t r D) (h : L = L0) :
    D.card = 2*L0 ∧ ∃ f : (Fin 2 × Fin (L0+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last L0) = Sum.inr t ∧ f (1,Fin.last L0) = Sum.inr r) ∨
       (f (0,Fin.last L0) = Sum.inr r ∧ f (1,Fin.last L0) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin L0), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1) := by
  subst h
  exact ⟨c.card, c.walk, c.first.1, c.first.2, c.last, c.step⟩

theorem map_trans (k pad n : ℕ) (σ : Equiv.Perm (Fin k)) (α β : FullPort (4*k) pad ≃ Fin n)
    (D : Finset (FullPort (4*k) pad × FullPort (4*k) pad)) :
    mapEdges ((rhoX k pad σ).trans α) ((rhoX k pad σ).trans β) D =
      mapEdges α β (D.map (Phi k pad σ).toEmbedding) := by
  simp only [mapEdges, Finset.map_map]
  rfl

theorem rhoX_exit (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (q : Fin 2) :
    rhoX k pad σ (exitName (baseTarget (4*k)) q) = exitName (baseTarget (4*k)) q := by
  simp only [exitName, baseTarget]
  split_ifs <;> rfl

theorem card_full (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) :
    Fintype.card (FullPort (4*k) ((2*m+1+1 - (24*k+14))/2)) = 2*m+1+1 := by
  have pc := port_card (inp k (fun _ => false) (fun _ => false))
  simp only [FullPort, Extended, Fresh, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pc]
  unfold Layout.dist levels
  omega

theorem construct (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) (s l t r : Fin (2*m+1+1)) (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (Fin (2*m+1+1) × Fin (2*m+1+1)))
      (C : Equiv.Perm (Fin k) → Finset (Fin (2*m+1+1) × Fin (2*m+1+1))),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ π x y, ((X x ∪ Y y ∪ C π).card = 2*(2*m+1) ∧ ∃ f : (Fin 2 × Fin (2*m+1+1)) ≃
          (Fin (2*m+1+1) ⊕ Fin (2*m+1+1)),
        f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
        ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
         (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
        ∀ (j : Fin 2) (i : Fin (2*m+1)), ∃ e ∈ X x ∪ Y y ∪ C π,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)) ∧
        (Good (X x ∪ Y y ∪ C π) s t ↔ (cntF k x (fun i => y (π i)) k) % 2 = 1)) := by
  set pad := (2*m+1+1 - (24*k+14))/2 with hpad
  have hc := card_full m k hn
  let e : FullPort (4*k) pad ≃ Fin (2*m+1+1) := Fintype.equivFinOfCardEq hc
  obtain ⟨α, hαs, hαl⟩ := Path.setPair e (distinctTerminals (4*k) pad).1 sl
  obtain ⟨β, hβt, hβr⟩ := Path.setPair e (distinctTerminals (4*k) pad).2 tr
  refine ⟨fun x => mapEdges α β (SA k pad x), fun y => mapEdges α β (SB k pad y),
    fun π => mapEdges α β ((S0 k pad).map (Phi k pad π).toEmbedding), ?_, ?_, ?_, ?_⟩
  · intro x x' h
    exact SA_inj k pad (Finset.map_injective _ h)
  · intro y y' h
    exact SB_inj k pad (Finset.map_injective _ h)
  · intro x y π
    simp only [mapEdges, Finset.disjoint_map]
    exact ⟨disj_AB k pad x y, disj_A0 k pad π x, disj_B0 k pad π y⟩
  · intro π x y
    have eq : mapEdges α β (SA k pad x) ∪ mapEdges α β (SB k pad y) ∪
        mapEdges α β ((S0 k pad).map (Phi k pad π).toEmbedding) =
        mapEdges ((rhoX k pad π).trans α) ((rhoX k pad π).trans β)
          (padGraph pad (baseTarget (4*k)) (raw (inp k x (fun i => y (π i))) (inp k x (fun i => y (π i))))) := by
      rw [map_trans, decomp]
      simp only [mapEdges, Finset.map_union]
    rw [eq]
    have hs : ((rhoX k pad π).trans α) (firstL (4*k) pad) = s := hαs
    have hl : ((rhoX k pad π).trans α) (secondL (4*k) pad) = l := hαl
    have ht : ((rhoX k pad π).trans β) (firstR (4*k) pad) = t := by
      simp only [Equiv.trans_apply, firstR, rhoX_exit]; exact hβt
    have hr : ((rhoX k pad π).trans β) (secondR (4*k) pad) = r := by
      simp only [Equiv.trans_apply, secondR, rhoX_exit]; exact hβr
    have ch := namedChart ((rhoX k pad π).trans α) ((rhoX k pad π).trans β) s l t r hs hl ht hr
      (inp k x (fun i => y (π i)))
    have hL : (3*Layout.dist (4*k)+4)+2*pad = 2*m+1 := by
      unfold Layout.dist levels; omega
    refine ⟨chart_F ch hL, ?_⟩
    have cg := correctName ((rhoX k pad π).trans α) ((rhoX k pad π).trans β) s l t r hs hl ht hr
      1 tr (inp k x (fun i => y (π i)))
    simp only [graphName, OneMemClass.coe_one, rename_one, Prod.snd_one, Equiv.Perm.one_apply,
      ite_true] at cg
    rw [cg]
    change (cntF k x (fun i => y (π i)) k + 1 + 0) % 2 = 0 ↔ _
    omega

end GraphFamily3273.Build

namespace GraphFamily3273
open Finset

theorem cnt_card {k : ℕ} (x y : Fin k → Bool) {d : DecidablePred (fun i : Fin k => x i = true ∧ y i = true)} :
    (@Finset.filter (Fin k) (fun i => x i = true ∧ y i = true) d univ).card = Build.cntF k x y k := by
  rw [Finset.card_filter, Build.cntF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Build.bitAt, dif_pos i.isLt, Fin.eta]
  by_cases h1 : x i = true <;> by_cases h2 : y i = true <;> simp [h1, h2]

abbrev Vert (m : ℕ) := Fin (2*m+1+1)
abbrev Edge (m : ℕ) := Vert m × Vert m

noncomputable def familySet (m : ℕ) (s l t r : Vert m) : Finset (Finset (Edge m)) := by
  classical
  exact Finset.univ.filter (fun D : Finset (Edge m) =>
    D.card = 2*(2*m+1) ∧ ∃ f : (Fin 2 × Fin (2*m+1+1)) ≃ (Vert m ⊕ Vert m),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
       (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin (2*m+1)), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))

def dot {k : ℕ} (x y : Fin k → Bool) : Bool :=
  decide (((Finset.univ.filter (fun i => x i = true ∧ y i = true)).card % 2) = 1)

theorem family (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) (s l t r : Vert m)
    (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (Edge m)) (C : Equiv.Perm (Fin k) → Finset (Edge m)),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      ∀ π x y, let D := X x ∪ Y y ∪ C π
               D ∈ familySet m s l t r ∧ (Layout.Good D s t ↔ dot x (fun i => y (π i)) = true) := by
  obtain ⟨X, Y, C, hX, hY, hD, hM⟩ := Build.construct m k hn s l t r sl tr
  refine ⟨X, Y, C, hX, hY, hD, ?_⟩
  intro π x y
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM π x y).1⟩, (hM π x y).2.trans ?_⟩
  rw [dot, decide_eq_true_iff, cnt_card]

end GraphFamily3273

end PEqualNP.Outside.L_lib_3273_aux

open PEqualNP.Outside.L_lib_3273_aux in
theorem PEqualNP.Outside.L_lib_3273 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ k : ℕ, 2 ≤ k → 24*k+16 ≤ n →
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
                D ∈ F ∧ (good D ↔ dot x (fun i => y (π i)) = true)) ∧
      ∀ h : ℕ, 0 < h →
        let exact := fun (w : ℕ) =>
          ∃ (L R : Finset E → Fin (2^w))
            (outL outR : ℕ → Finset E → Fin (2^w) → Bool),
            ∀ j < h, ∀ x y,
              (Bool.xor (outL j (X x) (R (Y y))) (outR j (Y y) (L (X x))) = true ↔
                good (X x ∪ Y y ∪ C ((finRotate k)^j)))
        (2 ∣ k → ∀ w, exact w ↔ k/2 ≤ w) ∧
        (∀ e : ℕ, k = 3^(e+1) → ∀ w,
          exact w ↔ min (2*3^e) ((k+h)/2) ≤ w) := by
  dsimp only
  intro m s l t r hsl htr k hk hn
  obtain ⟨X,Y,C,hx,hy,disj,graph⟩ := GraphFamily3273.family m k hn s l t r hsl htr
  refine ⟨X,Y,C,hx,hy,disj,?_,?_⟩
  · intro π x y
    have hg := graph π x y
    unfold GraphFamily3273.familySet GraphFamily3273.Layout.Good GraphFamily3273.dot at hg
    convert! hg using 1 <;> congr! (config := .unfoldSameFun)
  · intro h hh
    let test := fun (j : ℕ) (x y : CyclicCoord3182.Word k) =>
      GraphFamily3273.Layout.Good (X x ∪ Y y ∪ C ((finRotate k)^j)) s t
    have meaning : ∀ j x y, test j x y ↔ CyclicCoord3182.target j x y = true := by
      intro j x y
      have hg := (graph ((finRotate k)^j) x y).2
      unfold GraphFamily3273.dot at hg
      unfold test CyclicCoord3182.target CyclicCoord3182.hits
      exact hg
    have result := CyclicPlateau3273.budget (by omega : 0<k) X Y hx hy test meaning h hh
    unfold CyclicTransfer3273.graphWorks at result
    dsimp only [test,GraphFamily3273.Layout.Good] at result
    convert! result using 1 <;> congr! (config := .unfoldSameFun)
