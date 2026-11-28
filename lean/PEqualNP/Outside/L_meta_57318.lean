import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57318_aux

open scoped Pointwise

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
variable {k : ℕ}

theorem fieldCount [Fintype K] (basis : Module.Basis (Fin k) (ZMod 2) K) :
    Fintype.card K = 2^k := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Module.finrank_eq_card_basis basis, Fintype.card_fin]

theorem inverseComplCount [Fintype K] [DecidableEq K]
    (basis : Module.Basis (Fin k) (ZMod 2) K) (Z : Finset K)
    (hc : Z.card = 2^k - 2^(k-2)) :
    ((Z⁻¹ : Finset K)ᶜ).card = 2^(k-2) := by
  rw [Finset.card_compl, Finset.card_inv, fieldCount basis, hc]
  have h : 2^(k-2) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.sub_sub_self h

theorem zeroSubInv [Fintype K] [DecidableEq K] (Z : Finset K)
    (q : K → ZMod 2) (good : ∀ z ∈ Z, q z⁻¹ ≠ 0) :
    (Finset.univ.filter (fun w : K => q w = 0)) ⊆ (Z⁻¹ : Finset K)ᶜ := by
  intro w hw
  have hz := (Finset.mem_filter.mp hw).2
  apply Finset.mem_compl.mpr
  intro hin
  have hzin : w⁻¹ ∈ Z := Finset.mem_inv'.mp hin
  exact (good w⁻¹ hzin) (by simpa using hz)

theorem subspaceCount [Fintype K] (W : Submodule (ZMod 2) K) (T : Finset K)
    (h : ∀ x, x ∈ T ↔ x ∈ W) : T.card = 2^Module.finrank (ZMod 2) W := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  have hc : T.card = Fintype.card W := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivProp (funext fun x => propext (h x)))
  rw [hc, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

theorem saturateZeros [Fintype K] [DecidableEq K]
    (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 3 ≤ k) (Z : Finset K)
    (hc : Z.card = 2^k - 2^(k-2)) (q : K → ZMod 2)
    (good : ∀ z ∈ Z, q z⁻¹ ≠ 0) (W : Submodule (ZMod 2) K)
    (ker : ∀ x, x ∈ W ↔ q x = 0)
    (cnt : (Finset.univ.filter (fun x : K => q x = 0)).card = 2^(k-2)) :
    Module.finrank (ZMod 2) W + 2 = k ∧ ∀ z : K, z ∈ Z ↔ z⁻¹ ∉ W := by
  let T := Finset.univ.filter (fun x : K => q x = 0)
  have memT (x : K) : x ∈ T ↔ x ∈ W := by simp [T,ker]
  have heq : T = (Z⁻¹ : Finset K)ᶜ :=
    Finset.eq_of_subset_of_card_le (zeroSubInv Z q good) (by
      rw [inverseComplCount basis Z hc]; exact cnt.ge)
  have hdim : Module.finrank (ZMod 2) W = k - 2 :=
    (pow_right_strictMono₀ (a := (2:ℕ)) (by decide)).injective
      ((subspaceCount W T memT).symm.trans cnt)
  refine ⟨by omega, fun z => ?_⟩
  rw [← memT, heq]
  simp

theorem cardFromMissed (basis : Module.Basis (Fin k) (ZMod 2) K)
    (Z : Finset K) (W : Submodule (ZMod 2) K)
    (dim : Module.finrank (ZMod 2) W + 2 = k) (h : ∀ z : K, z ∈ Z ↔ z⁻¹ ∉ W) :
    Z.card = 2^k - 2^(k-2) := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI : Fintype K := Fintype.ofFinite K
  have hmem (x : K) : x ∈ (Z⁻¹ : Finset K)ᶜ ↔ x ∈ W := by
    simp [h]
  have col := subspaceCount W _ hmem
  rw [Finset.card_compl, Finset.card_inv, fieldCount basis] at col
  have hle : Z.card ≤ 2^k := (Finset.card_le_univ Z).trans_eq (fieldCount basis)
  have hd : Module.finrank (ZMod 2) W = k-2 := by omega
  rw [hd] at col
  rw [← col, Nat.sub_sub_self hle]

end PEqualNP.Outside.L_meta_57318_aux

namespace PEqualNP.Outside.L_meta_57318_aux

private theorem translation_cover {K : Type} [AddCommGroup K] (s t : Finset K) (v : K)
    (h : ∀ x ∈ s, x ∈ t ∨ x + v ∈ t) : s.card ≤ 2 * t.card := by
  classical
  have hs : s ⊆ t ∪ t.image (fun y => y-v) := by
    intro x hx
    rcases h x hx with a | b
    · exact Finset.mem_union_left _ a
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+v, b, by simp⟩)
  have hun := Finset.card_union_le t (t.image (fun y => y-v))
  have him : (t.image (fun y => y-v)).card ≤ t.card := Finset.card_image_le
  have := Finset.card_le_card hs
  omega

private theorem derivative_cover {K : Type} [AddCommGroup K] [Fintype K]
    (f : K → ZMod 2) (h : ∀ x w, f (x+w) - f x = f w - f 0)
    (hn : ∃ x, f x ≠ 0) :
    Fintype.card K ≤ 2 * (Finset.univ.filter (fun x => f x ≠ 0)).card := by
  classical
  by_cases hc : ∀ x, f x = f 0
  · obtain ⟨a,ha⟩ := hn
    have hv : ∀ x, f x ≠ 0 := fun x => by rwa [hc x, ← hc a]
    rw [Finset.filter_true_of_mem (fun x _ => hv x), Finset.card_univ]
    omega
  · obtain ⟨w,hw⟩ := Classical.not_forall.mp hc
    rw [← Finset.card_univ]
    apply translation_cover _ _ w
    intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! bad
    exact hw (sub_eq_zero.mp (by rw [← h x w, bad.1, bad.2, sub_self]))

private def qf {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    (A B C D : K →ₗ[ZMod 2] ZMod 2) (x : K) : ZMod 2 :=
  A x + D x + A x * D x + B x * C x

theorem quadraticZeros {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 3 ≤ k)
    (A B C D : K →ₗ[ZMod 2] ZMod 2)
    (hbound : (Finset.univ.filter (fun x : K => A x + D x + A x*D x + B x*C x = 0)).card ≤
      2^(k-2)) :
    ∃ W : Submodule (ZMod 2) K,
      (∀ x, x ∈ W ↔ A x + D x + A x*D x + B x*C x = 0) ∧
      (Finset.univ.filter (fun x : K => A x + D x + A x*D x + B x*C x = 0)).card = 2^(k-2) := by
  classical
  let q := qf A B C D
  let zeros := Finset.univ.filter (fun x => q x = 0)
  let d := fun v x => q (x+v) - q x
  let diff := fun v => Finset.univ.filter (fun x => d v x ≠ 0)
  have memzero (x : K) : x ∈ zeros ↔ q x = 0 := by simp [zeros]
  have memdiff (v x : K) : x ∈ diff v ↔ d v x ≠ 0 := by simp [diff]
  have q0 : q 0 = 0 := by simp [q, qf]
  have qneg (v : K) : q (-v) = q v := by simp [q, qf, CharTwo.neg_eq]
  have aff (v x w : K) : d v (x+w) - d v x = d v w - d v 0 := by
    simp [d,q,qf,map_add]
    <;> ring
  have split (v x : K) (hne : d v x ≠ 0) : q x = 0 ∨ q (x+v) = 0 := by
    have hh : ∀ a b : ZMod 2, b-a ≠ 0 → a=0 ∨ b=0 := by decide
    exact hh _ _ hne
  have total : Fintype.card K = 4 * 2^(k-2) := by
    rw [Module.card_fintype basis, ZMod.card, Fintype.card_fin]
    conv_lhs => rw [show k = 2 + (k-2) by omega, pow_add]
    norm_num
  have bounded : zeros.card ≤ 2^(k-2) := hbound
  have has0 : (0 : K) ∈ zeros := (memzero _).2 q0
  have strict : zeros.card < Fintype.card K := by
    have hp : 0 < 2^(k-2) := by positivity
    omega
  have someOutside : ∃ v, q v ≠ 0 := by
    by_contra! fail
    have h : zeros = Finset.univ := Finset.eq_univ_of_forall (fun x => (memzero x).2 (fail x))
    simpa [h] using strict
  have eqcard : zeros.card = 2^(k-2) := by
    obtain ⟨v,hv⟩ := someOutside
    have ne : d v 0 ≠ 0 := by simpa [d,q0] using hv
    have lo := derivative_cover (d v) (aff v) ⟨0,ne⟩
    change Fintype.card K ≤ 2*(diff v).card at lo
    have hi : (diff v).card ≤ 2*zeros.card := by
      apply translation_cover _ _ v
      intro x hx
      simpa only [memzero] using split v x ((memdiff v x).1 hx)
    omega
  have period (v : K) (hv : q v = 0) (x : K) : q (x+v) = q x := by
    by_contra h
    have ne : d v x ≠ 0 := sub_ne_zero.mpr h
    have lo := derivative_cover (d v) (aff v) ⟨x,ne⟩
    change Fintype.card K ≤ 2*(diff v).card at lo
    have hi : (diff v).card ≤ 2*(zeros.erase 0).card := by
      apply translation_cover _ _ v
      intro y hy
      have hdy := (memdiff v y).1 hy
      rcases split v y hdy with a | b
      · left
        refine Finset.mem_erase.mpr ⟨?_, (memzero _).2 a⟩
        rintro rfl
        exact hdy (by simp [d, hv, q0])
      · right
        refine Finset.mem_erase.mpr ⟨?_, (memzero _).2 b⟩
        intro bad
        have hy' : y = -v := eq_neg_of_add_eq_zero_left bad
        exact hdy (by simp [d,bad,hy',qneg,hv,q0])
    rw [Finset.card_erase_of_mem has0] at hi
    have hp : 0 < 2^(k-2) := by positivity
    omega
  let W : Submodule (ZMod 2) K :=
    { carrier := {x | q x = 0}
      zero_mem' := q0, add_mem' := fun ha hb => (period _ hb _).trans ha
      smul_mem' := by
        intro r x hx
        have binary : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
        rcases binary r with rfl | rfl
        · simpa using q0
        · simpa using hx }
  exact ⟨W, fun _ => Iff.rfl, eqcard⟩

end PEqualNP.Outside.L_meta_57318_aux

namespace PEqualNP.Outside.L_meta_57318_aux

theorem fieldTranslate {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (P Q : K →ₗ[ZMod 2] ZMod 2) (hp : P ≠ 0) :
    ∃ a : K, ∀ w : K, Q w = P (a^2 * w) := by
  let L : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => P.comp (LinearMap.mulLeft (ZMod 2) x)
      map_add' := by
        intro x y
        ext w
        simp [add_mul]
      map_smul' := by
        intro c x
        ext w
        simp }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    apply hp
    ext w
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (x⁻¹*w)
    change P (x * (x⁻¹*w)) = 0 at h
    simpa [← mul_assoc, mul_inv_cancel₀ hn] using h
  have hd : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi Q
  let : Finite K := Module.finite_of_finite (ZMod 2)
  let : CharP K 2 := (Algebra.charP_iff (ZMod 2) K 2).mp inferInstance
  obtain ⟨a,ha⟩ := surjective_frobenius K 2 b
  change a ^ 2 = b at ha
  refine ⟨a, fun w => ?_⟩
  rw [ha, ← hb]
  rfl

theorem existsFieldPair {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (W : Submodule (ZMod 2) K)
    (hdim : Module.finrank (ZMod 2) (K ⧸ W) = 2) :
    ∃ (P : K →ₗ[ZMod 2] ZMod 2) (a : K), P ≠ 0 ∧
      ∀ w : K, w ∈ W ↔ P w = 0 ∧ P (a^2 * w) = 0 := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 2) (K ⧸ W) hdim
  let P := (b.coord 0).comp W.mkQ
  let Q := (b.coord 1).comp W.mkQ
  have hp : P ≠ 0 := by
    intro zero
    obtain ⟨x,hx⟩ := W.mkQ_surjective (b 0)
    have h := DFunLike.congr_fun zero x
    change b.repr (W.mkQ x) 0 = 0 at h
    simp [hx, b.repr_self_apply] at h
  obtain ⟨a,ha⟩ := fieldTranslate P Q hp
  refine ⟨P,a,hp,fun w => ?_⟩
  rw [← ha]
  change w ∈ W ↔ b.repr (W.mkQ w) 0 = 0 ∧ b.repr (W.mkQ w) 1 = 0
  rw [← Submodule.Quotient.mk_eq_zero]
  change W.mkQ w = 0 ↔ _
  constructor
  · intro h
    simp [h]
  · rintro ⟨h0,h1⟩
    apply b.repr.injective
    ext i
    fin_cases i <;> simpa using (by first | exact h0 | exact h1)

end PEqualNP.Outside.L_meta_57318_aux

namespace PEqualNP.Outside.L_meta_57318_aux

def fieldPairU {K : Type} [Field K] (a : K) (i : Fin 1 × Fin 2) : K :=
  if i.2 = 0 then 1 else a

def fieldPairF {K : Type} [Field K] [Algebra (ZMod 2) K] (P : K →ₗ[ZMod 2] ZMod 2)
    (a : K) (i : Fin 1 × Fin 2) : K →ₗ[ZMod 2] ZMod 2 :=
  if i.2 = 0 then P else P + P.comp (LinearMap.mulLeft (ZMod 2) a)

theorem reverseEntries {K : Type} [Field K] [Algebra (ZMod 2) K]
    (P : K →ₗ[ZMod 2] ZMod 2) (a w : K) :
    let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
      fun i j => fieldPairF P a i (w * fieldPairU a j)
    H (0,0) (0,0) + H (0,1) (0,1) + H (0,0) (0,0) * H (0,1) (0,1) +
      H (0,0) (0,1) * H (0,1) (0,0) ≠ 0 ↔ ¬ (P w = 0 ∧ P (a^2 * w) = 0) := by
  have hbit : ∀ x y z : ZMod 2,
      (x + (y+z) + x * (y+z) + y * (x+y) ≠ 0) ↔ ¬ (x=0 ∧ z=0) := by decide
  dsimp only
  simp only [fieldPairF, fieldPairU, ↓reduceIte, Fin.zero_eta, Fin.isValue, one_ne_zero,
    mul_one, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [show w * a = a * w from mul_comm _ _, show a * (a * w) = a^2 * w by ring]
  exact hbit _ _ _

end PEqualNP.Outside.L_meta_57318_aux

namespace PEqualNP.Outside.L_meta_57318_aux

theorem singleMinor_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
          Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
      H (0,0) (0,0) + H (0,1) (0,1) + H (0,0) (0,0) * H (0,1) (0,1) +
        H (0,0) (0,1) * H (0,1) (0,0) ≠ 0 := by
  revert H
  decide +kernel

end PEqualNP.Outside.L_meta_57318_aux

open PEqualNP.Outside.L_meta_57318_aux

theorem PEqualNP.Outside.L_meta_57318 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  3 ≤ k → k % 2 = 1 → ∀ Z : Finset K, (0 : K) ∉ Z →
    ((serves 1 Z ∧ Z.card = 2^k - 2^(k-2)) ↔
      ∃ W : Submodule F K, Module.finrank F W + 2 = k ∧
        ∀ z : K, z ∈ Z ↔ z⁻¹ ∉ W)) := by
  classical
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves hk odd Z hZ
  have crit := PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z hZ
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI : Fintype K := Fintype.ofFinite K
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨u, f, hgood⟩ := crit.mp hs
    let entry (i j : Fin 2) : K →ₗ[ZMod 2] ZMod 2 :=
      (f (0,i)).comp (LinearMap.mulRight (ZMod 2) (u (0,j)))
    let A := entry 0 0
    let B := entry 0 1
    let C := entry 1 0
    let D := entry 1 1
    let q : K → ZMod 2 := fun w => A w + D w + A w * D w + B w * C w
    have good : ∀ z ∈ Z, q z⁻¹ ≠ 0 := by
      intro z hz
      let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
        fun i j => f i (z⁻¹ * u j)
      exact (singleMinor_iff H).mp (hgood z hz)
    have hbound : (Finset.univ.filter (fun x : K => q x = 0)).card ≤ 2^(k-2) :=
      (Finset.card_le_card (zeroSubInv Z q good)).trans_eq (inverseComplCount basis Z hc)
    obtain ⟨W, hker, hcnt⟩ := quadraticZeros basis hk A B C D hbound
    exact ⟨W, saturateZeros basis hk Z hc q good W hker hcnt⟩
  · rintro ⟨W, hdim, hW⟩
    refine ⟨crit.mpr ?_, cardFromMissed basis Z W hdim hW⟩
    have hq : Module.finrank (ZMod 2) (K ⧸ W) = 2 := by
      have h := W.finrank_quotient_add_finrank
      rw [Module.finrank_eq_card_basis basis, Fintype.card_fin] at h
      exact Nat.add_right_cancel (h.trans ((Nat.add_comm 2 _).trans hdim).symm)
    obtain ⟨P, a, _, hPa⟩ := existsFieldPair W hq
    refine ⟨fieldPairU a, fieldPairF P a, ?_⟩
    intro z hz
    let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
      fun i j => fieldPairF P a i (z⁻¹ * fieldPairU a j)
    apply (singleMinor_iff H).mpr
    exact (reverseEntries P a z⁻¹).mpr (fun hp => (hW z).mp hz ((hPa _).mpr hp))
