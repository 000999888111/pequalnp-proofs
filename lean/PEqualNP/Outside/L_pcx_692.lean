import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_692

abbrev Edges (h n : ℕ) := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))

def residual {h n : ℕ} (x : Edges h n → ZMod 3) (i : Fin h) (j : Fin n) : ZMod 3 :=
  x (.inl (i.castSucc, j)) + x (.inr (i, j.succ)) -
    (x (.inl (i.succ, j)) + x (.inr (i, j.castSucc)))

def scale (n B : ℕ) := Nat.log 3 (min n (B/6))

def digits (n B : ℕ) := max 1 (scale n B)

def choices (n B : ℕ) := 3 ^ scale n B

def length (n B : ℕ) := choices n B / 4 + 1

theorem scale_spec {n B : ℕ} (hn : 0 < n) (hB : 6 ≤ B) :
    0 < choices n B ∧ 6 * choices n B ≤ B ∧ choices n B ≤ n ∧
      min n (B / 6) < 3 * choices n B ∧ digits n B ≤ 1 + Nat.log 3 (n+1) := by
  have ht : min n (B / 6) ≠ 0 := by omega
  have hq := Nat.pow_log_le_self 3 ht
  have hu := Nat.lt_pow_succ_log_self (b := 3) (by decide) (min n (B/6))
  have hl := Nat.log_mono_right (b := 3) (show min n (B/6) ≤ n+1 by omega)
  simp only [pow_succ] at hu
  unfold choices scale digits
  unfold scale
  constructor
  · positivity
  omega

noncomputable def fieldBasis (w : ℕ) : PowerBasis (ZMod 3) (GaloisField 3 w) :=
  Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 w)

noncomputable def pack (w : ℕ) (hw : w ≠ 0) :
    (Fin w → ZMod 3) ≃ₗ[ZMod 3] GaloisField 3 w :=
  let pb := fieldBasis w
  let d : pb.dim = w := pb.finrank.symm.trans (GaloisField.finrank 3 hw)
  (pb.basis.reindex (finCongr d)).equivFun.symm

noncomputable def selector (n B : ℕ) : Fin (choices n B) ↪ GaloisField 3 (digits n B) := by
  classical
  letI := Fintype.ofFinite (GaloisField 3 (digits n B))
  apply Nonempty.some
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card]
  · exact Nat.pow_le_pow_right (by decide) (le_max_right 1 _)
  · unfold digits
    omega

def padded {h n : ℕ} (x : Edges h n → ZMod 3) (i : Fin h) (j : ℕ) : ZMod 3 :=
  if hj : j < n then residual x i ⟨j,hj⟩ else 0

noncomputable def chunk {h n : ℕ} (B : ℕ) (x : Edges h n → ZMod 3) (i : Fin h) (r : ℕ) :
    Polynomial (GaloisField 3 (digits n B)) := by
  classical
  exact Polynomial.ofFn (length n B) fun k =>
    pack (digits n B) (by unfold digits; omega) fun t =>
      padded x i ((r * length n B + k.val) * digits n B + t.val)

theorem all_zero_iff {h n : ℕ} (B : ℕ) (x : Edges h n → ZMod 3) :
    (∀ i j, residual x i j = 0) ↔ ∀ i r, chunk B x i r = 0 := by
  classical
  constructor
  · intro hall i r
    have hz (j : ℕ) : padded x i j = 0 := by
      unfold padded
      split
      · exact hall _ _
      · rfl
    simp [chunk, hz, show (fun _ : Fin (digits n B) => (0 : ZMod 3)) = 0 from rfl]
    exact map_zero _
  · intro hall i j
    let w := digits n B
    let k := length n B
    have hw : 0 < w := by unfold w digits; omega
    have hk : 0 < k := by unfold k length; omega
    let a : Fin k := ⟨(j.val / w) % k, Nat.mod_lt _ hk⟩
    let b : Fin w := ⟨j.val % w, Nat.mod_lt _ hw⟩
    have hh := hall i ((j.val / w) / k)
    unfold chunk at hh
    rw [← map_zero (Polynomial.ofFn (length n B))] at hh
    have hz := congrFun (Polynomial.injective_ofFn _ hh) a
    change pack w _ _ = 0 at hz
    rw [← map_zero (pack w (by omega))] at hz
    have hd := congrFun ((pack w (by omega)).injective hz) b
    have h1 : j.val / w / k * k + a.val = j.val / w := Nat.div_add_mod' _ _
    have h2 : j.val / w * w + b.val = j.val := Nat.div_add_mod' _ _
    change padded x i ((j.val / w / k * k + a.val) * w + b.val) = 0 at hd
    rw [h1, h2] at hd
    simpa only [padded, j.isLt, dite_true] using hd

noncomputable def accepted {h n : ℕ} (B : ℕ) (x : Edges h n → ZMod 3) :
    Finset (Fin (choices n B)) := by
  classical
  exact Finset.univ.filter fun t => ∀ (i : Fin h) (r : ℕ),
    (chunk B x i r).eval (selector n B t) = 0

theorem counting {h n : ℕ} (B : ℕ) (x : Edges h n → ZMod 3) :
    let D := 6 * choices n B
    let F := 6 * (choices n B + (accepted B x).card)
    ((∀ i j, residual x i j = 0) → F = 2*D) ∧
      (¬ (∀ i j, residual x i j = 0) → D ≤ F ∧ 4*F ≤ 5*D) := by
  classical
  dsimp only
  constructor
  · intro hflat
    have hz := (all_zero_iff B x).mp hflat
    simp [accepted, hz]
    omega
  · intro hbad
    obtain ⟨i,r,hnz⟩ : ∃ i r, chunk B x i r ≠ 0 := by
      by_contra! h
      exact hbad ((all_zero_iff B x).mpr h)
    let S := (accepted B x).map (selector n B)
    have hs : S.val ⊆ (chunk B x i r).roots := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp (show t ∈ S from ht)
      apply (Polynomial.mem_roots hnz).mpr
      exact (Finset.mem_filter.mp hk).2 i r
    have hcard := Polynomial.card_le_degree_of_subset_roots hs
    rw [Finset.card_map] at hcard
    have hdeg := Polynomial.ofFn_natDegree_lt (show 1 ≤ length n B by unfold length; omega)
      (fun k => pack (digits n B) (by unfold digits; omega) fun t =>
        padded x i ((r * length n B + k.val) * digits n B + t.val))
    change (chunk B x i r).natDegree < length n B at hdeg
    unfold length at hdeg
    omega

theorem count_width {n B : ℕ} (hn : 0 < n) (hB : 6 ≤ B) :
    (1 + n / (length n B * digits n B)) * digits n B ≤
      74 * (1 + Nat.log 3 (n + 1) + n / B) := by
  obtain ⟨hq, _, _, hnear, hw⟩ := scale_spec hn hB
  let q := choices n B
  let k := length n B
  let w := digits n B
  have hk : 0 < k := by unfold k length; omega
  have hw' : 0 < w := by unfold w digits; omega
  have hqk : q ≤ 4 * k := by unfold q k length; omega
  have hdisj : n < 3*q ∨ B < 18*q := by omega
  have hupper : n < (1 + n/B) * (18*q) := by
    rcases hdisj with h | h
    · have hle := Nat.mul_le_mul_right (18*q) (Nat.le_add_right 1 (n/B))
      omega
    · have hdiv := Nat.mod_add_div n B
      have hmod := Nat.mod_lt n (show 0 < B by omega)
      calc
        n < (1+n/B) * B := by nlinarith only [hdiv, hmod]
        _ ≤ (1+n/B) * (18*q) := Nat.mul_le_mul_left _ h.le
  have hd := Nat.div_mul_le_self n (k*w)
  have hu : (n / (k*w)*w) * k < (72*(1+n/B)) * k := by
    calc
      (n / (k*w)*w) * k ≤ n := by simpa only [Nat.mul_assoc, Nat.mul_comm w k] using hd
      _ < (1+n/B)*(18*q) := hupper
      _ ≤ (72*(1+n/B))*k := by
        calc
          (1+n/B)*(18*q) ≤ (1+n/B)*(18*(4*k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqk)
          _ = _ := by ring
  have hu' := Nat.lt_of_mul_lt_mul_right hu
  change (1+n/(k*w))*w ≤ 74*(1+Nat.log 3 (n+1)+n/B)
  rw [Nat.add_mul, Nat.one_mul]
  change w ≤ 1 + Nat.log 3 (n+1) at hw
  omega

noncomputable def chunkMap (n B r : ℕ) : (Fin n → ZMod 3) →ₗ[ZMod 3]
    Polynomial (GaloisField 3 (digits n B)) := by
  classical
  let w := digits n B
  let k := length n B
  let get (j : ℕ) : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    if h : j < n then LinearMap.proj ⟨j,h⟩ else 0
  let coeff (a : Fin k) := (pack w (by unfold w digits; omega)).toLinearMap.comp
    (LinearMap.pi fun b : Fin w => get ((r * k + a.val) * w + b.val))
  exact ((Polynomial.ofFn k).restrictScalars (ZMod 3)).comp (LinearMap.pi coeff)

theorem chunkMap_residual {h n : ℕ} (B r : ℕ) (x : Edges h n → ZMod 3) (i : Fin h) :
    chunkMap n B r (residual x i) = chunk B x i r := by
  classical
  unfold chunkMap chunk
  dsimp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe]
  apply congrArg (Polynomial.ofFn (length n B))
  funext a
  apply congrArg (pack (digits n B) (by unfold digits; omega))
  funext b
  unfold padded
  dsimp only [LinearMap.comp_apply, LinearMap.pi_apply]
  split <;> simp_all

def horizontal {h n : ℕ} (x : Edges h n → ZMod 3) (i : Fin (h+1)) (j : Fin n) : ZMod 3 :=
  x (.inl (i,j))

def verticalDiff {h n : ℕ} (x : Edges h n → ZMod 3) (i : Fin h) (j : Fin n) : ZMod 3 :=
  x (.inr (i,j.succ)) - x (.inr (i,j.castSucc))

theorem scan_identity {h n : ℕ} (B r : ℕ) (x : Edges h n → ZMod 3)
    (i : Fin h) (t : GaloisField 3 (digits n B)) :
    (chunk B x i r).eval t = 0 ↔
      (chunkMap n B r (horizontal x i.castSucc)).eval t +
        (chunkMap n B r (verticalDiff x i)).eval t =
        (chunkMap n B r (horizontal x i.succ)).eval t := by
  have e : residual x i = horizontal x i.castSucc + verticalDiff x i - horizontal x i.succ := by
    funext j
    change _ = (horizontal x i.castSucc j + verticalDiff x i j) - horizontal x i.succ j
    unfold residual horizontal verticalDiff
    abel
  rw [← chunkMap_residual, e, map_sub, map_add, Polynomial.eval_sub, Polynomial.eval_add,
    sub_eq_zero]

theorem chunk_beyond {h n : ℕ} (B r : ℕ) (x : Edges h n → ZMod 3) (i : Fin h)
    (hr : n / (length n B * digits n B) < r) : chunk B x i r = 0 := by
  classical
  have hw : 0 < digits n B := by unfold digits; omega
  have hk : 0 < length n B := by unfold length; omega
  have hl : n < r * (length n B * digits n B) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk hw)).mp hr
  have zero (a : Fin (length n B)) (b : Fin (digits n B)) :
      padded x i ((r * length n B + a.val) * digits n B + b.val) = 0 := by
    have hj : ¬ (r * length n B + a.val) * digits n B + b.val < n := by
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    simp [padded,hj]
  unfold chunk
  simp only [zero, show (fun _ : Fin (digits n B) => (0 : ZMod 3)) = 0 from rfl, map_zero]
  exact map_zero _

theorem accepted_finite {h n : ℕ} (B : ℕ) (x : Edges h n → ZMod 3) (t : Fin (choices n B)) :
    t ∈ accepted B x ↔ ∀ (i : Fin h) (r : Fin (1 + n / (length n B * digits n B))),
      (chunk B x i r.val).eval (selector n B t) = 0 := by
  classical
  simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun e i r => e i r.val
  · intro e i r
    by_cases hr : r < 1 + n / (length n B * digits n B)
    · exact e i ⟨r,hr⟩
    · rw [chunk_beyond B r x i (by omega), Polynomial.eval_zero]

def edgeKey {h n : ℕ} : Edges h n → ℕ := Sum.elim
  (fun z => z.1.val*(2*n+1)+z.2.val)
  (fun z => z.1.val*(2*n+1)+n+z.2.val)

theorem edgeKey_injective {h n : ℕ} : Function.Injective (@edgeKey h n) := by
  let stride := 2*n+1
  have unique {a b c d : ℕ} (hc : c < stride) (hd : d < stride)
      (e : a * stride + c = b * stride + d) : a = b ∧ c = d := by
    have hs : 0 < stride := by unfold stride; omega
    have de := congrArg (· / stride) e
    change (a*stride+c)/stride = (b*stride+d)/stride at de
    rw [Nat.mul_comm a, Nat.mul_comm b] at de
    simp only [Nat.mul_add_div hs, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hd, Nat.add_zero] at de
    subst b
    exact ⟨rfl, Nat.add_left_cancel e⟩
  rintro (⟨i,j⟩ | ⟨i,j⟩) (⟨k,l⟩ | ⟨k,l⟩) e
  all_goals simp only [edgeKey, Sum.elim_inl, Sum.elim_inr, Nat.add_assoc] at e
  · obtain ⟨e₁,e₂⟩ := unique (c := j.val) (d := l.val)
      (by unfold stride; omega) (by unfold stride; omega) e
    simp [Fin.ext e₁, Fin.ext e₂]
  · obtain ⟨_,e₂⟩ := unique (c := j.val) (d := n+l.val)
      (by unfold stride; omega) (by unfold stride; omega) e
    omega
  · obtain ⟨_,e₂⟩ := unique (c := n+j.val) (d := l.val)
      (by unfold stride; omega) (by unfold stride; omega) e
    omega
  · obtain ⟨e₁,e₂⟩ := unique (c := n+j.val) (d := n+l.val)
      (by unfold stride; omega) (by unfold stride; omega) e
    have e₃ : j = l := Fin.ext (by omega)
    simp [Fin.ext e₁, e₃]

def edgeMark {h n : ℕ} (v : Edges h n) : Fin ((h+1)*n + h*(n+1)) :=
  ⟨edgeKey v, by
    have e : (h+1)*n + h*(n+1) = h*(2*n+1)+n := by ring
    rw [e]
    rcases v with ⟨i,j⟩ | ⟨i,j⟩
    · have hi := Nat.mul_le_mul_right (2*n+1) (show i.val ≤ h by omega)
      change i.val*(2*n+1)+j.val < _
      omega
    · have hi := Nat.mul_le_mul_right (2*n+1) (show i.val+1 ≤ h by omega)
      rw [Nat.add_mul, Nat.one_mul] at hi
      change i.val*(2*n+1)+n+j.val < _
      omega⟩

theorem edgeMark_order {h n : ℕ} :
    Function.Injective (@edgeMark h n) ∧ ∀ v u : Edges h n, edgeKey v < edgeKey u →
      edgeMark v < edgeMark u :=
  ⟨fun _ _ e => edgeKey_injective (congrArg Fin.val e), fun _ _ e => e⟩

theorem perm_affine (π : Equiv.Perm (ZMod 3)) (a : ZMod 3) :
    π a = π 0 + (π 1 - π 0) * a := by
  have triple (g : ZMod 3 → ZMod 3) : ∑ i, g i = g 0 + g 1 + g 2 :=
    Fin.sum_univ_three (fun i : Fin 3 => g i)
  have tsum := Equiv.sum_comp π (fun b : ZMod 3 => b)
  have total : π 0 + π 1 + π 2 = 0 := calc
    _ = ∑ i, π i := (triple π).symm
    _ = ∑ i : ZMod 3, i := tsum
    _ = 0 + 1 + 2 := triple id
    _ = 0 := by decide
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    have h : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    exact h a
  rcases ha with rfl | rfl | rfl
  · ring
  · ring
  · have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination total - π 1 * h3

theorem residual_recolor {h n : ℕ} (π : Equiv.Perm (ZMod 3)) (x : Edges h n → ZMod 3)
    (i : Fin h) :
    residual (π ∘ x) i = (π 1 - π 0) • residual x i := by
  ext j
  change _ = (π 1 - π 0) * residual x i j
  simp only [residual, Function.comp_apply]
  rw [perm_affine π (x (.inl (i.castSucc,j))), perm_affine π (x (.inr (i,j.succ))),
    perm_affine π (x (.inl (i.succ,j))), perm_affine π (x (.inr (i,j.castSucc)))]
  ring

theorem accepted_recolor {h n : ℕ} (B : ℕ) (π : Equiv.Perm (ZMod 3))
    (x : Edges h n → ZMod 3) : accepted B (π ∘ x) = accepted B x := by
  classical
  ext t
  simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and,
    ← chunkMap_residual, residual_recolor, map_smul, Polynomial.eval_smul]
  have ha : π 1 - π 0 ≠ 0 := sub_ne_zero.mpr (π.injective.ne (by decide))
  simp [ha]

section Multiplication

variable {K : Type} [Field K] [Algebra (ZMod 3) K]

def decode (g : K) (w : ℕ) : (Fin w → ZMod 3) →ₗ[ZMod 3] K where
  toFun u := ∑ i, u i • g ^ i.val
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_smul]

def shiftDigits {w : ℕ} (feedback v : Fin (w+1) → ZMod 3) : Fin (w+1) → ZMod 3 :=
  Fin.cons 0 (fun i => v i.castSucc) + v (Fin.last w) • feedback

theorem decode_shift {w : ℕ} (g : K) (feedback v : Fin (w+1) → ZMod 3)
    (hfb : decode g (w+1) feedback = g^(w+1)) :
    decode g (w+1) (shiftDigits feedback v) = g * decode g (w+1) v := by
  unfold shiftDigits
  rw [map_add, map_smul, hfb]
  change (∑ i : Fin (w+1), (Fin.cons (α := fun _ : Fin (w+1) => ZMod 3) 0 (fun i => v i.castSucc) i) • g^i.val) +
      v (Fin.last w) • g^(w+1) = g * (∑ i : Fin (w+1), v i • g^i.val)
  rw [Fin.sum_univ_succ (fun i : Fin (w+1) => Fin.cons (α := fun _ : Fin (w+1) => ZMod 3) 0 (fun i => v i.castSucc) i • g^i.val),
    Fin.sum_univ_castSucc (fun i : Fin (w+1) => v i • g^i.val)]
  simp only [Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ, Fin.val_succ, Fin.val_castSucc,
    Fin.val_last, mul_add, Finset.mul_sum, mul_smul_comm, pow_succ', add_comm]

def digitProduct {w : ℕ} (feedback b : Fin (w+1) → ZMod 3) (a : List (ZMod 3)) :
    Fin (w+1) → ZMod 3 :=
  a.foldr (fun c acc => c • b + shiftDigits feedback acc) 0

def evalDigits (g : K) (a : List (ZMod 3)) : K :=
  a.foldr (fun c acc => algebraMap (ZMod 3) K c + g * acc) 0

theorem decode_product {w : ℕ} (g : K) (feedback b : Fin (w+1) → ZMod 3) (a : List (ZMod 3))
    (hfb : decode g (w+1) feedback = g^(w+1)) :
    decode g (w+1) (digitProduct feedback b a) = evalDigits g a * decode g (w+1) b := by
  induction a with
  | nil => simp [digitProduct, evalDigits]
  | cons c a ih =>
    change decode g _ (c • b + shiftDigits feedback (digitProduct feedback b a)) =
      (algebraMap (ZMod 3) K c + g * evalDigits g a) * decode g _ b
    rw [map_add, map_smul, decode_shift _ _ _ hfb, ih, Algebra.smul_def, add_mul, mul_assoc]

theorem evalDigits_ofFn (g : K) {w : ℕ} (u : Fin w → ZMod 3) :
    evalDigits g (List.ofFn u) = decode g w u := by
  induction w with
  | zero => simp [evalDigits,decode]
  | succ w ih =>
    rw [List.ofFn_succ]
    change algebraMap (ZMod 3) K (u 0) + g * evalDigits g (List.ofFn _) =
      ∑ i, u i • g ^ i.val
    rw [ih, Fin.sum_univ_succ]
    simp [decode, Finset.mul_sum, Algebra.smul_def, pow_succ', mul_left_comm]

end Multiplication

theorem decode_packed {w : ℕ} (hw : w ≠ 0) (u : Fin w → ZMod 3) :
    let pb := fieldBasis w
    decode pb.gen w u = pack w hw u := by
  simp [decode, pack, Module.Basis.equivFun_symm_apply]

theorem packed_multiplication (w : ℕ) :
    ∃ feedback : Fin (w+1) → ZMod 3, ∀ a b : Fin (w+1) → ZMod 3,
      pack (w+1) (by omega) (digitProduct feedback b (List.ofFn a)) =
        pack (w+1) (by omega) a * pack (w+1) (by omega) b := by
  let pb := fieldBasis (w+1)
  let g := pb.gen
  let fb := (pack (w+1) (by omega)).symm (g^(w+1))
  have hf : decode g (w+1) fb = g^(w+1) := (decode_packed _ _).trans
    ((pack (w+1) (by omega)).apply_symm_apply _)
  refine ⟨fb,fun a b => ?_⟩
  calc
    _ = decode g (w+1) (digitProduct fb b (List.ofFn a)) := (decode_packed _ _).symm
    _ = evalDigits g (List.ofFn a) * decode g (w+1) b :=
      decode_product g fb b _ hf
    _ = _ := by rw [evalDigits_ofFn, decode_packed, decode_packed]


def weightedScan {K : Type} [Field K] (t : K) (acc weight : K) (coeff : List K) : K × K :=
  coeff.foldl (fun st c => (st.1 + c*st.2, st.2*t)) (acc,weight)

theorem weightedScan_value {K : Type} [Field K] (t : K) (coeff : List K) (acc weight : K) :
    weightedScan t acc weight coeff =
      (acc + weight * coeff.foldr (fun c z => c+t*z) 0, weight*t^coeff.length) := by
  induction coeff generalizing acc weight with
  | nil => simp [weightedScan]
  | cons c cs ih =>
    change weightedScan t (acc+c*weight) (weight*t) cs = _
    rw [ih]
    simp only [List.foldr_cons,List.length_cons,pow_succ]
    congr 1 <;> ring

theorem ofFn_eval_fold {K : Type} [Field K] [DecidableEq K] (t : K) {k : ℕ} (v : Fin k → K) :
    (Polynomial.ofFn k v).eval t = (List.ofFn v).foldr (fun c z => c+t*z) 0 := by
  have eval (j : ℕ) (u : Fin j → K) :
      (Polynomial.ofFn j u).eval t = ∑ i : Fin j, u i * t^i.val := by
    rw [Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
  rw [eval]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.foldr_cons, ← ih, Fin.sum_univ_succ]
    simp [Finset.mul_sum, pow_succ', mul_left_comm]

theorem chunk_weightedScan {h n : ℕ} (B r : ℕ) (x : Edges h n → ZMod 3) (i : Fin h)
    (t : GaloisField 3 (digits n B)) :
    let coeff := fun k : Fin (length n B) => pack (digits n B) (by unfold digits; omega) fun b =>
      padded x i ((r * length n B + k.val) * digits n B + b.val)
    (weightedScan t 0 1 (List.ofFn coeff)).1 = (chunk B x i r).eval t := by
  classical
  dsimp only
  unfold chunk
  rw [weightedScan_value, ofFn_eval_fold]
  simp

theorem real_groups_cost {n B : ℕ} (hn : 0 < n) (hB : 6 ≤ B) :
    (n / digits n B + 1) * (digits n B * digits n B) ≤
      2 * n * (1 + Nat.log 3 (n+1)) := by
  obtain ⟨_,_,_,_,hwl⟩ := scale_spec hn hB
  let w := digits n B
  have hsmall : w ≤ n := by
    have hs := Nat.log_le_self 3 (min n (B/6))
    unfold w digits scale
    omega
  have ha := Nat.div_mul_le_self n w
  calc
    _ = (n / w * w + w)*w := by ring
    _ ≤ (n+n)*w := Nat.mul_le_mul_right _ (Nat.add_le_add ha hsmall)
    _ ≤ (n+n)*(1+Nat.log 3 (n+1)) := Nat.mul_le_mul_left _ hwl
    _ = _ := by ring

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

abbrev Color := ZMod 3

private theorem other_exists : ∀ a b : Color, ∃ c : Color, c ≠ a ∧ c ≠ b := by decide

private def other (a b : Color) : Color := if a ≠ 0 ∧ b ≠ 0 then 0 else
  if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem other_spec : ∀ a b : Color, other a b ≠ a ∧ other a b ≠ b := by decide

private theorem third_unique : ∀ a b c d : Color,
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  change ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d
  intro a b c d hab hca hcb hda hdb
  omega

def differing {ι : Type*} (x y : ι → Color) : Prop := ∀ i, x i ≠ y i

private theorem slice_constant_or_injective {ι : Type*}
    (g : Color → (ι → Color) → Color)
    (hg : ∀ a b x y, a ≠ b → differing x y → g a x ≠ g b y) (x : ι → Color) :
    (∀ a, g a x = g 0 x) ∨ Function.Injective (fun a => g a x) := by
  classical
  by_contra! hn
  obtain ⟨a,b,hab,hnab⟩ : ∃ a b, g a x = g b x ∧ a ≠ b := by
    have h := hn.2
    simp only [Function.Injective, not_forall] at h
    obtain ⟨a,b,e,ne⟩ := h
    exact ⟨a,b,e,ne⟩
  obtain ⟨e,he⟩ : ∃ e, g e x ≠ g a x := by
    by_contra! h
    exact hn.1.elim fun u hu => hu ((h u).trans (h 0).symm)
  have hea : e ≠ a := fun h => he (congrArg (g · x) h)
  have heb : e ≠ b := fun h => he ((congrArg (g · x) h).trans hab.symm)
  let y (i : ι) := other (x i) (x i)
  let z (i : ι) := other (x i) (y i)
  have hy : differing y x := fun i => (other_spec _ _).1
  have hz : differing z x := fun i => (other_spec _ _).1
  have hzy : differing z y := fun i => (other_spec _ _).2
  have hey := hg a e y x hea.symm hy
  have hay := hg a b y x hnab hy
  have hez := hg b e z x heb.symm hz
  have haz := hg b a z x hnab.symm hz
  rw [← hab] at hay
  exact hg b a z y hnab.symm hzy (third_unique _ _ _ _ he hez haz hey hay)

private theorem equal_slice_of_adj {ι : Type*}
    (g : Color → (ι → Color) → Color)
    (hg : ∀ a b x y, a ≠ b → differing x y → g a x ≠ g b y)
    {x y : ι → Color} (hx : Function.Injective (fun a => g a x)) (hxy : differing x y) :
    ∀ a, g a y = g a x := by
  intro a
  obtain ⟨b,hba,_⟩ := other_exists a a
  obtain ⟨c,hca,hcb⟩ := other_exists a b
  apply third_unique (g b x) (g c x)
  · exact fun h => hcb (hx h).symm
  · exact hg _ _ _ _ hba.symm (fun i => (hxy i).symm)
  · exact hg _ _ _ _ hca.symm (fun i => (hxy i).symm)
  · exact fun h => hba (hx h).symm
  · exact fun h => hca (hx h).symm

theorem coloring_projection (n : ℕ) (f : (Fin n → Color) → Color)
    (hf : ∀ x y, differing x y → f x ≠ f y) :
    ∃ i : Fin n, ∃ π : Equiv.Perm Color, ∀ x, f x = π (x i) := by
  induction n with
  | zero => exact False.elim (hf 0 0 (fun i => i.elim0) rfl)
  | succ n ih =>
    let g (a : Color) (x : Fin n → Color) := f (Fin.cons a x)
    have hg : ∀ a b x y, a ≠ b → differing x y → g a x ≠ g b y := by
      intro a b x y hab hxy
      apply hf
      exact Fin.cases hab fun i => hxy i
    by_cases hi : ∃ x, Function.Injective (fun a => g a x)
    · obtain ⟨x,hx⟩ := hi
      let π := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hx)
      refine ⟨0, π, ?_⟩
      intro u
      let y := Fin.tail u
      let z (i : Fin n) := other (x i) (y i)
      have hxz : differing x z := fun i => (other_spec _ _).1.symm
      have hzy : differing z y := fun i => (other_spec _ _).2
      have hzx := equal_slice_of_adj g hg hx hxz
      have hz : Function.Injective (fun a => g a z) := by
        intro a b h
        exact hx (by simpa only [hzx] using h)
      have hyz := equal_slice_of_adj g hg hz hzy
      have eqv := (hyz (u 0)).trans (hzx (u 0))
      change f u = g (u 0) x
      simpa only [g, y, Fin.cons_self_tail] using eqv
    · have hc (x : Fin n → Color) : ∀ a, g a x = g 0 x :=
        (slice_constant_or_injective g hg x).resolve_right fun e => hi ⟨x,e⟩
      have h0 : ∀ x y, differing x y → g 0 x ≠ g 0 y := by
        intro x y hxy
        rw [← hc y 1]
        exact hg 0 1 x y (by decide) hxy
      obtain ⟨i,π,hπ⟩ := ih (g 0) h0
      refine ⟨i.succ,π,?_⟩
      intro u
      have eqv := (hc (Fin.tail u) (u 0)).trans (hπ (Fin.tail u))
      simpa only [g, Fin.cons_self_tail, Fin.tail] using eqv

def powerGraph (n : ℕ) (hn : 0 < n) : SimpleGraph (Fin n → Color) where
  Adj := differing
  symm := ⟨fun _ _ h i => (h i).symm⟩
  loopless := ⟨fun _ h => h ⟨0,hn⟩ rfl⟩

theorem fixed_palette_projection {n : ℕ} (hn : 0 < n) (f : (Fin n → Color) → Color)
    (hf : ∀ x y, (powerGraph n hn).Adj x y → f x ≠ f y) (hfix : ∀ c, f (fun _ => c) = c) :
    ∃! i : Fin n, ∀ x, f x = x i := by
  obtain ⟨i,π,hπ⟩ := coloring_projection n f hf
  have hid (c : Color) : π c = c := (hπ (fun _ => c)).symm.trans (hfix c)
  refine ⟨i, fun x => (hπ x).trans (hid _), ?_⟩
  intro j hj
  by_contra hji
  let x (k : Fin n) : Color := if k = i then 0 else 1
  have e := (hj x).symm.trans ((hπ x).trans (hid _))
  simp [x,hji] at e

theorem palette_projection_unique {n : ℕ} (hn : 0 < n) (f : (Fin n → Color) → Color)
    (hf : ∀ x y, (powerGraph n hn).Adj x y → f x ≠ f y) :
    ∃! p : Fin n × Equiv.Perm Color, ∀ x, f x = p.2 (x p.1) := by
  obtain ⟨i,π,hπ⟩ := coloring_projection n f hf
  refine ⟨(i,π), hπ, ?_⟩
  rintro ⟨j,σ⟩ hj
  have he : σ = π := by
    ext c
    exact (hj (fun _ => c)).symm.trans (hπ (fun _ => c))
  subst σ
  suffices e : j = i by rw [e]
  by_contra hji
  let x (k : Fin n) : Color := if k = i then 0 else 1
  have e := π.injective ((hj x).symm.trans (hπ x))
  simp [x,hji] at e

def gadgetGraph {W P : Type*} {n : ℕ} (hn : 0 < n) (wire : P → W) (col : P → Fin n → Color) :
    SimpleGraph (W ⊕ (Fin n → Color)) where
  Adj
    | .inl _, .inl _ => False
    | .inl v, .inr x => ∃ p, wire p = v ∧ differing (col p) x
    | .inr x, .inl v => ∃ p, wire p = v ∧ differing (col p) x
    | .inr x, .inr y => differing x y
  symm := by
    constructor
    intro v u h
    cases v <;> cases u
    · exact h
    · exact h
    · exact h
    · exact fun i => (h i).symm
  loopless := by
    constructor
    rintro (v | x) h
    · exact h
    · exact h ⟨0,hn⟩ rfl

theorem forced_wire {n : ℕ} {i : Fin n} (π : Equiv.Perm Color) (v : Color) (x : Fin n → Color) :
    (∀ y, differing x y → v ≠ π (y i)) ↔ v = π (x i) := by
  constructor
  · contrapose!
    intro h
    let a := π.symm v
    have ha : a ≠ x i := fun e => h (by simpa [a] using congrArg π e)
    let y (j : Fin n) := if j = i then a else other (x j) (x j)
    refine ⟨y, ?_, ?_⟩
    · intro j
      by_cases he : j = i
      · subst j
        simpa [y] using ha.symm
      · simpa [y,he] using (other_spec (x j) (x j)).1.symm
    · simp [y,a]
  · rintro rfl y h
    exact fun e => h i (π.injective e)

def legalExtension {W V : Type*} (G : SimpleGraph (W ⊕ V)) (x : W → Color) (y : V → Color) :
    Prop := ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u

theorem gadget_iff {W P : Type*} {n : ℕ} (hn : 0 < n) (wire : P → W) (col : P → Fin n → Color)
    (x : W → Color) (y : (Fin n → Color) → Color) :
    legalExtension (gadgetGraph hn wire col) x y ↔
      ∃ p : Fin n × Equiv.Perm Color, (∀ u, y u = p.2 (u p.1)) ∧
        ∀ k, x (wire k) = p.2 (col k p.1) := by
  constructor
  · intro hy
    have hh (u v) (h : differing u v) := hy (.inr u) (.inr v) h
    obtain ⟨i,π,hπ⟩ := coloring_projection n y hh
    refine ⟨(i,π),hπ,fun k => (forced_wire π (x (wire k)) (col k)).mp ?_⟩
    intro v h
    rw [← hπ]
    exact hy (.inl (wire k)) (.inr v) ⟨k,rfl,h⟩
  · rintro ⟨⟨i,π⟩,hy,hx⟩ (u | u) (v | v) h
    · exact h.elim
    · obtain ⟨k,rfl,hk⟩ := h
      change x (wire k) ≠ y v
      rw [hx,hy]
      exact fun e => hk i (π.injective e)
    · obtain ⟨k,rfl,hk⟩ := h
      change y u ≠ x (wire k)
      rw [hy,hx]
      exact fun e => hk i (π.injective e.symm)
    · change y u ≠ y v
      rw [hy,hy]
      exact fun e => h i (π.injective e)

noncomputable def gadgetEquiv {W P : Type*} {n : ℕ} (hn : 0 < n) (wire : P → W)
    (col : P → Fin n → Color) (x : W → Color) :
    {y // legalExtension (gadgetGraph hn wire col) x y} ≃
      {p : Fin n × Equiv.Perm Color // ∀ k, x (wire k) = p.2 (col k p.1)} := by
  classical
  apply Equiv.symm
  apply Equiv.ofBijective
    (fun p => ⟨fun u => p.val.2 (u p.val.1),
      (gadget_iff hn wire col x _).mpr ⟨p.val,fun _ => rfl,p.property⟩⟩)
  constructor
  · intro p q he
    let f (u : Fin n → Color) := q.val.2 (u q.val.1)
    have hf (u v : Fin n → Color) (h : differing u v) : f u ≠ f v :=
      fun e => h _ (q.val.2.injective e)
    have eqp (u : Fin n → Color) : f u = p.val.2 (u p.val.1) := by
      exact (congrFun (congrArg Subtype.val he) u).symm
    apply Subtype.ext
    exact (palette_projection_unique hn f hf).unique eqp (fun _ => rfl)
  · intro y
    obtain ⟨p,hy,hp⟩ := (gadget_iff hn wire col x y.val).mp y.property
    exact ⟨⟨p,hp⟩, Subtype.ext (funext (fun u => (hy u).symm))⟩

structure TableSystem (W T : Type) where
  rows : T → ℕ
  pos : ∀ t, 0 < rows t
  arity : T → ℕ
  wire : (t : T) → Fin (arity t) → W
  column : (t : T) → Fin (arity t) → Fin (rows t) → Color

namespace TableSystem

variable {W T : Type} (S : TableSystem W T)

abbrev Local (t : T) := Fin (S.rows t) → Color

abbrev Aux := Σ t : T, S.Local t

def includeGate (t : T) : W ⊕ S.Local t ↪ W ⊕ S.Aux :=
  (Function.Embedding.refl W).sumMap (Function.Embedding.sigmaMk t)

def step (t : T) := gadgetGraph (S.pos t) (S.wire t) (S.column t)

def graph : SimpleGraph (W ⊕ S.Aux) := ⨆ t, (S.step t).map (S.includeGate t)

theorem graph_adj (u v : W ⊕ S.Aux) : S.graph.Adj u v ↔
    ∃ t a b, (S.step t).Adj a b ∧ S.includeGate t a = u ∧ S.includeGate t b = v := by
  simp only [graph, SimpleGraph.iSup_adj, SimpleGraph.map_adj]

theorem legal_iff (x : W → Color) (y : S.Aux → Color) :
    legalExtension S.graph x y ↔ ∀ t, legalExtension (S.step t) x (fun u => y ⟨t,u⟩) := by
  have val (t : T) (u : W ⊕ S.Local t) :
      Sum.elim x y (S.includeGate t u) = Sum.elim x (fun v => y ⟨t,v⟩) u := by cases u <;> rfl
  constructor
  · intro h t u v he
    rw [← val t u, ← val t v]
    exact h _ _ ((S.graph_adj _ _).mpr ⟨t,u,v,he,rfl,rfl⟩)
  · intro h u v he
    obtain ⟨t,a,b,hab,rfl,rfl⟩ := (S.graph_adj u v).mp he
    rw [val, val]
    exact h t a b hab

noncomputable def legalEquiv (x : W → Color) :
    {y // legalExtension S.graph x y} ≃
      ((t : T) → {p : Fin (S.rows t) × Equiv.Perm Color //
        ∀ k, x (S.wire t k) = p.2 (S.column t k p.1)}) := by
  let e : {y // legalExtension S.graph x y} ≃
      ((t : T) → {y // legalExtension (S.step t) x y}) :=
    { toFun := fun y t => ⟨fun a => y.val ⟨t,a⟩, (S.legal_iff x _).mp y.property t⟩
      invFun := fun f => ⟨fun a => (f a.1).val a.2,
        (S.legal_iff x _).mpr (fun t => (f t).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (Equiv.piCongrRight fun t => gadgetEquiv (S.pos t) (S.wire t) (S.column t) x)

noncomputable def bag (wires : T → Finset W) (t : T) : Finset (W ⊕ S.Aux) :=
  (wires t).disjSum (Finset.univ.map (Function.Embedding.sigmaMk t))

theorem wire_mem (wires : T → Finset W) (t : T) (w : W) :
    Sum.inl w ∈ S.bag wires t ↔ w ∈ wires t := by simp [bag]

theorem aux_mem (wires : T → Finset W) (t : T) (a : S.Aux) :
    Sum.inr a ∈ S.bag wires t ↔ a.1 = t := by
  obtain ⟨s,u⟩ := a
  simp only [bag, Finset.inr_mem_disjSum, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v,e⟩
    exact (congrArg Sigma.fst e).symm
  · rintro rfl
    exact ⟨u,rfl⟩

theorem bag_card (wires : T → Finset W) (t : T) :
    (S.bag wires t).card = (wires t).card + 3^(S.rows t) := by
  simp [bag, Local, ZMod.card]

theorem cover_vertices (wires : T → Finset W) (hc : ∀ w, ∃ t, w ∈ wires t) :
    ∀ v, ∃ t, v ∈ S.bag wires t := by
  rintro (w | a)
  · obtain ⟨t,h⟩ := hc w
    exact ⟨t, (S.wire_mem wires t w).mpr h⟩
  · exact ⟨a.1,(S.aux_mem wires _ _).mpr rfl⟩

theorem cover_edges (wires : T → Finset W) (hc : ∀ t k, S.wire t k ∈ wires t) :
    ∀ v u, S.graph.Adj v u → ∃ t, v ∈ S.bag wires t ∧ u ∈ S.bag wires t := by
  have mem (t : T) (u v : W ⊕ S.Local t) (h : (S.step t).Adj u v) :
      S.includeGate t u ∈ S.bag wires t := by
    cases u with
    | inl w =>
      apply (S.wire_mem wires t w).mpr
      cases v with
      | inl w' => exact h.elim
      | inr a =>
        obtain ⟨k,rfl,_⟩ := h
        exact hc t k
    | inr a => exact (S.aux_mem wires t ⟨t,a⟩).mpr rfl
  intro v u h
  obtain ⟨t,a,b,hab,rfl,rfl⟩ := (S.graph_adj _ _).mp h
  exact ⟨t, mem t a b hab, mem t b a hab.symm⟩

theorem running [PartialOrder T] (wires : T → Finset W)
    (hc : ∀ i j k : T, i ≤ j → j ≤ k → ∀ w, w ∈ wires i → w ∈ wires k → w ∈ wires j) :
    ∀ i j k : T, i ≤ j → j ≤ k → ∀ v, v ∈ S.bag wires i → v ∈ S.bag wires k →
      v ∈ S.bag wires j := by
  rintro i j k hij hjk (w | a)
  · simpa only [S.wire_mem] using hc i j k hij hjk w
  · simp only [S.aux_mem]
    rintro rfl rfl
    exact le_antisymm hij hjk

noncomputable def ports (t : T) : Finset W := by
  classical
  exact Finset.univ.image (S.wire t)

theorem port_mem (t : T) (k : Fin (S.arity t)) : S.wire t k ∈ S.ports t := by
  classical
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩

open Classical in
noncomputable def incidence [Fintype T] (w : W) : ℕ :=
  (Finset.univ.filter (fun t => w ∈ S.ports t)).card

open Classical in
theorem degree_bound [Fintype T] [Fintype W] (R K d : ℕ) (hd : 0 < d)
    (hR : ∀ t, S.rows t ≤ R) (hK : ∀ t, S.arity t ≤ K)
    (hf : ∀ w, S.incidence w ≤ d)
    (v : W ⊕ S.Aux) :
    (Finset.univ.filter (S.graph.Adj v)).card ≤ d*(K+3^R) := by
  classical
  let times := Finset.univ.filter fun t => v ∈ S.bag S.ports t
  have htimes : times.card ≤ d := by
    cases v with
    | inl w => simpa only [times, incidence, S.wire_mem] using hf w
    | inr a =>
      simp only [times, S.aux_mem]
      simpa [Finset.filter_eq] using (show 1 ≤ d by omega)
  have hb (t : T) : (S.bag S.ports t).card ≤ K+3^R := by
    rw [S.bag_card]
    apply Nat.add_le_add _ (Nat.pow_le_pow_right (by decide) (hR _))
    exact Finset.card_image_le.trans ((by simp : (Finset.univ : Finset (Fin (S.arity t))).card
      = S.arity t).le.trans (hK _))
  have hsub : Finset.univ.filter (S.graph.Adj v) ⊆ times.biUnion (S.bag S.ports) := by
    intro u hu
    obtain ⟨t,hv,hu'⟩ := S.cover_edges S.ports S.port_mem v u (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,hu'⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ times, (S.bag S.ports t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ times, (K+3^R) := Finset.sum_le_sum fun t _ => hb t
    _ ≤ d*(K+3^R) := by simp only [Finset.sum_const, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ htimes

theorem size_aux [Fintype T] (R : ℕ) (hR : ∀ t, S.rows t ≤ R) :
    Fintype.card S.Aux ≤ Fintype.card T * 3^R := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _t : T, 3^R := Finset.sum_le_sum fun t _ => by
      simpa [Local,ZMod.card] using Nat.pow_le_pow_right (n := 3) (by decide) (hR t)
    _ = _ := by simp

end TableSystem

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

noncomputable def wordFiberEquiv {W : Type} (R : (W → Color) → Type) {n : ℕ}
    (rows : (Σ x, R x) ≃ Fin n) (x : W → Color) :
    (Σ π : Equiv.Perm Color, R (π.symm ∘ x)) ≃
      {p : Fin n × Equiv.Perm Color // ∀ w, x w = p.2 ((rows.symm p.1).1 w)} := by
  let f (z : Σ π : Equiv.Perm Color, R (π.symm ∘ x)) :
      {p : Fin n × Equiv.Perm Color // ∀ w, x w = p.2 ((rows.symm p.1).1 w)} :=
    ⟨(rows ⟨z.1.symm ∘ x,z.2⟩, z.1), fun w => by simp⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨π,b⟩ ⟨σ,c⟩ e
    have ep : π = σ := congrArg (fun u => u.val.2) e
    subst σ
    have ek := rows.injective (congrArg (fun u => u.val.1) e)
    exact congrArg (Sigma.mk π) (by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using ek)
  · rintro ⟨⟨j,π⟩,hp⟩
    obtain ⟨⟨u,b⟩,rfl⟩ := rows.surjective j
    have hu : u = π.symm ∘ x := by
      funext w
      apply π.injective
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using (hp w).symm
    subst u
    exact ⟨⟨π,b⟩,rfl⟩

noncomputable def relabelAux {W V U : Type} (e : U ≃ V) (G : SimpleGraph (W ⊕ V))
    (x : W → Color) :
    {y // legalExtension (G.comap (Sum.map id e)) x y} ≃ {z // legalExtension G x z} := by
  let s := (Equiv.refl W).sumCongr e
  have compat (w : W ⊕ U) (y : U → Color) :
      Sum.elim x (y ∘ e.symm) (s w) = Sum.elim x y w := by cases w <;> simp [s]
  have compat' (w : W ⊕ U) (z : V → Color) :
      Sum.elim x z (s w) = Sum.elim x (z ∘ e) w := by cases w <;> rfl
  refine {
    toFun := fun y => ⟨y.val ∘ e.symm, ?_⟩
    invFun := fun z => ⟨z.val ∘ e, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro w u
    obtain ⟨w,rfl⟩ := s.surjective w
    obtain ⟨u,rfl⟩ := s.surjective u
    rw [compat,compat]
    exact y.property w u
  · intro w u
    rw [← compat', ← compat']
    exact z.property _ _
  · intro y
    exact Subtype.ext (funext fun a => by simp)
  · intro z
    exact Subtype.ext (funext fun a => by simp)

open Classical in
theorem finite_word_graph {W : Type} [Fintype W] (R : (W → Color) → Type)
    [∀ x, Fintype (R x)] [Nonempty (Σ x, R x)] :
    ∃ (a : ℕ) (G : SimpleGraph (W ⊕ Fin a)),
      (∀ v u : W, ¬ G.Adj (.inl v) (.inl u)) ∧
      ∀ x : W → Color, (Finset.univ.filter (legalExtension G x)).card =
        ∑ π : Equiv.Perm Color, Fintype.card (R (π.symm ∘ x)) := by
  classical
  let n := Fintype.card (Σ x, R x)
  let e := Fintype.equivFin (Σ x, R x)
  let hn : 0 < n := Fintype.card_pos
  let G := gadgetGraph hn id (fun w j => (e.symm j).1 w)
  let u := (Fintype.equivFin (Fin n → Color)).symm
  refine ⟨_, G.comap (Sum.map id u), fun _ _ h => h, ?_⟩
  intro x
  let h := (relabelAux u G x).trans ((gadgetEquiv hn id _ x).trans (wordFiberEquiv R e x).symm)
  rw [← Fintype.card_subtype, Fintype.card_congr h, Fintype.card_sigma]

abbrev Branches {h n : ℕ} (B : ℕ) (x : Edges h n → Color) :=
  Fin (choices n B) ⊕ ↥(accepted B x)

open Classical in
theorem flat_graph_counts {h n : ℕ} (B : ℕ) :
    ∃ (a : ℕ) (G : SimpleGraph (Edges h n ⊕ Fin a)),
      (∀ v u : Edges h n, ¬ G.Adj (.inl v) (.inl u)) ∧
      ∀ x : Edges h n → Color, (Finset.univ.filter (legalExtension G x)).card =
        6 * (choices n B + (accepted B x).card) := by
  classical
  let : Nonempty (Σ x : Edges h n → Color, Branches B x) :=
    ⟨⟨0, Sum.inl ⟨0,by unfold choices; positivity⟩⟩⟩
  obtain ⟨a,G,hG,hx⟩ := finite_word_graph (fun x : Edges h n → Color => Branches B x)
  refine ⟨a,G,hG,?_⟩
  intro x
  rw [hx]
  have hc : Fintype.card (Equiv.Perm Color) = 6 := by
    rw [Fintype.card_perm, ZMod.card]
    rfl
  simp [Branches, accepted_recolor, hc]

noncomputable def splitHidden {E H A : Type} (G : SimpleGraph ((E ⊕ H) ⊕ A)) (x : E → Color) :
    {y // legalExtension (G.comap (Equiv.sumAssoc E H A).symm) x y} ≃
      (Σ z : H → Color, {y // legalExtension G (Sum.elim x z) y}) := by
  let s := Equiv.sumAssoc E H A
  have eval (z : H → Color) (y : A → Color) (u : (E ⊕ H) ⊕ A) :
      Sum.elim x (Sum.elim z y) (s u) = Sum.elim (Sum.elim x z) y u := by
    rcases u with (u | u) | u <;> rfl
  have eval' (y : H ⊕ A → Color) (u : (E ⊕ H) ⊕ A) :
      Sum.elim x y (s u) = Sum.elim (Sum.elim x (y ∘ Sum.inl)) (y ∘ Sum.inr) u := by
    rcases u with (u | u) | u <;> rfl
  refine {
    toFun := fun y => ⟨y.val ∘ Sum.inl, ⟨y.val ∘ Sum.inr,?_⟩⟩
    invFun := fun y => ⟨Sum.elim y.1 y.2.val,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro u v he
    rw [← eval', ← eval']
    apply y.property (s u) (s v)
    change G.Adj (s.symm (s u)) (s.symm (s v))
    simpa using he
  · intro u v he
    obtain ⟨u,rfl⟩ := s.surjective u
    obtain ⟨v,rfl⟩ := s.surjective v
    rw [eval,eval]
    apply y.2.property u v
    change G.Adj (s.symm (s u)) (s.symm (s v)) at he
    simpa using he
  · intro y
    apply Subtype.ext
    funext a
    cases a <;> rfl
  · intro z
    rfl

open Classical in
noncomputable def tableModels {E H T : Type} [Fintype H] [Fintype T]
    (S : TableSystem (E ⊕ H) T) (x : E → Color) : ℕ :=
  ∑ z : H → Color, ∏ t : T, Fintype.card
    {p : Fin (S.rows t) × Equiv.Perm Color //
      ∀ k, Sum.elim x z (S.wire t k) = p.2 (S.column t k p.1)}

open Classical in
theorem table_solution_count {E H T : Type} [Fintype H] [Fintype T]
    (S : TableSystem (E ⊕ H) T) (x : E → Color) :
    let a := Fintype.card (H ⊕ S.Aux)
    let e := (Fintype.equivFin (H ⊕ S.Aux)).symm
    let G := (S.graph.comap (Equiv.sumAssoc E H S.Aux).symm).comap (Sum.map id e)
    (Finset.univ.filter (fun y : Fin a → Color => legalExtension G x y)).card = tableModels S x := by
  classical
  dsimp only
  let e := (Fintype.equivFin (H ⊕ S.Aux)).symm
  let eqv := ((relabelAux e _ x).trans (splitHidden S.graph x)).trans
    (Equiv.sigmaCongrRight fun z => S.legalEquiv (Sum.elim x z))
  unfold tableModels
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_sigma]
  simp only [Fintype.card_pi]

open Classical in
theorem pointwise (h n B : ℕ) (hn : 0 < n) (hB : 6 ≤ B) :
  ∃ C : ℕ, 0 < C ∧
  let E := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))
  let key : E → ℕ := Sum.elim
    (fun z => z.1.val*(2*n+1)+z.2.val)
    (fun z => z.1.val*(2*n+1)+n+z.2.val)
  let flat := fun x : E → ZMod 3 => ∀ (i : Fin h) (j : Fin n),
    x (Sum.inl (i.castSucc,j)) + x (Sum.inr (i,j.succ)) =
      x (Sum.inl (i.succ,j)) + x (Sum.inr (i,j.castSucc))
  ∃ (a m D : ℕ) (G : SimpleGraph (E ⊕ Fin a))
      (bag : Fin m → Finset (E ⊕ Fin a)) (mark : E → Fin m),
    0 < D ∧ D ≤ B ∧ D ≤ 6*n ∧
    (∀ v, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ C) ∧
    (h+1)*n+h*(n+1)+a+G.edgeFinset.card+m ≤ C*(h+1)*(n+1)*(1+Nat.log 3 (n+1)) ∧
    (∀ j, (bag j).card ≤ C*(1+Nat.log 3 (n+1)+n/B)) ∧
    (∀ v, ∃ j, v ∈ bag j) ∧
    (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
    (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
    Function.Injective mark ∧ (∀ i j, key i < key j → mark i < mark j) ∧
    (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
    ∀ x : E → ZMod 3,
      let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
      (flat x → F = 2*D) ∧ (¬ flat x → D ≤ F ∧ 4*F ≤ 5*D) := by
  classical
  dsimp only
  obtain ⟨a,G,hG,hF⟩ := flat_graph_counts (h := h) (n := n) B
  let m := (h+1)*n+h*(n+1)
  let V := Edges h n ⊕ Fin a
  let C := Fintype.card V + G.edgeFinset.card + m + 1
  let bag (j : Fin m) : Finset V :=
    (Finset.univ.filter (fun v : Edges h n => edgeMark v = j)).disjSum Finset.univ
  have ap : 0 < (h+1)*n := Nat.mul_pos (by omega) hn
  let j₀ : Fin m := ⟨0,by unfold m; omega⟩
  have left (v : Edges h n) (j : Fin m) : Sum.inl v ∈ bag j ↔ j = edgeMark v := by
    unfold bag
    rw [Finset.inl_mem_disjSum, Finset.mem_filter]
    simp [eq_comm]
  have right (v : Fin a) (j : Fin m) : Sum.inr v ∈ bag j := by
    unfold bag
    rw [Finset.inr_mem_disjSum]
    exact Finset.mem_univ _
  have cardV : Fintype.card V = m+a := by simp [V,Edges,m]
  have area : 1 ≤ (h+1)*(n+1)*(1+Nat.log 3 (n+1)) := by
    change 0 < _
    positivity
  have width : 1 ≤ 1+Nat.log 3 (n+1)+n/B := (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)
  obtain ⟨hq,hB',hn',_,_⟩ := scale_spec hn hB
  refine ⟨C,by unfold C; omega,a,m,6*choices n B,G,bag,edgeMark,
    by omega,hB',by omega,?_,?_,?_,?_,?_,?_,edgeMark_order.1,edgeMark_order.2,left,?_⟩
  · intro v
    exact (Finset.card_le_univ _).trans (show Fintype.card V ≤ C by unfold C; omega)
  · have he : m + a + G.edgeFinset.card + m ≤ C := by unfold C; rw [cardV]; omega
    calc
      _ ≤ C := he
      _ ≤ C*((h+1)*(n+1)*(1+Nat.log 3 (n+1))) := Nat.le_mul_of_pos_right _ area
      _ = _ := by ring
  · intro j
    exact (Finset.card_le_univ (bag j)).trans ((show Fintype.card V ≤ C by unfold C; omega).trans
      (Nat.le_mul_of_pos_right _ width))
  · rintro (v | v)
    · exact ⟨edgeMark v,(left v _).mpr rfl⟩
    · exact ⟨j₀,right v j₀⟩
  · rintro (v | v) (u | u) hadj
    · exact False.elim (hG v u hadj)
    · exact ⟨edgeMark v,(left v _).mpr rfl,right _ _⟩
    · exact ⟨edgeMark u,right _ _,(left u _).mpr rfl⟩
    · exact ⟨j₀,right _ _,right _ _⟩
  · rintro i j k hij hjk (v | v) hi hk
    · apply (left v j).mpr
      rw [(left v i).mp hi] at hij
      rw [(left v k).mp hk] at hjk
      exact le_antisymm hjk hij
    · exact right _ _
  · intro x
    let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
      ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
    have hc : F = 6 * (choices n B + (accepted B x).card) := by
      calc
        _ = (Finset.univ.filter (legalExtension G x)).card := by
          apply congrArg Finset.card
          ext z
          simp [legalExtension]
        _ = _ := hF x
    have z := counting B x
    dsimp only at z
    rw [← hc] at z
    simpa only [residual,sub_eq_zero] using z

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace RegisterSchedule

variable {R : Type} [DecidableEq R] (touch : ℕ → Finset R)

def last (r : R) : ℕ → ℕ
  | 0 => 0
  | t+1 => if r ∈ touch t then t+1 else last r t

theorem last_le (r : R) (t : ℕ) : last touch r t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [last]
    split <;> omega

theorem last_mono (r : R) : Monotone (last touch r) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [last]
  split
  · exact (last_le touch r t).trans (Nat.le_succ _)
  · rfl

variable [Fintype R]

def writes (m : ℕ) : Finset (R × ℕ) :=
  Finset.univ.image (fun r : R => (r,0)) ∪ Finset.univ.biUnion
    (fun t : Fin m => (touch t.val).image (fun r => (r,t.val+1)))

def bag (t : ℕ) : Finset (R × ℕ) := Finset.univ.image (fun r : R => (r,last touch r t)) ∪
  Finset.univ.image (fun r : R => (r,last touch r (t+1)))

theorem in_bag (v : R × ℕ) (t : ℕ) : v ∈ bag touch t ↔
    v.2 = last touch v.1 t ∨ v.2 = last touch v.1 (t+1) := by
  obtain ⟨r,s⟩ := v
  simp [bag,eq_comm]

theorem bag_size (t : ℕ) : (bag touch t).card ≤ 2 * Fintype.card R := by
  unfold bag
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset R).card + (Finset.univ : Finset R).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp [two_mul]

theorem running {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) {v : R × ℕ}
    (hi : v ∈ bag touch i) (hk : v ∈ bag touch k) : v ∈ bag touch j := by
  rcases hij.eq_or_lt with e | e
  · simpa only [e] using hi
  apply (in_bag touch v j).mpr
  left
  have mi := last_mono touch v.1 (show i+1 ≤ j from e)
  have mi' := last_mono touch v.1 (Nat.le_succ i)
  have mk := last_mono touch v.1 hjk
  have mk' := last_mono touch v.1 (Nat.le_succ k)
  change last touch v.1 i ≤ last touch v.1 (i+1) at mi'
  change last touch v.1 k ≤ last touch v.1 (k+1) at mk'
  rcases (in_bag touch v i).mp hi with h | h <;>
    rcases (in_bag touch v k).mp hk with h' | h' <;> omega

theorem write_size (m K : ℕ) (hK : ∀ t : Fin m, (touch t.val).card ≤ K) :
    (writes touch m).card ≤ Fintype.card R + m*K := by
  unfold writes
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add (Finset.card_image_le.trans (Finset.card_univ.le))
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, K := Finset.sum_le_sum fun t _ => Finset.card_image_le.trans (hK t)
    _ = _ := by simp

theorem writes_covered (m : ℕ) (hm : 0 < m) {v : R × ℕ} (h : v ∈ writes touch m) :
    ∃ t : Fin m, v ∈ bag touch t.val := by
  rcases Finset.mem_union.mp h with hi | he
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨⟨0,hm⟩,(in_bag touch _ _).mpr (Or.inl rfl)⟩
  · obtain ⟨t,_,hr⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r,hw,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨t,(in_bag touch _ _).mpr (Or.inr (by simp [last,hw]))⟩

theorem in_writes_before (m : ℕ) (r : R) {t : ℕ} (ht : t ≤ m) :
    (r,last touch r t) ∈ writes touch m := by
  induction t with
  | zero => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)
  | succ t ih =>
    by_cases h : r ∈ touch t
    · rw [last,ite_eq_left h]
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨⟨t,ht⟩,Finset.mem_univ _,Finset.mem_image.mpr ⟨r,h,rfl⟩⟩
    · simpa only [last,ite_eq_right h] using ih (by omega)

theorem bag_subset (m : ℕ) (t : Fin m) : bag touch t.val ⊆ writes touch m := by
  rintro ⟨r,s⟩ h
  rcases (in_bag touch _ _).mp h with e | e
  · change s = last touch r t.val at e
    subst s
    exact in_writes_before touch m r t.isLt.le
  · change s = last touch r (t.val+1) at e
    subst s
    exact in_writes_before touch m r t.isLt

def currentPorts (t : ℕ) : Finset (R × ℕ) :=
  (touch t).image (fun r => (r,last touch r t)) ∪ (touch t).image (fun r => (r,t+1))

theorem port_bag (t : ℕ) : currentPorts touch t ⊆ bag touch t := by
  intro v h
  rcases Finset.mem_union.mp h with hi | ho
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
    exact (in_bag touch _ _).mpr (Or.inl rfl)
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ho
    exact (in_bag touch _ _).mpr (Or.inr (by simp [last,hr]))

omit [Fintype R] in
theorem fanout (m : ℕ) (v : R × ℕ) :
    (Finset.univ.filter (fun t : Fin m => v ∈ currentPorts touch t.val)).card ≤ 2 := by
  let incoming := Finset.univ.filter fun t : Fin m => v.1 ∈ touch t.val ∧ last touch v.1 t.val = v.2
  let outgoing := Finset.univ.filter fun t : Fin m => t.val+1 = v.2
  have hi : incoming.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨har,hal⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbr,hbl⟩ := (Finset.mem_filter.mp hb).2
    have once (r : R) {i j : ℕ} (hij : i < j) (hr : r ∈ touch i) :
        last touch r i < last touch r j := by
      have e := last_mono touch r (show i+1 ≤ j from hij)
      rw [last,ite_eq_left hr] at e
      exact (last_le touch r i).trans_lt (by omega)
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((once v.1 h har).ne (hal.trans hbl.symm))
    · exact h
    · exact False.elim ((once v.1 h hbr).ne (hbl.trans hal.symm))
  have ho : outgoing.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact Fin.ext (Nat.succ.inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
  have sub : Finset.univ.filter (fun t : Fin m => v ∈ currentPorts touch t.val) ⊆
      incoming ∪ outgoing := by
    intro t ht
    rcases Finset.mem_union.mp (Finset.mem_filter.mp ht).2 with h | h
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,rfl⟩)
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem written_spec {m : ℕ} {v : R × ℕ} (hv : v ∈ writes touch m) :
    v.2 ≤ m ∧ last touch v.1 v.2 = v.2 := by
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Nat.zero_le _,rfl⟩
  · obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨t.isLt,by simp [last,hr]⟩

def Trace (m : ℕ) :=
  {f : Fin (m+1) → R → ZMod 3 // ∀ t : Fin m, ∀ r, r ∉ touch t.val →
    f t.succ r = f t.castSucc r}

def readAt {m : ℕ} (z : ↥(writes touch m) → ZMod 3) (t : Fin (m+1)) (r : R) : ZMod 3 :=
  z ⟨(r,last touch r t.val),in_writes_before touch m r (by omega)⟩

omit [Fintype R] in
theorem trace_last {m : ℕ} (f : Trace touch m) (r : R) {t : ℕ} (ht : t ≤ m) :
    f.val ⟨t,by omega⟩ r = f.val ⟨last touch r t,by have := last_le touch r t; omega⟩ r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases hr : r ∈ touch t
    · apply congrArg (fun v : Fin (m+1) => f.val v r)
      exact Fin.ext (by simp [last,hr])
    · have step := f.property ⟨t,ht⟩ r hr
      refine step.trans ((ih (by omega)).trans ?_)
      apply congrArg (fun v : Fin (m+1) => f.val v r)
      exact Fin.ext (by simp [last,hr])

def valuationEquiv (m : ℕ) : (↥(writes touch m) → ZMod 3) ≃ Trace touch m where
  toFun z := ⟨readAt touch z, fun t r hr => by
    unfold readAt
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl (by simp [last,hr])⟩
  invFun f v := f.val ⟨v.val.2, by have := (written_spec touch v.property).1; omega⟩ v.val.1
  left_inv z := by
    funext v
    apply congrArg z
    exact Subtype.ext (Prod.ext rfl (written_spec touch v.property).2)
  right_inv f := by
    apply Subtype.ext
    funext t r
    exact (trace_last touch f r (t := t.val) (by omega)).symm

end RegisterSchedule

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

open Classical in
structure Scan (h n B J : ℕ) where
  hidden : ℕ
  steps : ℕ
  tables : TableSystem (Edges h n ⊕ Fin hidden) (Fin steps)
  bags : Fin steps → Finset (Edges h n ⊕ Fin hidden)
  mark : Edges h n → Fin steps
  rows_le : ∀ t, tables.rows t ≤ J
  ports_le : ∀ t, tables.arity t ≤ J
  fanout : ∀ w, tables.incidence w ≤ J
  size_le : hidden + steps ≤ J * ((h+1)*(n+1)*(1+Nat.log 3 (n+1)))
  width_le : ∀ t, (bags t).card ≤ J * (1+Nat.log 3 (n+1)+n/B)
  covers : ∀ w, ∃ t, w ∈ bags t
  live : ∀ t k, tables.wire t k ∈ bags t
  interval : ∀ i j k, i ≤ j → j ≤ k → ∀ w, w ∈ bags i → w ∈ bags k → w ∈ bags j
  injective : Function.Injective mark
  ordered : ∀ i j, edgeKey i < edgeKey j → mark i < mark j
  marked : ∀ i t, Sum.inl i ∈ bags t ↔ t = mark i
  models : ∀ x : Edges h n → Color, tableModels tables x = 6 * (choices n B + (accepted B x).card)

open Classical in
theorem edge_count_bound {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ d) :
    G.edgeFinset.card ≤ Fintype.card V * d := by
  classical
  have e : 2 * G.edgeFinset.card ≤ Fintype.card V * d := calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ => by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
      exact hd v
    _ = _ := by simp
  omega

private theorem card_filter_instances {α : Type} {A B : Fintype α}
    {p q : α → Prop} {d₁ : DecidablePred p} {d₂ : DecidablePred q} (h : ∀ u, p u ↔ q u) :
    (@Finset.filter α p d₁ (@Finset.univ α A)).card =
      (@Finset.filter α q d₂ (@Finset.univ α B)).card := by
  obtain rfl : p = q := funext fun u => propext (h u)
  obtain rfl : A = B := Subsingleton.elim _ _
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

theorem uniform_of_scan {J : ℕ} (hp : 0 < J)
    (programs : ∀ h n B : ℕ, 0 < n → n ≤ h → 6 ≤ B → Nonempty (Scan h n B J)) : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ h n B : ℕ, 0 < n → n ≤ h → 6 ≤ B →
  let E := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))
  let key : E → ℕ := Sum.elim
    (fun z => z.1.val*(2*n+1)+z.2.val)
    (fun z => z.1.val*(2*n+1)+n+z.2.val)
  let flat := fun x : E → ZMod 3 => ∀ (i : Fin h) (j : Fin n),
    x (Sum.inl (i.castSucc,j)) + x (Sum.inr (i,j.succ)) =
      x (Sum.inl (i.succ,j)) + x (Sum.inr (i,j.castSucc))
  ∃ (a m D : ℕ) (G : SimpleGraph (E ⊕ Fin a))
      (bag : Fin m → Finset (E ⊕ Fin a)) (mark : E → Fin m),
    0 < D ∧ D ≤ B ∧ D ≤ 6*n ∧
    (∀ v, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ C) ∧
    (h+1)*n+h*(n+1)+a+G.edgeFinset.card+m ≤ C*(h+1)*(n+1)*(1+Nat.log 3 (n+1)) ∧
    (∀ j, (bag j).card ≤ C*(1+Nat.log 3 (n+1)+n/B)) ∧
    (∀ v, ∃ j, v ∈ bag j) ∧
    (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
    (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
    Function.Injective mark ∧ (∀ i j, key i < key j → mark i < mark j) ∧
    (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
    ∀ x : E → ZMod 3,
      let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
      (flat x → F = 2*D) ∧ (¬ flat x → D ≤ F ∧ 4*F ≤ 5*D)) := by
  classical
  let k := 3^J
  let deg := J*(J+k)
  let vbound := 2+J*(1+k)
  let C := vbound+deg*vbound+J+deg+k+1
  refine ⟨C,Nat.zero_lt_succ _,?_⟩
  intro h n B hn hnh hB
  obtain ⟨P⟩ := programs h n B hn hnh hB
  dsimp only
  let S := P.tables
  let a := Fintype.card (Fin P.hidden ⊕ S.Aux)
  let e := (Fintype.equivFin (Fin P.hidden ⊕ S.Aux)).symm
  let assoc := Equiv.sumAssoc (Edges h n) (Fin P.hidden) S.Aux
  let iso := ((Equiv.refl (Edges h n)).sumCongr e).trans assoc.symm
  let G := S.graph.comap iso
  let bag (t : Fin P.steps) := (S.bag P.bags t).map iso.symm.toEmbedding
  let T := (h+1)*(n+1)*(1+Nat.log 3 (n+1))
  have hT : 0 < T := by unfold T; positivity
  have hbase : (h+1)*n + h*(n+1) ≤ 2*T := by
    have ht : (h+1)*(n+1) ≤ T := Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _)
    nlinarith only [ht]
  have haux : Fintype.card S.Aux ≤ P.steps * k := by
    simpa only [Fintype.card_fin] using S.size_aux J P.rows_le
  have ha : a = P.hidden + Fintype.card S.Aux := by simp [a]
  have hs : P.hidden + P.steps ≤ J*T := P.size_le
  have hs1 : P.hidden + P.steps*k ≤ (P.hidden+P.steps)*(1+k) := by
    nlinarith only [Nat.zero_le (P.hidden*k)]
  have hbound : (h+1)*n+h*(n+1)+a ≤ vbound*T := calc
    _ ≤ 2*T + (P.hidden + P.steps*k) := by omega
    _ ≤ 2*T + (J*T)*(1+k) := Nat.add_le_add_left
      (hs1.trans (Nat.mul_le_mul_right _ hs)) _
    _ = _ := by unfold vbound; ring
  have vcard : Fintype.card (Edges h n ⊕ Fin a) = (h+1)*n+h*(n+1)+a := by
    simp only [Edges,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have hd (v : Edges h n ⊕ Fin a) : (Finset.univ.filter (G.Adj v)).card ≤ deg := by
    have eqv : (Finset.univ.filter (G.Adj v)).map iso.toEmbedding =
        Finset.univ.filter (S.graph.Adj (iso v)) := by
      ext u
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
      change S.graph.Adj (iso v) (iso (iso.symm u)) ↔ _
      rw [iso.apply_symm_apply]
    rw [← Finset.card_map (f := iso.toEmbedding), eqv]
    exact S.degree_bound J J J hp P.rows_le P.ports_le P.fanout _
  have edges := edge_count_bound G deg hd
  rw [vcard] at edges
  have he : G.edgeFinset.card ≤ deg*vbound*T := calc
    _ ≤ ((h+1)*n+h*(n+1)+a)*deg := edges
    _ ≤ (vbound*T)*deg := Nat.mul_le_mul_right _ hbound
    _ = _ := by ring
  have hb (t : Fin P.steps) (v : Edges h n ⊕ Fin a) : v ∈ bag t ↔ iso v ∈ S.bag P.bags t :=
    Finset.mem_map_equiv
  obtain ⟨hpos,hcap,hn',_,_⟩ := scale_spec hn hB
  refine ⟨a,P.steps,6*choices n B,G,bag,P.mark,by omega,hcap,by omega,?_,?_,?_,?_,?_,?_,
    P.injective,P.ordered,?_,?_⟩
  · intro v
    exact (hd v).trans (by unfold C; clear_value k deg vbound; omega)
  · calc
      _ ≤ vbound*T + deg*vbound*T + J*T := Nat.add_le_add
        (Nat.add_le_add hbound (by convert! he using 3))
        ((Nat.le_add_left _ _).trans hs)
      _ ≤ C*T := by unfold C; nlinarith only [Nat.zero_le (deg*T), Nat.zero_le (k*T), Nat.zero_le T]
      _ = _ := by unfold T; ring
  · intro t
    let width := 1+Nat.log 3 (n+1)+n/B
    have hw : 1 ≤ width := (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)
    have hkw := Nat.mul_le_mul_left k hw
    have hwt : (P.bags t).card ≤ J*width := P.width_le t
    change ((S.bag P.bags t).map iso.symm.toEmbedding).card ≤ C*width
    rw [Finset.card_map,S.bag_card]
    calc
      _ ≤ J*width + k*width := Nat.add_le_add hwt ((Nat.pow_le_pow_right (by decide) (P.rows_le t)).trans
        (by simpa using hkw))
      _ ≤ C*width := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by unfold C; omega)
  · intro v
    obtain ⟨t,h⟩ := S.cover_vertices P.bags P.covers (iso v)
    exact ⟨t,(hb t v).mpr h⟩
  · intro v u h
    obtain ⟨t,hv,hu⟩ := S.cover_edges P.bags P.live (iso v) (iso u) h
    exact ⟨t,(hb t v).mpr hv,(hb t u).mpr hu⟩
  · intro i j k' hij hjk v hi hk
    exact (hb _ _).mpr (S.running P.bags P.interval i j k' hij hjk _
      ((hb _ _).mp hi) ((hb _ _).mp hk))
  · intro i t
    exact (hb t (.inl i)).trans ((S.wire_mem P.bags t (.inl i)).trans (P.marked i t))
  · intro x
    generalize eqF : Finset.card _ = F
    have ee := (table_solution_count S x).trans (P.models x)
    have hc : F = 6 * (choices n B + (accepted B x).card) := by
      rw [← eqF]
      exact (card_filter_instances (fun _ => Iff.rfl)).trans ee
    have z := counting B x
    dsimp only at z
    rw [← hc] at z
    simpa only [residual,sub_eq_zero] using z

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

def groupCount (n B : ℕ) := n / digits n B + 1
def stripCount (n B : ℕ) := 1 + n / (length n B * digits n B)
def groupsIn (n B r : ℕ) := min (length n B) (groupCount n B - r*length n B)

theorem stripCount_eq (n B : ℕ) : stripCount n B = n / digits n B / length n B + 1 := by
  simp [stripCount, Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]

theorem groupsIn_telescopes (n B r : ℕ) :
    groupsIn n B r = min (groupCount n B) ((r+1)*length n B) -
      min (groupCount n B) (r*length n B) := by
  unfold groupsIn
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem total_groups (n B : ℕ) :
    ∑ r : Fin (stripCount n B), groupsIn n B r.val = groupCount n B := by
  have hs (p : ℕ) : ∑ r ∈ Finset.range p, groupsIn n B r = min (groupCount n B) (p*length n B) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, ih, groupsIn_telescopes]
      have hu : min (groupCount n B) (p*length n B) ≤ min (groupCount n B) ((p+1)*length n B) :=
        min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      omega
  rw [Fin.sum_univ_eq_sum_range,hs,min_eq_left]
  rw [stripCount_eq,groupCount]
  have hk : 0 < length n B := Nat.zero_lt_succ _
  have e := Nat.mod_add_div (n / digits n B) (length n B)
  have hmod := Nat.mod_lt (n / digits n B) hk
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n / digits n B / length n B)] 
  omega

def getDigit {n : ℕ} (row : Fin n → Color) (j : ℕ) : Color :=
  if hj : j < n then row ⟨j,hj⟩ else 0

noncomputable def coefficient {n : ℕ} (B g : ℕ) (row : Fin n → Color) :
    GaloisField 3 (digits n B) :=
  pack (digits n B) (by unfold digits; omega) fun b => getDigit row (g*digits n B+b.val)

theorem coefficient_zero {n : ℕ} (B g : ℕ) (row : Fin n → Color) (hg : groupCount n B ≤ g) :
    coefficient B g row = 0 := by
  have hw : 0 < digits n B := by unfold digits; omega
  have hn : n < g * digits n B := (Nat.div_lt_iff_lt_mul hw).mp (by unfold groupCount at hg; omega)
  unfold coefficient
  apply (pack _ _).map_eq_zero_iff.mpr
  funext b
  simp [getDigit,show ¬ g*digits n B + b.val < n by omega]

theorem chunkMap_coefficients {n : ℕ} (B r : ℕ) (row : Fin n → Color) :
    letI := Classical.decEq (GaloisField 3 (digits n B))
    chunkMap n B r row = Polynomial.ofFn (length n B)
      (fun k => coefficient B (r*length n B+k.val) row) := by
  classical
  unfold chunkMap
  apply congrArg (Polynomial.ofFn _)
  funext a
  apply congrArg (pack (digits n B) (by unfold digits; omega))
  funext b
  unfold getDigit
  dsimp only [LinearMap.comp_apply,LinearMap.pi_apply]
  split <;> simp_all

noncomputable def rowDigest {n : ℕ} (B r : ℕ) (row : Fin n → Color)
    (t : GaloisField 3 (digits n B)) : GaloisField 3 (digits n B) :=
  (weightedScan t 0 1 (List.ofFn fun k : Fin (groupsIn n B r) =>
    coefficient B (r*length n B+k.val) row)).1

theorem rowDigest_spec {n : ℕ} (B r : ℕ) (row : Fin n → Color) (t : GaloisField 3 (digits n B)) :
    rowDigest B r row t = (chunkMap n B r row).eval t := by
  classical
  rw [chunkMap_coefficients, rowDigest,weightedScan_value]
  simp only [zero_add,one_mul]
  rw [← ofFn_eval_fold]
  apply congrArg (Polynomial.eval t)
  ext j
  let f (k : ℕ) := coefficient B (r*length n B + k) row
  have hle : groupsIn n B r ≤ length n B := min_le_left _ _
  by_cases hs : j < groupsIn n B r
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hs,
      Polynomial.ofFn_coeff_eq_val_of_lt _ (hs.trans_le hle)]
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
    by_cases hk : j < length n B
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hk]
      exact (coefficient_zero B _ row (by change groupCount n B ≤ r*length n B+j; unfold groupsIn at hs; omega)).symm
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]

abbrev Bank (n B : ℕ) := Fin (stripCount n B) → GaloisField 3 (digits n B)

noncomputable def digestBank {n : ℕ} (B : ℕ) (row : Fin n → Color) (t : Fin (choices n B)) :
    Bank n B := fun r => rowDigest B r.val row (selector n B t)

noncomputable def gridRun {h n : ℕ} (B : ℕ) (x : Edges h n → Color) (t : Fin (choices n B)) :
    ℕ → Bank n B × Prop
  | 0 => (digestBank B (horizontal x 0) t, True)
  | i+1 =>
    let old := gridRun B x t i
    if hi : i < h then
      let v := digestBank B (verticalDiff x ⟨i,hi⟩) t
      let next := digestBank B (horizontal x (Fin.succ ⟨i,hi⟩)) t
      (next, old.2 ∧ old.1 + v = next)
    else old

theorem gridRun_spec {h n : ℕ} (B : ℕ) (x : Edges h n → Color) (t : Fin (choices n B)) :
    ∀ i (hi : i ≤ h),
      (gridRun B x t i).1 = digestBank B (horizontal x ⟨i,by omega⟩) t ∧
      ((gridRun B x t i).2 ↔ ∀ (j : Fin h), j.val < i → ∀ r : Fin (stripCount n B),
        (chunk B x j r.val).eval (selector n B t) = 0) := by
  intro i
  induction i with
  | zero => intro hi; simp [gridRun]
  | succ i ih =>
    intro hi
    obtain ⟨hold,hok⟩ := ih (by omega)
    let j : Fin h := ⟨i,hi⟩
    have check : (gridRun B x t i).1 + digestBank B (verticalDiff x j) t =
        digestBank B (horizontal x j.succ) t ↔
      ∀ r : Fin (stripCount n B), (chunk B x j r.val).eval (selector n B t) = 0 := by
      rw [hold, funext_iff]
      simp only [Pi.add_apply, digestBank, rowDigest_spec,scan_identity]
      rfl
    unfold gridRun
    simp only [show i < h from hi, dite_true]
    refine ⟨rfl,?_⟩
    change ((gridRun B x t i).2 ∧
      (gridRun B x t i).1 + digestBank B (verticalDiff x j) t =
        digestBank B (horizontal x j.succ) t) ↔ _
    rw [hok, check]
    constructor
    · rintro ⟨prev,cur⟩ a ha
      by_cases hlt : a.val < i
      · exact prev a hlt
      · obtain rfl : a = j := Fin.ext (by change a.val = i; omega)
        exact cur
    · intro hall
      exact ⟨fun a ha => hall a (by omega),hall j (Nat.lt_succ_self _)⟩

theorem gridRun_accepts {h n : ℕ} (B : ℕ) (x : Edges h n → Color) (t : Fin (choices n B)) :
    (gridRun B x t h).2 ↔ t ∈ accepted B x := by
  rw [(gridRun_spec B x t h le_rfl).2,accepted_finite]
  exact ⟨fun hh i => hh i i.isLt, fun hh i _ => hh i⟩

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace TableSystem

variable {E H : Type} {m : ℕ} (S : TableSystem (E ⊕ H) (Fin m))

abbrev PaletteSlots (H : Type) (m : ℕ) := H ⊕ (Fin (m+1) × Color)

abbrev AnchoredPort (t : Fin m) := (Bool × Color) ⊕ Fin (S.arity t)

def anchoredWire (t : Fin m) : S.AnchoredPort t → E ⊕ PaletteSlots H m
  | .inl (b,c) => .inr (.inr (if b then t.succ else t.castSucc,c))
  | .inr k => Sum.map id Sum.inl (S.wire t k)

def anchoredColumn (t : Fin m) (p : S.AnchoredPort t) (j : Fin (S.rows t)) : Color :=
  match p with
  | .inl (_,c) => c
  | .inr k => S.column t k j

noncomputable def anchored : TableSystem (E ⊕ PaletteSlots H m) (Fin m) where
  rows := S.rows
  pos := S.pos
  arity t := Fintype.card (S.AnchoredPort t)
  wire t i := S.anchoredWire t ((Fintype.equivFin (S.AnchoredPort t)).symm i)
  column t i j := S.anchoredColumn t ((Fintype.equivFin (S.AnchoredPort t)).symm i) j

theorem anchored_condition (x : E → Color) (z : PaletteSlots H m → Color)
    (t : Fin m) (j : Fin (S.rows t)) (π : Equiv.Perm Color) :
    (∀ k, Sum.elim x z (S.anchored.wire t k) = π (S.anchored.column t k j)) ↔
      (∀ c, z (.inr (t.castSucc,c)) = π c) ∧ (∀ c, z (.inr (t.succ,c)) = π c) ∧
      ∀ k, Sum.elim x (z ∘ Sum.inl) (S.wire t k) = π (S.column t k j) := by
  let e := Fintype.equivFin (S.AnchoredPort t)
  have wire (w : E ⊕ H) : Sum.elim x z (Sum.map id Sum.inl w) = Sum.elim x (z ∘ Sum.inl) w := by
    cases w <;> rfl
  change (∀ k, Sum.elim x z (S.anchoredWire t (e.symm k)) = π (S.anchoredColumn t (e.symm k) j)) ↔ _
  rw [e.symm.forall_congr_left]
  simp only [Equiv.symm_symm,Equiv.symm_apply_apply]
  constructor
  · intro hh
    exact ⟨fun c => hh (.inl (false,c)),fun c => hh (.inl (true,c)),fun k => (wire _).symm.trans (hh (.inr k))⟩
  · rintro ⟨a,b,c⟩ (⟨u,v⟩ | k)
    · cases u
      · exact a v
      · exact b v
    · exact (wire _).trans (c k)

abbrev Witness (x : E → Color) :=
  Σ z : H → Color, (t : Fin m) → {p : Fin (S.rows t) × Equiv.Perm Color //
    ∀ k, Sum.elim x z (S.wire t k) = p.2 (S.column t k p.1)}

abbrev Plain (x : E → Color) :=
  Σ z : H → Color, (t : Fin m) → {j : Fin (S.rows t) //
    ∀ k, Sum.elim x z (S.wire t k) = S.column t k j}

theorem models_as_card [Fintype H] (x : E → Color) : tableModels S x = Nat.card (S.Witness x) := by
  classical
  simp only [tableModels,Witness,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_pi]

private theorem constant_palette {z : Fin (m+1) → Color → Color}
    {π : Fin m → Equiv.Perm Color}
    (l : ∀ t c, z t.castSucc c = π t c) (r : ∀ t c, z t.succ c = π t c) :
    ∀ i c, z i c = z 0 c := by
  intro i c
  induction i using Fin.induction with
  | zero => rfl
  | succ t ih => exact ((r t c).trans (l t c).symm).trans ih

def attachPalette (x : E → Color) :
    (Σ π : Equiv.Perm Color, S.Plain (π.symm ∘ x)) → S.anchored.Witness x := by
  rintro ⟨π,z,f⟩
  let raw : PaletteSlots H m → Color := Sum.elim (π ∘ z) (fun q => π q.2)
  refine ⟨raw,fun t => ⟨((f t).val,π),(S.anchored_condition _ _ _ _ _).mpr ⟨fun _ => rfl,fun _ => rfl,?_⟩⟩⟩
  intro k
  have e := congrArg π ((f t).property k)
  cases he : S.wire t k with
  | inl v => simpa only [he,Sum.elim_inl,Function.comp_apply,Equiv.apply_symm_apply] using e
  | inr v => simpa only [he,raw,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] using e

theorem witness_ext {x : E → Color} {u v : S.Witness x} (h : u.1 = v.1)
    (hrows : ∀ t, (u.2 t).val = (v.2 t).val) : u = v := by
  obtain ⟨z,f⟩ := u
  obtain ⟨z',f'⟩ := v
  change z = z' at h
  subst z'
  exact congrArg (Sigma.mk z) (funext fun t => Subtype.ext (hrows t))

theorem attach_bijective (hm : 0 < m) (x : E → Color) : Function.Bijective (S.attachPalette x) := by
  let first : Fin m := ⟨0,hm⟩
  constructor
  · rintro ⟨π,z,f⟩ ⟨σ,z',f'⟩ eqv
    have he : π = σ := congrArg (fun v => (v.2 first).val.2) eqv
    subst σ
    have hz : z = z' := funext fun r => π.injective (congrArg (fun v => v.1 (.inl r)) eqv)
    subst z'
    have hf : f = f' := funext fun t => Subtype.ext (congrArg (fun v => (v.2 t).val.1) eqv)
    subst f'
    rfl
  · rintro ⟨z,f⟩
    let π := (f first).val.2
    let states (i : Fin (m+1)) (c : Color) := z (.inr (i,c))
    have h (t : Fin m) := (S.anchored_condition x z t _ _).mp (f t).property
    have hstates (i : Fin (m+1)) (c : Color) : states i c = π c :=
      (constant_palette (z := states) (fun t => (h t).1) (fun t => (h t).2.1) i c).trans
        ((h first).1 c)
    have hp (t : Fin m) : (f t).val.2 = π := by
      ext c
      exact ((h t).1 c).symm.trans (hstates t.castSucc c)
    let norm (r : H) := π.symm (z (.inl r))
    have val (w : E ⊕ H) : Sum.elim (π.symm ∘ x) norm w = π.symm (Sum.elim x (z ∘ Sum.inl) w) := by
      cases w <;> rfl
    let rows (t : Fin m) : {j : Fin (S.rows t) //
        ∀ k, Sum.elim (π.symm ∘ x) norm (S.wire t k) = S.column t k j} :=
      ⟨(f t).val.1, fun k => (val _).trans (by rw [(h t).2.2 k,hp,Equiv.symm_apply_apply])⟩
    refine ⟨⟨π,norm,rows⟩,?_⟩
    apply S.anchored.witness_ext
    · funext u
      cases u with
      | inl r => exact π.apply_symm_apply _
      | inr q => exact (hstates q.1 q.2).symm
    · intro t
      exact Prod.ext rfl (hp t).symm

noncomputable def paletteEquiv (hm : 0 < m) (x : E → Color) :
    (Σ π : Equiv.Perm Color, S.Plain (π.symm ∘ x)) ≃ S.anchored.Witness x :=
  Equiv.ofBijective _ (S.attach_bijective hm x)

theorem anchored_models [Fintype H] (hm : 0 < m) (x : E → Color) :
    tableModels S.anchored x = ∑ π : Equiv.Perm Color, Nat.card (S.Plain (π.symm ∘ x)) := by
  classical
  rw [S.anchored.models_as_card,← Nat.card_congr (S.paletteEquiv hm x)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

end TableSystem

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

structure Gate (E R : Type) where
  touch : Finset R
  input : Finset E
  allow : (touch → Color) → (input → Color) → (touch → Color) → Prop
  possible : ∃ a b c, allow a b c

namespace Gate

variable {E R : Type} {m : ℕ} [Fintype R] [DecidableEq R]
variable (p : Fin m → Gate E R)

def touched (t : ℕ) : Finset R := if ht : t < m then (p ⟨t,ht⟩).touch else ∅

omit [Fintype R] [DecidableEq R] in
theorem touched_step (t : Fin m) : touched p t.val = (p t).touch := by simp [touched]

abbrev Memory := ↥(RegisterSchedule.writes (touched p) m)

abbrev Port (g : Gate E R) := (Bool × ↥g.touch) ⊕ ↥g.input

abbrev Row (g : Gate E R) :=
  {u : (g.touch → Color) × (g.input → Color) × (g.touch → Color) //
    g.allow u.1 u.2.1 u.2.2}

def physical (t : Fin m) : (p t).Port → E ⊕ Memory p
  | .inl (b,r) =>
    let k := if b then t.val+1 else t.val
    .inr ⟨(r.val,RegisterSchedule.last (touched p) r.val k),
      RegisterSchedule.in_writes_before _ _ _ (by unfold k; split <;> omega)⟩
  | .inr i => .inl i.val

def digit (g : Gate E R) (r : g.Row) : g.Port → Color
  | .inl (false,k) => r.val.1 k
  | .inl (true,k) => r.val.2.2 k
  | .inr k => r.val.2.1 k

noncomputable def tables : TableSystem (E ⊕ Memory p) (Fin m) := by
  classical
  exact {
    arity t := Fintype.card (p t).Port
    rows t := Fintype.card (p t).Row
    pos t := by
      obtain ⟨a,b,c,h⟩ := (p t).possible
      exact Fintype.card_pos_iff.mpr ⟨⟨(a,b,c),h⟩⟩
    wire t j := physical p t ((Fintype.equivFin (p t).Port).symm j)
    column t j k := digit (p t) ((Fintype.equivFin (p t).Row).symm k)
      ((Fintype.equivFin (p t).Port).symm j) }

def before (z : Memory p → Color) (t : Fin m) (r : ↥(p t).touch) :=
  RegisterSchedule.readAt (touched p) z t.castSucc r.val

def after (z : Memory p → Color) (t : Fin m) (r : ↥(p t).touch) :=
  RegisterSchedule.readAt (touched p) z t.succ r.val

omit [Fintype R] [DecidableEq R] in
theorem row_ext (g : Gate E R) {u v : g.Row} (h : ∀ k, digit g u k = digit g v k) : u = v := by
  apply Subtype.ext
  exact Prod.ext (funext fun k => h (.inl (false,k)))
    (Prod.ext (funext fun k => h (.inr k)) (funext fun k => h (.inl (true,k))))

open Classical in
theorem consistent_iff (x : E → Color) (z : Memory p → Color) (t : Fin m)
    (k : Fin ((tables p).rows t)) :
    let g := p t
    let row := (Fintype.equivFin g.Row).symm k
    (∀ j, Sum.elim x z ((tables p).wire t j) = (tables p).column t j k) ↔
      row.val = (before p z t, fun v => x v.val, after p z t) := by
  classical
  let g := p t
  let e := Fintype.equivFin g.Port
  let row := (Fintype.equivFin g.Row).symm k
  change (∀ j, Sum.elim x z (physical p t (e.symm j)) = digit g row (e.symm j)) ↔ _
  rw [e.symm.forall_congr_left]
  simp only [Equiv.symm_symm,Equiv.symm_apply_apply]
  constructor
  · intro hh
    exact Prod.ext (funext fun r => (hh (.inl (false,r))).symm)
      (Prod.ext (funext fun v => (hh (.inr v)).symm) (funext fun r => (hh (.inl (true,r))).symm))
  · intro h j
    change row.val = _ at h
    rcases j with ⟨b,r⟩ | v
    · cases b
      · exact (congrArg (fun u => u.1 r) h).symm
      · exact (congrArg (fun u => u.2.2 r) h).symm
    · exact (congrArg (fun u => u.2.1 v) h).symm

abbrev Run (x : E → Color) := {f : RegisterSchedule.Trace (touched p) m // ∀ t : Fin m,
  (p t).allow (fun r => f.val t.castSucc r.val) (fun v => x v.val) (fun r => f.val t.succ r.val)}

noncomputable def modelEquiv (x : E → Color) : (tables p).Plain x ≃ Run p x := by
  classical
  let v := RegisterSchedule.valuationEquiv (touched p) m
  let row (t : Fin m) := Fintype.equivFin (p t).Row
  have eqrow (z : Memory p → Color) (t : Fin m) (k : Fin ((tables p).rows t)) :
      (∀ j, Sum.elim x z ((tables p).wire t j) = (tables p).column t j k) ↔
      ((row t).symm k).val = (before p z t, fun u => x u.val, after p z t) :=
    consistent_iff p x z t k
  let f (u : (tables p).Plain x) : Run p x :=
    ⟨v u.1, fun t => by
      let r := (row t).symm (u.2 t).val
      have hh := r.property
      change (p t).allow r.val.1 r.val.2.1 r.val.2.2 at hh
      rw [show r.val = _ from (eqrow _ _ _).mp (u.2 t).property] at hh
      exact hh⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨z,a⟩ ⟨z',b⟩ h
    obtain rfl : z = z' := v.injective (congrArg Subtype.val h)
    apply congrArg (Sigma.mk z)
    funext t
    apply Subtype.ext
    apply (row t).symm.injective
    apply Subtype.ext
    exact ((eqrow z t _).mp (a t).property).trans ((eqrow z t _).mp (b t).property).symm
  · rintro ⟨f',hf⟩
    obtain ⟨z,rfl⟩ := v.surjective f'
    have hs (t : Fin m) : (p t).allow (before p z t) (fun u => x u.val) (after p z t) := hf t
    let r (t : Fin m) : (p t).Row := ⟨(before p z t,fun u => x u.val,after p z t),hs t⟩
    refine ⟨⟨z,fun t => ⟨row t (r t),(eqrow _ _ _).mpr ?_⟩⟩,rfl⟩
    rw [Equiv.symm_apply_apply]

end Gate

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

inductive TritOp (E R : Type) where
  | assign (dst : R) (args : Fin 4 → R) (f : (Fin 4 → Color) → Color)
  | read (dst : R) (edge : E)
  | test (src : R) (ok : Color → Prop) (possible : ∃ c, ok c)

namespace TritOp

variable {E R : Type} [DecidableEq R] [DecidableEq E]

def touch : TritOp E R → Finset R
  | .assign dst args _ => insert dst (Finset.univ.image args)
  | .read dst _ => {dst}
  | .test r _ _ => {r}

def input : TritOp E R → Finset E
  | .read _ e => {e}
  | _ => ∅

def signal : TritOp E R → Option E
  | .read _ e => some e
  | _ => none

def next (x : E → Color) (s : R → Color) : TritOp E R → R → Color
  | .assign dst args f => Function.update s dst (f (s ∘ args))
  | .read dst e => Function.update s dst (x e)
  | .test _ _ _ => s

def allowed (s : R → Color) : TritOp E R → Prop
  | .test r ok _ => ok (s r)
  | _ => True

omit [DecidableEq E] in
theorem touch_le (a : TritOp E R) : a.touch.card ≤ 5 := by
  cases a with
  | assign dst args f =>
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_image_le (s := Finset.univ) (f := args)).trans (by simp)) _)
  | read _ _ => simp [touch]
  | test _ _ _ => simp [touch]

omit [DecidableEq R] [DecidableEq E] in
theorem input_le (a : TritOp E R) : a.input.card ≤ 1 := by cases a <;> simp [input]

omit [DecidableEq R] [DecidableEq E] in
theorem signal_spec (a : TritOp E R) (e : E) : e ∈ a.input ↔ a.signal = some e := by
  cases a <;> simp [input,signal,eq_comm]

def patch {α : Type} [DecidableEq α] (d : Finset α) (f : d → Color) (i : α) : Color :=
  if h : i ∈ d then f ⟨i,h⟩ else 0

def gate (op : TritOp E R) : Gate E R where
  touch := op.touch
  input := op.input
  allow a b c := op.allowed (patch op.touch a) ∧
    ∀ r, c r = op.next (patch op.input b) (patch op.touch a) r.val
  possible := by
    have possible : ∃ a : op.touch → Color, op.allowed (patch op.touch a) := by
      cases op with
      | assign => exact ⟨0,trivial⟩
      | read => exact ⟨0,trivial⟩
      | test r ok hh =>
        obtain ⟨v,hv⟩ := hh
        exact ⟨fun _ => v, by simpa [allowed,patch,touch] using hv⟩
    obtain ⟨a,ha⟩ := possible
    exact ⟨a,0,fun r => op.next (patch op.input 0) (patch op.touch a) r.val, ha,fun _ => rfl⟩

theorem gate_spec (a : TritOp E R) (x : E → Color) (s u : R → Color) :
    ((a.gate.allow (fun r => s r.val) (fun e => x e.val) (fun r => u r.val)) ∧
      ∀ r, r ∉ a.touch → u r = s r) ↔ a.allowed s ∧ u = a.next x s := by
  have loc {A : Type} [DecidableEq A] (S : Finset A) (f : A → Color) {r : A} (hr : r ∈ S) :
      patch S (fun y => f y.val) r = f r := by simp [patch,hr]
  have hz (r : R) (hr : r ∉ a.touch) : a.next x s r = s r := by
    cases a with
    | assign dst args f =>
      have h : r ≠ dst := by intro e; subst r; exact hr (Finset.mem_insert_self _ _)
      exact Function.update_of_ne h _ _
    | read dst e =>
      exact Function.update_of_ne (fun eq => hr (Finset.mem_singleton.mpr eq)) _ _
    | test => rfl
  have hal : a.allowed (patch a.touch fun r => s r.val) ↔ a.allowed s := by
    cases a <;> simp [allowed,touch,patch]
  have hnext (r : R) (hr : r ∈ a.touch) :
      a.next (patch a.input fun e => x e.val) (patch a.touch fun i => s i.val) r = a.next x s r := by
    cases a with
    | assign dst args f =>
      have ha : (patch (insert dst (Finset.univ.image args)) (fun i => s i.val)) ∘ args = s ∘ args := by
        funext j
        exact loc _ s (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      simp only [next,touch,ha]
      by_cases h : r = dst
      · simp [h]
      · rw [Function.update_of_ne h,Function.update_of_ne h]
        exact loc _ s hr
    | read dst e =>
      have e' : r = dst := Finset.mem_singleton.mp hr
      subst r
      simp [next,patch,input]
    | test => exact loc _ s hr
  change ((a.allowed _ ∧ ∀ r : a.touch, u r.val = _) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨hok,hstep⟩,hold⟩
    refine ⟨hal.mp hok,funext fun r => ?_⟩
    by_cases hr : r ∈ a.touch
    · exact (hstep ⟨r,hr⟩).trans (hnext r hr)
    · exact (hold r hr).trans (hz r hr).symm
  · rintro ⟨hok,rfl⟩
    exact ⟨⟨hal.mpr hok,fun r => (hnext _ r.property).symm⟩, hz⟩

def exec (x : E → Color) (s : R → Color) (p : List (TritOp E R)) : R → Color :=
  p.foldl (fun u op => op.next x u) s

def permits (x : E → Color) : (R → Color) → List (TritOp E R) → Prop
  | _, [] => True
  | s, op :: p => op.allowed s ∧ permits x (op.next x s) p

omit [DecidableEq E] in
theorem exec_append (x : E → Color) (s : R → Color) (a b : List (TritOp E R)) :
    exec x s (a++b) = exec x (exec x s a) b := List.foldl_append

omit [DecidableEq E] in
theorem permits_append (x : E → Color) (s : R → Color) (a b : List (TritOp E R)) :
    permits x s (a++b) ↔ permits x s a ∧ permits x (exec x s a) b := by
  induction a generalizing s with
  | nil => simp [permits,exec]
  | cons op a ih =>
    simp only [List.cons_append,permits,ih]
    exact and_assoc.symm

def trajectory (p : List (TritOp E R)) (x : E → Color) (s : R → Color) (t : Fin (p.length+1)) :=
  exec x s (p.take t.val)

omit [DecidableEq E] in
theorem advance (p : List (TritOp E R)) (x : E → Color) (s : R → Color) (t : Fin p.length) :
    trajectory p x s t.succ = (p.get t).next x (trajectory p x s t.castSucc) := by
  unfold trajectory
  rw [Fin.val_succ,List.take_succ_eq_append_getElem t.isLt,exec_append]
  rfl

omit [DecidableEq E] in
theorem permits_time (p : List (TritOp E R)) (x : E → Color) (s : R → Color) :
    permits x s p ↔ ∀ t : Fin p.length, (p.get t).allowed (trajectory p x s t.castSucc) := by
  induction p generalizing s with
  | nil => exact ⟨fun _ t => t.elim0, fun _ => trivial⟩
  | cons a p ih =>
    change (a.allowed s ∧ permits x (a.next x s) p) ↔ _
    rw [ih]
    constructor
    · rintro ⟨ha,hp⟩ t
      exact Fin.cases ha (fun i => hp i) t
    · intro hh
      exact ⟨hh 0, fun i => hh i.succ⟩

def gates (p : List (TritOp E R)) (i : Fin p.length) := (p.get i).gate

noncomputable def initialEquiv (p : List (TritOp E R)) (x : E → Color) :
    {s // permits x s p} ≃ Gate.Run (gates p) x := by
  let f (s : {s // permits x s p}) : Gate.Run (gates p) x := by
    have descr (t : Fin p.length) :=
      ((p.get t).gate_spec x (trajectory p x s.val t.castSucc) (trajectory p x s.val t.succ)).mpr
        ⟨(permits_time p x s.val).mp s.property t,advance p x s.val t⟩
    exact ⟨⟨trajectory p x s.val,fun t r hr => (descr t).2 r
      (by simpa only [Gate.touched_step,gates,gate] using hr)⟩,fun t => (descr t).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    exact Subtype.ext (congrArg (fun v => v.val.val 0) e)
  · rintro ⟨q,hq⟩
    have steps (t : Fin p.length) :=
      ((p.get t).gate_spec x (q.val t.castSucc) (q.val t.succ)).mp
        ⟨hq t, fun r hr => q.property t r (by simpa only [Gate.touched_step,gates,gate] using hr)⟩
    have trace (t : Fin (p.length+1)) : trajectory p x (q.val 0) t = q.val t := by
      induction t using Fin.induction with
      | zero => rfl
      | succ i ih => rw [advance,ih,(steps i).2]
    have acc : permits x (q.val 0) p := (permits_time p x _).mpr
      fun t => (trace t.castSucc).symm ▸ (steps t).1
    exact ⟨⟨q.val 0,acc⟩,Subtype.ext (Subtype.ext (funext trace))⟩

end TritOp

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace TritOp

variable {E R I : Type} [DecidableEq R] [DecidableEq I]

def put (r : R) (v : Color) : TritOp E R := .assign r (fun _ => r) (fun _ => v)
def unary (dst a : R) (f : Color → Color) : TritOp E R :=
  .assign dst (fun _ => a) (fun v => f (v 0))
def binary (dst a b : R) (f : Color → Color → Color) : TritOp E R :=
  .assign dst ![a,b,a,b] (fun v => f (v 0) (v 1))

theorem map_writes (d : I ↪ R) (ops : I → TritOp E R) (x : E → Color)
    (value : I → (R → Color) → Color)
    (hstep : ∀ i s, (ops i).next x s = Function.update s (d i) (value i s))
    (hstable : ∀ i j, i ≠ j → ∀ s v, value i (Function.update s (d j) v) = value i s)
    (l : List I) (hnd : l.Nodup) (s : R → Color) :
    (∀ i, exec x s (l.map ops) (d i) = if i ∈ l then value i s else s (d i)) ∧
    ∀ r, (∀ i, r ≠ d i) → exec x s (l.map ops) r = s r := by
  induction l generalizing s with
  | nil => simp [exec]
  | cons j l ih =>
    obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hnd
    let u := Function.update s (d j) (value j s)
    have he : exec x s ((j::l).map ops) = exec x u (l.map ops) := by
      change exec x ((ops j).next x s) (l.map ops) = _
      rw [hstep]
    rw [he]
    obtain ⟨hi,hr⟩ := ih hnd u
    constructor
    · intro i
      rw [hi]
      by_cases h : i ∈ l
      · have ne : i ≠ j := fun e => hj (e ▸ h)
        simpa [h,u] using hstable i j ne s (value j s)
      · by_cases e : i = j
        · subst i
          simp [h,u]
        · simp [h,e,u]
    · intro r h
      rw [hr r h]
      exact Function.update_of_ne (h j) _ _

omit [DecidableEq I] in
theorem permits_map (l : List I) (op : I → TritOp E R) (x : E → Color)
    (h : ∀ i s, (op i).allowed s) (s : R → Color) : permits x s (l.map op) := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih => exact ⟨h _ _,ih _⟩

end TritOp

abbrev Registers (A V : Type) (w : ℕ) := A ⊕ (V × Fin w)

namespace Registers

variable {A V E : Type} [DecidableEq A] [DecidableEq V] {w : ℕ}

def slot (v : V) : Fin w ↪ Registers A V w :=
  ⟨fun i => .inr (v,i),fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

def view (s : Registers A V w → Color) (v : V) (i : Fin w) := s (slot v i)

def replace (s : Registers A V w → Color) (v : V) (b : Fin w → Color) : Registers A V w → Color
  | .inl a => s (.inl a)
  | .inr (v',j) => if v' = v then b j else s (.inr (v',j))

omit [DecidableEq A] in
theorem view_replace (s : Registers A V w → Color) (v j : V) (b : Fin w → Color) :
    view (replace s v b) j = if j = v then b else view s j := by
  funext i
  change (if j = v then b i else s (.inr (j,i))) = _
  by_cases e : j = v
  · simp [e]
  · simp [e]; rfl

def bulk (out : V) (args : Fin w → Fin 4 → Registers A V w)
    (f : Fin w → (Fin 4 → Color) → Color) : List (TritOp E (Registers A V w)) :=
  List.ofFn fun i : Fin w => TritOp.assign (slot out i) (args i) (f i)

theorem bulk_exec (out : V) (args : Fin w → Fin 4 → Registers A V w)
    (f : Fin w → (Fin 4 → Color) → Color)
    (hdis : ∀ i j, i ≠ j → ∀ k, args i k ≠ slot out j) (x : E → Color) (s : Registers A V w → Color) :
    TritOp.exec x s (bulk out args f) = replace s out (fun i => f i (s ∘ args i)) := by
  let ops (i : Fin w) : TritOp E (Registers A V w) := .assign (slot out i) (args i) (f i)
  let val (i : Fin w) (u : Registers A V w → Color) := f i (u ∘ args i)
  have stable (i j : Fin w) (h : i ≠ j) (u : Registers A V w → Color) (v : Color) :
      val i (Function.update u (slot out j) v) = val i u :=
    congrArg (f i) (funext (fun k => Function.update_of_ne (hdis _ _ h k) _ _))
  obtain ⟨hr,ho⟩ := TritOp.map_writes (slot out) ops x val (fun _ _ => rfl) stable
    (List.finRange w) (List.nodup_finRange _) s
  have ep : bulk out args f = (List.finRange w).map ops := List.ofFn_eq_map
  rw [ep]
  funext r
  rcases r with a | ⟨v,j⟩
  · exact ho _ (fun _ e => nomatch e)
  · by_cases h : v = out
    · subst v
      change TritOp.exec x s ((List.finRange w).map ops) (slot out j) = _
      rw [hr]
      simp [val,replace]
    · have none (i : Fin w) : (Sum.inr (v,j) : Registers A V w) ≠ slot out i :=
        fun e => h (congrArg Prod.fst (Sum.inr.inj e))
      simpa [replace,h] using ho _ none

theorem bulk_permits (out : V) (args : Fin w → Fin 4 → Registers A V w)
    (f : Fin w → (Fin 4 → Color) → Color) (x : E → Color) (s : Registers A V w → Color) :
    TritOp.permits x s (bulk out args f) := by
  unfold bulk
  rw [List.ofFn_eq_map]
  apply TritOp.permits_map
  intro i u
  trivial

def fill (v : V) (a : Fin w → Color) : List (TritOp E (Registers A V w)) :=
  bulk v (fun i _ => slot v i) (fun i _ => a i)

def copy (v u : V) : List (TritOp E (Registers A V w)) :=
  bulk v (fun i _ => slot u i) (fun _ a => a 0)

theorem fill_exec (v : V) (a : Fin w → Color) (x : E → Color) (s : Registers A V w → Color) :
    TritOp.exec x s (fill v a) = replace s v a :=
  bulk_exec _ _ _ (fun _ _ h _ => (slot v).injective.ne h) x s

theorem copy_exec (v u : V) (x : E → Color) (s : Registers A V w → Color) :
    TritOp.exec x s (copy v u) = replace s v (view s u) := by
  apply bulk_exec
  intro i j hij k e
  exact hij (congrArg Prod.snd (Sum.inr.inj e))

end Registers

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace Registers

variable {A V E : Type} [DecidableEq A] [DecidableEq V] {w : ℕ}

abbrev MachineRegs (A V : Type) (w : ℕ) := Registers A (V ⊕ Bool) w

omit [DecidableEq A] [DecidableEq V] in
theorem physical_slot (v : V) (i : Fin w) : slot (A := A) v i = Sum.inr (v,i) := rfl

def visible (s : MachineRegs A V w → Color) : Registers A V w → Color
  | .inl a => s (.inl a)
  | .inr (v,j) => s (slot (.inl v) j)

def previousDigit (j : Fin (w+1)) : Fin (w+1) := ⟨j.val-1,by omega⟩

def productArgs (a b : V) (i j : Fin (w+1)) : Fin 4 → MachineRegs A V (w+1) :=
  ![slot (.inl a) i,slot (.inl b) j,slot (.inr false) (previousDigit j),slot (.inr false) (Fin.last w)]

def productOut (fb : Fin (w+1) → Color) (j : Fin (w+1)) (v : Fin 4 → Color) : Color :=
  v 0*v 1 + ((if j.val = 0 then 0 else v 2) + v 3*fb j)

def productRound (a b : V) (i : Fin (w+1)) (fb : Fin (w+1) → Color) :
    List (TritOp E (MachineRegs A V (w+1))) :=
  bulk (.inr true) (productArgs a b i) (productOut fb) ++ copy (.inr false) (.inr true)

def product (dst a b : V) (fb : Fin (w+1) → Color) : List (TritOp E (MachineRegs A V (w+1))) :=
  fill (.inr false) (fun _ => 0) ++
    (List.finRange (w+1)).reverse.flatMap (fun i => productRound a b i fb) ++
    copy (.inl dst) (.inr false)

omit [DecidableEq A] in
theorem visible_scratch (s : MachineRegs A V w → Color) (z : Bool) (v : Fin w → Color) :
    visible (replace s (.inr z) v) = visible s := by
  funext r
  rcases r with a | ⟨q,j⟩
  · rfl
  · rfl

omit [DecidableEq A] in
theorem visible_main (s : MachineRegs A V w → Color) (z : V) (v : Fin w → Color) :
    visible (replace s (.inl z) v) = replace (visible s) z v := by
  funext r
  rcases r with a | ⟨q,j⟩
  · rfl
  · change (if (Sum.inl q : V ⊕ Bool) = .inl z then _ else _) = if q = z then _ else _
    simp [visible,physical_slot]

theorem round_exec (a b : V) (i : Fin (w+1)) (fb : Fin (w+1) → Color) (x : E → Color)
    (s : MachineRegs A V (w+1) → Color) :
    let u := TritOp.exec x s (productRound a b i fb)
    visible u = visible s ∧ view u (.inr false) =
      view (visible s) a i • view (visible s) b + shiftDigits fb (view s (.inr false)) := by
  dsimp only
  unfold productRound
  rw [TritOp.exec_append,copy_exec,bulk_exec]
  · constructor
    · rw [visible_scratch,visible_scratch]
    · rw [view_replace,view_replace]
      simp only [ite_true]
      funext j
      induction j using Fin.cases with
      | zero =>
        change productOut fb 0 (s ∘ productArgs a b i 0) = _
        simp [productOut,productArgs,shiftDigits,view,visible,physical_slot]
      | succ j =>
        change productOut fb j.succ (s ∘ productArgs a b i j.succ) = _
        have hprev : previousDigit j.succ = j.castSucc := Fin.ext (by simp [previousDigit])
        simp [productOut,productArgs,shiftDigits,view,visible,physical_slot,hprev]
  · intro j l _ k
    fin_cases k <;> simp [productArgs,physical_slot]

theorem rounds_exec (a b : V) (fb : Fin (w+1) → Color) (x : E → Color)
    (l : List (Fin (w+1))) (s : MachineRegs A V (w+1) → Color) :
    let u := TritOp.exec x s (l.flatMap fun i => productRound a b i fb)
    visible u = visible s ∧ view u (.inr false) =
      l.foldl (fun acc i => view (visible s) a i • view (visible s) b + shiftDigits fb acc)
        (view s (.inr false)) := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    dsimp only
    rw [List.flatMap_cons,TritOp.exec_append]
    let u := TritOp.exec x s (productRound a b i fb)
    obtain ⟨hv,hd⟩ := round_exec a b i fb x s
    obtain ⟨hl,hs⟩ := ih u
    exact ⟨hl.trans hv, by simpa only [u,hv,hd,List.foldl_cons] using hs⟩

theorem product_exec (dst a b : V) (fb : Fin (w+1) → Color) (x : E → Color)
    (s : MachineRegs A V (w+1) → Color) :
    visible (TritOp.exec x s (product dst a b fb)) =
      replace (visible s) dst (digitProduct fb (view (visible s) b) (List.ofFn (view (visible s) a))) := by
  unfold product
  rw [TritOp.exec_append,TritOp.exec_append,fill_exec,copy_exec,visible_main]
  obtain ⟨hv,hd⟩ := rounds_exec a b fb x (List.finRange (w+1)).reverse
    (replace s (.inr false) (fun _ => 0))
  rw [hv,hd,visible_scratch,view_replace]
  simp only [ite_true]
  unfold digitProduct
  rw [List.foldl_reverse,List.ofFn_eq_map,List.foldr_map]
  rfl

omit [DecidableEq A] [DecidableEq V] in
theorem product_length (dst a b : V) (fb : Fin (w+1) → Color) :
    (product (A := A) (E := E) dst a b fb).length = 2*(w+1)*(w+1)+2*(w+1) := by
  simp [product,productRound,copy,fill,bulk,List.length_flatMap,List.map_const']
  ring

omit [DecidableEq A] [DecidableEq V] in
theorem product_no_read (dst a b : V) (fb : Fin (w+1) → Color) :
    ((product (A := A) (E := E) dst a b fb).filterMap TritOp.signal) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro op hop
  simp only [product,List.mem_append,List.mem_flatMap,fill,copy,bulk,List.mem_ofFn,productRound] at hop
  rcases hop with ((⟨_,rfl⟩ | ⟨i,_,h⟩) | ⟨_,rfl⟩)
  · rfl
  · rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  · rfl

theorem product_permits (dst a b : V) (fb : Fin (w+1) → Color) (x : E → Color)
    (s : MachineRegs A V (w+1) → Color) : TritOp.permits x s (product dst a b fb) := by
  rw [TritOp.permits_time]
  intro t
  have ok (op : TritOp E (MachineRegs A V (w+1))) (hop : op ∈ product dst a b fb)
      (u : MachineRegs A V (w+1) → Color) : op.allowed u := by
    simp only [product,List.mem_append,List.mem_flatMap,fill,copy,bulk,List.mem_ofFn,productRound] at hop
    rcases hop with ((⟨_,rfl⟩ | ⟨i,_,h⟩) | ⟨_,rfl⟩)
    · trivial
    · rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> trivial
    · trivial
  exact ok _ (List.get_mem _ t) _

end Registers

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace TableSystem

variable {E H H' : Type} {m : ℕ} (S : TableSystem (E ⊕ H) (Fin m)) (e : H ≃ H')

def renameHidden : TableSystem (E ⊕ H') (Fin m) where
  rows := S.rows
  arity := S.arity
  pos := S.pos
  wire t k := Sum.map id e (S.wire t k)
  column := S.column

def renameModels (x : E → Color) : S.Witness x ≃ (S.renameHidden e).Witness x := by
  have a (z : H → Color) (i : E ⊕ H) : Sum.elim x (z ∘ e.symm) (Sum.map id e i) = Sum.elim x z i := by
    cases i <;> simp
  have b (z : H' → Color) (i : E ⊕ H) : Sum.elim x (z ∘ e) i = Sum.elim x z (Sum.map id e i) := by
    cases i <;> rfl
  refine {
    toFun := fun y => ⟨y.1 ∘ e.symm,fun t => ⟨(y.2 t).val,fun k => (a _ _).trans ((y.2 t).property k)⟩⟩
    invFun := fun y => ⟨y.1 ∘ e,fun t => ⟨(y.2 t).val,fun k => (b _ _).trans ((y.2 t).property k)⟩⟩
    left_inv := fun y => S.witness_ext (funext fun _ => by simp) (fun _ => rfl)
    right_inv := fun y => (S.renameHidden e).witness_ext (funext fun _ => by simp) (fun _ => rfl) }

end TableSystem

namespace Gate

variable {E R : Type} {m : ℕ} [Fintype R] [DecidableEq R] (p : Fin m → Gate E R)

abbrev Hidden := TableSystem.PaletteSlots (Memory p) m

noncomputable def encoding : Hidden p ≃ Fin (Fintype.card (Hidden p)) := Fintype.equivFin _
noncomputable def physicalTables := ((tables p).anchored).renameHidden (encoding p)

theorem physical_count (hm : 0 < m) (x : E → Color) :
    tableModels (physicalTables p) x = ∑ π : Equiv.Perm Color, Nat.card (Run p (π.symm ∘ x)) := by
  calc
    _ = Nat.card ((physicalTables p).Witness x) := (physicalTables p).models_as_card x
    _ = Nat.card ((tables p).anchored.Witness x) := Nat.card_congr (((tables p).anchored.renameModels _ x).symm)
    _ = tableModels (tables p).anchored x := ((tables p).anchored.models_as_card x).symm
    _ = _ := ((tables p).anchored_models hm x).trans
      (Finset.sum_congr rfl fun π _ => Nat.card_congr (modelEquiv p _))

def paletteAt (t : Fin m) : Finset (Fin (m+1) × Color) :=
  ({t.castSucc,t.succ} : Finset _).product Finset.univ

theorem palette_member (t : Fin m) (u : Fin (m+1) × Color) :
    u ∈ paletteAt t ↔ u.1 = t.castSucc ∨ u.1 = t.succ := by simp [paletteAt]

noncomputable def rawBag (t : Fin m) : Finset (E ⊕ Hidden p) := by
  classical
  exact (p t).input.disjSum ((Finset.univ.filter (fun u : Memory p =>
    u.val ∈ RegisterSchedule.bag (touched p) t.val)).disjSum (paletteAt t))

noncomputable def packedBag (t : Fin m) : Finset (E ⊕ Fin (Fintype.card (Hidden p))) :=
  (rawBag p t).map ((Equiv.refl E).sumCongr (encoding p)).toEmbedding

theorem packed_mem (t : Fin m) (u : E ⊕ Hidden p) :
    ((Equiv.refl E).sumCongr (encoding p)) u ∈ packedBag p t ↔ u ∈ rawBag p t := Finset.mem_map' _

theorem raw_left (t : Fin m) (i : E) : Sum.inl i ∈ rawBag p t ↔ i ∈ (p t).input := by
  simp [rawBag]

theorem raw_mem (t : Fin m) (r : Memory p) : Sum.inr (Sum.inl r) ∈ rawBag p t ↔
    r.val ∈ RegisterSchedule.bag (touched p) t.val := by simp [rawBag]

theorem raw_palette (t : Fin m) (u : Fin (m+1) × Color) :
    Sum.inr (Sum.inr u) ∈ rawBag p t ↔ u.1 = t.castSucc ∨ u.1 = t.succ := by
  simp [rawBag,palette_member]

theorem palette_cover (hm : 0 < m) (u : Fin (m+1) × Color) :
    ∃ t : Fin m, u ∈ paletteAt t := by
  obtain ⟨i,c⟩ := u
  by_cases h : i.val < m
  · exact ⟨⟨i.val,h⟩,(palette_member _ _).mpr (Or.inl (Fin.ext rfl))⟩
  · let j : Fin m := ⟨m-1,by omega⟩
    exact ⟨j,(palette_member _ _).mpr (Or.inr (Fin.ext (by change i.val = m-1+1; omega)))⟩

theorem palette_run {i j k : Fin m} (hij : i ≤ j) (hjk : j ≤ k) {u : Fin (m+1) × Color}
    (ha : u ∈ paletteAt i) (hb : u ∈ paletteAt k) : u ∈ paletteAt j := by
  apply (palette_member _ _).mpr
  have a := (palette_member _ _).mp ha
  have b := (palette_member _ _).mp hb
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at a b ⊢
  omega

theorem rawBag_bound (t : Fin m) :
    (rawBag p t).card ≤ (p t).input.card + 2*Fintype.card R + 6 := by
  classical
  have hh : (Finset.univ.filter (fun u : Memory p => u.val ∈ RegisterSchedule.bag (touched p) t.val)).card ≤
      (RegisterSchedule.bag (touched p) t.val).card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · exact Subtype.val_injective.injOn
  have hc : (paletteAt t).card ≤ 6 := by
    unfold paletteAt
    change (({t.castSucc,t.succ} : Finset _) ×ˢ (Finset.univ : Finset Color)).card ≤ 6
    rw [Finset.card_product,Finset.card_univ,ZMod.card]
    exact Nat.mul_le_mul_right 3 Finset.card_le_two
  simp only [rawBag,Finset.card_disjSum]
  have hb := RegisterSchedule.bag_size (touched p) t.val
  omega

theorem physical_port (t : Fin m) (k : Fin ((physicalTables p).arity t)) :
    ∃ u : E ⊕ Hidden p, (physicalTables p).wire t k = ((Equiv.refl E).sumCongr (encoding p)) u ∧
      match u with
      | .inl e => e ∈ (p t).input
      | .inr (.inl r) => r.val ∈ RegisterSchedule.currentPorts (touched p) t.val
      | .inr (.inr c) => c ∈ paletteAt t := by
  classical
  let s := tables p
  let u := s.anchoredWire t ((Fintype.equivFin (s.AnchoredPort t)).symm k)
  refine ⟨u,rfl,?_⟩
  unfold u
  generalize (Fintype.equivFin (s.AnchoredPort t)).symm k = port
  rcases port with ⟨b,c⟩ | j
  · cases b <;> simp [TableSystem.anchoredWire,paletteAt]
  · change (match Sum.map id Sum.inl (physical p t ((Fintype.equivFin (p t).Port).symm j)) with
      | .inl e => e ∈ (p t).input
      | .inr (.inl r) => r.val ∈ RegisterSchedule.currentPorts (touched p) t.val
      | .inr (.inr c) => c ∈ paletteAt t)
    generalize (Fintype.equivFin (p t).Port).symm j = q
    rcases q with ⟨b,r⟩ | j
    · have hr : r.val ∈ touched p t.val := (touched_step p t).symm ▸ r.property
      cases b with
      | false =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r.val,hr,rfl⟩)
      | true =>
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨r.val,hr,?_⟩
        exact Prod.ext rfl (by simp [RegisterSchedule.last,hr])
    · exact j.property

theorem port_live (t : Fin m) (k : Fin ((physicalTables p).arity t)) :
    (physicalTables p).wire t k ∈ packedBag p t := by
  obtain ⟨u,h,hu⟩ := physical_port p t k
  rw [h,packed_mem]
  rcases u with e | (r | c)
  · exact (raw_left p _ _).mpr hu
  · exact (raw_mem p _ _).mpr (RegisterSchedule.port_bag _ _ hu)
  · exact (raw_palette p _ _).mpr ((palette_member _ _).mp hu)

theorem ports_arity (t : Fin m) :
    (physicalTables p).arity t = 6 + (2*(p t).touch.card + (p t).input.card) := by
  change Fintype.card ((Bool × Color) ⊕ Fin (Fintype.card (p t).Port)) = _
  simp [Port,ZMod.card]

theorem rows_bound (t : Fin m) : (physicalTables p).rows t ≤ 3 ^ (2*(p t).touch.card + (p t).input.card) := by
  classical
  change Fintype.card (p t).Row ≤ _
  apply (Fintype.card_subtype_le _).trans_eq
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,ZMod.card,← pow_add]
  congr 1
  omega

theorem hidden_size (K : ℕ) (hk : ∀ t, (p t).touch.card ≤ K) :
    Fintype.card (Hidden p) ≤ Fintype.card R + m*K + (m+1)*3 := by
  have a := RegisterSchedule.write_size (touched p) m K (fun t => by rw [touched_step]; exact hk t)
  simpa only [Hidden,TableSystem.PaletteSlots,Memory,Fintype.card_sum,Fintype.card_coe,
    Fintype.card_prod,Fintype.card_fin,ZMod.card] using Nat.add_le_add_right a ((m+1)*3)

private theorem port_exists {W T : Type} (s : TableSystem W T) (t : T) (w : W) :
    w ∈ s.ports t ↔ ∃ i, s.wire t i = w := by
  classical
  simp [TableSystem.ports]

private theorem incidence_le_filter {W T : Type} [Fintype T] (s : TableSystem W T) (v : W)
    (P : T → Prop) [DecidablePred P] (h : ∀ t i, s.wire t i = v → P t) :
    s.incidence v ≤ (Finset.univ.filter P).card := by
  classical
  unfold TableSystem.incidence
  apply Finset.card_le_card
  intro t ht
  obtain ⟨i,e⟩ := (port_exists _ _ _).mp (Finset.mem_filter.mp ht).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h t i e⟩

theorem time_incidence (mark : E → Fin m) (hv : ∀ i t, i ∈ (p t).input ↔ t = mark i)
    (v : E ⊕ Fin (Fintype.card (Hidden p))) : (physicalTables p).incidence v ≤ 2 := by
  classical
  let e := (Equiv.refl E).sumCongr (encoding p)
  obtain ⟨u,rfl⟩ := e.surjective v
  let ports (u : E ⊕ Hidden p) (t : Fin m) : Prop :=
    match u with
    | .inl i => i ∈ (p t).input
    | .inr (.inl r) => r.val ∈ RegisterSchedule.currentPorts (touched p) t.val
    | .inr (.inr c) => c ∈ paletteAt t
  have bound (u : E ⊕ Hidden p) (P : Fin m → Prop) [DecidablePred P] (hP : ∀ t, ports u t → P t) :
      (physicalTables p).incidence (e u) ≤ (Finset.univ.filter P).card := by
    apply incidence_le_filter
    intro t i hi
    obtain ⟨v,hv,h⟩ := physical_port p t i
    have eqv : v = u := e.injective (hv.symm.trans hi)
    exact hP t (eqv ▸ h)
  rcases u with i | (r | c)
  · apply (bound _ (fun t => t = mark i) (fun t h => (hv i t).mp h)).trans
    simp [Finset.filter_eq']
  · exact (bound _ (fun t => r.val ∈ RegisterSchedule.currentPorts (touched p) t.val)
      (fun _ h => h)).trans (RegisterSchedule.fanout _ _ _)
  · let l := Finset.univ.filter fun t : Fin m => c.1 = t.castSucc
    let r := Finset.univ.filter fun t : Fin m => c.1 = t.succ
    have hl : l.card ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb =>
      Fin.castSucc_injective _ (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
    have hr : r.card ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb =>
      Fin.succ_inj.mp (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
    have sub := bound (.inr (.inr c)) (fun t => t ∈ l ∪ r) (by
      intro t he
      rcases (palette_member t c).mp he with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    apply sub.trans
    simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using
      (Finset.card_union_le l r).trans (Nat.add_le_add hl hr)


theorem all_live (hm : 0 < m) (mark : E → Fin m) (hv : ∀ i t, i ∈ (p t).input ↔ t = mark i)
    (v : E ⊕ Fin (Fintype.card (Hidden p))) : ∃ t, v ∈ packedBag p t := by
  obtain ⟨u,rfl⟩ := ((Equiv.refl E).sumCongr (encoding p)).surjective v
  rcases u with i | (r | c)
  · exact ⟨mark i,(packed_mem p _ _).mpr ((raw_left p _ _).mpr ((hv _ _).mpr rfl))⟩
  · obtain ⟨t,h⟩ := RegisterSchedule.writes_covered _ _ hm r.property
    exact ⟨t,(packed_mem p _ _).mpr ((raw_mem p _ _).mpr h)⟩
  · obtain ⟨t,h⟩ := palette_cover hm c
    exact ⟨t,(packed_mem p _ _).mpr ((raw_palette p _ _).mpr ((palette_member _ _).mp h))⟩

theorem bag_interval (mark : E → Fin m) (hv : ∀ i t, i ∈ (p t).input ↔ t = mark i)
    {i j k : Fin m} (hij : i ≤ j) (hjk : j ≤ k) (v : E ⊕ Fin (Fintype.card (Hidden p))) :
    v ∈ packedBag p i → v ∈ packedBag p k → v ∈ packedBag p j := by
  obtain ⟨u,rfl⟩ := ((Equiv.refl E).sumCongr (encoding p)).surjective v
  simp only [packed_mem]
  rcases u with e | (r | c)
  · simp only [raw_left,hv]
    rintro rfl rfl
    exact le_antisymm hjk hij
  · simp only [raw_mem]
    exact RegisterSchedule.running _ hij hjk
  · intro h b
    apply (raw_palette p _ _).mpr
    apply (palette_member _ _).mp
    exact palette_run hij hjk ((palette_member _ _).mpr ((raw_palette p _ _).mp h))
      ((palette_member _ _).mpr ((raw_palette p _ _).mp b))

end Gate

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

def areaBound (h n : ℕ) := (h+1)*(n+1)*(1+Nat.log 3 (n+1))
def widthBound (n B : ℕ) := 1+Nat.log 3 (n+1)+n/B

theorem width_le_area (h n B : ℕ) : widthBound n B ≤ areaBound h n := by
  have hdiv := Nat.div_le_self n B
  unfold widthBound areaBound
  nlinarith only [hdiv,Nat.zero_le (h*n),Nat.zero_le (h*Nat.log 3 (n+1)),
    Nat.zero_le (n*Nat.log 3 (n+1)),Nat.zero_le (h*n*Nat.log 3 (n+1)),Nat.zero_le h]

theorem scan_of_program {h n B A : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : List (TritOp (Edges h n) R)) (hp : 0 < p.length)
    (hsize : p.length ≤ A * areaBound h n) (hwidth : Fintype.card R ≤ A * widthBound n B)
    (mark : Edges h n → Fin p.length) (hinj : Function.Injective mark)
    (horder : ∀ i j, edgeKey i < edgeKey j → mark i < mark j)
    (hread : ∀ e t, (p.get t).signal = some e ↔ t = mark e)
    (hcount : ∀ x : Edges h n → Color, Nat.card {s // TritOp.permits x s p} =
      choices n B + (accepted B x).card) : Nonempty (Scan h n B (200000+12*A)) := by
  classical
  let gates := TritOp.gates p
  have ht (t : Fin p.length) : (gates t).touch.card ≤ 5 := (p.get t).touch_le
  have hi (t : Fin p.length) : (gates t).input.card ≤ 1 := (p.get t).input_le
  have he (i : Edges h n) (t : Fin p.length) : i ∈ (gates t).input ↔ t = mark i :=
    ((p.get t).signal_spec i).trans (hread i t)
  have hwpos : 1 ≤ widthBound n B := (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)
  have hapos : 1 ≤ areaBound h n := by unfold areaBound; change 0 < _; positivity
  refine ⟨{ hidden := Fintype.card (Gate.Hidden gates)
            steps := p.length
            tables := Gate.physicalTables gates
            bags := Gate.packedBag gates
            mark := mark
            rows_le := ?_
            ports_le := ?_
            fanout := fun v => (Gate.time_incidence gates mark he v).trans (by omega)
            size_le := ?_
            width_le := ?_
            covers := Gate.all_live gates hp mark he
            interval := fun _ _ _ hij hjk => Gate.bag_interval gates mark he hij hjk
            live := Gate.port_live gates
            injective := hinj
            ordered := horder
            marked := ?_
            models := ?_ }⟩
  · intro t
    have hh : 2*(gates t).touch.card+(gates t).input.card ≤ 11 := by have := ht t; have := hi t; omega
    calc
      _ ≤ _ := Gate.rows_bound gates t
      _ ≤ 3^11 := Nat.pow_le_pow_right (by decide) hh
      _ ≤ _ := by norm_num; omega
  · intro t
    rw [Gate.ports_arity]
    have := ht t
    have := hi t
    omega
  · have hw := hwidth.trans (Nat.mul_le_mul_left A (width_le_area h n B))
    have hh := Gate.hidden_size gates 5 ht
    change _ ≤ (200000+12*A)*areaBound h n
    nlinarith only [hh,hw,hsize,hapos,Nat.zero_le (A*areaBound h n)]
  · intro t
    change ((Gate.rawBag gates t).map _).card ≤ (200000+12*A)*widthBound n B
    rw [Finset.card_map]
    have hh := Gate.rawBag_bound gates t
    have hh' := hi t
    nlinarith only [hh,hh',hwidth,hwpos,Nat.zero_le (A*widthBound n B)]
  · intro e t
    exact (Gate.packed_mem gates t (.inl e)).trans ((Gate.raw_left gates t e).trans (he e t))
  · intro x
    rw [Gate.physical_count gates hp x]
    have hc (π : Equiv.Perm Color) :
        Nat.card (Gate.Run gates (π.symm ∘ x)) = choices n B + (accepted B x).card :=
      (Nat.card_congr (TritOp.initialEquiv p (π.symm ∘ x)).symm).trans
        ((hcount _).trans (by rw [accepted_recolor]))
    have h6 : Fintype.card (Equiv.Perm Color) = 6 := by rw [Fintype.card_perm,ZMod.card]; rfl
    simp only [hc,Finset.sum_const,Finset.card_univ,h6,nsmul_eq_mul]
    rfl

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

abbrev Reg (V : Type) (w : ℕ) := Registers.MachineRegs (Fin 3) V w
abbrev Op (E V : Type) (w : ℕ) := TritOp E (Reg V w)

structure State (V : Type) (w : ℕ) where
  branch : Color
  prev : Color
  banks : V → Fin w → Color

def readState {V : Type} {w : ℕ} (s : Reg V w → Color) : State V w :=
  ⟨s (.inl 0),s (.inl 1),fun v => Registers.view s (.inl v)⟩

def setBank {V : Type} [DecidableEq V] {w : ℕ} (s : State V w) (dst : V) (v : Fin w → Color) : State V w :=
  {s with banks := Function.update s.banks dst v}

structure Macro (E V : Type) [DecidableEq V] (w : ℕ) where
  code : List (Op E V w)
  act : (E → Color) → State V w → State V w
  check : (E → Color) → State V w → Prop
  eval : ∀ x s, readState (TritOp.exec x s code) = act x (readState s)
  lawful : ∀ x s, TritOp.permits x s code ↔ check x (readState s)

namespace Macro

variable {E V I : Type} [DecidableEq V] {w : ℕ}

def nop : Macro E V w := ⟨[],fun _ s => s,fun _ _ => True,fun _ _ => rfl,fun _ _ => Iff.rfl⟩

def seq (a b : Macro E V w) : Macro E V w where
  code := a.code ++ b.code
  act x s := b.act x (a.act x s)
  check x s := a.check x s ∧ b.check x (a.act x s)
  eval x s := by rw [TritOp.exec_append, b.eval,a.eval]
  lawful x s := by rw [TritOp.permits_append,a.lawful,b.lawful,a.eval]

def blocks : List (Macro E V w) → Macro E V w
  | [] => nop
  | a::l => seq a (blocks l)

theorem blocks_code (l : List (Macro E V w)) :
    (blocks l).code = l.flatMap Macro.code := by induction l <;> simp_all [blocks,nop,seq]

theorem blocks_act (l : List (Macro E V w)) (x : E → Color) (s : State V w) :
    (blocks l).act x s = l.foldl (fun st a => a.act x st) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem blocks_check (l : List (Macro E V w)) (x : E → Color) (s : State V w)
    (h : ∀ a ∈ l, ∀ st, a.check x st) : (blocks l).check x s := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self _,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

omit [DecidableEq V] in
theorem state_of_visible {s u : Reg V w → Color} (h : Registers.visible s = Registers.visible u) :
    readState s = readState u := by
  apply State.mk.injEq .. |>.mpr
  exact ⟨congrFun h (.inl 0),congrFun h (.inl 1),funext fun v => funext fun j => congrFun h (.inr (v,j))⟩

theorem state_replace (s : Reg V w → Color) (dst : V) (v : Fin w → Color) :
    readState (Registers.replace s (.inl dst) v) = setBank (readState s) dst v := by
  unfold readState setBank
  congr 1
  funext b
  rw [Registers.view_replace]
  simp [Function.update_apply]

def set (dst : V) (b : Fin w → Color) : Macro E V w where
  code := Registers.fill (.inl dst) b
  act _ s := setBank s dst b
  check _ _ := True
  eval x s := by rw [Registers.fill_exec,state_replace]
  lawful x s := iff_true_intro (Registers.bulk_permits _ _ _ x s)

def copy (dst src : V) : Macro E V w where
  code := Registers.copy (.inl dst) (.inl src)
  act _ s := setBank s dst (s.banks src)
  check _ _ := True
  eval x s := by rw [Registers.copy_exec,state_replace]; rfl
  lawful x s := iff_true_intro (Registers.bulk_permits _ _ _ x s)

def add (dst a b : V) : Macro E V w where
  code := Registers.bulk (.inl dst)
    (fun i => ![Registers.slot (.inl a) i, Registers.slot (.inl b) i,
      Registers.slot (.inl a) i, Registers.slot (.inl b) i])
    (fun _ z => z 0 + z 1)
  act _ s := setBank s dst (s.banks a + s.banks b)
  check _ _ := True
  eval x s := by
    rw [Registers.bulk_exec,state_replace]
    · rfl
    · intro i j hij k he
      fin_cases k <;> exact hij (congrArg Prod.snd (Sum.inr.inj he))
  lawful x s := iff_true_intro (Registers.bulk_permits _ _ _ x s)

noncomputable def mulSucc {n : ℕ} (dst a b : V) : Macro E V (n+1) := by
  let fb := (packed_multiplication n).choose
  let q := pack (n+1) (by omega)
  refine {
    code := Registers.product dst a b fb
    act := fun _ s => setBank s dst (q.symm (q (s.banks a) * q (s.banks b)))
    check := fun _ _ => True
    eval := ?_
    lawful := fun x s => iff_true_intro (Registers.product_permits _ _ _ _ x s) }
  intro x s
  have he := Registers.product_exec dst a b fb x s
  let v := digitProduct fb (Registers.view (Registers.visible s) b)
    (List.ofFn (Registers.view (Registers.visible s) a))
  have hv : v = q.symm (q ((readState s).banks a) * q ((readState s).banks b)) := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact (packed_multiplication n).choose_spec _ _
  rw [← hv,← state_replace]
  apply state_of_visible
  exact he.trans (Registers.visible_main s dst v).symm

noncomputable def mul (dst a b : V) : (w : ℕ) → Macro E V w
  | 0 => nop
  | _+1 => mulSucc dst a b

theorem mul_act {w : ℕ} (hw : w ≠ 0) (dst a b : V) (x : E → Color) (s : State V w) :
    ((mul dst a b w).act x s) = setBank s dst ((pack w hw).symm (pack w hw (s.banks a) * pack w hw (s.banks b))) := by
  cases w with
  | zero => contradiction
  | succ n => rfl

theorem mul_true (dst a b : V) (x : E → Color) (s : State V w) : (mul dst a b w).check x s := by
  cases w <;> trivial

theorem mul_length (dst a b : V) :
    ((mul (E := E) dst a b w).code).length ≤ 2*w*w+2*w := by
  cases w with
  | zero => exact Nat.zero_le _
  | succ n => exact (Registers.product_length _ _ _ _).le

theorem mul_signals (dst a b : V) :
    ((mul (E := E) dst a b w).code.filterMap TritOp.signal) = [] := by
  cases w with
  | zero => rfl
  | succ n => exact Registers.product_no_read _ _ _ _

def loop {n : ℕ} (f : Fin n → Macro E V w) : Macro E V w := blocks (List.ofFn f)

theorem loop_spec {n : ℕ} (f : Fin n → Macro E V w) (x : E → Color) (s : ℕ → State V w)
    (ok : Fin n → Prop) (ha : ∀ i, (f i).act x (s i.val) = s (i.val+1))
    (hc : ∀ i, (f i).check x (s i.val) ↔ ok i) :
    (loop f).act x (s 0) = s n ∧ ((loop f).check x (s 0) ↔ ∀ i, ok i) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,⟨fun _ i => i.elim0,fun _ => trivial⟩⟩
  | succ n ih =>
    let rest := fun i : Fin n => f i.succ
    have ih' := ih rest (fun j => s (j+1)) (fun j => ok j.succ)
      (fun j => ha j.succ) (fun j => hc j.succ)
    unfold loop
    rw [List.ofFn_succ]
    change (loop rest).act x ((f 0).act x (s 0)) = _ ∧
      ((f 0).check x (s 0) ∧ (loop rest).check x ((f 0).act x (s 0)) ↔ _)
    rw [show (f 0).act x (s 0) = s 1 from ha 0,show (f 0).check x (s 0) ↔ ok 0 from hc 0]
    exact ⟨ih'.1,((Iff.rfl.and ih'.2).trans Fin.forall_fin_succ.symm)⟩

theorem loop_rule {n : ℕ} (f : Fin n → Macro E V w) (x : E → Color) (Inv : ℕ → State V w → Prop)
    (ok : Fin n → Prop) (step : ∀ i s, Inv i.val s →
      Inv (i.val+1) ((f i).act x s) ∧ ((f i).check x s ↔ ok i)) (s : State V w) (hs : Inv 0 s) :
    Inv n ((loop f).act x s) ∧ ((loop f).check x s ↔ ∀ i, ok i) := by
  induction n generalizing Inv s with
  | zero => exact ⟨hs,⟨fun _ i => i.elim0,fun _ => trivial⟩⟩
  | succ n ih =>
    let rest := fun i : Fin n => f i.succ
    obtain ⟨h0,hc⟩ := step 0 s hs
    have tail := ih rest (fun j => Inv (j+1)) (fun j => ok j.succ)
      (fun j st h => step j.succ st h) _ h0
    unfold loop
    rw [List.ofFn_succ]
    exact ⟨tail.1,((hc.and tail.2).trans Fin.forall_fin_succ.symm)⟩

theorem state_prev (s : Reg V w → Color) (v : Color) :
    readState (Function.update s (.inl 1) v) = {readState s with prev := v} := by
  rfl

theorem state_temp (s : Reg V w → Color) (v : Color) :
    readState (Function.update s (.inl 2) v) = readState s := by
  rfl

theorem state_digit (s : Reg V w → Color) (v : V) (j : Fin w) (c : Color) :
    readState (Function.update s (Registers.slot (.inl v) j) c) =
      setBank (readState s) v (Function.update ((readState s).banks v) j c) := by
  unfold readState setBank
  apply (State.mk.injEq ..).mpr
  refine ⟨?_,?_,?_⟩
  · rfl
  · rfl
  · funext u i
    by_cases hu : u = v
    · subst u
      by_cases he : i = j
      · subst i; simp [Registers.view]
      · simp [Registers.view,he,Registers.physical_slot]
    · simp [Registers.view,hu,Registers.physical_slot]

def startVertical (e : E) : Macro E V w where
  code := [.read (.inl 1) e]
  act x s := {s with prev := x e}
  check _ _ := True
  eval _ s := state_prev s _
  lawful _ _ := iff_true_intro ⟨trivial,trivial⟩

def digit (dst : V) (j : Fin w) (vert : Bool) (edge : Option E) : Macro E V w := by
  let d : Reg V w := Registers.slot (.inl dst) j
  cases edge with
  | none =>
    exact {
      code := [TritOp.put d 0]
      act := fun _ s => setBank s dst (Function.update (s.banks dst) j 0)
      check := fun _ _ => True
      eval := fun _ s => state_digit s dst j 0
      lawful := fun _ _ => iff_true_intro ⟨trivial,trivial⟩ }
  | some e =>
    cases vert with
    | false =>
      exact {
        code := [.read d e]
        act := fun x s => setBank s dst (Function.update (s.banks dst) j (x e))
        check := fun _ _ => True
        eval := fun x s => state_digit s dst j (x e)
        lawful := fun _ _ => iff_true_intro ⟨trivial,trivial⟩ }
    | true =>
      refine {
        code := [.read (.inl 2) e,TritOp.binary d (.inl 2) (.inl 1) (· - ·),TritOp.unary (.inl 1) (.inl 2) id]
        act := fun x s => {setBank s dst (Function.update (s.banks dst) j (x e - s.prev)) with prev := x e}
        check := fun _ _ => True
        eval := ?_
        lawful := fun _ _ => iff_true_intro ⟨trivial,trivial,trivial,trivial⟩ }
      intro x s
      simp only [TritOp.exec,List.foldl_cons,List.foldl_nil,TritOp.next,TritOp.unary,TritOp.binary,
        Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,id_eq]
      have h1 : (Sum.inl (1 : Fin 3) : Reg V w) ≠ .inl 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (Sum.inl.inj h)
      have h2 : (Sum.inl (2 : Fin 3) : Reg V w) ≠ d := fun he => nomatch he
      simp only [Function.update_of_ne h1,Function.update_of_ne h2,Function.update_self,
        state_prev,d,state_digit,state_temp]
      rfl

def checkDigit (a b : V) (j : Fin w) : Macro E V w := by
  let args : Fin 4 → Reg V w := ![.inl 0,Registers.slot (.inl a) j,Registers.slot (.inl b) j,.inl 0]
  let value (z : Fin 4 → Color) : Color := if z 0 = 0 ∨ z 1 = z 2 then 0 else 1
  refine {
    code := [.assign (.inl 2) args value,.test (.inl 2) (· = 0) ⟨0,rfl⟩]
    act := fun _ s => s
    check := fun _ s => s.branch = 0 ∨ s.banks a j = s.banks b j
    eval := fun _ s => state_temp s _
    lawful := ?_ }
  intro x s
  change (True ∧ Function.update s (.inl 2) (value (s ∘ args)) (.inl 2) = 0 ∧ True) ↔ _
  simp only [Function.update_self,true_and,and_true,value,Function.comp_apply]
  split <;> rename_i h
  · simp only [true_iff]; exact h
  · simp only [one_ne_zero,false_iff]; exact h

def checkBank (a b : V) : Macro E V w := loop (fun j => checkDigit a b j)

theorem checkBank_spec (a b : V) (x : E → Color) (s : State V w) :
    (checkBank a b).act x s = s ∧ ((checkBank a b).check x s ↔ s.branch = 0 ∨ s.banks a = s.banks b) := by
  have he := loop_spec (fun j : Fin w => checkDigit a b j) x (fun _ => s)
    (fun j => s.branch = 0 ∨ s.banks a j = s.banks b j) (fun _ => rfl) (fun _ => Iff.rfl)
  refine ⟨he.1,he.2.trans ?_⟩
  by_cases hb : s.branch = 0 <;> simp [hb,funext_iff]

end Macro

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

abbrev ChunkId (n B : ℕ) := Fin (stripCount n B)
abbrev Label (n B : ℕ) := ChunkId n B ⊕ Fin 5
abbrev Block (h n B : ℕ) := Macro (Edges h n) (Label n B) (digits n B)
abbrev Config (n B : ℕ) := State (Label n B) (digits n B)
abbrev RowKind (h : ℕ) := Fin (h+1) ⊕ Fin h

def seed {n B : ℕ} : Label n B := .inr 0
def coeff {n B : ℕ} : Label n B := .inr 1
def weight {n B : ℕ} : Label n B := .inr 2
def acc {n B : ℕ} : Label n B := .inr 3
def scratch {n B : ℕ} : Label n B := .inr 4

noncomputable def encode (n B : ℕ) := pack (digits n B) (by unfold digits; omega)
noncomputable def field {n B : ℕ} (s : Config n B) (v : Label n B) := encode n B (s.banks v)

def vert {h : ℕ} : RowKind h → Bool := Sum.elim (fun _ => false) (fun _ => true)

def termAt {h : ℕ} (n : ℕ) (row : RowKind h) (j : ℕ) : Option (Edges h n) :=
  if hj : j < n then some (row.elim (fun i => .inl (i,⟨j,hj⟩)) (fun i => .inr (i,(⟨j,hj⟩ : Fin n).succ))) else none

def line {h n : ℕ} (x : Edges h n → Color) : RowKind h → Fin n → Color :=
  Sum.elim (horizontal x) (verticalDiff x)

def cursor {h n : ℕ} (x : Edges h n → Color) (i : Fin h) (j : ℕ) : Color :=
  x (.inr (i,⟨min j n,by omega⟩))

def loadGroup {h n B : ℕ} (row : RowKind h) (g : ℕ) : Block h n B :=
  Macro.loop fun b : Fin (digits n B) => Macro.digit coeff b (vert row) (termAt n row (g*digits n B+b.val))

noncomputable def group {h n B : ℕ} (row : RowKind h) (g : ℕ) : Block h n B :=
  Macro.blocks [loadGroup row g, Macro.mul scratch coeff weight (digits n B),
    Macro.add acc acc scratch, Macro.mul weight weight seed (digits n B)]

def finish {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) : Block h n B :=
  match row with
  | .inl i => Macro.seq (if i.val = 0 then Macro.nop else Macro.checkBank (.inl r) acc) (Macro.copy (.inl r) acc)
  | .inr _ => Macro.add (.inl r) (.inl r) acc

noncomputable def strip {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) : Block h n B :=
  Macro.blocks [Macro.set acc 0,Macro.set weight ((encode n B).symm 1),
    Macro.loop (fun k : Fin (groupsIn n B r.val) => group row (r.val*length n B + k.val)),finish row r]

noncomputable def sweep {h n B : ℕ} (row : RowKind h) : Block h n B :=
  Macro.seq (row.elim (fun _ => Macro.nop) (fun i => Macro.startVertical (.inr (i,0))))
    (Macro.loop fun r => strip row r)

noncomputable def body (h n B : ℕ) : Block h n B :=
  Macro.seq (sweep (.inl 0)) (Macro.loop fun i : Fin h => Macro.seq (sweep (.inr i)) (sweep (.inl i.succ)))

theorem exec_invariant {h n B : ℕ} (row : RowKind h) (g : ℕ) (x : Edges h n → Color)
    (s : Config n B) (pre : ∀ i, row = Sum.inr i → s.prev = cursor x i (g*digits n B)) :
    let u := (loadGroup row g).act x s
    u.branch = s.branch ∧ (∀ v, v ≠ coeff → u.banks v = s.banks v) ∧
      encode n B (u.banks coeff) = coefficient B g (line x row) ∧
      (∀ i, row = Sum.inr i → u.prev = cursor x i ((g+1)*digits n B)) := by
  classical
  let w := digits n B
  let j0 := g*w
  let prevAt (k : ℕ) := row.elim (fun _ => s.prev) (fun i => cursor x i (j0+k))
  let col (k : ℕ) (b : Fin w) := if b.val < k then getDigit (line x row) (j0+b.val) else s.banks coeff b
  let st (k : ℕ) : Config n B := {setBank s coeff (col k) with prev := prevAt k}
  have p0 : prevAt 0 = s.prev := by
    cases row with
    | inl i => rfl
    | inr i => exact (pre i rfl).symm
  have c0 : col 0 = s.banks coeff := by funext b; simp [col]
  have s0 : st 0 = s := by simp [st,setBank,c0,p0]
  have cup (b : Fin w) : col (b.val+1) =
      Function.update (col b.val) b (getDigit (line x row) (j0+b.val)) := by
    funext k
    by_cases he : k = b
    · subst k; simp [col]
    · rw [Function.update_of_ne he]
      have hk : k.val ≠ b.val := fun h => he (Fin.ext h)
      simp only [col,show k.val < b.val+1 ↔ k.val < b.val by omega]
  have rel (b : Fin w) : (Macro.digit coeff b (vert row) (termAt n row (j0+b.val))).act x (st b.val) =
      st (b.val+1) := by
    have cb : (st b.val).banks coeff = col b.val := by simp [st,setBank]
    have goal (v v' : Color) (hcol : v = getDigit (line x row) (j0+b.val))
        (hprev : v' = prevAt (b.val+1)) :
        {setBank (st b.val) coeff (Function.update ((st b.val).banks coeff) b v) with prev := v'} =
          st (b.val+1) := by
      rw [cb,hcol,← cup,hprev]
      simp [st,setBank]
    rcases row with i | i
    · by_cases hj : j0+b.val < n
      · rw [termAt,dite_eq_left hj]
        exact goal _ _ (by simp [getDigit,hj,line,horizontal]) rfl
      · rw [termAt,dite_eq_right hj]
        exact goal _ _ (by simp [getDigit,hj]) rfl
    · by_cases hj : j0+b.val < n
      · rw [termAt,dite_eq_left hj]
        apply goal
        · change _ - cursor x i (j0+b.val) = _
          simp [getDigit,hj,line,verticalDiff,cursor,Nat.min_eq_left hj.le]
        · change x _ = cursor x i (j0+(b.val+1))
          have hn : min (j0+(b.val+1)) n = j0+b.val+1 := by omega
          simp [cursor,hn]
      · rw [termAt,dite_eq_right hj]
        apply goal
        · simp [getDigit,hj]
        · change cursor x i (j0+b.val) = cursor x i (j0+(b.val+1))
          have hn : min (j0+(b.val+1)) n = min (j0+b.val) n := by omega
          simp [cursor,hn]
  have rr := (Macro.loop_spec (fun b : Fin w => Macro.digit coeff b (vert row) (termAt n row (j0+b.val)))
    x st (fun b => (Macro.digit coeff b (vert row) (termAt n row (j0+b.val))).check x (st b.val)) rel
    (fun _ => Iff.rfl)).1
  rw [s0] at rr
  dsimp only
  change (loadGroup row g).act x s = st w at rr
  rw [rr]
  refine ⟨rfl,fun v hv => Function.update_of_ne hv _ _,?_,?_⟩
  · unfold st setBank coefficient
    simp only [Function.update_self]
    apply congrArg (encode n B)
    funext b
    simp [col,b.isLt,j0,w]
  · rintro i rfl
    change cursor x i (j0+w) = _
    rw [Nat.add_mul,Nat.one_mul]

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

def positioned {h n B : ℕ} (row : RowKind h) (x : Edges h n → Color) (j : ℕ) (s : Config n B) : Prop :=
  ∀ i, row = .inr i → s.prev = cursor x i j

structure Preserved {n B : ℕ} (s u : Config n B) : Prop where
  branch_eq : u.branch = s.branch
  seed_eq : field u seed = field s seed
  bank_eq : ∀ r : ChunkId n B, field u (.inl r) = field s (.inl r)

theorem Preserved.trans {n B : ℕ} {s u v : Config n B} (h : Preserved s u) (g : Preserved u v) :
    Preserved s v := ⟨g.branch_eq.trans h.branch_eq,g.seed_eq.trans h.seed_eq,
      fun i => (g.bank_eq i).trans (h.bank_eq i)⟩

theorem group_spec {h n B : ℕ} (row : RowKind h) (g : ℕ) (x : Edges h n → Color) (s : Config n B)
    (hp : positioned row x (g*digits n B) s) :
    let u := (group row g).act x s
    Preserved s u ∧ positioned row x ((g+1)*digits n B) u ∧
      field u acc = field s acc + coefficient B g (line x row) * field s weight ∧
      field u weight = field s weight * field s seed ∧ (group row g).check x s := by
  let loader : Block h n B := loadGroup row g
  let q := encode n B
  let l := loader.act x s
  let c := coefficient B g (line x row)
  obtain ⟨hlbranch,hlbanks,hlc,hlpos⟩ := exec_invariant row g x s hp
  change l.branch = _ at hlbranch
  change ∀ v, v ≠ coeff → l.banks v = s.banks v at hlbanks
  change q (l.banks coeff) = c at hlc
  let z := setBank l scratch (q.symm (q (l.banks coeff) * q (l.banks weight)))
  let a := setBank z acc (z.banks acc + z.banks scratch)
  have hh : (group row g).act x s = setBank a weight (q.symm (q (a.banks weight)*q (a.banks seed))) := by
    simp only [group,Macro.blocks,Macro.seq,Macro.nop,Macro.mul_act (show digits n B ≠ 0 by unfold digits; omega)]
    rfl
  dsimp only
  rw [hh]
  have hf (v : Label n B) (e : v ≠ coeff) : q (l.banks v) = field s v := congrArg q (hlbanks v e)
  have ha : acc ≠ (coeff : Label n B) := by intro h; exact (by decide : (3 : Fin 5) ≠ 1) (Sum.inr.inj h)
  have hw : weight ≠ (coeff : Label n B) := by intro h; exact (by decide : (2 : Fin 5) ≠ 1) (Sum.inr.inj h)
  have hs : seed ≠ (coeff : Label n B) := by intro h; exact (by decide : (0 : Fin 5) ≠ 1) (Sum.inr.inj h)
  refine ⟨⟨hlbranch,?_,?_⟩,hlpos,?_,?_,?_⟩
  · exact hf seed hs
  · intro r
    exact hf (.inl r) (fun h => nomatch h)
  · change q (l.banks acc + q.symm (q (l.banks coeff) * q (l.banks weight))) = _
    rw [map_add,q.apply_symm_apply,hf _ ha,hlc,hf _ hw]
  · change q (q.symm (q (l.banks weight)*q (l.banks seed))) = _
    rw [q.apply_symm_apply,hf _ hw,hf _ hs]
  · have loadOk : loader.check x s := by
      unfold loader loadGroup Macro.loop
      apply Macro.blocks_check
      intro op hop st
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hop
      cases vert row <;> cases termAt n row (g*digits n B+j.val) <;> trivial
    exact ⟨loadOk,Macro.mul_true _ _ _ _ _, trivial,Macro.mul_true _ _ _ _ _, trivial⟩

noncomputable def hashPrefix {n : ℕ} (B r : ℕ) (row : Fin n → Color) (t : GaloisField 3 (digits n B)) :
    ℕ → GaloisField 3 (digits n B) × GaloisField 3 (digits n B)
  | 0 => (0,1)
  | i+1 =>
    let p := hashPrefix B r row t i
    (p.1 + coefficient B (r*length n B+i) row * p.2, p.2*t)

theorem hashPrefix_value {n : ℕ} (B r : ℕ) (row : Fin n → Color) (t : GaloisField 3 (digits n B)) (k : ℕ) :
    hashPrefix B r row t k = weightedScan t 0 1 (List.ofFn (fun i : Fin k => coefficient B (r*length n B+i.val) row)) := by
  induction k with
  | zero => simp [hashPrefix,weightedScan]
  | succ k ih =>
    rw [hashPrefix,ih,List.ofFn_succ']
    simp [weightedScan,List.foldl_append]

noncomputable def groupsBlock {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) : Block h n B :=
  Macro.loop (fun k : Fin (groupsIn n B r.val) => group row (r.val*length n B + k.val))

theorem groups_spec {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) (x : Edges h n → Color)
    (s : Config n B) (hp : positioned row x (r.val*length n B*digits n B) s)
    (ha : field s acc = 0) (hw : field s weight = 1) :
    let u := (groupsBlock row r).act x s
    Preserved s u ∧ positioned row x ((r.val*length n B+groupsIn n B r.val)*digits n B) u ∧
      field u acc = rowDigest B r (line x row) (field s seed) ∧ (groupsBlock row r).check x s := by
  let start := r.val*length n B
  let hash := hashPrefix B r.val (line x row) (field s seed)
  let Inv (k : ℕ) (u : Config n B) := Preserved s u ∧ positioned row x ((start+k)*digits n B) u ∧
    field u acc = (hash k).1 ∧ field u weight = (hash k).2
  have init : Inv 0 s := ⟨⟨rfl,rfl,fun _ => rfl⟩,hp,ha,hw⟩
  have step (i : Fin (groupsIn n B r.val)) (u : Config n B) (hu : Inv i.val u) :
      Inv (i.val+1) ((group row (start+i.val)).act x u) ∧ ((group row (start+i.val)).check x u ↔ True) := by
    obtain ⟨hold,hpos,hacc,hweight⟩ := hu
    obtain ⟨hnew,hpos',ha',hw',hok⟩ := group_spec row (start+i.val) x u hpos
    refine ⟨⟨hold.trans hnew,hpos',?_,?_⟩,iff_true_intro hok⟩
    · rw [ha',hacc,hweight]
      rfl
    · rw [hw',hweight,hold.seed_eq]
      rfl
  obtain ⟨⟨hkeep,hcursor,he,_⟩,hc⟩ := Macro.loop_rule _ x Inv (fun _ => True) step s init
  refine ⟨hkeep,hcursor,he.trans ?_,hc.mpr (fun _ => trivial)⟩
  exact congrArg Prod.fst (hashPrefix_value B r.val _ _ _)

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

noncomputable def valueAt {h n B : ℕ} (row : RowKind h) (x : Edges h n → Color) (s : Config n B)
    (r : ChunkId n B) := rowDigest B r (line x row) (field s seed)

noncomputable def updated {h n B : ℕ} (row : RowKind h) (old v : GaloisField 3 (digits n B)) :=
  row.elim (fun _ => v) (fun _ => old + v)

def rowCheck {h n B : ℕ} (row : RowKind h) (s : Config n B) (r : ChunkId n B)
    (v : GaloisField 3 (digits n B)) : Prop :=
  row.elim (fun i => i.val = 0 ∨ s.branch = 0 ∨ field s (.inl r) = v) (fun _ => True)

theorem finish_spec {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) (x : Edges h n → Color) (s : Config n B) :
    let u := (finish row r).act x s
    u.branch = s.branch ∧ u.prev = s.prev ∧ field u seed = field s seed ∧
      (∀ j, field u (.inl j) = if j = r then updated row (field s (.inl r)) (field s acc) else field s (.inl j)) ∧
      ((finish row r).check x s ↔ rowCheck row s r (field s acc)) := by
  classical
  have bk (v : Fin (digits n B) → Color) (j : ChunkId n B) :
      field (setBank s (.inl r) v) (.inl j) = if j = r then encode n B v else field s (.inl j) := by
    by_cases he : j = r <;> simp [he,field,setBank]
  rcases row with i | i
  · simp only [finish]
    by_cases hz : i.val = 0
    · rw [ite_eq_left hz]
      exact ⟨rfl,rfl,rfl,bk _ ,by simp [Macro.seq,Macro.nop,Macro.copy,rowCheck,show i = 0 from Fin.ext hz]⟩
    · rw [ite_eq_right hz]
      obtain ⟨ha,hc⟩ := Macro.checkBank_spec (.inl r) acc x s
      change _ = _ at ha
      simp only [Macro.seq,Macro.copy,ha,hc,and_true]
      exact ⟨rfl,rfl,rfl,bk _, by simp [rowCheck,show i ≠ 0 from fun he => hz (congrArg Fin.val he),field]⟩
  · refine ⟨rfl,rfl,rfl,fun j => ?_,Iff.rfl⟩
    have he := bk (s.banks (.inl r) + s.banks acc) j
    rw [map_add] at he
    exact he

theorem strip_spec {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) (x : Edges h n → Color) (s : Config n B)
    (hp : positioned row x (r.val*length n B*digits n B) s) :
    let u := (strip row r).act x s
    u.branch = s.branch ∧ field u seed = field s seed ∧
      positioned row x ((r.val+1)*length n B*digits n B) u ∧
      (∀ j, field u (.inl j) = if j = r then updated row (field s (.inl r)) (valueAt row x s r) else field s (.inl j)) ∧
      ((strip row r).check x s ↔ rowCheck row s r (valueAt row x s r)) := by
  let st := setBank (setBank s acc 0) weight ((encode n B).symm 1)
  let mid := (groupsBlock row r).act x st
  have ha : field st acc = 0 := (encode n B).map_zero
  have hw : field st weight = 1 := (encode n B).apply_symm_apply _
  obtain ⟨pres,pos,digest,allowed⟩ := groups_spec row r x st hp ha hw
  obtain ⟨hb,hp',hs,hu,hc⟩ := finish_spec row r x mid
  have hd : field mid acc = valueAt row x s r := digest
  have b0 : mid.branch = s.branch := pres.branch_eq
  have s0 : field mid seed = field s seed := pres.seed_eq
  have k0 (j : ChunkId n B) : field mid (.inl j) = field s (.inl j) := pres.bank_eq j
  dsimp only
  refine ⟨hb.trans b0,hs.trans s0,?_,fun j => (hu j).trans ?_,?_⟩
  · intro i hi
    change ((finish row r).act x mid).prev = _
    rw [hp',pos i hi]
    unfold cursor
    congr 3
    apply Fin.ext
    change min _ n = min _ n
    have wpos : 0 < digits n B := by unfold digits; omega
    have bound : n < groupCount n B * digits n B := (Nat.div_lt_iff_lt_mul wpos).mp (Nat.lt_succ_self _)
    unfold groupsIn
    by_cases eq : length n B ≤ groupCount n B - r.val*length n B
    · rw [min_eq_left eq,Nat.add_mul (r.val) 1,Nat.one_mul]
    · rw [min_eq_right (by omega : groupCount n B - r.val*length n B ≤ length n B)]
      have hle : groupCount n B ≤ r.val*length n B + (groupCount n B-r.val*length n B) := by omega
      have hle' : groupCount n B ≤ (r.val+1)*length n B := by rw [Nat.add_mul,Nat.one_mul]; omega
      rw [min_eq_right (by exact bound.le.trans (Nat.mul_le_mul_right _ hle)),
          min_eq_right (by exact bound.le.trans (Nat.mul_le_mul_right _ hle'))]
  · rw [hd,k0,k0]
  · change (True ∧ True ∧ (groupsBlock row r).check x st ∧ (finish row r).check x mid ∧ True) ↔ _
    simp only [allowed,true_and,and_true,hc]
    rw [hd]
    cases row <;> simp [rowCheck,b0,k0]

theorem sweep_spec {h n B : ℕ} (row : RowKind h) (x : Edges h n → Color) (s : Config n B) :
    let u := (sweep row).act x s
    u.branch = s.branch ∧ field u seed = field s seed ∧
      (∀ j, field u (.inl j) = updated row (field s (.inl j)) (valueAt row x s j)) ∧
      ((sweep row).check x s ↔ ∀ j, rowCheck row s j (valueAt row x s j)) := by
  classical
  let pre : Block h n B := row.elim (fun _ => Macro.nop) (fun i => Macro.startVertical (.inr (i,0)))
  let Inv (k : ℕ) (u : Config n B) := u.branch = s.branch ∧ field u seed = field s seed ∧
    positioned row x (k*length n B*digits n B) u ∧
    ∀ j : ChunkId n B, field u (.inl j) = if j.val < k then updated row (field s (.inl j)) (valueAt row x s j) else field s (.inl j)
  have initial : Inv 0 (pre.act x s) := by
    refine ⟨by cases row <;> rfl,by cases row <;> rfl,?_,?_⟩
    · rintro i rfl
      simp [pre,Macro.startVertical,cursor]
    · intro j
      cases row <;> simp [pre,Macro.nop,Macro.startVertical,field]
  have ok : pre.check x s := by cases row <;> trivial
  have step (r : ChunkId n B) (u : Config n B) (hu : Inv r.val u) :
      Inv (r.val+1) ((strip row r).act x u) ∧ ((strip row r).check x u ↔ rowCheck row s r (valueAt row x s r)) := by
    obtain ⟨hb,hs,pos,hh⟩ := hu
    obtain ⟨hb',hs',pos',he,hc⟩ := strip_spec row r x u pos
    have hv : valueAt row x u r = valueAt row x s r := by unfold valueAt; rw [hs]
    have hr := hh r
    rw [ite_eq_right (Nat.lt_irrefl _)] at hr
    refine ⟨⟨hb'.trans hb,hs'.trans hs,pos',fun j => ?_⟩,?_⟩
    · by_cases hj : j = r
      · subst j; rw [he,ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _),hv,hr]
      · have hn : j.val ≠ r.val := fun hh => hj (Fin.ext hh)
        simp only [he,ite_eq_right hj,hh,show j.val < r.val+1 ↔ j.val < r.val by omega]
    · rw [hc,hv]
      cases row <;> simp [rowCheck,hb,hr]
  obtain ⟨⟨hb,hs,_,hh⟩,hc⟩ := Macro.loop_rule _ x Inv _ step _ initial
  exact ⟨hb,hs,fun j => (hh j).trans (ite_eq_left j.isLt), (and_iff_right ok).trans hc⟩

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

theorem body_spec {h n B : ℕ} (x : Edges h n → Color) (s : Config n B) (t : Fin (choices n B))
    (ht : field s seed = selector n B t) :
    (body h n B).check x s ↔ s.branch = 0 ∨ t ∈ accepted B x := by
  let top : Block h n B := sweep (.inl 0)
  let Inv (k : ℕ) (u : Config n B) := u.branch = s.branch ∧ field u seed = selector n B t ∧
    ∀ (i : Fin (h+1)), i.val = k → ∀ r : ChunkId n B, field u (.inl r) = digestBank B (horizontal x i) t r
  obtain ⟨hb,hs,hh,hc⟩ := sweep_spec (.inl 0) x s
  have pre : Inv 0 (top.act x s) := by
    refine ⟨hb,hs.trans ht,?_⟩
    intro i hi r
    obtain rfl : i = 0 := Fin.ext hi
    exact (hh r).trans (by simp only [updated,Sum.elim_inl,valueAt,ht,digestBank,line])
  have ok : top.check x s := hc.mpr (fun _ => Or.inl rfl)
  let condition (i : Fin h) := s.branch = 0 ∨ ∀ r : ChunkId n B, (chunk B x i r.val).eval (selector n B t) = 0
  have step (i : Fin h) (u : Config n B) (hu : Inv i.val u) :
      Inv (i.val+1) ((Macro.seq (sweep (.inr i)) (sweep (.inl i.succ))).act x u) ∧
      ((Macro.seq (sweep (.inr i)) (sweep (.inl i.succ))).check x u ↔ condition i) := by
    let v := (sweep (.inr i)).act x u
    obtain ⟨ub,us,uk⟩ := hu
    obtain ⟨vb,vs,vk,vc⟩ := sweep_spec (.inr i) x u
    obtain ⟨zb,zs,zk,zc⟩ := sweep_spec (.inl i.succ) x v
    have ve : field v seed = selector n B t := vs.trans us
    have vbr : v.branch = s.branch := vb.trans ub
    have vertOk := vc.mpr (fun _ => trivial)
    refine ⟨⟨zb.trans vbr,zs.trans ve,?_⟩,?_⟩
    · intro j hj r
      obtain rfl : j = i.succ := Fin.ext hj
      exact (zk r).trans (by simp only [updated,Sum.elim_inl,valueAt,ve,digestBank,line])
    · change (_ ∧ _) ↔ _
      rw [and_iff_right vertOk,zc]
      change (∀ r, i.val+1 = 0 ∨ v.branch = 0 ∨ field v (.inl r) = _) ↔ _
      simp only [Nat.succ_ne_zero,false_or,vbr]
      by_cases hb0 : s.branch = 0
      · simp [condition,hb0]
      · simp only [hb0,false_or,condition]
        apply forall_congr'
        intro r
        rw [scan_identity]
        change field ((sweep (.inr i)).act x u) (.inl r) = _ ↔ _
        rw [vk]
        change field u (.inl r) + rowDigest B _ (verticalDiff x i) (field u seed) =
          rowDigest B _ (horizontal x i.succ) (field v seed) ↔ _
        rw [uk i.castSucc rfl r,us,ve]
        simp only [digestBank,rowDigest_spec]
  have all := (Macro.loop_rule _ x Inv condition step _ pre).2
  change (top.check x s ∧ _) ↔ _
  rw [and_iff_right ok,all,accepted_finite]
  by_cases h0 : s.branch = 0
  · simp [condition,h0]
  · simp [condition,h0]
    rfl

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

abbrev RawReg (n B : ℕ) := Reg (Label n B) (digits n B)
abbrev Raw (n B : ℕ) := RawReg n B → Color

noncomputable def seedVec {n B : ℕ} (t : Fin (choices n B)) :=
  (encode n B).symm (selector n B t)

theorem seedVec_injective (n B : ℕ) : Function.Injective (@seedVec n B) :=
  (encode n B).symm.injective.comp (selector n B).injective

def defaultChoice (n B : ℕ) : Fin (choices n B) := ⟨0,by unfold choices; positivity⟩

def slotOK {n B : ℕ} (j : Fin (digits n B)) (c : Color) : Prop :=
  scale n B ≠ 0 ∨ c = seedVec (defaultChoice n B) j

theorem seedVec_slots {n B : ℕ} (t : Fin (choices n B)) (j : Fin (digits n B)) :
    slotOK j (seedVec t j) := by
  by_cases hh : scale n B = 0
  · have h1 : choices n B = 1 := by simp [choices,hh]
    have he : t = defaultChoice n B := Fin.ext (by have := t.isLt; unfold defaultChoice; dsimp; omega)
    exact Or.inr (congrArg (fun u => seedVec u j) he)
  · exact Or.inl hh

theorem all_slots {n B : ℕ} (v : Fin (digits n B) → Color) (hv : ∀ j, slotOK j (v j)) :
    ∃ t : Fin (choices n B), seedVec t = v := by
  by_cases hz : scale n B = 0
  · exact ⟨defaultChoice n B,funext fun j => ((hv j).resolve_left (not_not_intro hz)).symm⟩
  · apply ((Fintype.bijective_iff_injective_and_card (@seedVec n B)).mpr ⟨seedVec_injective _ _,?_⟩).2 v
    simp [choices,digits,max_eq_right (by omega : 1 ≤ scale n B),ZMod.card]
    exact Fintype.card_fin _

def patternState {n B : ℕ} (br : Color) (v : Fin (digits n B) → Color) : Raw n B
  | .inl a => if a = 0 then br else 0
  | .inr (b,j) => if b = Sum.inl seed then v j else 0

def rule {n B : ℕ} : RawReg n B → Color → Prop
  | .inl a,c => if a = 0 then c = 0 ∨ c = 1 else c = 0
  | .inr (b,j),c => if b = Sum.inl seed then slotOK j c else c = 0

theorem possibleRule {n B : ℕ} (r : RawReg n B) : ∃ c, rule r c := by
  rcases r with a | ⟨b,j⟩
  · exact ⟨0,by simp [rule]⟩
  · by_cases h : b = Sum.inl seed
    · exact ⟨_,by simpa only [rule,ite_eq_left h] using seedVec_slots (defaultChoice n B) j⟩
    · exact ⟨0,by simp [rule,h]⟩

theorem pattern_ok {n B : ℕ} (br : Color) (hb : br = 0 ∨ br = 1) (t : Fin (choices n B)) :
    ∀ r, rule r (patternState br (seedVec t) r) := by
  rintro (a | ⟨b,j⟩)
  · by_cases he : a = 0 <;> simp [rule,patternState,he,hb]
  · by_cases he : b = Sum.inl seed
    · simpa only [rule,patternState,ite_eq_left he] using seedVec_slots t j
    · simp [rule,patternState,he]

theorem pattern_branch {n B : ℕ} (br : Color) (v : Fin (digits n B) → Color) :
    (readState (patternState br v)).branch = br := rfl

theorem pattern_seed {n B : ℕ} (br : Color) (t : Fin (choices n B)) :
    field (readState (patternState br (seedVec t))) seed = selector n B t := (encode n B).apply_symm_apply _

theorem reconstruct {n B : ℕ} (s : Raw n B) (hs : ∀ r, rule r (s r)) :
    ∃ t : Fin (choices n B), s = patternState (readState s).branch (seedVec t) := by
  let v := (readState s).banks seed
  have hv (j : Fin (digits n B)) : slotOK j (v j) := hs (.inr (Sum.inl seed,j))
  obtain ⟨t,ht⟩ := all_slots v hv
  refine ⟨t,?_⟩
  rw [ht]
  funext r
  rcases r with a | ⟨b,j⟩
  · by_cases he : a = 0
    · subst a; rfl
    · simpa [rule,he,patternState] using hs (.inl a)
  · by_cases he : b = Sum.inl seed
    · subst b; rfl
    · simpa [rule,patternState,he] using hs (.inr (b,j))

noncomputable def regList (n B : ℕ) := List.ofFn (Fintype.equivFin (RawReg n B)).symm

noncomputable def initCode (h n B : ℕ) : List (TritOp (Edges h n) (RawReg n B)) :=
  (regList n B).map (fun r => .test r (rule r) (possibleRule r))

theorem init_spec {h n B : ℕ} (x : Edges h n → Color) (s : Raw n B) :
    TritOp.exec x s (initCode h n B) = s ∧ (TritOp.permits x s (initCode h n B) ↔ ∀ r, rule r (s r)) := by
  have aux (l : List (RawReg n B)) :
      let ops : List (TritOp (Edges h n) (RawReg n B)) := l.map (fun r => .test r (rule r) (possibleRule r))
      TritOp.exec x s ops = s ∧ (TritOp.permits x s ops ↔ ∀ r ∈ l, rule r (s r)) := by
    induction l with
    | nil => simp [TritOp.exec,TritOp.permits]
    | cons r l ih =>
      exact ⟨ih.1,(Iff.rfl.and ih.2).trans (List.forall_mem_cons (p := fun z => rule z (s z))).symm⟩
  refine ⟨(aux _).1,(aux _).2.trans ?_⟩
  have mem (r : RawReg n B) : r ∈ regList n B := List.mem_ofFn.mpr ((Fintype.equivFin (RawReg n B)).symm.surjective r)
  exact ⟨fun hh r => hh r (mem r),fun hh r _ => hh r⟩

noncomputable def program (h n B : ℕ) := initCode h n B ++ (body h n B).code

theorem program_ok {h n B : ℕ} (x : Edges h n → Color) (s : Raw n B) :
    TritOp.permits x s (program h n B) ↔ (∀ r, rule r (s r)) ∧ (body h n B).check x (readState s) := by
  rw [program,TritOp.permits_append,(init_spec x s).1,(init_spec x s).2,(body h n B).lawful]

theorem pattern_unique {n B : ℕ} {a b : Color} {t u : Fin (choices n B)}
    (he : patternState a (seedVec t) = patternState b (seedVec u)) : a = b ∧ t = u := by
  refine ⟨congrFun he (.inl 0),(selector n B).injective ?_⟩
  exact (pattern_seed a t).symm.trans ((congrArg (fun z => field (readState z) seed) he).trans (pattern_seed b u))

theorem program_count {h n B : ℕ} (x : Edges h n → Color) :
    Nat.card {s // TritOp.permits x s (program h n B)} = choices n B + (accepted B x).card := by
  classical
  let model (br : Color) (t : Fin (choices n B)) (hb : br = 0 ∨ br = 1)
      (ha : br = 0 ∨ t ∈ accepted B x) : {s // TritOp.permits x s (program h n B)} :=
    ⟨patternState br (seedVec t),(program_ok _ _).mpr ⟨pattern_ok _ hb _,(body_spec _ _ t (pattern_seed br t)).mpr ha⟩⟩
  let make : Fin (choices n B) ⊕ ↥(accepted B x) → {s // TritOp.permits x s (program h n B)} :=
    Sum.elim (fun t => model 0 t (Or.inl rfl) (Or.inl rfl)) (fun t => model 1 t.val (Or.inr rfl) (Or.inr t.property))
  have inj : Function.Injective make := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (pattern_unique (a := 0) (b := 0) (t := a) (u := b) (congrArg Subtype.val he)).2
    · exact False.elim (zero_ne_one (pattern_unique (a := 0) (b := 1) (t := a) (u := b.val) (congrArg Subtype.val he)).1)
    · exact False.elim (one_ne_zero (pattern_unique (a := 1) (b := 0) (t := a.val) (u := b) (congrArg Subtype.val he)).1)
    · exact congrArg Sum.inr (Subtype.ext (pattern_unique (a := 1) (b := 1) (t := a.val) (u := b.val) (congrArg Subtype.val he)).2)
  have sur : Function.Surjective make := by
    rintro ⟨s,hs⟩
    obtain ⟨hu,hc⟩ := (program_ok _ _).mp hs
    obtain ⟨t,ht⟩ := reconstruct s hu
    have hb : (readState s).branch = 0 ∨ (readState s).branch = 1 := hu (.inl 0)
    rcases hb with hz | ho
    · rw [hz] at ht
      exact ⟨Sum.inl t,Subtype.ext ht.symm⟩
    · rw [ho] at ht
      rw [ht] at hc
      have ok := (body_spec _ _ t (pattern_seed 1 t)).mp hc
      have mem : t ∈ accepted B x := ok.resolve_left (by rw [pattern_branch]; exact one_ne_zero)
      exact ⟨Sum.inr ⟨t,mem⟩,Subtype.ext ht.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective make ⟨inj,sur⟩)]
  simp

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

theorem loop_length {E V : Type} [DecidableEq V] {w k : ℕ} (f : Fin k → Macro E V w) :
    (Macro.loop f).code.length = ∑ i, (f i).code.length := by
  induction k with
  | zero => simp [Macro.loop,Macro.blocks,Macro.nop]
  | succ k ih =>
    rw [Macro.loop,List.ofFn_succ,Fin.sum_univ_succ]
    change ((f 0).code ++ (Macro.loop (fun i : Fin k => f i.succ)).code).length = _
    rw [List.length_append,ih]

theorem loop_cost {E V : Type} [DecidableEq V] {w k : ℕ} (f : Fin k → Macro E V w) (a : ℕ)
    (bound : ∀ i, (f i).code.length ≤ a) : (Macro.loop f).code.length ≤ k*a := by
  rw [loop_length]
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bound i)

theorem group_length {h n B : ℕ} (row : RowKind h) (g : ℕ) :
    (group (n := n) (B := B) row g).code.length ≤ 12*(digits n B*digits n B) := by
  let w := digits n B
  have hw : 0 < w := by unfold w digits; omega
  have loader : (loadGroup (n := n) (B := B) row g).code.length ≤ w*3 := by
    apply loop_cost
    intro b
    cases termAt n row (g*w+b.val) <;> cases vert row <;> first | exact (by decide : 1 ≤ 3) | exact le_rfl
  have a := Macro.mul_length (E := Edges h n) (w := digits n B) (scratch (n := n) (B := B)) coeff weight
  have b := Macro.mul_length (E := Edges h n) (w := digits n B) (weight (n := n) (B := B)) weight seed
  simp only [group,Macro.blocks,Macro.seq,Macro.nop,List.length_append,List.length_nil,Nat.add_zero]
  have addSize : (Macro.add (E := Edges h n) (w := digits n B) (acc (n := n) (B := B)) acc scratch).code.length = w :=
    List.length_ofFn
  rw [addSize]
  change _ ≤ 12*(w*w)
  change _ ≤ 2*w*w+2*w at a b
  nlinarith only [a,b,loader,Nat.mul_le_mul_left w hw]

theorem finish_length {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) :
    (finish row r).code.length ≤ 3*digits n B := by
  have cc : (Macro.checkBank (E := Edges h n) (w := digits n B) (.inl r) acc).code.length ≤ digits n B*2 :=
    loop_cost _ 2 (fun _ => le_rfl)
  rcases row with i | i
  · by_cases hi : i.val = 0
    · simp [finish,hi,Macro.seq,Macro.nop,Macro.copy,Registers.copy,Registers.bulk]
      omega
    · simp only [finish,ite_eq_right hi,Macro.seq,List.length_append]
      have hc : (Macro.copy (E := Edges h n) (w := digits n B) (.inl r) acc).code.length = digits n B := List.length_ofFn
      omega
  · change (List.ofFn _).length ≤ _
    rw [List.length_ofFn]
    omega

theorem strip_length {h n B : ℕ} (row : RowKind h) (r : ChunkId n B) :
    (strip row r).code.length ≤ 5*digits n B+groupsIn n B r.val*(12*(digits n B*digits n B)) := by
  have hh := loop_cost (fun k : Fin (groupsIn n B r.val) => group (n := n) (B := B) row (r.val*length n B+k.val))
    _ (fun k => group_length row _)
  have ff := finish_length row r
  simp only [strip,Macro.blocks,Macro.seq,Macro.nop,List.length_append,List.length_nil,Nat.add_zero]
  have a : (Macro.set (E := Edges h n) (w := digits n B) (acc (n := n) (B := B)) 0).code.length = digits n B := List.length_ofFn
  have b : (Macro.set (E := Edges h n) (weight (n := n) (B := B)) ((encode n B).symm 1)).code.length = digits n B := List.length_ofFn
  rw [a,b]
  omega

theorem sweep_length {h n B : ℕ} (hn : 0 < n) (hB : 6 ≤ B) (row : RowKind h) :
    (sweep (n := n) (B := B) row).code.length ≤ 35*(n+1)*(1+Nat.log 3 (n+1)) := by
  let w := digits n B
  let g := groupCount n B
  have strips : stripCount n B ≤ g := by rw [stripCount_eq]; exact Nat.succ_le_succ (Nat.div_le_self _ _)
  have ww : w ≤ w*w := by exact Nat.le_mul_of_pos_right _ (by unfold w digits; omega)
  have ss := Nat.mul_le_mul strips ww
  have gc := real_groups_cost hn hB
  change g*(w*w) ≤ 2*n*(1+Nat.log 3 (n+1)) at gc
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (ChunkId n B))) (fun j _ => strip_length row j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,total_groups] at hh
  have pre : ((row.elim (fun _ => Macro.nop) (fun i => Macro.startVertical (.inr (i,0))) : Block h n B)).code.length ≤ 1 := by
    cases row <;> first | exact le_rfl | exact Nat.zero_le _
  rw [sweep,Macro.seq,List.length_append,loop_length]
  change _ ≤ stripCount n B*(5*w)+g*(12*(w*w)) at hh
  nlinarith only [hh,pre,gc,ss,Nat.zero_le (Nat.log 3 (n+1))]

theorem raw_size {n B : ℕ} (hn : 0 < n) (hB : 6 ≤ B) :
    Fintype.card (RawReg n B) ≤ 90*widthBound n B := by
  have hh := count_width hn hB
  have hw := (scale_spec hn hB).2.2.2.2
  change stripCount n B * digits n B ≤ 74*widthBound n B at hh
  have hw' : digits n B ≤ widthBound n B := hw.trans (Nat.le_add_right _ _)
  have hp : 1 ≤ widthBound n B := (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)
  simp only [RawReg,Reg,Registers.MachineRegs,Registers,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool]
  change 3+(stripCount n B+5+2)*digits n B ≤ _
  nlinarith only [hh,hw',hp]

theorem program_bounds {h n B : ℕ} (hn : 0 < n) (hB : 6 ≤ B) :
    0 < (program h n B).length ∧ (program h n B).length ≤ 300*areaBound h n := by
  let a := 35*(n+1)*(1+Nat.log 3 (n+1))
  have sweepCost (row : RowKind h) : (sweep (n := n) (B := B) row).code.length ≤ a := sweep_length hn hB row
  have rest := loop_cost (fun i : Fin h => (sweep (.inr i) : Block h n B).seq (sweep (.inl i.succ)))
    (a+a) (fun i => by rw [Macro.seq,List.length_append]; exact Nat.add_le_add (sweepCost _) (sweepCost _))
  have top := sweepCost (.inl 0)
  have ini : (initCode h n B).length = Fintype.card (RawReg n B) := by simp [initCode,regList]
  have pos : 0 < Fintype.card (RawReg n B) := Fintype.card_pos
  have hw := (raw_size hn hB).trans (Nat.mul_le_mul_left 90 (width_le_area h n B))
  rw [program,List.length_append,ini]
  change 0 < _ + ((sweep (.inl 0) : Block h n B).code ++ (Macro.loop (fun i : Fin h => (sweep (.inr i) : Block h n B).seq (sweep (.inl i.succ)))).code).length ∧ _
  let rem := Macro.loop (fun i : Fin h => (sweep (.inr i) : Block h n B).seq (sweep (.inl i.succ)))
  change 0 < Fintype.card (RawReg n B) + ((sweep (.inl 0) : Block h n B).code ++ rem.code).length ∧ Fintype.card (RawReg n B) + ((sweep (.inl 0) : Block h n B).code ++ rem.code).length ≤ _
  rw [List.length_append]
  change rem.code.length ≤ _ at rest
  constructor
  · omega
  · have aa : (1+2*h)*a ≤ 210*areaBound h n := by unfold a areaBound; ring_nf; omega
    nlinarith only [top,rest,aa,hw]

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

def span (a b : ℕ) := List.range' a (b-a)

theorem span_join {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    span a b ++ span b c = span a c := by
  have he : a+(b-a) = b := by omega
  unfold span
  nth_rw 2 [← he]
  rw [List.range'_append_1]
  congr 1
  omega

def trace {h n V w} [DecidableEq V] (m : Macro (Edges h n) V w) :=
  (m.code.filterMap TritOp.signal).map edgeKey

theorem trace_seq {h n V w} [DecidableEq V] (a b : Macro (Edges h n) V w) :
    trace (a.seq b) = trace a ++ trace b := by simp [trace,Macro.seq]

theorem trace_loop {h n V w k} [DecidableEq V] (steps : Fin k → Macro (Edges h n) V w)
    (p : ℕ → ℕ) (hp : Monotone p) (hs : ∀ j : Fin k, trace (steps j) = span (p j.val) (p (j.val+1))) :
    trace (Macro.loop steps) = span (p 0) (p k) := by
  induction k generalizing p with
  | zero => simp [Macro.loop,Macro.blocks,Macro.nop,trace,span]
  | succ k ih =>
    rw [Macro.loop,List.ofFn_succ]
    change trace ((steps 0).seq (Macro.loop fun i : Fin k => steps i.succ)) = _
    rw [trace_seq,hs 0,ih _ (fun j => p (j+1)) (hp.comp (fun _ _ h => Nat.add_le_add_right h 1)) (fun j => hs j.succ)]
    exact span_join (hp (Nat.zero_le 1)) (hp (by omega : 1 ≤ k+1))

theorem trace_bulk {h n A V w} (out : V) (args : Fin w → Fin 4 → Registers A V w)
    (f : Fin w → (Fin 4 → Color) → Color) :
    (Registers.bulk (E := Edges h n) out args f).filterMap TritOp.signal = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro op hop
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hop
  rfl

theorem trace_check {h n V w} [DecidableEq V] (a b : V) :
    trace (Macro.checkBank (E := Edges h n) (w := w) a b) = [] :=
  trace_loop _ (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => rfl)

theorem trace_finish {h n B} (row : RowKind h) (r : ChunkId n B) : trace (finish row r) = [] := by
  rcases row with i | i
  · by_cases hi : i.val = 0
    · simp only [finish,ite_eq_left hi,trace_seq]
      change [] ++ ((Registers.bulk _ _ _).filterMap TritOp.signal).map edgeKey = []
      rw [trace_bulk]; rfl
    · simp only [finish,ite_eq_right hi,trace_seq,trace_check,List.nil_append]
      change ((Registers.bulk _ _ _).filterMap TritOp.signal).map edgeKey = []
      rw [trace_bulk]; rfl
  · change ((Registers.bulk _ _ _).filterMap TritOp.signal).map edgeKey = []
    rw [trace_bulk]; rfl

def offset {h : ℕ} (n : ℕ) : RowKind h → ℕ := Sum.elim
  (fun i => i.val*(2*n+1)) (fun i => i.val*(2*n+1)+n+1)

def point {h : ℕ} (n : ℕ) (row : RowKind h) (j : ℕ) := offset n row + min j n

theorem point_mono {h n} (row : RowKind h) : Monotone (point n row) :=
  fun _ _ he => Nat.add_le_add_left (min_le_min_right _ he) _

theorem trace_digit {h n B} (row : RowKind h) (j : ℕ) (b : Fin (digits n B)) :
    trace (Macro.digit (coeff (n := n) (B := B)) b (vert row) (termAt n row j)) =
      span (point n row j) (point n row (j+1)) := by
  by_cases hj : j < n
  · have he : (j+1) ≤ n := by omega
    have hl : point n row (j+1)-point n row j = 1 := by unfold point; omega
    simp only [span,hl,List.range'_succ,List.range'_zero]
    rw [termAt,dite_eq_left hj]
    rcases row with i | i
    · change [i.val*(2*n+1)+j] = [_]
      simp [point,offset,min_eq_left hj.le]
    · change [i.val*(2*n+1)+n+(j+1)] = [_]
      simp [point,offset,min_eq_left hj.le,Nat.add_assoc,Nat.add_comm 1]
  · have he : point n row (j+1) = point n row j := by unfold point; omega
    rw [he]
    rw [termAt,dite_eq_right hj]
    cases vert row <;> simp [span,trace,Macro.digit,TritOp.put,TritOp.signal]

theorem trace_group {h n B} (row : RowKind h) (g : ℕ) :
    trace (group (n := n) (B := B) row g) =
      span (point n row (g*digits n B)) (point n row ((g+1)*digits n B)) := by
  let w := digits n B
  have lo := trace_loop (fun b : Fin w => Macro.digit (coeff (n := n) (B := B)) b (vert row) (termAt n row (g*w+b.val)))
    (fun b => point n row (g*w+b)) ((point_mono row).comp (fun _ _ hh => Nat.add_le_add_left hh _))
    (fun b => trace_digit row (g*w+b.val) b)
  have endp : (g+1)*w = g*w+w := by ring
  change trace ((loadGroup row g : Block h n B).seq _) = _
  simp only [trace_seq,Macro.blocks]
  have noneMul (a b c : Label n B) : trace (Macro.mul (E := Edges h n) a b c w) = [] := by
    unfold trace; rw [Macro.mul_signals]; rfl
  have noneAdd : trace (Macro.add (E := Edges h n) (w := w) (acc (n := n) (B := B)) acc scratch) = [] := by
    unfold trace; rw [show (Macro.add (E := Edges h n) (w := w) (acc (n := n) (B := B)) acc scratch).code = Registers.bulk _ _ _ from rfl,trace_bulk]; rfl
  change trace (loadGroup row g : Block h n B) ++ (trace (Macro.mul scratch coeff weight w) ++ (trace (Macro.add acc acc scratch : Block h n B) ++ (trace (Macro.mul weight weight seed w : Block h n B) ++ []))) = _
  rw [noneMul,noneAdd,noneMul]
  change trace (loadGroup row g : Block h n B) ++ ([] ++ ([] ++ ([] ++ []))) = span (point n row (g*w)) (point n row ((g+1)*w))
  rw [List.nil_append,List.nil_append,List.nil_append,List.append_nil,endp]
  exact lo

theorem clamp_end (n B r : ℕ) :
    min ((r*length n B+groupsIn n B r)*digits n B) n = min (((r+1)*length n B)*digits n B) n := by
  have wpos : 0 < digits n B := by unfold digits; omega
  have bound : n < groupCount n B * digits n B := (Nat.div_lt_iff_lt_mul wpos).mp (Nat.lt_succ_self _)
  unfold groupsIn
  by_cases eq : length n B ≤ groupCount n B - r*length n B
  · rw [min_eq_left eq,Nat.add_mul r 1,Nat.one_mul]
  · rw [min_eq_right (by omega : groupCount n B - r*length n B ≤ length n B)]
    have hle : groupCount n B ≤ r*length n B + (groupCount n B-r*length n B) := by omega
    have hle' : groupCount n B ≤ (r+1)*length n B := by rw [Nat.add_mul,Nat.one_mul]; omega
    rw [min_eq_right (by exact bound.le.trans (Nat.mul_le_mul_right _ hle)),min_eq_right (by exact bound.le.trans (Nat.mul_le_mul_right _ hle'))]

theorem trace_strip {h n B} (row : RowKind h) (r : ChunkId n B) :
    trace (strip row r) = span (point n row (r.val*length n B*digits n B)) (point n row ((r.val+1)*length n B*digits n B)) := by
  let a := r.val*length n B
  let w := digits n B
  have hh := trace_loop (fun k : Fin (groupsIn n B r.val) => group (n := n) (B := B) row (a+k.val))
    (fun k => point n row ((a+k)*w)) ((point_mono row).comp (fun _ _ he => Nat.mul_le_mul_right w (Nat.add_le_add_left he a)))
    (fun k => trace_group row (a+k.val))
  have blank (v : Label n B) (c : Fin w → Color) : trace (Macro.set (E := Edges h n) v c) = [] := by
    change ((Registers.bulk _ _ _).filterMap TritOp.signal).map edgeKey = []
    rw [trace_bulk]; rfl
  simp only [strip,Macro.blocks,trace_seq,blank,trace_finish,List.nil_append]
  change trace (groupsBlock row r) ++ [] = _
  rw [List.append_nil]
  have e : point n row ((a+groupsIn n B r.val)*w) = point n row ((r.val+1)*length n B*w) := congrArg (offset n row + ·) (clamp_end n B r.val)
  exact hh.trans (by rw [e,Nat.add_zero])

theorem trace_sweep {h n B} (row : RowKind h) :
    trace (sweep (n := n) (B := B) row) = span (row.elim (fun i => i.val*(2*n+1)) (fun i => i.val*(2*n+1)+n)) (offset n row+n) := by
  let k := length n B
  let w := digits n B
  have ww : 0 < w := by unfold w digits; omega
  have kk : 0 < k := Nat.zero_lt_succ _
  have hn : n < stripCount n B*k*w := by
    rw [Nat.mul_assoc]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos kk ww)).mp (by unfold stripCount k w; omega)
  have hh := trace_loop (fun r : ChunkId n B => strip row r)
    (fun r => point n row (r*k*w)) ((point_mono row).comp (fun _ _ he => Nat.mul_le_mul_right w (Nat.mul_le_mul_right k he)))
    (trace_strip row)
  have hend : point n row (stripCount n B*k*w) = offset n row+n := by simp [point,min_eq_right hn.le]
  have hstart : point n row (0*k*w) = offset n row := by simp [point]
  rw [hend,hstart] at hh
  rw [sweep,trace_seq,hh]
  rcases row with i | i
  · exact List.nil_append _
  · let a := i.val*(2*n+1)+n
    change [a] ++ span (a+1) _ = span a _
    have e : [a] = span a (a+1) := by simp [span]
    rw [e]
    exact span_join (by omega) (Nat.le_add_right _ _)

end GridMachine

end PEqualNP.Outside.L_pcx_692

namespace PEqualNP.Outside.L_pcx_692

namespace GridMachine

theorem program_trace (h n B : ℕ) :
    (((program h n B).filterMap TritOp.signal).map edgeKey) = List.range (h*(2*n+1)+n) := by
  let stride := 2*n+1
  let p (k : ℕ) := k*stride+n
  have hm : Monotone p := fun i j hij => Nat.add_le_add_right (Nat.mul_le_mul_right _ hij) _
  have one (i : Fin h) : trace (Macro.seq (sweep (.inr i) : Block h n B) (sweep (.inl i.succ))) =
      span (p i.val) (p (i.val+1)) := by
    rw [trace_seq,trace_sweep,trace_sweep]
    change span (p i.val) ((i.val*stride+n+1)+n) ++ span ((i.val+1)*stride) (p (i.val+1)) = _
    have he : (i.val*stride+n+1)+n = (i.val+1)*stride := by unfold stride; ring
    rw [he]
    apply span_join
    · unfold p stride
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · exact Nat.le_add_right _ _
  have hh := trace_loop _ p hm one
  have top := @trace_sweep h n B (.inl 0)
  have ni : (initCode h n B).filterMap TritOp.signal = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro o ho
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ho
    rfl
  simp only [program,List.filterMap_append,ni,List.nil_append]
  change trace (body h n B) = _
  rw [body,trace_seq,hh,top]
  change span (0*stride) (0*stride+n) ++ span (0*stride+n) (p h) = _
  rw [span_join (Nat.le_add_right _ _) (hm (Nat.zero_le h))]
  simp [span,p,stride,List.range_eq_range']

theorem sorted_reads {h n R} (p : List (TritOp (Edges h n) R))
    (hh : ((p.filterMap TritOp.signal).map edgeKey).Pairwise (· < ·)) {i j : Fin p.length}
    {a b : Edges h n} (hi : (p.get i).signal = some a) (hj : (p.get j).signal = some b)
    (hij : i < j) : edgeKey a < edgeKey b := by
  induction p with
  | nil => exact i.elim0
  | cons op rest ih =>
    have sorted : ((rest.filterMap TritOp.signal).map edgeKey).Pairwise (· < ·) := by
      cases he : op.signal with
      | none => simpa only [List.filterMap_cons_none he] using hh
      | some e => exact List.pairwise_cons.mp (by simpa only [List.filterMap_cons_some he,List.map_cons] using hh) |>.2
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        change op.signal = some a at hi
        have hhead := List.pairwise_cons.mp (by simpa only [List.filterMap_cons_some hi,List.map_cons] using hh)
        apply hhead.1
        exact List.mem_map.mpr ⟨b,List.mem_filterMap.mpr ⟨rest.get j,List.get_mem _ _,hj⟩,rfl⟩
      | succ i => exact ih sorted hi hj (Fin.succ_lt_succ_iff.mp hij)

theorem markers (h n B : ℕ) :
    ∃ mark : Edges h n → Fin (program h n B).length, Function.Injective mark ∧
      (∀ i j, edgeKey i < edgeKey j → mark i < mark j) ∧
      ∀ e t, ((program h n B).get t).signal = some e ↔ t = mark e := by
  classical
  let p := program h n B
  have he := program_trace h n B
  have so : ((p.filterMap TritOp.signal).map edgeKey).Pairwise (· < ·) := he ▸ List.pairwise_lt_range
  have existsHit (e : Edges h n) : ∃ t : Fin p.length, (p.get t).signal = some e := by
    have bound : edgeKey e < h*(2*n+1)+n := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · have hi : i.val ≤ h := by omega
        have hh := Nat.mul_le_mul_right (2*n+1) hi
        change i.val*(2*n+1)+j.val < _
        omega
      · have hh := Nat.mul_le_mul_right (2*n+1) (show i.val+1 ≤ h from i.isLt)
        rw [Nat.add_mul,Nat.one_mul] at hh
        change i.val*(2*n+1)+n+j.val < _
        omega
    have mem : edgeKey e ∈ ((p.filterMap TritOp.signal).map edgeKey) := he ▸ List.mem_range.mpr bound
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp mem
    obtain rfl : u = e := edgeKey_injective eu
    obtain ⟨op,hop,hs⟩ := List.mem_filterMap.mp hu
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hop
    exact ⟨j,hs⟩
  choose mark good using existsHit
  have inj : Function.Injective mark := by
    intro i j eq
    have rr := good i
    rw [eq,good j] at rr
    exact (Option.some.inj rr).symm
  refine ⟨mark,inj,?_,?_⟩
  · intro i j hk
    rcases lt_trichotomy (mark i) (mark j) with yes | eq | rev
    · exact yes
    · exact (Nat.ne_of_lt hk (congrArg edgeKey (inj eq))).elim
    · exact (Nat.lt_asymm hk (sorted_reads p so (good j) (good i) rev)).elim
  · intro e t
    constructor
    · intro read
      rcases lt_trichotomy t (mark e) with lt | eq | gt
      · exact (Nat.lt_irrefl _ (sorted_reads p so read (good e) lt)).elim
      · exact eq
      · exact (Nat.lt_irrefl _ (sorted_reads p so (good e) read gt)).elim
    · rintro rfl; exact good e

theorem realized (h n B : ℕ) (hn : 0 < n) (hB : 6 ≤ B) : Nonempty (Scan h n B (200000+12*300)) := by
  obtain ⟨mark,inj,ord,hit⟩ := markers h n B
  obtain ⟨pos,cost⟩ := program_bounds (h := h) hn hB
  apply scan_of_program (program h n B) pos cost _ mark inj ord hit program_count
  exact (raw_size hn hB).trans (Nat.mul_le_mul_right _ (by decide : 90 ≤ 300))

end GridMachine

end PEqualNP.Outside.L_pcx_692

theorem PEqualNP.Outside.L_pcx_692 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ h n B : ℕ, 0 < n → n ≤ h → 6 ≤ B →
  let E := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))
  let key : E → ℕ := Sum.elim
    (fun z => z.1.val*(2*n+1)+z.2.val)
    (fun z => z.1.val*(2*n+1)+n+z.2.val)
  let flat := fun x : E → ZMod 3 => ∀ (i : Fin h) (j : Fin n),
    x (Sum.inl (i.castSucc,j)) + x (Sum.inr (i,j.succ)) =
      x (Sum.inl (i.succ,j)) + x (Sum.inr (i,j.castSucc))
  ∃ (a m D : ℕ) (G : SimpleGraph (E ⊕ Fin a))
      (bag : Fin m → Finset (E ⊕ Fin a)) (mark : E → Fin m),
    0 < D ∧ D ≤ B ∧ D ≤ 6*n ∧
    (∀ v, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ C) ∧
    (h+1)*n+h*(n+1)+a+G.edgeFinset.card+m ≤ C*(h+1)*(n+1)*(1+Nat.log 3 (n+1)) ∧
    (∀ j, (bag j).card ≤ C*(1+Nat.log 3 (n+1)+n/B)) ∧
    (∀ v, ∃ j, v ∈ bag j) ∧
    (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
    (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
    Function.Injective mark ∧ (∀ i j, key i < key j → mark i < mark j) ∧
    (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
    ∀ x : E → ZMod 3,
      let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
      (flat x → F = 2*D) ∧ (¬ flat x → D ≤ F ∧ 4*F ≤ 5*D)) := by
  exact PEqualNP.Outside.L_pcx_692.uniform_of_scan (J := 200000+12*300) (by decide)
    (fun h n B hn _ hB => PEqualNP.Outside.L_pcx_692.GridMachine.realized h n B hn hB)
