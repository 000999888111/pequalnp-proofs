import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Perm

namespace PEqualNP.Outside.L_pcx_575.Aux

def Part (m c r : Nat) : Prop :=
  ∃ F : Fin r → Finset (Finset (Fin m)),
    (∀ X : Finset (Fin m), (c = 2 ∨ X.card % 2 = c) ↔ ∃ i, X ∈ F i) ∧
    (∀ i j X, X ∈ F i → X ∈ F j → i = j) ∧
    ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i,
      X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i

def split {m n : Nat} (X : Finset (Fin (m+n))) : Finset (Fin m ⊕ Fin n) :=
  X.map finSumFinEquiv.symm.toEmbedding

theorem split_inter {m n} (X Y : Finset (Fin (m+n))) :
    split (X ∩ Y) = (split X : Finset (Fin m ⊕ Fin n)) ∩ split Y := by
  simp [split, Finset.map_inter]

theorem split_union {m n} (X Y : Finset (Fin (m+n))) :
    split (X ∪ Y) = (split X : Finset (Fin m ⊕ Fin n)) ∪ split Y := by
  simp [split, Finset.map_union]

theorem part_mul {m n r s} (hm : Part m 2 r) (hn : Part n 2 s) :
    Part (m+n) 2 (r*s) := by
  classical
  obtain ⟨F,hF,uF,cF⟩ := hm
  obtain ⟨G,hG,uG,cG⟩ := hn
  let H := fun (k : Fin (r*s)) =>
    Finset.univ.filter (fun X : Finset (Fin (m+n)) =>
      (split X).toLeft ∈ F (finProdFinEquiv.symm k).1 ∧
      (split X).toRight ∈ G (finProdFinEquiv.symm k).2)
  have memH (k) (X) : X ∈ H k ↔ (split X).toLeft ∈ F (finProdFinEquiv.symm k).1 ∧
      (split X).toRight ∈ G (finProdFinEquiv.symm k).2 := by simp [H]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro X
    obtain ⟨i,hi⟩ := (hF (split X).toLeft).mp (Or.inl rfl)
    obtain ⟨j,hj⟩ := (hG (split X).toRight).mp (Or.inl rfl)
    exact ⟨fun _ => ⟨finProdFinEquiv (i,j),(memH _ _).mpr (by simpa using And.intro hi hj)⟩, fun _ => Or.inl rfl⟩
  · intro i j X hi hj
    obtain ⟨ui,vi⟩ := (memH _ _).mp hi
    obtain ⟨uj,vj⟩ := (memH _ _).mp hj
    exact finProdFinEquiv.symm.injective (Prod.ext (uF _ _ _ ui uj) (uG _ _ _ vi vj))
  · intro k X hx Y hy
    obtain ⟨xl,xr⟩ := (memH _ _).mp hx
    obtain ⟨yl,yr⟩ := (memH _ _).mp hy
    obtain ⟨pl,il,ul⟩ := cF _ _ xl _ yl
    obtain ⟨pr,ir,ur⟩ := cG _ _ xr _ yr
    have card (Z : Finset (Fin (m+n))) :
        (split Z : Finset (Fin m ⊕ Fin n)).toLeft.card + (split Z).toRight.card = Z.card := by
      rw [Finset.card_toLeft_add_card_toRight]
      simp [split]
    refine ⟨?_, (memH _ _).mpr ?_, (memH _ _).mpr ?_⟩
    · rw [← card X, ← card Y, Nat.add_mod, pl, pr, ← Nat.add_mod]
    · simpa only [split_inter, Finset.toLeft_inter, Finset.toRight_inter] using And.intro il ir
    · simpa only [split_union, Finset.toLeft_union, Finset.toRight_union] using And.intro ul ur

theorem part_pos {m r} (h : Part m 2 r) : 0 < r := by
  obtain ⟨F,hF,_⟩ := h
  obtain ⟨i,_⟩ := (hF ∅).mp (Or.inl rfl)
  exact Nat.zero_lt_of_lt i.isLt

theorem part_singleton (m : Nat) : Part m 2 (2^m) := by
  classical
  let e : Finset (Fin m) ≃ Fin (2^m) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => {e.symm i}, ?_, ?_, ?_⟩
  · intro X
    exact ⟨fun _ => ⟨e X, by simp⟩, fun _ => Or.inl rfl⟩
  · intro i j X hi hj
    apply e.symm.injective
    exact (Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)
  · intro i X hx Y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    simp

theorem part_parity {m r} (h : Part m 2 r) (c : Nat) (hc : c < 2) : Part m c r := by
  classical
  obtain ⟨F,hF,uF,cF⟩ := h
  refine ⟨fun i => (F i).filter (fun X => X.card % 2 = c), ?_, ?_, ?_⟩
  · intro X
    obtain ⟨i,hi⟩ := (hF X).mp (Or.inl rfl)
    constructor
    · intro hx
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩⟩
    · rintro ⟨j,hj⟩
      exact Or.inr (Finset.mem_filter.mp hj).2
  · intro i j X hi hj
    exact uF _ _ _ (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  · intro i X hx Y hy
    obtain ⟨hx,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,py⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxy,hi,hu⟩ := cF i X hx Y hy
    exact ⟨hxy, Finset.mem_filter.mpr ⟨hi, ((cF i _ hi X hx).1).trans px⟩,
      Finset.mem_filter.mpr ⟨hu, ((cF i _ hu X hx).1).trans px⟩⟩

theorem part_blocks {m r} (h : Part m 2 r) (k : Nat) : Part (k*m) 2 (r^k) := by
  induction k with
  | zero => simpa using part_singleton 0
  | succ k ih => simpa [Nat.succ_mul, pow_succ] using part_mul ih h

def Roots : Set ℝ := {z | ∃ m r : Nat, 0 < m ∧ Part m 2 r ∧ z = (r : ℝ) ^ (1/(m : ℝ))}
noncomputable def rate : ℝ := sInf Roots

theorem two_mem_roots : (2 : ℝ) ∈ Roots := by
  exact ⟨1,2,by decide,by simpa using part_singleton 1,by norm_num⟩

theorem root_ge_one {z} (hz : z ∈ Roots) : 1 ≤ z := by
  obtain ⟨m,r,hm,hr,rfl⟩ := hz
  have h : (1 : ℝ) ≤ r := by exact_mod_cast part_pos hr
  exact Real.one_le_rpow h (by positivity)

theorem rate_bounds : 1 ≤ rate ∧ rate ≤ 2 :=
  ⟨le_csInf ⟨2,two_mem_roots⟩ (fun _ h => root_ge_one h),
    csInf_le ⟨1,fun _ h => root_ge_one h⟩ two_mem_roots⟩

theorem near_rate {ε : ℝ} (he : 0 < ε) :
    ∃ m r : Nat, 0 < m ∧ Part m 2 r ∧ (r : ℝ) ^ (1/(m : ℝ)) < rate + ε := by
  obtain ⟨z,hz,hlt⟩ := exists_lt_of_csInf_lt (s := Roots) ⟨2,two_mem_roots⟩
    (show sInf Roots < rate + ε by unfold rate; linarith)
  obtain ⟨m,r,hm,hr,rfl⟩ := hz
  exact ⟨m,r,hm,hr,hlt⟩

theorem base_power {m r : Nat} (hm : 0 < m) (hr : Part m 2 r) :
    rate ^ m ≤ (r : ℝ) := by
  have z : (r : ℝ)^(1/(m : ℝ)) ∈ Roots := ⟨m,r,hm,hr,rfl⟩
  have hz : rate ≤ (r : ℝ)^(1/(m : ℝ)) := csInf_le ⟨1,fun _ h => root_ge_one h⟩ z
  have hpos : 0 ≤ rate := by linarith [rate_bounds.1]
  have h := pow_le_pow_left₀ hpos hz m
  have e : 1/(m : ℝ)*(m : ℝ) = 1 := by field_simp
  simpa only [← Real.rpow_natCast ((r : ℝ) ^ (1/(m : ℝ))), ← Real.rpow_mul (Nat.cast_nonneg r), e, Real.rpow_one] using h

theorem uniform_parts {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : Nat, ∃ s : Nat, Part n 2 s ∧ (s : ℝ) ≤ K*(rate+ε)^n := by
  obtain ⟨m,r,hm,hr,hu⟩ := near_rate he
  let b := rate+ε
  have hb : 1 ≤ b := by dsimp [b]; linarith [rate_bounds.1]
  have h0 : 0 ≤ b := by linarith
  have e : 1/(m : ℝ)*(m : ℝ) = 1 := by field_simp
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg r) _) hu.le m
  have hpow : (r : ℝ) ≤ b^m := by
    simpa only [← Real.rpow_natCast ((r : ℝ) ^ (1/(m : ℝ))), ← Real.rpow_mul (Nat.cast_nonneg r), e, Real.rpow_one] using hp
  refine ⟨(2 : ℝ)^m, one_le_pow₀ (by norm_num), ?_⟩
  intro n
  have eqn : n / m * m + n % m = n := by
    simpa only [Nat.mul_comm (n/m) m] using (Nat.mod_add_div n m |> Eq.trans (Nat.add_comm _ _))
  have hrem : n % m ≤ m := (Nat.mod_lt n hm).le
  have hh := part_mul (part_blocks hr (n/m)) (part_singleton (n % m))
  rw [eqn] at hh
  refine ⟨r^(n/m)*2^(n % m), hh, ?_⟩
  push_cast
  change (r : ℝ)^(n/m)*2^(n % m) ≤ 2^m*b^n
  rw [mul_comm (2^m)]
  apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) hrem) (by positivity) (pow_nonneg h0 _)
  calc (r : ℝ)^(n/m) ≤ (b^m)^(n/m) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpow _
       _ = b^(n/m*m) := by rw [← pow_mul, Nat.mul_comm]
       _ ≤ b^n := pow_le_pow_right₀ hb (by omega)

def extra (b : Fin 2) : Finset (Fin 1) := if b = 0 then ∅ else Finset.univ

def lift {m : Nat} (b : Fin 2) (X : Finset (Fin m)) : Finset (Fin (m+1)) :=
  (X.disjSum (extra b)).map finSumFinEquiv.toEmbedding

theorem lift_card {m} (b : Fin 2) (X : Finset (Fin m)) :
    (lift b X).card = X.card + b.val := by
  fin_cases b <;> simp [lift, extra, Finset.card_disjSum]

theorem lift_inter {m} (b : Fin 2) (X Y : Finset (Fin m)) :
    lift b (X ∩ Y) = lift b X ∩ lift b Y := by
  unfold lift
  rw [← Finset.map_inter]
  congr 1
  ext (t | t) <;> simp

theorem lift_union {m} (b : Fin 2) (X Y : Finset (Fin m)) :
    lift b (X ∪ Y) = lift b X ∪ lift b Y := by
  unfold lift
  rw [← Finset.map_union]
  congr 1
  ext (t | t) <;> simp

theorem from_parity {m c r : Nat} (hc : c < 2) (h : Part (m+1) c r) :
    Part m 2 (r*2) := by
  classical
  obtain ⟨F,hF,uF,cF⟩ := h
  let H := fun k : Fin (r*2) => Finset.univ.filter (fun X : Finset (Fin m) =>
    lift (finProdFinEquiv.symm k).2 X ∈ F (finProdFinEquiv.symm k).1)
  have memH k X : X ∈ H k ↔ lift (finProdFinEquiv.symm k).2 X ∈ F (finProdFinEquiv.symm k).1 := by simp [H]
  have par {b : Fin 2} {i X} (hX : lift b X ∈ F i) : (X.card+b.val) % 2 = c := by
    have h' := (hF _).mpr ⟨i,hX⟩
    rw [lift_card] at h'
    omega
  refine ⟨H,?_,?_,?_⟩
  · intro X
    let b : Fin 2 := ⟨(c+X.card) % 2, Nat.mod_lt _ (by decide)⟩
    have p : (lift b X).card % 2 = c := by rw [lift_card]; dsimp [b]; omega
    obtain ⟨i,hi⟩ := (hF _).mp (Or.inr p)
    exact ⟨fun _ => ⟨finProdFinEquiv (i,b),(memH _ _).mpr (by simpa using hi)⟩,fun _ => Or.inl rfl⟩
  · intro i j X xi xj
    have hi := (memH _ _).mp xi
    have hj := (memH _ _).mp xj
    have pi := par hi
    have pj := par hj
    have eb : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := by
      apply Fin.ext
      have a := (finProdFinEquiv.symm i).2.isLt
      have b := (finProdFinEquiv.symm j).2.isLt
      omega
    rw [eb] at hi
    exact finProdFinEquiv.symm.injective (Prod.ext (uF _ _ _ hi hj) eb)
  · intro i X xi Y yi
    have hx := (memH _ _).mp xi
    have hy := (memH _ _).mp yi
    obtain ⟨p,hi,hu⟩ := cF _ _ hx _ hy
    rw [lift_card, lift_card] at p
    exact ⟨by omega, (memH _ _).mpr (by rwa [lift_inter]), (memH _ _).mpr (by rwa [lift_union])⟩

theorem parity_cost {m c r : Nat} (hc : c < 2) (h : Part (m+1) c r) :
    rate ^ m ≤ 2*(r : ℝ) := by
  have hh := from_parity hc h
  cases m with
  | zero =>
    have hr := part_pos hh
    simp only [pow_zero]
    exact_mod_cast (show 1 ≤ 2*r by omega)
  | succ k =>
    have hcost := base_power (Nat.succ_pos _) hh
    simpa [Nat.cast_mul, mul_comm] using hcost

theorem compatible_pairs {α : Type*} [DecidableEq α] (V : Finset α)
    (f : α → Bool) (P : α × α → Prop) [DecidablePred P]
    (good : ∀ p ∈ V ×ˢ V, P p → f p.1 ≠ f p.2) :
    2 * ((V ×ˢ V).filter P).card ≤ V.card^2 := by
  classical
  let T := V.filter (fun x => f x = true)
  let F := V.filter (fun x => f x = false)
  have hsum : T.card + F.card = V.card := by
    simpa [T,F] using Finset.card_filter_add_card_filter_not (s := V) (fun x => f x = true)
  have sub : (V ×ˢ V).filter P ⊆ (T ×ˢ F) ∪ (F ×ˢ T) := by
    intro p hp
    obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hp
    have h := good p hv hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hv
    cases a : f p.1 <;> cases b : f p.2 <;> simp_all [T,F]
  have hcount := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product,Finset.card_product] at hcount
  have hreal : (0 : ℤ) ≤ ((T.card : ℤ) - F.card)^2 := sq_nonneg _
  zify at hsum hcount ⊢
  nlinarith

theorem exposure_factor {m q : Nat} (hq : 0 < q) (hm : 2*q ≤ m) (a : ℝ)
    (ha : 1/2 ≤ a) :
    ((1+a)/2) * ((q : ℝ)/(q+1)) ≤ 1 - (1-a)*((m : ℝ)/(2*(m-1))) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (2 : ℝ)*q ≤ m := by exact_mod_cast hm
  have hm2 : (2 : ℝ) ≤ m := by linarith
  have p : (0 : ℝ) < (m : ℝ)-1 := by linarith
  have v : (0 : ℝ) < (q : ℝ)+1 := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ a-1/2 by linarith) (show 0 ≤ (q : ℝ)+m by positivity),
    mul_nonneg (show 0 ≤ a+1 by linarith) (show (0 : ℝ) ≤ (m : ℝ)-2*q by linarith)]

open Finset

theorem step_average {α : Type*} [DecidableEq α] {q : Nat} (V : Finset α)
    (f : α → Bool) (P : α × α → Bool)
    (good : ∀ p, P p = true → f p.1 ≠ f p.2)
    (hq : 0 < q) (hm : 2*q ≤ V.card) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) :
    ((1+a)/2)*((q : ℝ)/(q+1)) ≤
      (∑ p ∈ V.offDiag, (if P p then a else 1)) / (V.offDiag.card : ℝ) := by
  classical
  let U := V.offDiag
  let t := (U.filter (fun p => P p = true)).card
  have hsub : U.filter (fun p => P p = true) ⊆ (V ×ˢ V).filter (fun p => P p = true) := by
    intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr,_⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl,hr⟩,he⟩
  have ht : 2*t ≤ V.card^2 := (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans
    (compatible_pairs V f (fun p => P p = true) (fun p _ h => good p h))
  have hsum : (∑ p ∈ U, (if P p then a else 1)) = (U.card : ℝ) - (1-a)*t := by
    have hcard := Finset.card_filter_add_card_filter_not (s := U) (fun p => P p = true)
    have hz : ((U.filter (fun p => P p = true)).card : ℝ) +
        ((U.filter (fun p => ¬ P p = true)).card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcard
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    dsimp [t]
    linarith
  have htwo : 2 ≤ V.card := by omega
  have hcard : (U.card : ℝ) = (V.card : ℝ)*((V.card : ℝ)-1) := by
    have hn : V.card ≤ V.card * V.card := by nlinarith
    dsimp [U]
    rw [Finset.offDiag_card, Nat.cast_sub hn, Nat.cast_mul]
    ring
  have hreal : (2 : ℝ) ≤ V.card := by exact_mod_cast htwo
  have htp : (2 : ℝ)*t ≤ (V.card : ℝ)^2 := by exact_mod_cast ht
  have hden : (0 : ℝ) < (V.card : ℝ) * ((V.card : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  change _ ≤ (∑ p ∈ U, (if P p then a else 1)) / (U.card : ℝ)
  rw [hsum,hcard]
  refine (exposure_factor hq hm a ha).trans ?_
  apply (le_div_iff₀ hden).mpr
  have h : (0 : ℝ) < (V.card : ℝ)-1 := by linarith
  have e : (1-(1-a)*((V.card : ℝ)/(2*((V.card : ℝ)-1)))) *
        ((V.card : ℝ)*((V.card : ℝ)-1)) =
      (V.card : ℝ)*((V.card : ℝ)-1) - (1-a)*((V.card : ℝ)^2/2) := by
    field_simp
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ (V.card : ℝ)^2/2-t by linarith)]

open Finset

noncomputable def mean {α : Type*} [DecidableEq α] (P : Nat → α × α → Bool)
    (a : ℝ) : Nat → Finset α → ℝ
  | 0, _ => 1
  | k+1, V => (∑ p ∈ V.offDiag,
      (if P k p then a else 1) * mean P a k ((V.erase p.1).erase p.2)) / (V.offDiag.card : ℝ)

theorem mean_lower {α : Type*} [DecidableEq α] (P : Nat → α × α → Bool)
    (f : Nat → α → Bool) (good : ∀ k p, P k p = true → f k p.1 ≠ f k p.2)
    {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) (q : Nat) (V : Finset α) (hv : 2*q ≤ V.card) :
    ((1+a)/2)^q / (q+1 : Nat) ≤ mean P a q V := by
  classical
  induction q generalizing V with
  | zero => simp [mean]
  | succ k ih =>
    let c := (1+a)/2
    let B := c^k / ((k : ℝ)+1)
    have hc : 0 ≤ c := by dsimp [c]; linarith
    have hB : 0 ≤ B := div_nonneg (pow_nonneg hc _) (by positivity)
    have hs := step_average V (f k) (P k) (good k) (Nat.succ_pos k) hv ha ha'
    have point (p) (hp : p ∈ V.offDiag) :
        B ≤ mean P a k ((V.erase p.1).erase p.2) := by
      obtain ⟨hl,hr,ne⟩ := Finset.mem_offDiag.mp hp
      have hr' : p.2 ∈ V.erase p.1 := Finset.mem_erase.mpr ⟨ne.symm,hr⟩
      have hcard : 2*k ≤ ((V.erase p.1).erase p.2).card := by
        rw [Finset.card_erase_of_mem hr', Finset.card_erase_of_mem hl]
        omega
      simpa [B,c] using ih _ hcard
    have sub : (∑ p ∈ V.offDiag, (if P k p then a else 1)*B) ≤
        ∑ p ∈ V.offDiag, (if P k p then a else 1)*mean P a k ((V.erase p.1).erase p.2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left (point p hp)
      split <;> linarith
    calc ((1+a)/2)^(k+1) / (((k+1)+1 : Nat) : ℝ)
          = (c*((k+1 : ℕ)/((k+1 : ℕ)+1 : ℝ)))*B := by
            dsimp [c,B]
            push_cast
            rw [pow_succ]
            field_simp
        _ ≤ ((∑ p ∈ V.offDiag, (if P k p then a else 1))/(V.offDiag.card : ℝ))*B :=
          mul_le_mul_of_nonneg_right hs hB
        _ = (∑ p ∈ V.offDiag, (if P k p then a else 1)*B)/(V.offDiag.card : ℝ) := by
          rw [← Finset.sum_mul]
          ring
        _ ≤ mean P a (k+1) V := div_le_div_of_nonneg_right sub (by positivity)

open Finset

section Mixing
variable {α : Type*} [Fintype α] [DecidableEq α]

def mix (s a b : Finset α) : Finset α :=
  ((a ∩ b) ∩ s) ∪ ((a ∪ b) \ s)

theorem mem_mix {s a b : Finset α} {u : α} :
    u ∈ mix s a b ↔ (if u ∈ s then u ∈ a ∧ u ∈ b else u ∈ a ∨ u ∈ b) := by
  by_cases h : u ∈ s <;> simp [mix,h]

theorem fixed_mem {s a b : Finset α} {u : α} (h : u ∈ a ↔ u ∈ b) :
    u ∈ mix s a b ↔ u ∈ a := by
  by_cases hs : u ∈ s <;> simp [mem_mix,hs,h]

def Covers (g : Finset (α × α)) (c : Finset α) : Prop :=
  ∀ e ∈ g, e.1 ∈ c ∨ e.2 ∈ c

theorem mix_covers (g : Finset (α × α)) (d s a b : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (fixed : ∀ u ∈ d, u ∈ a ↔ u ∈ b) (ha : Covers g a) (hb : Covers g b) :
    Covers g (mix s a b) := by
  intro e he
  have aa := ha e he
  have bb := hb e he
  rw [mem_mix,mem_mix]
  by_cases hx : e.1 ∈ d
  · have h := fixed _ hx
    split_ifs <;> tauto
  by_cases hy : e.2 ∈ d
  · have h := fixed _ hy
    split_ifs <;> tauto
  have h := bip e he hx hy
  split_ifs <;> tauto

theorem mix_weight (s a b : Finset α) (w : α → Nat) :
    (mix s a b).sum w + (mix (univ \ s) a b).sum w = a.sum w + b.sum w := by
  classical
  have expand (t : Finset α) : t.sum w = ∑ i : α, (if i ∈ t then w i else 0) := by
    simp [← Finset.sum_filter]
  rw [expand (mix s a b),expand (mix (univ \ s) a b),expand a,expand b]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [mem_mix,hs,ha,hb]

def Selected (g : Finset (α × α)) (w : α → Nat) (inc exc c : Finset α) : Prop :=
  Covers g c ∧ (∀ b, Covers g b → c.sum w ≤ b.sum w) ∧ inc ⊆ c ∧ Disjoint exc c

theorem selected_mix (g : Finset (α × α)) (w : α → Nat) (d s inc exc a b : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (fixed : a ∩ d = b ∩ d) (ha : Selected g w inc exc a) (hb : Selected g w inc exc b) :
    Selected g w inc exc (mix s a b) ∧ mix s a b ∩ d = a ∩ d := by
  classical
  have eq (u) (hu : u ∈ d) : u ∈ a ↔ u ∈ b := by
    simpa [hu] using Finset.ext_iff.mp fixed u
  have hc := mix_covers g d s a b bip eq ha.1 hb.1
  have hd := mix_covers g d (univ \ s) a b (by
    intro e he hx hy
    have h := bip e he hx hy
    simp only [mem_sdiff,mem_univ,true_and,not_not]
    tauto) eq ha.1 hb.1
  have sum := mix_weight s a b w
  have ma := ha.2.1 _ hc
  have mb := hb.2.1 _ hd
  refine ⟨⟨hc,?_,?_,?_⟩,?_⟩
  · intro c h
    have bound := ha.2.1 c h
    omega
  · intro u hu
    have x := ha.2.2.1 hu
    have y := hb.2.2.1 hu
    rw [mem_mix]
    split_ifs <;> tauto
  · rw [Finset.disjoint_left]
    intro u hu
    have x := Finset.disjoint_left.mp ha.2.2.2 hu
    have y := Finset.disjoint_left.mp hb.2.2.2 hu
    rw [mem_mix]
    split_ifs <;> tauto
  · ext u
    by_cases hu : u ∈ d
    · simp [hu,fixed_mem (s := s) (eq u hu)]
    · simp [hu]
end Mixing

theorem row_change {α V : Type*} [Fintype α] [DecidableEq α]
    (s a b : Finset α) (p : V → V → α) (σ τ κ : V → V)
    (ha : ∀ i j, p i j ∈ a ↔ σ i = j) (hb : ∀ i j, p i j ∈ b ↔ τ i = j)
    (hk : ∀ i j, p i j ∈ mix s a b ↔ κ i = j)
    (i : V) (h : σ i ≠ τ i) :
    ¬ (p i (σ i) ∈ s ↔ p i (τ i) ∈ s) := by
  intro eqv
  have neither (j : V) (x : σ i ≠ j) (y : τ i ≠ j) : p i j ∉ mix s a b := by
    rw [mem_mix]
    split <;> simp_all [ha, hb]
  have val : κ i = σ i ∨ κ i = τ i := by
    by_contra! contra
    exact neither (κ i) contra.1.symm contra.2.symm ((hk _ _).mpr rfl)
  by_cases hs : p i (σ i) ∈ s
  · have ht := eqv.mp hs
    rcases val with v | v
    · have z := (hk _ _).mpr v
      rw [mem_mix, ite_eq_left hs] at z
      exact h ((hb _ _).mp z.2).symm
    · have z := (hk _ _).mpr v
      rw [mem_mix, ite_eq_left ht] at z
      exact h ((ha _ _).mp z.1)
  · have ht : p i (τ i) ∉ s := fun e => hs (eqv.mpr e)
    have x : κ i = σ i := (hk _ _).mp (by rw [mem_mix,ite_eq_right hs]; exact Or.inl ((ha _ _).mpr rfl))
    have y : κ i = τ i := (hk _ _).mp (by rw [mem_mix,ite_eq_right ht]; exact Or.inr ((hb _ _).mpr rfl))
    exact h (x.symm.trans y)

theorem incompatible_row_fixed {α V : Type*} [Fintype α] [DecidableEq α]
    (g : Finset (α × α)) (w : α → Nat) (d s inc exc : Finset α)
    (p : V → V → α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (reads : ∀ c, Selected g w inc exc c → ∃ ρ : Equiv.Perm V, ∀ i j, p i j ∈ c ↔ ρ i = j)
    {a b : Finset α} (fixed : a ∩ d = b ∩ d)
    (ha : Selected g w inc exc a) (hb : Selected g w inc exc b)
    (σ τ : Equiv.Perm V)
    (ra : ∀ i j, p i j ∈ a ↔ σ i = j) (rb : ∀ i j, p i j ∈ b ↔ τ i = j)
    (i : V) (same : p i (σ i) ∈ s ↔ p i (τ i) ∈ s) : σ i = τ i := by
  obtain ⟨ρ,hρ⟩ := reads _ (selected_mix g w d s inc exc a b bip fixed ha hb).1
  exact Classical.byContradiction (fun h => row_change s a b p σ τ ρ ra rb hρ i h same)

open Finset

def bits {α} [DecidableEq α] {m : Nat} (p : Fin m → α) (s a : Finset α) : Finset (Fin m) :=
  univ.filter (fun i => if p i ∈ s then p i ∈ a else p i ∉ a)

theorem bits_meet {α} [Fintype α] [DecidableEq α] {m} (p : Fin m → α)
    (s a b : Finset α) : bits p s (mix s a b) = bits p s a ∩ bits p s b := by
  ext i
  by_cases h : p i ∈ s <;> simp [bits,mem_mix,h,not_or]

theorem bits_join {α} [Fintype α] [DecidableEq α] {m} (p : Fin m → α)
    (s a b : Finset α) : bits p s (mix (univ \ s) a b) = bits p s a ∪ bits p s b := by
  ext i
  by_cases h : p i ∈ s <;> simp [bits,mem_mix,h] <;> tauto

theorem pattern_partition {α τ : Type*} [Fintype α] [DecidableEq α] [Fintype τ]
    {m c : Nat} (hc : c < 2) (p : Fin m → α) (s : Finset α)
    (active : τ → Finset α → Prop)
    (reads : ∀ X : Finset (Fin m), X.card % 2 = c ↔ ∃ i a, active i a ∧ bits p s a = X)
    (unique : ∀ i j a b, active i a → active j b → bits p s a = bits p s b → i = j)
    (closed : ∀ i a b, active i a → active i b →
      active i (mix s a b) ∧ active i (mix (univ \ s) a b)) :
    Part m c (Fintype.card τ) := by
  classical
  let e := Fintype.equivFin τ
  let F := fun k : Fin (Fintype.card τ) => univ.filter (fun X : Finset (Fin m) =>
    ∃ a, active (e.symm k) a ∧ bits p s a = X)
  have memF k X : X ∈ F k ↔ ∃ a, active (e.symm k) a ∧ bits p s a = X := by simp [F]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro X
    constructor
    · intro hx
      obtain ⟨i,a,ha,hh⟩ := (reads X).mp (by omega)
      exact ⟨e i,(memF _ _).mpr ⟨a, by simpa using ha,hh⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨a,ha,hh⟩ := (memF _ _).mp hk
      exact Or.inr ((reads _).mpr ⟨_,a,ha,hh⟩)
  · intro i j X hi hj
    obtain ⟨a,ha,ea⟩ := (memF _ _).mp hi
    obtain ⟨b,hb,eb⟩ := (memF _ _).mp hj
    exact e.symm.injective (unique _ _ _ _ ha hb (ea.trans eb.symm))
  · intro k X hx Y hy
    obtain ⟨a,ha,rfl⟩ := (memF _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (memF _ _).mp hy
    obtain ⟨hm,hj⟩ := closed _ a b ha hb
    exact ⟨((reads _).mpr ⟨_,a,ha,rfl⟩).trans ((reads _).mpr ⟨_,b,hb,rfl⟩).symm,
      (memF _ _).mpr ⟨_,hm,bits_meet _ _ _ _⟩,(memF _ _).mpr ⟨_,hj,bits_join _ _ _ _⟩⟩

open Equiv

def flips {ι V : Type*} [DecidableEq V] (p : ι × Bool ↪ V) : List ι → Perm V
  | [] => 1
  | t :: ts => flips p ts * swap (p (t,false)) (p (t,true))

theorem flips_at {ι V : Type*} [DecidableEq V] [DecidableEq ι]
    (p : ι × Bool ↪ V) (xs : List ι) (hx : xs.Nodup) (t : ι) (b : Bool) :
    flips p xs (p (t,b)) = p (t,if t ∈ xs then !b else b) := by
  induction xs generalizing b with
  | nil => simp [flips]
  | cons z xs ih =>
    obtain ⟨hz,hd⟩ := List.nodup_cons.mp hx
    by_cases h : t = z
    · subst z
      cases b <;> simp [flips,Perm.mul_apply,ih hd,hz]
    · have left : p (t,b) ≠ p (z,false) := fun e => h (congrArg Prod.fst (p.injective e))
      have right : p (t,b) ≠ p (z,true) := fun e => h (congrArg Prod.fst (p.injective e))
      simp [flips,Perm.mul_apply,swap_apply_of_ne_of_ne left right,ih hd,h]

theorem flips_outside {ι V : Type*} [DecidableEq V] (p : ι × Bool ↪ V)
    (xs : List ι) (v : V) (hv : ∀ k, v ≠ p k) : flips p xs v = v := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simpa [flips, Perm.mul_apply, swap_apply_of_ne_of_ne (hv (z,false)) (hv (z,true))] using ih

theorem sign_flips {ι V : Type*} [Fintype V] [DecidableEq V]
    (p : ι × Bool ↪ V) (xs : List ι) :
    Perm.sign (flips p xs) = (-1 : ℤˣ)^xs.length := by
  induction xs with
  | nil => simp [flips]
  | cons z xs ih =>
    have ne : p (z,false) ≠ p (z,true) := fun e => Bool.false_ne_true (congrArg Prod.snd (p.injective e))
    simp [flips,Perm.sign_swap ne,ih,pow_succ]

noncomputable def oriented {ι V : Type*} [DecidableEq V]
    (p : ι × Bool ↪ V) (σ : Perm V) (X : Finset ι) : Perm V :=
  σ * flips p X.toList

theorem oriented_at {ι V : Type*} [DecidableEq V] [DecidableEq ι]
    (p : ι × Bool ↪ V) (σ : Perm V) (X : Finset ι) (t : ι) (b : Bool) :
    oriented p σ X (p (t,b)) = σ (p (t,if t ∈ X then !b else b)) := by
  simp [oriented,Perm.mul_apply,flips_at p X.toList X.nodup_toList]

theorem oriented_sign {ι V : Type*} [Fintype V] [DecidableEq V]
    (p : ι × Bool ↪ V) (σ : Perm V) (X : Finset ι) :
    Perm.sign (oriented p σ X) = Perm.sign σ * (-1 : ℤˣ)^X.card := by
  simp [oriented, sign_flips]

def rowPair (n : Nat) : Fin (n/2) × Bool ↪ Fin n where
  toFun := fun ⟨t,b⟩ => ⟨2*t.val + b.toNat, by have := t.isLt; cases b <;> simp <;> omega⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have eqn := congrArg Fin.val h
    change 2*i.val+a.toNat = 2*j.val+b.toNat at eqn
    cases a <;> cases b <;> simp at eqn ⊢ <;> try omega
    all_goals apply Fin.ext; omega

open Equiv

theorem rowPair_image (n : Nat) (v : Fin n) (t : Fin (n/2)) :
    v.val/2 = t.val ↔ ∃ b, v = rowPair n (t,b) := by
  constructor
  · intro h
    by_cases e : v.val % 2 = 0
    · exact ⟨false, Fin.ext (by change v.val = 2*t.val+0; omega)⟩
    · exact ⟨true, Fin.ext (by change v.val = 2*t.val+1; omega)⟩
  · rintro ⟨b,rfl⟩
    change (2*t.val+b.toNat)/2=t.val
    cases b <;> simp <;> omega

theorem outside_unique (n : Nat) (x y : Fin n)
    (hx : ∀ k, x ≠ rowPair n k) (hy : ∀ k, y ≠ rowPair n k) : x = y := by
  have bound (v : Fin n) (h : ∀ k, v ≠ rowPair n k) : n/2 ≤ v.val/2 := by
    by_contra! hc
    obtain ⟨b,hb⟩ := (rowPair_image n v ⟨v.val/2,hc⟩).mp rfl
    exact h _ hb
  have a := bound x hx
  have b := bound y hy
  apply Fin.ext
  have := x.isLt
  have := y.isLt
  omega

def samePairs {n : Nat} (σ τ : Perm (Fin n)) : Prop :=
  ∀ (t : Fin (n/2)) (j : Fin n), (∃ b, σ (rowPair n (t,b)) = j) ↔
    (∃ b, τ (rowPair n (t,b)) = j)

theorem oriented_injective {ι V : Type*} [DecidableEq V] [DecidableEq ι]
    (p : ι × Bool ↪ V) (σ : Perm V) : Function.Injective (oriented p σ) := by
  intro X Y h
  ext t
  have e := congrArg (fun z : Perm V => z (p (t,false))) h
  simp only [oriented_at] at e
  by_cases hx : t ∈ X <;> by_cases hy : t ∈ Y <;> simp_all

theorem oriented_pairs {n : Nat} (σ : Perm (Fin n)) (X : Finset (Fin (n/2))) :
    samePairs σ (oriented (rowPair n) σ X) := by
  intro t j
  by_cases h : t ∈ X
  · constructor <;> rintro ⟨b,e⟩ <;> refine ⟨!b,?_⟩ <;> simpa [oriented_at,h] using e
  · simp [oriented_at,h]

theorem all_oriented {n : Nat} {σ τ : Perm (Fin n)} (h : samePairs σ τ) :
    ∃! X, oriented (rowPair n) σ X = τ := by
  classical
  let p := rowPair n
  let X := Finset.univ.filter (fun t => τ (p (t,false)) = σ (p (t,true)))
  have inside (t : Fin (n/2)) (b : Bool) :
      τ (p (t,b)) = σ (p (t,if t ∈ X then !b else b)) := by
    have pick (b : Bool) := (h t (τ (p (t,b)))).mpr ⟨b,rfl⟩
    have ne : p (t,false) ≠ p (t,true) := fun e => Bool.false_ne_true (congrArg Prod.snd (p.injective e))
    by_cases hx : t ∈ X
    · have hx' : τ (p (t,false)) = σ (p (t,true)) := (Finset.mem_filter.mp hx).2
      cases b
      · simpa [hx] using hx'
      · obtain ⟨c,e⟩ := pick true
        cases c
        · simpa [hx] using e.symm
        · exact False.elim (ne (τ.injective (hx'.trans e)))
    · have hx' : τ (p (t,false)) ≠ σ (p (t,true)) := fun e => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      have ef : τ (p (t,false)) = σ (p (t,false)) := by
        obtain ⟨c,e⟩ := pick false
        cases c
        · exact e.symm
        · exact (hx' e.symm).elim
      cases b
      · simpa [hx] using ef
      · obtain ⟨c,e⟩ := pick true
        cases c
        · exact False.elim (ne (τ.injective (ef.trans e)))
        · simpa [hx] using e.symm
  have eqv : oriented p σ X = τ := by
    apply Equiv.ext
    intro v
    by_cases hv : ∃ k, v = p k
    · obtain ⟨⟨t,b⟩,rfl⟩ := hv
      exact (oriented_at p σ X t b).trans (inside t b).symm
    · push Not at hv
      have u : ∀ k, σ.symm (τ v) ≠ p k := by
        rintro ⟨t,b⟩ e
        have x : σ (p (t,b)) = τ v := by rw [← e,σ.apply_symm_apply]
        obtain ⟨c,hc⟩ := (h t _).mp ⟨b,x⟩
        exact hv _ (τ.injective hc).symm
      have ev := outside_unique n _ v u hv
      change σ (flips p X.toList v) = τ v
      rw [flips_outside p _ v hv]
      exact (congrArg σ ev.symm).trans (σ.apply_symm_apply _)
  exact ⟨X,eqv,fun Y ey => oriented_injective p σ (ey.trans eqv.symm)⟩

open Equiv

theorem split_lift {g : Nat} (b : Fin 2) (X : Finset (Fin g)) :
    split (lift b X) = X.disjSum (extra b) := by
  simp [split,lift,Finset.map_map]

theorem lift_slice {g : Nat} (W : Finset (Fin (g+1))) :
    ∃ b : Fin 2, lift b (split W).toLeft = W := by
  let T : Finset (Fin g ⊕ Fin 1) := split W
  let b : Fin 2 := if (0 : Fin 1) ∈ T.toRight then 1 else 0
  have ex : extra b = T.toRight := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    by_cases h : (0 : Fin 1) ∈ T.toRight <;> simp [extra,b,h]
  refine ⟨b,?_⟩
  change (T.toLeft.disjSum (extra b)).map finSumFinEquiv.toEmbedding = W
  rw [ex,Finset.toLeft_disjSum_toRight]
  simp [T,split,Finset.map_map]

def signBit (c : Fin 2) (k : Nat) : Fin 2 := ⟨(c.val+k) % 2,Nat.mod_lt _ (by decide)⟩

def parityWord {g : Nat} (c : Fin 2) (X : Finset (Fin g)) : Finset (Fin (g+1)) :=
  lift (signBit c X.card) X

theorem parityWord_iff {g : Nat} (c : Fin 2) (W : Finset (Fin (g+1))) :
    W.card % 2=c.val ↔ ∃! X, parityWord c X = W := by
  constructor
  · intro hw
    obtain ⟨b,hb⟩ := lift_slice W
    have ec := congrArg Finset.card hb
    rw [lift_card] at ec
    have eb : signBit c (split W).toLeft.card = b := by
      apply Fin.ext
      change (c.val + (split W).toLeft.card) % 2 = b.val
      have := b.isLt
      omega
    refine ⟨(split W).toLeft, ?_, ?_⟩
    · simpa [parityWord,eb] using hb
    · intro Y hy
      rw [← hy]
      simp [parityWord,split_lift]
  · rintro ⟨X,e,_⟩
    rw [← e,parityWord,lift_card]
    change (X.card + (c.val+X.card) % 2) % 2 = c.val
    have := c.isLt
    omega

theorem signBit_mul {ι V : Type*} [Fintype V] [DecidableEq V]
    (p : ι × Bool ↪ V) (σ : Perm V) (X : Finset ι) :
    Perm.sign (oriented p σ X) = -1 ↔
    signBit (if Perm.sign σ = -1 then 1 else 0) X.card = 1 := by
  rw [oriented_sign]
  have alt := Int.units_eq_one_or (Perm.sign σ)
  rcases alt with h | h <;> rw [h] <;>
    rcases Nat.mod_two_eq_zero_or_one X.card with e | e <;>
    simp [signBit,Fin.ext_iff,e,Nat.add_mod, Int.units_mul_self]
    <;> obtain ⟨k,hk⟩ : ∃ k, X.card = 2*k + X.card % 2 := ⟨X.card/2,by omega⟩
    <;> rw [e] at hk <;> rw [hk,pow_add,pow_mul] <;> norm_num

open Equiv

theorem orbit_card {n : Nat} (σ : Perm (Fin n)) :
    Nat.card {τ : Perm (Fin n) // samePairs σ τ} = 2^(n/2) := by
  classical
  let f (X : Finset (Fin (n/2))) : {τ : Perm (Fin n) // samePairs σ τ} :=
    ⟨_,oriented_pairs σ X⟩
  have hb : Function.Bijective f := by
    constructor
    · intro X Y h
      exact oriented_injective _ _ (congrArg Subtype.val h)
    · intro τ
      obtain ⟨X,hx,_⟩ := all_oriented τ.property
      exact ⟨X,Subtype.ext hx⟩
  rw [Nat.card_eq_fintype_card]
  simpa using (Fintype.card_congr (Equiv.ofBijective f hb)).symm

def cubePort {α V} {g : Nat} (p : Option (V × V) → α) (a : Fin g × Bool ↪ V)
    (σ : Perm V) (k : Fin (g+1)) : α :=
  (finSumFinEquiv.symm k).elim (fun t => p (some (a (t,false), σ (a (t,true))))) (fun _ : Fin 1 => p none)

theorem signed_projection {α V : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] {g : Nat}
    (p : Option (V × V) → α) (a : Fin g × Bool ↪ V) (σ : Perm V)
    (s C : Finset α) (X : Finset (Fin g))
    (side : ∀ t, p (some (a (t,false),σ (a (t,true)))) ∈ s)
    (cells : ∀ i j, p (some (i,j)) ∈ C ↔ oriented a σ X i = j)
    (sign : p none ∈ C ↔ Perm.sign (oriented a σ X) = -1) :
    bits (cubePort p a σ) s C =
      parityWord (if (p none ∈ s ↔ Perm.sign σ = -1) then 1 else 0) X := by
  classical
  apply Finset.ext
  intro k
  have mb : k ∈ bits (cubePort p a σ) s C ↔ (if cubePort p a σ k ∈ s then cubePort p a σ k ∈ C else cubePort p a σ k ∉ C) := by
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))
  rw [mb]
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective k
  have ep : cubePort p a σ (finSumFinEquiv u) = u.elim (fun t => p (some (a (t,false),σ (a (t,true))))) (fun _ : Fin 1 => p none) := by
    unfold cubePort
    rw [Equiv.symm_apply_apply]
  rw [ep]
  cases u with
  | inl t =>
    have hr := cells (a (t,false)) (σ (a (t,true)))
    rw [oriented_at] at hr
    have en : a (t,false) ≠ a (t,true) := fun e => Bool.false_ne_true (congrArg Prod.snd (a.injective e))
    simp only [Sum.elim_inl,ite_eq_left (side t)]
    rw [hr]
    by_cases hx : t ∈ X <;> simp [hx,parityWord,lift,Finset.mem_map_equiv,en,side t]
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hs := sign.trans (signBit_mul a σ X)
    have alt : X.card % 2 = 0 ∨ X.card % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    by_cases h : p none ∈ s <;> by_cases z : Perm.sign σ = -1 <;>
      rcases alt with e | e <;>
      simp_all [bits,cubePort,parityWord,lift,Finset.mem_map_equiv,extra,signBit,Nat.add_mod]

open Equiv Finset

def reads {α V : Type*} [Fintype V] [DecidableEq V] (p : Option (V × V) → α)
    (C : Finset α) (τ : Perm V) : Prop :=
  (∀ i j, p (some (i,j)) ∈ C ↔ τ i = j) ∧ (p none ∈ C ↔ Perm.sign τ = -1)

theorem cube_cost {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    {g : Nat} (p : Option (V × V) → α) (a : Fin g × Bool ↪ V) (σ : Perm V)
    (G : Finset (α × α)) (w : α → Nat) (D S I O : Finset α)
    (Z : Finset (Finset α))
    (bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (side : ∀ t, p (some (a (t,false),σ (a (t,true)))) ∈ S)
    (unique : ∀ τ, ∃! C, Selected G w I O C ∧ reads p C τ)
    (represented : ∀ X, ∃ C, Selected G w I O C ∧ C ∩ D ∈ Z ∧ reads p C (oriented a σ X))
    (only : ∀ C, Selected G w I O C → C ∩ D ∈ Z → ∃ X, reads p C (oriented a σ X)) :
    rate^g ≤ 2*(Z.card : ℝ) := by
  classical
  let c : Fin 2 := if (p none ∈ S ↔ Perm.sign σ = -1) then 1 else 0
  let active := fun (z : Z) (C : Finset α) => Selected G w I O C ∧ C ∩ D = z.val
  let q := cubePort p a σ
  have proj {C : Finset α} {X : Finset (Fin g)} (hr : reads p C (oriented a σ X)) :
      bits q S C = parityWord c X := signed_projection p a σ S C X side hr.1 hr.2
  have hh := @pattern_partition α Z _ _ _ (g+1) c.val c.isLt q S active
  have part : Part (g+1) c.val (Fintype.card Z) := by
    apply hh
    · intro W
      constructor
      · intro hw
        obtain ⟨X,hx,_⟩ := (parityWord_iff c W).mp hw
        obtain ⟨C,hs,hz,hr⟩ := represented X
        exact ⟨⟨C ∩ D,hz⟩,C,⟨hs,rfl⟩,(proj hr).trans hx⟩
      · rintro ⟨z,C,⟨hs,hz⟩,rfl⟩
        obtain ⟨X,hr⟩ := only C hs (hz ▸ z.property)
        rw [proj hr,parityWord,lift_card]
        change (X.card + (c.val+X.card) % 2) % 2 = c.val
        have := c.isLt
        omega
    · intro i j C B hc hb eqv
      obtain ⟨hs,hz⟩ := hc
      obtain ⟨ht,hy⟩ := hb
      obtain ⟨X,hX⟩ := only C hs (hz ▸ i.property)
      obtain ⟨Y,hY⟩ := only B ht (hy ▸ j.property)
      rw [proj hX,proj hY] at eqv
      have ex : X = Y := by
        simpa [parityWord,split_lift] using congrArg (fun W : Finset (Fin (g+1)) => (split W).toLeft) eqv
      subst Y
      have cb := (unique (oriented a σ X)).unique ⟨hs,hX⟩ ⟨ht,hY⟩
      exact Subtype.ext (hz.symm.trans ((congrArg (fun A => A ∩ D) cb).trans hy))
    · intro z C B hc hb
      obtain ⟨hc,ec⟩ := hc
      obtain ⟨hb,eb⟩ := hb
      have h₁ := selected_mix G w D S I O C B bip (ec.trans eb.symm) hc hb
      have opp : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ univ \ S ↔ e.2 ∉ univ \ S) := by
        intro e he u v
        simpa using (not_congr (bip e he u v))
      have h₂ := selected_mix G w D (univ \ S) I O C B opp (ec.trans eb.symm) hc hb
      exact ⟨⟨h₁.1,h₁.2.trans ec⟩,⟨h₂.1,h₂.2.trans ec⟩⟩
  simpa using parity_cost c.isLt part

open Finset

theorem lattice_constraints {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (ne : F.Nonempty)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F ∧ A ∪ B ∈ F) (X : Finset α) :
    X ∈ F ↔
      (∀ j, (∀ A ∈ F, j ∈ A) → j ∈ X) ∧
      (∀ i ∈ X, ∃ A ∈ F, i ∈ A) ∧
      (∀ i ∈ X, ∀ j, (∀ A ∈ F, i ∈ A → j ∈ A) → j ∈ X) := by
  classical
  constructor
  · intro hx
    exact ⟨fun j h => h _ hx,fun i hi => ⟨_,hx,hi⟩,fun i hi j h => h _ hx hi⟩
  rintro ⟨low,high,imp⟩
  have meet (T : Finset (Finset α)) (nt : T.Nonempty) (st : T ⊆ F) :
      T.inf' nt id ∈ F := Finset.inf'_mem (F : Set (Finset α))
        (fun A ha B hb => (cl _ ha _ hb).1) T nt id st
  let L := F.filter (fun A => A ⊆ X)
  have bottom : F.inf' ne id ∈ L := by
    apply mem_filter.mpr
    refine ⟨meet F ne (fun _ h => h), ?_⟩
    intro j hj
    exact low j (Finset.mem_inf' ne |>.mp hj)
  have one (i : α) (hi : i ∈ X) : ∃ A ∈ L, i ∈ A := by
    let T := F.filter (fun A => i ∈ A)
    obtain ⟨A,ha,hia⟩ := high i hi
    have nt : T.Nonempty := ⟨A,mem_filter.mpr ⟨ha,hia⟩⟩
    refine ⟨T.inf' nt id, mem_filter.mpr ⟨meet T nt (fun _ h => (mem_filter.mp h).1),?_⟩,?_⟩
    · intro j hj
      exact imp i hi j (fun A ha hia => (Finset.mem_inf' nt).mp hj A (mem_filter.mpr ⟨ha,hia⟩))
    · exact (Finset.mem_inf' nt).mpr (fun _ h => (mem_filter.mp h).2)
  have nl : L.Nonempty := ⟨_, bottom⟩
  have hsup : L.sup' nl id ∈ F := Finset.sup'_mem (F : Set (Finset α))
      (fun A ha B hb => (cl _ ha _ hb).2) L nl id (fun _ h => (mem_filter.mp h).1)
  have eqn : L.sup' nl id = X := by
    apply Finset.ext
    intro x
    rw [Finset.mem_sup']
    exact ⟨fun ⟨A,hA,hx⟩ => (mem_filter.mp hA).2 hx,one x⟩
  exact eqn ▸ hsup

open Finset

def antecedent {α} (X : Finset α) : Option α → Prop
  | none => True
  | some x => x ∈ X

def consequent {α} (X : Finset α) : Option α → Prop
  | none => False
  | some x => x ∈ X

def obeys {α} (X : Finset α) (uv : Option α × Option α) : Prop :=
  antecedent X uv.1 → consequent X uv.2

theorem lattice_tests {α} [DecidableEq α] (F : Finset (Finset α))
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F ∧ A ∪ B ∈ F) (X : Finset α) :
    X ∈ F ↔ ∀ uv, (∀ A ∈ F, obeys A uv) → obeys X uv := by
  classical
  constructor
  · intro hx uv hu
    exact hu _ hx
  · intro all
    have ne : F.Nonempty := by
      by_contra! hempty
      have e := all (none,none) (by simp [hempty])
      exact e trivial
    apply (lattice_constraints F ne cl X).mpr
    refine ⟨fun j hj => all (none,some j) (fun A h _ => hj A h) trivial, ?_, ?_⟩
    · intro i hi
      by_contra! he
      exact all (some i,none) (fun A ha => he A ha) hi
    · intro i hi j hij
      exact all (some i,some j) hij hi

def rewardBox {α} (F : Finset (Finset α)) (X : Finset α) (uv : Option α × Option α)
    (v : Bool) : Prop :=
  (¬ (∀ A ∈ F, obeys A uv) ∧ v = false) ∨
  ((∀ A ∈ F, obeys A uv) ∧
    (if v then antecedent X uv.1 ∧ consequent X uv.2 else ¬ antecedent X uv.1))

theorem reward_obeys {α} (F : Finset (Finset α)) (X : Finset α) (uv : Option α × Option α) :
    (∃! v, rewardBox F X uv v) ↔ ((∀ A ∈ F, obeys A uv) → obeys X uv) := by
  classical
  simp only [ExistsUnique, Bool.exists_bool, Bool.forall_bool, rewardBox, Bool.false_eq_true,
    Bool.true_eq_false, ite_true, ite_false, and_false,
    and_true, true_and, imp_false, eq_self, implies_true]
  change _ ↔ ((∀ A ∈ F, obeys A uv) → (antecedent X uv.1 → consequent X uv.2))
  tauto

theorem reward_unique {α} (F : Finset (Finset α)) (X : Finset α) (uv) (b c : Bool)
    (h : rewardBox F X uv b) (k : rewardBox F X uv c) : b = c := by
  by_cases hreq : ∀ A ∈ F, obeys A uv <;> cases b <;> cases c <;> simp_all [rewardBox] <;> grind

open Finset

abbrev Base (d : Nat) (α : Type*) := (Fin d × Fin 3) ⊕ (α × Bool)
abbrev Vertex (d : Nat) (α β : Type*) := Base d α ⊕ β

def selector {d α β} (k : Fin d) (j : Fin 3) : Vertex d α β := Sum.inl (Sum.inl (k,j))
def port {d α β} (i : α) (v : Bool) : Vertex d α β := Sum.inl (Sum.inr (i,v))

def baseOK {d α β} (C : Finset (Vertex d α β)) : Prop :=
  (∀ k j, j ≠ 0 → selector k 0 ∈ C ∨ selector k j ∈ C) ∧
  (∀ i, port i false ∈ C ∨ port i true ∈ C)

def bitWeight (v : Bool) : Nat := v.toNat

def selectorLoad {d α β} [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) (k : Fin d) : Nat :=
  2*bitWeight (decide (selector k 0 ∈ C)) + bitWeight (decide (selector k 1 ∈ C)) +
  bitWeight (decide (selector k 2 ∈ C))

def portLoad {d α β} [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) (i : α) : Nat :=
  bitWeight (decide (port i false ∈ C)) + bitWeight (decide (port i true ∈ C))

theorem selector_load {d α β} [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β))
    (h : baseOK C) (k : Fin d) :
    2 ≤ selectorLoad C k ∧ (selectorLoad C k = 2 ↔
      (selector k 1 ∈ C ↔ selector k 0 ∉ C) ∧ (selector k 2 ∈ C ↔ selector k 0 ∉ C)) := by
  have h1 := h.1 k 1 (by decide)
  have h2 := h.1 k 2 (by decide)
  by_cases e₀ : selector k 0 ∈ C <;> by_cases e₁ : selector k 1 ∈ C <;>
    by_cases e₂ : selector k 2 ∈ C <;> simp_all [selectorLoad,bitWeight]

theorem port_load {d α β} [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β))
    (h : baseOK C) (i : α) :
    1 ≤ portLoad C i ∧ (portLoad C i = 1 ↔ (port i false ∈ C ↔ port i true ∉ C)) := by
  have hi := h.2 i
  by_cases e₀ : port i false ∈ C <;> by_cases e₁ : port i true ∈ C <;>
    simp_all [portLoad,bitWeight]

def baseLoad {d α β} [Fintype α] [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) :=
  (∑ k, selectorLoad C k) + ∑ i, portLoad C i

theorem tight_base {d α β} [Fintype α] [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β))
    (h : baseOK C) :
    2*d + Fintype.card α ≤ baseLoad C ∧ (baseLoad C = 2*d + Fintype.card α ↔
      (∀ k, (selector k 1 ∈ C ↔ selector k 0 ∉ C) ∧ (selector k 2 ∈ C ↔ selector k 0 ∉ C)) ∧
      ∀ i, port i false ∈ C ↔ port i true ∉ C) := by
  have sl := fun k => (selector_load C h k).1
  have pl := fun i => (port_load C h i).1
  have sn : (∑ _ : Fin d, (2 : Nat)) = 2*d := by simp [mul_comm]
  have pn : (∑ _ : α, (1 : Nat)) = Fintype.card α := by simp
  have sb := Finset.sum_le_sum (s := univ) (fun k _ => sl k)
  have pb := Finset.sum_le_sum (s := univ) (fun i _ => pl i)
  rw [sn] at sb
  rw [pn] at pb
  constructor
  · exact Nat.add_le_add sb pb
  constructor
  · intro eqn
    unfold baseLoad at eqn
    have se : (∑ _ : Fin d, (2 : Nat)) = ∑ k, selectorLoad C k := by omega
    have pe : (∑ _ : α, (1 : Nat)) = ∑ i, portLoad C i := by omega
    exact ⟨fun k => (selector_load C h k).2.mp ((Finset.sum_eq_sum_iff_of_le
      (fun k _ => sl k)).mp se k (mem_univ _)).symm,
      fun i => (port_load C h i).2.mp ((Finset.sum_eq_sum_iff_of_le
      (fun i _ => pl i)).mp pe i (mem_univ _)).symm⟩
  · rintro ⟨s,p⟩
    have e₁ := fun k => (selector_load C h k).2.mpr (s k)
    have e₂ := fun i => (port_load C h i).2.mpr (p i)
    simp only [baseLoad,e₁,e₂,sn,pn]

open Finset

def baseMember {d α} (A : Finset (Fin d)) (X : Finset α) : Base d α → Prop
  | Sum.inl (k,j) => if j = 0 then k ∈ A else k ∉ A
  | Sum.inr (i,b) => if b then i ∈ X else i ∉ X

def fullOK {d α β} (adj : β → Base d α → Prop) (C : Finset (Vertex d α β)) :=
  baseOK C ∧ ∀ y v, adj y v → Sum.inr y ∈ C ∨ Sum.inl v ∈ C

noncomputable def unavailable {d α β} [Fintype β] (adj : β → Base d α → Prop)
    (A : Finset (Fin d)) (X : Finset α) : Finset β := by
  classical
  exact univ.filter (fun y => ∃ v, adj y v ∧ ¬baseMember A X v)

theorem mem_unavailable {d α β} [Fintype β] (adj : β → Base d α → Prop)
    (A : Finset (Fin d)) (X : Finset α) (y : β) :
    y ∈ unavailable adj A X ↔ ∃ v, adj y v ∧ ¬baseMember A X v := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))

noncomputable def canonical {d α β} [Fintype α] [Fintype β] (adj : β → Base d α → Prop)
    (A : Finset (Fin d)) (X : Finset α) : Finset (Vertex d α β) := by
  classical
  exact univ.filter (Sum.elim (baseMember A X) (fun y => y ∈ unavailable adj A X))

theorem mem_canonical_base {d α β} [Fintype α] [Fintype β] (adj : β → Base d α → Prop)
    (A : Finset (Fin d)) (X : Finset α) (v : Base d α) :
    Sum.inl v ∈ canonical adj A X ↔ baseMember A X v := by classical simp [canonical]

theorem mem_canonical_extra {d α β} [Fintype α] [Fintype β] (adj : β → Base d α → Prop)
    (A : Finset (Fin d)) (X : Finset α) (y : β) :
    Sum.inr y ∈ canonical adj A X ↔ y ∈ unavailable adj A X := by classical simp [canonical]

theorem canonical_ok {d α β} [Fintype α] [Fintype β] (adj : β → Base d α → Prop)
    (A : Finset (Fin d)) (X : Finset α) : fullOK adj (canonical adj A X) := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k j hj
    simp [selector,mem_canonical_base,baseMember,hj,Classical.em]
  · intro i
    simp [port,mem_canonical_base,baseMember] <;> tauto
  · intro y v h
    by_cases e : baseMember A X v
    · exact Or.inr ((mem_canonical_base ..).mpr e)
    · exact Or.inl ((mem_canonical_extra ..).mpr ((mem_unavailable ..).mpr ⟨v,h,e⟩))

theorem canonical_load {d α β} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (adj : β → Base d α → Prop) (A : Finset (Fin d)) (X : Finset α) :
    baseLoad (canonical adj A X) = 2*d+Fintype.card α := by
  apply (tight_base _ (canonical_ok adj A X).1).2.mpr
  constructor <;> intro i <;> simp [selector,port,mem_canonical_base,baseMember]

def decodeA {d α β} [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) : Finset (Fin d) :=
  univ.filter (fun k => selector k 0 ∈ C)
def decodeX {d α β} [Fintype α] [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) : Finset α :=
  univ.filter (fun i => port i true ∈ C)
def extras {d α β} [Fintype β] [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) : Finset β :=
  univ.filter (fun y => Sum.inr y ∈ C)

theorem decode_tight {d α β} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {adj : β → Base d α → Prop} {C : Finset (Vertex d α β)} (h : fullOK adj C)
    (tight : baseLoad C = 2*d+Fintype.card α) :
    (∀ v : Base d α, Sum.inl v ∈ C ↔ baseMember (decodeA C) (decodeX C) v) ∧
    unavailable adj (decodeA C) (decodeX C) ⊆ extras C := by
  classical
  obtain ⟨s,p⟩ := (tight_base _ h.1).2.mp tight
  have ma (k : Fin d) : k ∈ decodeA C ↔ selector k 0 ∈ C := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have mx (i : α) : i ∈ decodeX C ↔ port i true ∈ C := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have eqn : ∀ v : Base d α, Sum.inl v ∈ C ↔ baseMember (decodeA C) (decodeX C) v := by
    rintro (⟨k,j⟩|⟨i,b⟩)
    · fin_cases j
      · simp [baseMember,ma,selector]
      · simpa [baseMember,ma,selector] using (s k).1
      · simpa [baseMember,ma,selector] using (s k).2
    · cases b
      · simpa [baseMember,mx,port] using p i
      · simp [baseMember,mx,port]
  refine ⟨eqn,?_⟩
  intro y hy
  obtain ⟨v,hv,notM⟩ := (mem_unavailable ..).mp hy
  have ey := (h.2 y v hv).resolve_right (fun he => notM ((eqn v).mp he))
  exact mem_filter.mpr ⟨mem_univ _,ey⟩

open Finset

def score {d α β} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (C : Finset (Vertex d α β)) := (Fintype.card β+1)*baseLoad C + (extras C).card

theorem canonical_score {d α β} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (adj : β → Base d α → Prop) (A : Finset (Fin d)) (X : Finset α) :
    score (canonical adj A X) = (Fintype.card β+1)*(2*d+Fintype.card α) + (unavailable adj A X).card := by
  have ex : extras (canonical adj A X) = unavailable adj A X := by
    apply Finset.ext
    intro y
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))).trans (mem_canonical_extra ..)
  rw [score,canonical_load,ex]

theorem minimum_cover {d α β} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (adj : β → Base d α → Prop) (k : Nat)
    (lower : ∀ A X, k ≤ (unavailable adj A X).card)
    (hit : ∃ A X, (unavailable adj A X).card = k) (C : Finset (Vertex d α β)) :
    (fullOK adj C ∧ ∀ B, fullOK adj B → score C ≤ score B) ↔
    ∃ A X, (unavailable adj A X).card = k ∧ C = canonical adj A X := by
  classical
  let W := Fintype.card β + 1
  let L := 2*d + Fintype.card α
  obtain ⟨A₀,X₀,h₀⟩ := hit
  have ks : k < W := by
    have b := Finset.card_le_univ (unavailable adj A₀ X₀)
    dsimp [W]
    omega
  have loose (B : Finset (Vertex d α β)) (h : L < baseLoad B) : W*L+k < score B := by
    have hmul := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    change _ < W*baseLoad B+(extras B).card
    omega
  have floor (B) (hB : fullOK adj B) : W*L+k ≤ score B := by
    have hb := (tight_base B hB.1).1
    change L ≤ baseLoad B at hb
    rcases hb.eq_or_lt with he|he
    · have sub := (decode_tight hB he.symm).2
      exact (by
        change W*L+k ≤ W*baseLoad B+(extras B).card
        rw [← he]
        exact Nat.add_le_add_left ((lower _ _).trans (Finset.card_le_card sub)) _)
    · exact (loose B he).le
  constructor
  · rintro ⟨hc,hm⟩
    have comp := hm _ (canonical_ok adj A₀ X₀)
    rw [canonical_score,h₀] at comp
    change score C ≤ W*L+k at comp
    have hb := (tight_base C hc.1).1
    change L ≤ baseLoad C at hb
    have ht : baseLoad C = L := by
      by_contra! ne
      exact (not_lt_of_ge comp) (loose C (by omega))
    obtain ⟨vals,sub⟩ := decode_tight hc ht
    have ec : (extras C).card ≤ k := by
      change W * baseLoad C + (extras C).card ≤ W*L+k at comp
      rw [ht] at comp
      omega
    have lc := lower (decodeA C) (decodeX C)
    have e : unavailable adj (decodeA C) (decodeX C) = extras C :=
      eq_of_subset_of_card_le sub (ec.trans lc)
    refine ⟨decodeA C,decodeX C,le_antisymm ((Finset.card_le_card sub).trans ec) lc,?_⟩
    apply Finset.ext
    rintro (v|y)
    · exact (vals v).trans (mem_canonical_base ..).symm
    · rw [mem_canonical_extra,e]
      symm
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))
  · rintro ⟨A,X,hx,rfl⟩
    refine ⟨canonical_ok adj A X,?_⟩
    intro B hB
    rw [canonical_score,hx]
    exact floor B hB

open Finset

def weight {d α β} [Fintype β] : Vertex d α β → Nat
  | Sum.inl (Sum.inl (_,j)) => if j = 0 then 2*(Fintype.card β+1) else Fintype.card β+1
  | Sum.inl (Sum.inr _) => Fintype.card β+1
  | Sum.inr _ => 1

theorem weight_pos {d α β} [Fintype β] (v : Vertex d α β) : 0 < weight v := by
  rcases v with (⟨k,j⟩|⟨i,b⟩)|y <;> simp [weight] <;> split <;> omega

theorem sum_weight {d α β} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (C : Finset (Vertex d α β)) :
    C.sum weight = score C := by
  classical
  let W := Fintype.card β+1
  have e : C.sum weight = ∑ z : Vertex d α β, (if z ∈ C then weight z else 0) := by
    simp [← Finset.sum_filter]
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have sel (k : Fin d) :
      (∑ j : Fin 3, (if selector k j ∈ C then weight (selector k j : Vertex d α β) else 0)) =
      W * selectorLoad C k := by
    rw [Fin.sum_univ_three]
    by_cases h₀ : selector k 0 ∈ C <;> by_cases h₁ : selector k 1 ∈ C <;> by_cases h₂ : selector k 2 ∈ C <;>
      simp only [selector] at h₀ h₁ h₂ <;>
      simp [selectorLoad,selector,weight,bitWeight,W,h₀,h₁,h₂] <;> omega
  have prt (i : α) :
      (∑ b : Bool, (if port i b ∈ C then weight (port i b : Vertex d α β) else 0)) =
      W*portLoad C i := by
    rw [Fintype.sum_bool]
    by_cases h₀ : port i false ∈ C <;> by_cases h₁ : port i true ∈ C <;>
      simp only [port] at h₀ h₁ <;> simp [portLoad,port,weight,bitWeight,W,h₀,h₁] <;> omega
  have bon : (∑ y : β, (if Sum.inr y ∈ C then weight (Sum.inr y : Vertex d α β) else 0)) = (extras C).card := by
    simp [weight,extras]
  change (∑ k : Fin d, ∑ j : Fin 3, (if selector k j ∈ C then weight (selector k j) else 0)) +
    (∑ i : α, ∑ b : Bool, (if port i b ∈ C then weight (port i b) else 0)) + _ = _
  simp_rw [sel,prt]
  rw [← Finset.mul_sum,← Finset.mul_sum,bon,← Nat.mul_add]
  rfl

def rawEdge {d α β} (adj : β → Base d α → Prop) (x y : Vertex d α β) : Prop :=
  (∃ k j, j ≠ 0 ∧ x = selector k 0 ∧ y = selector k j) ∨
  (∃ i, x = port i false ∧ y = port i true) ∨ (∃ z v, x = Sum.inr z ∧ y = Sum.inl v ∧ adj z v)

theorem raw_covers {d α β} (adj : β → Base d α → Prop) (C : Finset (Vertex d α β)) :
    (∀ x y, rawEdge adj x y → x ∈ C ∨ y ∈ C) ↔ fullOK adj C := by
  constructor
  · intro h
    exact ⟨⟨fun k j e => h _ _ (Or.inl ⟨k,j,e,rfl,rfl⟩),
      fun i => h _ _ (Or.inr (Or.inl ⟨i,rfl,rfl⟩))⟩,
      fun z v e => h _ _ (Or.inr (Or.inr ⟨z,v,rfl,rfl,e⟩))⟩
  · rintro ⟨⟨s,p⟩,b⟩ x y (⟨k,j,h,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨z,v,rfl,rfl,h⟩)
    · exact s k j h
    · exact p i
    · exact b z v h

open Finset

def column (b : Bool) : Fin 3 := if b then 2 else 1

def boxAdj {d α β} (label : β → Finset (Fin d)) (pol : β → Bool)
    (needs : β → Finset α) (y : β) : Base d α → Prop
  | Sum.inl (k,j) => (k ∈ label y ∧ j = 0) ∨ (k ∉ label y ∧ j = column (pol y))
  | Sum.inr (i,b) => i ∈ needs y ∧ b = pol y

theorem enabled_box {d α β} [Fintype β] (label : β → Finset (Fin d)) (pol : β → Bool)
    (needs : β → Finset α) (A : Finset (Fin d)) (X : Finset α) (y : β) :
    y ∉ unavailable (boxAdj label pol needs) A X ↔
      A = label y ∧ ∀ i ∈ needs y, (i ∈ X ↔ pol y = true) := by
  classical
  rw [mem_unavailable]
  have neq : column (pol y) ≠ 0 := by cases h : pol y <;> decide +revert
  constructor
  · intro hn
    have all (v : Base d α) (h : boxAdj label pol needs y v) : baseMember A X v :=
      Classical.byContradiction (fun e => hn ⟨v,h,e⟩)
    constructor
    · apply Finset.ext
      intro k
      by_cases e : k ∈ label y
      · have hv := all (Sum.inl (k,0)) (Or.inl ⟨e,rfl⟩)
        simpa [baseMember,e] using hv
      · have hv := all (Sum.inl (k,column (pol y))) (Or.inr ⟨e,rfl⟩)
        simpa [baseMember,neq,e] using hv
    · intro i hi
      have hv := all (Sum.inr (i,pol y)) ⟨hi,rfl⟩
      cases h : pol y <;> simpa [baseMember,h] using hv
  · rintro ⟨rfl,fit⟩ ⟨v,hv,hn⟩
    apply hn
    rcases v with ⟨k,j⟩|⟨i,b⟩
    · rcases hv with ⟨hk,rfl⟩|⟨hk,rfl⟩ <;> simp [baseMember,neq,hk]
    · obtain ⟨hi,rfl⟩ := hv
      have hv := fit i hi
      cases h : pol y <;> simpa [baseMember,h] using hv

def deleted {d α β} : Vertex d α β → Prop
  | Sum.inl (Sum.inl (_,j)) => j=0
  | _ => False

def paint {d α β} (pol : β → Bool) : Vertex d α β → Bool
  | Sum.inl (Sum.inl (_,j)) => decide (j = 2)
  | Sum.inl (Sum.inr (_,b)) => b
  | Sum.inr y => !(pol y)

theorem box_bipartite {d α β} (label : β → Finset (Fin d)) (pol : β → Bool)
    (needs : β → Finset α) (x y : Vertex d α β)
    (h : rawEdge (boxAdj label pol needs) x y) (hx : ¬deleted x) (hy : ¬deleted y) :
    paint pol x ≠ paint pol y := by
  rcases h with ⟨k,j,ne,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨z,v,rfl,rfl,hv⟩
  · exact (hx rfl).elim
  · exact Bool.false_ne_true
  · rcases v with ⟨k,j⟩|⟨i,b⟩
    · rcases hv with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact (hy rfl).elim
      · cases e : pol z <;> simp [paint,column,e]
    · obtain ⟨_,rfl⟩ := hv
      cases e : pol z <;> simp [paint,e]

open Finset

abbrev Test (α : Type*) := Option α × Option α
def required {α} (F : Finset (Finset α)) (t : Test α) := ∀ A ∈ F, obeys A t

noncomputable def eligibleTemplate {α} (F : Finset (Finset α)) (t : Test α) (b : Bool) : Prop := by
  classical
  exact if required F t then (if b then t.2.isSome = true else t.1.isSome = true) else b = false

noncomputable def needsOf {α} [DecidableEq α] (F : Finset (Finset α)) (t : Test α)
    (b : Bool) : Finset α := by
  classical
  exact if required F t then (if b then t.1.toFinset ∪ t.2.toFinset else t.1.toFinset) else ∅

theorem reward_fits {α} [DecidableEq α] (F : Finset (Finset α)) (X : Finset α) (t : Test α) (b : Bool) :
    rewardBox F X t b ↔ eligibleTemplate F t b ∧ ∀ i ∈ needsOf F t b, (i ∈ X ↔ b = true) := by
  classical
  by_cases h : ∀ A ∈ F, obeys A t
  · have hh : required F t := h
    rcases t with ⟨u,v⟩
    cases u <;> cases v <;> cases b <;>
      simp [rewardBox,eligibleTemplate,needsOf,hh,h,antecedent,consequent] <;> grind
  · have hh : ¬ required F t := h
    simp [rewardBox,eligibleTemplate,needsOf,hh,h]

noncomputable def pieces {d α} [Fintype α] (F : Finset (Fin d) → Finset (Finset α)) :
    Finset (Finset (Fin d) × Test α × Bool) := by
  classical
  exact univ.filter (fun t => eligibleTemplate (F t.1) t.2.1 t.2.2)

theorem mem_pieces {d α} [Fintype α] (F : Finset (Fin d) → Finset (Finset α)) (A t b) :
    (A,t,b) ∈ pieces F ↔ eligibleTemplate (F A) t b := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

noncomputable def bonuses {d α} [Fintype α] [DecidableEq α] (F : Finset (Fin d) → Finset (Finset α)) :
    (pieces F) → Base d α → Prop :=
  boxAdj (fun z => z.val.1) (fun z => z.val.2.2) (fun z => needsOf (F z.val.1) z.val.2.1 z.val.2.2)

theorem reward_available {d α} [Fintype α] [DecidableEq α] (F : Finset (Fin d) → Finset (Finset α))
    (A : Finset (Fin d)) (X : Finset α) (z : pieces F) :
    z ∉ unavailable (bonuses F) A X ↔ A = z.val.1 ∧ rewardBox (F A) X z.val.2.1 z.val.2.2 := by
  classical
  rcases z with ⟨⟨B,t,b⟩,hz⟩
  rw [bonuses,enabled_box]
  dsimp only
  by_cases e : A = B
  · subst B
    simp only [true_and, reward_fits, (mem_pieces F A t b).mp hz]
  · simp [e]

open Finset

theorem eligible_count {d α} [Fintype α] [DecidableEq α] (F : Finset (Fin d) → Finset (Finset α))
    (cl : ∀ A, ∀ X ∈ F A, ∀ Y ∈ F A, X ∩ Y ∈ F A ∧ X ∪ Y ∈ F A)
    (A : Finset (Fin d)) (X : Finset α) :
    let E := (unavailable (bonuses F) A X)ᶜ
    E.card ≤ Fintype.card (Test α) ∧ (E.card = Fintype.card (Test α) ↔ X ∈ F A) := by
  classical
  let E := (unavailable (bonuses F) A X)ᶜ
  let key (z : E) : Test α := z.val.val.2.1
  have ok (z : E) : A = z.val.val.1 ∧ rewardBox (F A) X (key z) z.val.val.2.2 :=
    (reward_available ..).mp (mem_compl.mp z.property)
  have inj : Function.Injective key := by
    intro z y eqn
    have hz := ok z
    have hy := ok y
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext (hz.1.symm.trans hy.1)
    apply Prod.ext eqn
    rw [← eqn] at hy
    exact reward_unique _ _ _ _ _ hz.2 hy.2
  have sur : Function.Surjective key ↔ X ∈ F A := by
    constructor
    · intro hs
      apply (lattice_tests (F A) (cl A) X).mpr
      intro t
      obtain ⟨z,e⟩ := hs t
      have hz := (ok z).2
      rw [e] at hz
      exact (reward_obeys (F A) X t).mp ⟨_,hz,fun b hb => reward_unique _ _ _ _ _ hb hz⟩
    · intro hx t
      obtain ⟨b,hb,_⟩ := (reward_obeys (F A) X t).mpr (fun hall => hall X hx)
      have valid := (reward_fits _ _ _ _).mp hb
      let z : pieces F := ⟨(A,t,b),(mem_pieces ..).mpr valid.1⟩
      have he : z ∈ E := mem_compl.mpr ((reward_available ..).mpr ⟨rfl,hb⟩)
      exact ⟨⟨z,he⟩,rfl⟩
  have hle := Fintype.card_le_of_injective key inj
  have eqn : Fintype.card E = Fintype.card (Test α) ↔ X ∈ F A := by
    rw [← sur]
    constructor
    · intro e
      exact ((Fintype.bijective_iff_injective_and_card key).mpr ⟨inj,e⟩).2
    · intro hs
      exact Fintype.card_congr (Equiv.ofBijective key ⟨inj,hs⟩)
  change E.card ≤ Fintype.card (Test α) ∧ (E.card = Fintype.card (Test α) ↔ X ∈ F A)
  simpa only [Fintype.card_coe] using And.intro hle eqn

theorem family_minimum {d α} [Fintype α] [DecidableEq α] (F : Finset (Fin d) → Finset (Finset α))
    (cl : ∀ A, ∀ X ∈ F A, ∀ Y ∈ F A, X ∩ Y ∈ F A ∧ X ∪ Y ∈ F A)
    (hit : ∃ A, (F A).Nonempty) (C : Finset (Vertex d α (pieces F))) :
    (fullOK (bonuses F) C ∧ ∀ B, fullOK (bonuses F) B → score C ≤ score B) ↔
    ∃ A X, X ∈ F A ∧ C = canonical (bonuses F) A X := by
  classical
  let k := Fintype.card (pieces F) - Fintype.card (Test α)
  have cnt (A X) := eligible_count F cl A X
  have card (A X) := Finset.card_compl_add_card (unavailable (bonuses F) A X)
  have lower : ∀ A X, k ≤ (unavailable (bonuses F) A X).card := by
    intro A X
    have h := (cnt A X).1
    have e := card A X
    dsimp [k]
    omega
  obtain ⟨A₀,X₀,h₀⟩ := hit
  have e₀ := (cnt A₀ X₀).2.mpr h₀
  have e₁ := card A₀ X₀
  have iffK (A X) : (unavailable (bonuses F) A X).card = k ↔ X ∈ F A := by
    rw [← (cnt A X).2]
    have h := card A X
    dsimp [k]
    omega
  simpa only [iffK] using minimum_cover (bonuses F) k lower ⟨A₀,X₀,(iffK _ _).mpr h₀⟩ C

open Finset

theorem raw_ne {d α β} {adj : β → Base d α → Prop} {x y : Vertex d α β} (h : rawEdge adj x y) :
    x ≠ y := by
  rcases h with ⟨k,j,h,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨z,v,rfl,rfl,h⟩
  · simpa [selector,eq_comm] using h
  · simp [port]
  · simp

noncomputable def numberEdges {V : Type*} [Fintype V] (R : V → V → Prop) :
    Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) := by
  classical
  let e := Fintype.equivFin V
  exact univ.filter (fun xy => xy.1 < xy.2 ∧
    (R (e.symm xy.1) (e.symm xy.2) ∨ R (e.symm xy.2) (e.symm xy.1)))

theorem numbered_cover {V : Type*} [Fintype V] (R : V → V → Prop) (nr : ∀ x y, R x y → x ≠ y) (C : Finset V) :
    Covers (numberEdges R) (C.map (Fintype.equivFin V).toEmbedding) ↔ ∀ x y, R x y → x ∈ C ∨ y ∈ C := by
  classical
  let e := Fintype.equivFin V
  have memE (x y : V) : (e x,e y) ∈ numberEdges R ↔ e x < e y ∧ (R x y ∨ R y x) := by
    simp [numberEdges,e]
  have memC (x : V) : e x ∈ C.map e.toEmbedding ↔ x ∈ C := by simp
  constructor
  · intro h x y hr
    rcases lt_or_gt_of_ne (e.injective.ne (nr x y hr)) with l|l
    · have hh := h (e x,e y) ((memE x y).mpr ⟨l,Or.inl hr⟩)
      exact hh.imp (memC x).mp (memC y).mp
    · have hh := h (e y,e x) ((memE y x).mpr ⟨l,Or.inr hr⟩)
      exact hh.symm.imp (memC x).mp (memC y).mp
  · rintro h ⟨u,v⟩ he
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    have hh := ((memE x y).mp he).2
    rw [memC,memC]
    exact hh.elim (h x y) (fun hy => (h y x hy).symm)

theorem numbered_minimal {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (nr : ∀ x y, R x y → x ≠ y) (w : V → Nat) (C : Finset V) :
    let e := Fintype.equivFin V
    Selected (numberEdges R) (fun i => w (e.symm i)) ∅ ∅ (C.map e.toEmbedding) ↔
      (∀ x y, R x y → x ∈ C ∨ y ∈ C) ∧
      ∀ B : Finset V, (∀ x y, R x y → x ∈ B ∨ y ∈ B) → C.sum w ≤ B.sum w := by
  classical
  let e := Fintype.equivFin V
  have sm (B : Finset V) : (B.map e.toEmbedding).sum (fun i => w (e.symm i)) = B.sum w := by simp
  have ep (B : Finset (Fin (Fintype.card V))) : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
    simp [Finset.map_map]
  constructor
  · intro h
    refine ⟨(numbered_cover R nr C).mp h.1,?_⟩
    intro B hb
    rw [← sm C, ← sm B]
    exact h.2.1 _ ((numbered_cover R nr B).mpr hb)
  · rintro ⟨hc,hm⟩
    refine ⟨(numbered_cover R nr C).mpr hc,?_,by simp,by simp⟩
    intro B hb
    rw [← ep B] at hb ⊢
    rw [sm,sm]
    exact hm _ ((numbered_cover R nr _).mp hb)

open Finset

theorem realize_family {α : Type*} [Fintype α] [DecidableEq α] (d : Nat) (sense : α → Bool)
    (F : Finset (Fin d) → Finset (Finset α))
    (cl : ∀ A, ∀ X ∈ F A, ∀ Y ∈ F A, X ∩ Y ∈ F A ∧ X ∪ Y ∈ F A)
    (hit : ∃ A, (F A).Nonempty) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : α → Fin N)
      (D S : Finset (Fin N)) (liftC : Finset (Fin d) → Finset α → Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ C, Selected G w ∅ ∅ C ↔ ∃ A X, X ∈ F A ∧ C = liftC A X) ∧
      (∀ A X i, p i ∈ liftC A X ↔ (i ∈ X ↔ sense i = true)) ∧
      ∀ A X B Y, liftC A X ∩ D = liftC B Y ∩ D ↔ A = B := by
  classical
  let e := Fintype.equivFin (Vertex d α ↥(pieces F))
  let adj := bonuses F
  let R := rawEdge adj
  let pol := fun y : ↥(pieces F) => y.val.2.2
  let p := fun i : α => e (port i (sense i))
  let D := univ.image (fun k : Fin d => e (selector k 0))
  let S := univ.filter (fun z => paint pol (e.symm z) = true)
  let Q := fun A X => (canonical adj A X).map e.toEmbedding
  have md (v : (Vertex d α ↥(pieces F))) : e v ∈ D ↔ deleted v := by
    rcases v with (⟨k,j⟩|⟨i,b⟩)|y
    · simp [D,deleted,selector,eq_comm] <;> grind
    · simp [D,deleted,selector] <;> grind
    · simp [D,deleted,selector] <;> grind
  have ms (v : (Vertex d α ↥(pieces F))) : e v ∈ S ↔ paint pol v = true := by
    change e v ∈ univ.filter _ ↔ _
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans (by rw [e.symm_apply_apply])
  have me (x y : (Vertex d α ↥(pieces F))) : (e x,e y) ∈ numberEdges R ↔ e x < e y ∧ (R x y ∨ R y x) := by
    simp [numberEdges,e]
  have label (A : Finset (Fin d)) (X : Finset α) (k : Fin d) :
      e (selector k 0) ∈ Q A X ↔ k ∈ A := by
    change e (Sum.inl (Sum.inl (k,0))) ∈ (canonical adj A X).map e.toEmbedding ↔ _
    rw [Finset.mem_map_equiv,e.symm_apply_apply,mem_canonical_base]
    simp [baseMember]
  refine ⟨_,numberEdges R,fun i => weight (e.symm i),p,D,S,Q,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (Finset.card_image_le (s := (univ : Finset (Fin d))) (f := fun k => e (selector k 0)))
  · rintro ⟨x,y⟩ hx dx dy
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    have du : ¬ deleted u := fun h => dx ((md u).mpr h)
    have dv : ¬ deleted v := fun h => dy ((md v).mpr h)
    have neq : paint pol u ≠ paint pol v := by
      rcases ((me u v).mp hx).2 with hh|hh
      · exact box_bipartite _ _ _ _ _ hh du dv
      · exact (box_bipartite _ _ _ _ _ hh dv du).symm
    change e u ∈ S ↔ e v ∉ S
    rw [ms,ms]
    cases a : paint pol u <;> cases b : paint pol v <;> simp_all
  · intro i j he
    have h := e.injective he
    simpa [port] using congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj h))
  · intro i h
    exact (md _).mp h
  · intro v
    exact weight_pos _
  · rintro ⟨x,y⟩ h
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact ((me u v).mp h).1
  · intro C
    let B := C.map e.symm.toEmbedding
    have eqB : B.map e.toEmbedding = C := by simp [B,map_map]
    have hh := numbered_minimal R (fun _ _ h => raw_ne h) (@weight d α ↥(pieces F) _) B
    dsimp only at hh
    rw [← eqB,hh,raw_covers]
    simp only [R,raw_covers,sum_weight]
    rw [family_minimum F cl hit]
    constructor
    · rintro ⟨A,X,hX,hB⟩
      exact ⟨A,X,hX,by rw [hB]⟩
    · rintro ⟨A,X,hX,hB⟩
      exact ⟨A,X,hX,Finset.map_injective _ hB⟩
  · intro A X i
    change e (Sum.inl (Sum.inr (i,sense i))) ∈ (canonical adj A X).map e.toEmbedding ↔ _
    rw [Finset.mem_map_equiv,e.symm_apply_apply,mem_canonical_base]
    cases h : sense i <;> simp [baseMember,h]
  · intro A X B Y
    constructor
    · intro h
      apply Finset.ext
      intro k
      have m := Finset.ext_iff.mp h (e (selector k 0))
      have hd : e (selector k 0) ∈ D := (md _).mpr rfl
      simpa only [mem_inter,hd,and_true,label] using m
    · rintro rfl
      apply Finset.ext
      intro v
      by_cases hv : v ∈ D
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
        simp only [mem_inter,label]
      · simp [hv]

open Equiv Finset

abbrev Port (n : Nat) := Option (Fin n × Fin n)

def legalAt {n} (σ : Perm (Fin n)) : Port n → Prop
  | none => Perm.sign σ = -1
  | some (i,j) => σ i = j

noncomputable def word {n} (sense : Port n → Bool) (σ : Perm (Fin n)) : Finset (Port n) := by
  classical
  exact univ.filter (fun z => legalAt σ z ↔ sense z = true)

theorem mem_word {n} (sense : Port n → Bool) (σ : Perm (Fin n)) (z) :
    z ∈ word sense σ ↔ (legalAt σ z ↔ sense z = true) := by
  classical exact mem_filter.trans (and_iff_right (mem_univ z))

theorem proj_word {n N} (sense : Port n → Bool) (p : Port n → Fin N) (C : Finset (Fin N))
    (X : Finset (Port n)) (h : ∀ z, p z ∈ C ↔ (z ∈ X ↔ sense z = true)) (σ : Perm (Fin n)) :
    reads p C σ ↔ X = word sense σ := by
  classical
  have raw : reads p C σ ↔ ∀ z, p z ∈ C ↔ legalAt σ z := by
    constructor
    · rintro ⟨cell,sign⟩ (_|⟨i,j⟩)
      · exact sign
      · exact cell i j
    · intro all
      exact ⟨fun i j => all (some (i,j)),all none⟩
  rw [raw,Finset.ext_iff]
  constructor <;> intro H z
  · rw [mem_word,← H z,h]
    cases e : sense z <;> simp
  · rw [h,H z,mem_word]
    cases e : sense z <;> simp

def strictHost (n d : Nat) : Prop :=
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Port n → Fin N) (D S : Finset (Fin N)),
    D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∀ C, Selected G w ∅ ∅ C → ∃ σ, reads p C σ) ∧ (∀ σ, ∃! C, Selected G w ∅ ∅ C ∧ reads p C σ) ∧
    ∀ C B, Selected G w ∅ ∅ C → Selected G w ∅ ∅ B → C ∩ D = B ∩ D →
      ∀ (t : Fin (n/2)) (j : Fin n),
        (∃ i : Fin n, i.val/2=t.val ∧ p (some (i,j)) ∈ C) ↔
        (∃ i : Fin n, i.val/2=t.val ∧ p (some (i,j)) ∈ B)

theorem strict_from_partition {n d} (sense : Port n → Bool) (F : Finset (Fin d) → Finset (Finset (Port n)))
    (cl : ∀ A, ∀ X ∈ F A, ∀ Y ∈ F A, X ∩ Y ∈ F A ∧ X ∪ Y ∈ F A)
    (legal : ∀ A, ∀ X ∈ F A, ∃ σ, X = word sense σ)
    (total : ∀ σ, ∃! A, word sense σ ∈ F A)
    (grouped : ∀ A σ τ, word sense σ ∈ F A → word sense τ ∈ F A → samePairs σ τ) :
    strictHost n d := by
  classical
  obtain ⟨A₀,h₀,_⟩ := total 1
  obtain ⟨N,G,w,p,D,S,Q,hd,hbip,hpi,hpd,hw,he,mins,ports,tags⟩ :=
    realize_family d sense F cl ⟨A₀,word sense 1,h₀⟩
  have rd (A X σ) := proj_word sense p (Q A X) X (ports A X) σ
  have used (C : Finset (Fin N)) {σ} (hr : reads p C σ) (t : Fin (n/2)) (j : Fin n) :
      (∃ i : Fin n, i.val/2=t.val ∧ p (some (i,j)) ∈ C) ↔ ∃ b, σ (rowPair n (t,b)) = j := by
    constructor
    · rintro ⟨i,ht,hh⟩
      obtain ⟨b,rfl⟩ := (rowPair_image n i t).mp ht
      exact ⟨b,(hr.1 _ _).mp hh⟩
    · rintro ⟨b,e⟩
      exact ⟨_,(rowPair_image n _ t).mpr ⟨b,rfl⟩,(hr.1 _ _).mpr e⟩
  refine ⟨N,G,w,p,D,S,hd,hbip,hpi,hpd,hw,he,?_,?_,?_⟩
  · intro C hc
    obtain ⟨A,X,hX,rfl⟩ := (mins C).mp hc
    obtain ⟨σ,e⟩ := legal A X hX
    exact ⟨σ,(rd _ _ _).mpr e⟩
  · intro σ
    obtain ⟨A,hA,uA⟩ := total σ
    refine ⟨Q A (word sense σ),⟨(mins _).mpr ⟨A,_,hA,rfl⟩,(rd _ _ _).mpr rfl⟩,?_⟩
    rintro C ⟨hc,hr⟩
    obtain ⟨B,X,hX,rfl⟩ := (mins C).mp hc
    obtain rfl := (rd _ _ _).mp hr
    rw [uA B hX]
  · intro C B hc hb eqn t j
    obtain ⟨A,X,hX,rfl⟩ := (mins C).mp hc
    obtain ⟨T,Y,hY,rfl⟩ := (mins B).mp hb
    obtain rfl := (tags _ _ _ _).mp eqn
    obtain ⟨σ,rfl⟩ := legal A X hX
    obtain ⟨τ,rfl⟩ := legal A Y hY
    rw [used _ ((rd A _ σ).mpr rfl),used _ ((rd A _ τ).mpr rfl)]
    exact grouped A _ _ hX hY t j

open Finset Equiv

theorem word_injective {n} (sense : Port n → Bool) : Function.Injective (word sense) := by
  classical
  intro σ τ e
  apply Equiv.ext
  intro i
  let z : Port n := some (i,τ i)
  have h := Finset.ext_iff.mp e z
  rw [mem_word,mem_word] at h
  change ((σ i = τ i ↔ sense z = true) ↔ (τ i = τ i ↔ sense z = true)) at h
  cases hs : sense z <;> simp_all

theorem strict_with_labels {n d : Nat} {ι : Type*} [Fintype ι]
    (sense : Port n → Bool) (tag : Perm (Fin n) → ι)
    (capacity : Fintype.card ι ≤ 2^d)
    (grouped : ∀ σ τ, tag σ = tag τ → samePairs σ τ)
    (closed : ∀ σ τ, tag σ = tag τ →
      (∃ ρ, tag ρ = tag σ ∧ word sense ρ = word sense σ ∩ word sense τ) ∧
       ∃ ρ, tag ρ = tag σ ∧ word sense ρ = word sense σ ∪ word sense τ) :
    strictHost n d := by
  classical
  obtain ⟨enc⟩ : Nonempty (ι ↪ Finset (Fin d)) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using capacity)
  let F := fun A : Finset (Fin d) => univ.filter (fun X : Finset (Port n) =>
    ∃ σ, enc (tag σ) = A ∧ word sense σ = X)
  have memF A X : X ∈ F A ↔ ∃ σ, enc (tag σ) = A ∧ word sense σ = X :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  apply strict_from_partition sense F
  · intro A X hX Y hY
    obtain ⟨σ,hs,rfl⟩ := (memF _ _).mp hX
    obtain ⟨τ,ht,rfl⟩ := (memF _ _).mp hY
    obtain ⟨⟨ρ,hr,er⟩,⟨π,hp,ep⟩⟩ := closed σ τ (enc.injective (hs.trans ht.symm))
    exact ⟨(memF _ _).mpr ⟨ρ,(congrArg enc hr).trans hs,er⟩,
      (memF _ _).mpr ⟨π,(congrArg enc hp).trans hs,ep⟩⟩
  · intro A X h
    obtain ⟨σ,_,e⟩ := (memF _ _).mp h
    exact ⟨σ,e.symm⟩
  · intro σ
    refine ⟨enc (tag σ),(memF _ _).mpr ⟨σ,rfl,rfl⟩,?_⟩
    intro A h
    obtain ⟨τ,hτ,e⟩ := (memF _ _).mp h
    obtain rfl := word_injective sense e
    exact hτ.symm
  · intro A σ τ hσ hτ
    obtain ⟨u,hu,eu⟩ := (memF _ _).mp hσ
    obtain ⟨v,hv,ev⟩ := (memF _ _).mp hτ
    obtain rfl := word_injective sense eu
    obtain rfl := word_injective sense ev
    exact grouped _ _ (enc.injective (hu.trans hv.symm))

theorem strict_factorial {n d : Nat} (h : n.factorial ≤ 2^d) : strictHost n d := by
  classical
  apply strict_with_labels (fun _ => true) (id : Perm (Fin n) → Perm (Fin n))
  · simpa only [Fintype.card_perm,Fintype.card_fin] using h
  · rintro σ τ rfl
    exact fun _ _ => Iff.rfl
  · rintro σ τ rfl
    exact ⟨⟨_,rfl,by simp⟩,⟨_,rfl,by simp⟩⟩

theorem strict_large_epsilon {n d : Nat} {ε : ℝ} (e : 2 ≤ rate + ε)
    (h : (n.factorial : ℝ) * ((2+rate+ε)/4)^(n/2) ≤ (2 : ℝ)^d) : strictHost n d := by
  have hbase : (1 : ℝ) ≤ (2+rate+ε)/4 := by linarith
  have hp : (1 : ℝ) ≤ ((2+rate+ε)/4)^(n/2) := one_le_pow₀ hbase
  apply strict_factorial
  exact_mod_cast (calc (n.factorial : ℝ) ≤ (n.factorial : ℝ)*((2+rate+ε)/4)^(n/2) := by
                        simpa using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n.factorial)
                       _ ≤ (2 : ℝ)^d := h)

def projectHost (n d : Nat) (strong : Bool) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let q := n/2
  let V := Fin n
  let Port := Option (V × V)
  let host := fun (strict : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ ∀ e ∈ G, e.1 < e.2) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val / 2 = t.val ∧ p (some (i,j)) ∈ C
      (∀ C, sel C → ∃ σ, reads C σ) ∧ (∀ σ, ∃! C, sel C ∧ reads C σ) ∧
      ∀ C B, sel C → sel B → C ∩ D = B ∩ D →
        ∀ t j, used C t j ↔ used B t j
  host strong

theorem strict_actual {n d : Nat} (h : strictHost n d) : projectHost n d true := by
  classical
  obtain ⟨N,G,w,p,D,S,hd,bip,inj,nd,pos,ord,sound,unique,uses⟩ := h
  refine ⟨N,G,w,p,D,S,∅,∅,hd,bip,fun _ => ⟨rfl,rfl,inj,nd,pos,ord⟩,?_,?_,?_⟩
  all_goals
    dsimp only
    try rw [show (fun x y : Fin N => Classical.propDecidable (x = y)) = instDecidableEqFin N from Subsingleton.elim _ _]
    try rw [show (fun x y : Fin n => Classical.propDecidable (x = y)) = instDecidableEqFin n from Subsingleton.elim _ _]
  · exact sound
  · exact unique
  · exact uses

open Finset Equiv

def toggle {V : Type*} [DecidableEq V] (u : V) : (V → Bool) ≃ (V → Bool) where
  toFun f i := if i = u then !f i else f i
  invFun f i := if i = u then !f i else f i
  left_inv f := by funext i; by_cases e : i = u <;> simp [e]
  right_inv f := by funext i; by_cases e : i = u <;> simp [e]

theorem row_average {V : Type*} [DecidableEq V] [Fintype V] (u v : V) (ne : u ≠ v) (a : ℝ) :
    (∑ f : V → Bool, (if f u ≠ f v then a else 1)) =
    (Fintype.card (V → Bool) : ℝ)*((1+a)/2) := by
  classical
  let w (f : V → Bool) : ℝ := if f u ≠ f v then a else 1
  have perm : (∑ f, w ((toggle u) f)) = ∑ f, w f :=
    Fintype.sum_equiv (toggle u) _ _ (fun _ => rfl)
  have pair (f : V → Bool) : w f + w ((toggle u) f) = 1+a := by
    cases h : f u <;> cases k : f v <;> simp [w,toggle,ne.symm,h,k,add_comm]
  have both : (∑ f, w f) + (∑ f, w ((toggle u) f)) = (Fintype.card (V → Bool) : ℝ)*(1+a) := by
    rw [← Finset.sum_add_distrib]
    simp [pair,mul_add]
  rw [perm] at both
  change (∑ f, w f) = _
  linarith

abbrev Coloring (n : Nat) := Fin (n/2) → Fin n → Bool

def flex {n} (C : Coloring n) (σ : Perm (Fin n)) : Finset (Fin (n/2)) :=
  univ.filter (fun t => C t (σ (rowPair n (t,false))) ≠ C t (σ (rowPair n (t,true))))

theorem color_average {n} (σ : Perm (Fin n)) (a : ℝ) :
    (∑ C : Coloring n, a^(flex C σ).card) =
    (Fintype.card (Coloring n) : ℝ)*((1+a)/2)^(n/2) := by
  classical
  let u := fun t => σ (rowPair n (t,false))
  let v := fun t => σ (rowPair n (t,true))
  let w (t : Fin (n/2)) (f : Fin n → Bool) : ℝ := if f (u t) ≠ f (v t) then a else 1
  have prod (C : Coloring n) : (∏ t, w t (C t)) = a^(flex C σ).card := by
    rw [← Finset.prod_filter]
    simp [flex,u,v]
  have row (t) : (∑ f, w t f) = (Fintype.card (Fin n → Bool) : ℝ)*((1+a)/2) := by
    apply row_average
    intro h
    exact Bool.false_ne_true (congrArg Prod.snd ((rowPair n).injective (σ.injective h)))
  simp_rw [← prod]
  rw [← Fintype.prod_sum]
  simp only [row,prod_const,card_univ,Fintype.card_fin,mul_pow]
  congr 1
  simp [Coloring]

theorem economical_color (n : Nat) (a : ℝ) :
    ∃ C : Coloring n, (∑ σ : Perm (Fin n), a^(flex C σ).card) ≤
      (n.factorial : ℝ)*((1+a)/2)^(n/2) := by
  classical
  let b := (n.factorial : ℝ)*((1+a)/2)^(n/2)
  have mass : (∑ C : Coloring n, ∑ σ : Perm (Fin n), a^(flex C σ).card) = ∑ _ : Coloring n, b := by
    rw [Finset.sum_comm]
    simp only [color_average, sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin,b]
    ring
  by_contra! h
  have lt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Coloring n))) univ_nonempty (fun C _ => h C)
  linarith

open Equiv Finset

theorem oriented_other {ι V : Type*} [DecidableEq V] (p : ι × Bool ↪ V) (σ : Perm V)
    (X : Finset ι) (v : V) (h : ∀ k, v ≠ p k) : oriented p σ X v = σ v := by
  change σ (flips p X.toList v) = σ v
  rw [flips_outside p _ v h]

theorem oriented_twice {ι V : Type*} [DecidableEq V] [DecidableEq ι] (p : ι × Bool ↪ V)
    (σ : Perm V) (X : Finset ι) : oriented p (oriented p σ X) X = σ := by
  classical
  apply Equiv.ext
  intro v
  by_cases h : ∃ k, v = p k
  · obtain ⟨⟨t,b⟩,rfl⟩ := h
    by_cases hx : t ∈ X <;> simp [oriented_at,hx]
  · push Not at h
    rw [oriented_other p _ X v h,oriented_other p σ X v h]

def colorAt {n} (C : Coloring n) (σ : Perm (Fin n)) (t : Fin (n/2)) (b : Bool) : Bool :=
  C t (σ (rowPair n (t,b)))

theorem flex_iff {n} (C : Coloring n) (σ : Perm (Fin n)) (t) :
    t ∈ flex C σ ↔ colorAt C σ t false ≠ colorAt C σ t true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem color_swaps {n} (C : Coloring n) (σ : Perm (Fin n)) (X) (t) (b) :
    colorAt C (oriented (rowPair n) σ X) t b = colorAt C σ t (if t ∈ X then !b else b) := by
  simp only [colorAt,oriented_at]

theorem flex_swaps {n} (C : Coloring n) (σ : Perm (Fin n)) (X) :
    flex C (oriented (rowPair n) σ X) = flex C σ := by
  apply Finset.ext
  intro t
  rw [flex_iff,flex_iff,color_swaps,color_swaps]
  by_cases hx : t ∈ X <;> simp [hx,ne_comm]

def inverted {n} (C : Coloring n) (σ : Perm (Fin n)) : Finset (Fin (n/2)) :=
  (flex C σ).filter (fun t => colorAt C σ t false = true)

def normal {n} (C : Coloring n) (σ : Perm (Fin n)) : Prop :=
  ∀ t ∈ flex C σ, colorAt C σ t false = false

noncomputable def baseOf {n} (C : Coloring n) (σ : Perm (Fin n)) :=
  oriented (rowPair n) σ (inverted C σ)

theorem base_normal {n} (C : Coloring n) (σ : Perm (Fin n)) : normal C (baseOf C σ) := by
  intro t ht
  rw [baseOf,flex_swaps] at ht
  have ne := (flex_iff C σ t).mp ht
  rw [baseOf,color_swaps]
  cases a : colorAt C σ t false <;> cases b : colorAt C σ t true <;>
    simp_all [inverted]

theorem inverted_from_normal {n} (C : Coloring n) (σ : Perm (Fin n)) (hn : normal C σ)
    (X : Finset (Fin (n/2))) (hX : X ⊆ flex C σ) :
    inverted C (oriented (rowPair n) σ X) = X := by
  apply Finset.ext
  intro t
  rw [inverted,mem_filter,flex_swaps,color_swaps]
  by_cases hx : t ∈ X
  · have ht := hX hx
    have a := hn t ht
    have ne := (flex_iff C σ t).mp ht
    cases b : colorAt C σ t true <;> simp_all
  · by_cases ht : t ∈ flex C σ
    · simp [hx,ht,hn t ht]
    · simp [ht,hx]

theorem base_decode {n} (C : Coloring n) (σ : Perm (Fin n)) (hn : normal C σ) (X)
    (hX : X ⊆ flex C σ) : baseOf C (oriented (rowPair n) σ X) = σ := by
  rw [baseOf,inverted_from_normal C σ hn X hX,oriented_twice]

open Equiv Finset

noncomputable def indices {ι : Type*} (T : Finset ι) : Fin T.card ↪ ι :=
  (Fintype.equivFinOfCardEq (show Fintype.card T = T.card by simp)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

noncomputable def activeRows {n} (T : Finset (Fin (n/2))) : Fin T.card × Bool ↪ Fin n :=
  ((indices T).prodMap (Function.Embedding.refl Bool)).trans (rowPair n)

theorem index_mem {ι : Type*} (T : Finset ι) (k) : indices T k ∈ T :=
  ((Fintype.equivFinOfCardEq (show Fintype.card T = T.card by simp)).symm k).property

theorem index_onto {ι : Type*} (T : Finset ι) (x : ι) (hx : x ∈ T) : ∃ k, indices T k = x := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card T = T.card by simp)
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

theorem map_subset_indices {ι} (T : Finset ι) (X : Finset (Fin T.card)) : X.map (indices T) ⊆ T := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := mem_map.mp ht
  exact index_mem T j

theorem encode_subset {ι} (T X : Finset ι) (h : X ⊆ T) :
    ∃ Y : Finset (Fin T.card), Y.map (indices T) = X := by
  classical
  refine ⟨univ.filter (fun k => indices T k ∈ X),?_⟩
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hk).2
  · intro hx
    obtain ⟨k,e⟩ := index_onto T x (h hx)
    exact mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,e ▸ hx⟩,e⟩

theorem active_swaps {n} (T : Finset (Fin (n/2))) (σ : Perm (Fin n)) (X : Finset (Fin T.card)) :
    oriented (activeRows T) σ X = oriented (rowPair n) σ (X.map (indices T)) := by
  classical
  apply Equiv.ext
  intro v
  by_cases h : ∃ z, v = rowPair n z
  · obtain ⟨⟨t,b⟩,rfl⟩ := h
    by_cases ht : t ∈ T
    · obtain ⟨k,rfl⟩ := index_onto T t ht
      change oriented (activeRows T) σ X (activeRows T (k,b)) = _
      rw [oriented_at,oriented_at]
      simp [activeRows]
    · have ne : ∀ z, rowPair n (t,b) ≠ activeRows T z := by
        rintro ⟨k,c⟩ eqn
        change rowPair n (t,b) = rowPair n (indices T k,c) at eqn
        have e : t = indices T k := congrArg Prod.fst ((rowPair n).injective eqn)
        exact ht (e ▸ index_mem T k)
      have nx : t ∉ X.map (indices T) := fun hh => ht (map_subset_indices T X hh)
      rw [oriented_other _ _ _ _ ne,oriented_at]
      simp [nx]
  · push Not at h
    rw [oriented_other (rowPair n) _ _ _ h]
    exact oriented_other _ _ _ _ (fun z => h (indices T z.1,z.2))

noncomputable def unpack {n} (C : Coloring n) (v : (B : {σ : Perm (Fin n) // normal C σ}) ×
    Finset (Fin (flex C B.val).card)) : Perm (Fin n) :=
  oriented (activeRows (flex C v.1.val)) v.1.val v.2

theorem unpack_bijective {n} (C : Coloring n) : Function.Bijective (unpack C) := by
  classical
  constructor
  · rintro ⟨b,X⟩ ⟨c,Y⟩ eqn
    change oriented _ b.val X = oriented _ c.val Y at eqn
    have eb := congrArg (baseOf C) eqn
    simp only [active_swaps,base_decode C _ b.property _ (map_subset_indices _ _),
      base_decode C _ c.property _ (map_subset_indices _ _)] at eb
    obtain rfl : b = c := Subtype.ext eb
    obtain rfl := oriented_injective _ _ eqn
    rfl
  · intro σ
    let B : {τ : Perm (Fin n) // normal C τ} := ⟨baseOf C σ,base_normal C σ⟩
    have hT : flex C B.val = flex C σ := flex_swaps C σ _
    have hsub : inverted C σ ⊆ flex C B.val := by rw [hT]; exact filter_subset _ _
    obtain ⟨Y,he⟩ := encode_subset _ _ hsub
    refine ⟨⟨B,Y⟩,?_⟩
    change oriented _ B.val Y = σ
    rw [active_swaps,he]
    exact oriented_twice _ _ _

open Equiv Finset

def colors {n} (C : Coloring n) : Port n → Bool
  | none => true
  | some (i,j) => if h : i.val/2 < n/2 then xor (decide (i.val % 2=1)) (C ⟨i.val/2,h⟩ j) else true

theorem pair_colors {n} (C : Coloring n) (t : Fin (n/2)) (b : Bool) (j : Fin n) :
    colors C (some (rowPair n (t,b),j)) = xor b (C t j) := by
  simp only [colors]
  have e := (rowPair_image n _ t).mpr ⟨b,rfl⟩
  have lt : (rowPair n (t,b)).val/2 < n/2 := e ▸ t.isLt
  rw [dite_eq_left lt]
  have et : (⟨(rowPair n (t,b)).val/2,lt⟩ : Fin (n/2)) = t := Fin.ext e
  rw [et]
  have m : decide ((rowPair n (t,b)).val % 2 = 1) = b := by
    change decide ((2*t.val+b.toNat) % 2=1) = b
    cases b <;> simp
  rw [m]

def baseSign {V} [Fintype V] [DecidableEq V] (σ : Perm V) : Fin 2 :=
  if Perm.sign σ = -1 then 1 else 0

theorem word_inl {g} (c : Fin 2) (X : Finset (Fin g)) (t : Fin g) :
    finSumFinEquiv (Sum.inl t : Fin g ⊕ Fin 1) ∈ parityWord c X ↔ t ∈ X := by
  simp [parityWord,lift,mem_map_equiv]

theorem word_last {g n} (a : Fin g × Bool ↪ Fin n) (σ : Perm (Fin n)) (X : Finset (Fin g)) :
    finSumFinEquiv (Sum.inr 0 : Fin g ⊕ Fin 1) ∈ parityWord (baseSign σ) X ↔
      Perm.sign (oriented a σ X) = -1 := by
  rw [signBit_mul]
  have aux (b : Fin 2) : (0 : Fin 1) ∈ extra b ↔ b = 1 := by fin_cases b <;> decide
  simp [parityWord,lift,mem_map_equiv,aux,baseSign]

theorem coordinate {n} (C : Coloring n) (σ : Perm (Fin n)) (hn : normal C σ) (z : Port n) :
    let T := flex C σ
    let assign := fun X => word (colors C) (oriented (activeRows T) σ X)
    (∃ d : Prop, ∀ X, z ∈ assign X ↔ d) ∨
    ∃ i : Fin (T.card+1), ∀ X, z ∈ assign X ↔ i ∈ parityWord (baseSign σ) X := by
  classical
  let T := flex C σ
  let a := activeRows T
  cases z with
  | none =>
    right
    exact ⟨finSumFinEquiv (Sum.inr 0),fun X => (mem_word ..).trans (by simpa [legalAt,colors] using (word_last a σ X).symm)⟩
  | some ij =>
    obtain ⟨i,j⟩ := ij
    by_cases hi : ∃ k, i = a k
    · obtain ⟨⟨k,b⟩,rfl⟩ := hi
      have tmem := index_mem T k
      have c₀ := hn _ tmem
      have ne := (flex_iff C σ _).mp tmem
      have c₁ : colorAt C σ (indices T k) true = true := by cases h : colorAt C σ (indices T k) true <;> simp_all
      have cval (v : Bool) : C (indices T k) (σ (a (k,v))) = v := by cases v <;> assumption
      have col (j') : colors C (some (a (k,b),j')) = xor b (C (indices T k) j') := pair_colors C _ _ _
      by_cases hj : ∃ v, j = σ (a (k,v))
      · obtain ⟨v,rfl⟩ := hj
        right
        refine ⟨finSumFinEquiv (Sum.inl k),?_⟩
        intro X
        rw [word_inl,mem_word]
        change ((oriented a σ X (a (k,b)) = σ (a (k,v))) ↔ colors C (some (a (k,b),_)) = true) ↔ _
        rw [oriented_at,col,cval]
        cases b <;> cases v <;> by_cases hx : k ∈ X <;> simp [hx]
      · left
        refine ⟨colors C (some (a (k,b),j)) ≠ true,?_⟩
        intro X
        rw [mem_word]
        have e : ¬ legalAt (oriented a σ X) (some (a (k,b),j)) := by
          change oriented a σ X (a (k,b)) ≠ j
          rw [oriented_at]
          exact fun h => hj ⟨_,h.symm⟩
        tauto
    · push Not at hi
      left
      refine ⟨(σ i = j ↔ colors C (some (i,j)) = true),?_⟩
      intro X
      rw [mem_word]
      change ((oriented a σ X i = j ↔ _) ↔ _)
      rw [oriented_other a σ X i hi]

open Equiv Finset

abbrev NormalBase {n} (C : Coloring n) := {σ : Perm (Fin n) // normal C σ}

theorem parityWord_par {g : Nat} (c : Fin 2) (X : Finset (Fin g)) :
    (parityWord c X).card % 2 = c.val := by
  rw [parityWord,lift_card]
  change (X.card+(c.val+X.card) % 2) % 2 = c.val
  have := c.isLt
  omega

theorem lift_lattice {n} {C : Coloring n} (B : NormalBase C) {X Y Z : Finset (Fin (flex C B.val).card)} :
    let c := baseSign B.val
    let w := fun X => word (colors C) (oriented (activeRows (flex C B.val)) B.val X)
    (parityWord c Z = parityWord c X ∩ parityWord c Y → w Z = w X ∩ w Y) ∧
    (parityWord c Z = parityWord c X ∪ parityWord c Y → w Z = w X ∪ w Y) := by
  classical
  constructor <;> intro e <;> apply Finset.ext <;> intro z
  · rcases coordinate C B.val B.property z with ⟨d,h⟩|⟨i,h⟩
    · simp only [mem_inter,h,and_self]
    · simp only [mem_inter,h,e]
  · rcases coordinate C B.val B.property z with ⟨d,h⟩|⟨i,h⟩
    · simp only [mem_union,h,or_self]
    · simp only [mem_union,h,e]

theorem classify_cube {n r} {C : Coloring n} (B : NormalBase C)
    (part : Part ((flex C B.val).card+1) (baseSign B.val).val r) :
    let T := flex C B.val
    let w := fun X => word (colors C) (oriented (activeRows T) B.val X)
    ∃ tag : Finset (Fin T.card) → Fin r, ∀ X Y, tag X = tag Y →
      (∃ Z, tag Z = tag X ∧ w Z = w X ∩ w Y) ∧
       ∃ Z, tag Z = tag X ∧ w Z = w X ∪ w Y := by
  classical
  let c := baseSign B.val
  obtain ⟨F,cover,uniq,closed⟩ := part
  have ex (X : Finset (Fin (flex C B.val).card)) : ∃ i, parityWord c X ∈ F i :=
    (cover _).mp (Or.inr (parityWord_par c X))
  let tag := fun X => (ex X).choose
  have ht (X) : parityWord c X ∈ F (tag X) := (ex X).choose_spec
  refine ⟨tag,?_⟩
  intro X Y e
  have hx := ht X
  have hy := ht Y
  rw [← e] at hy
  obtain ⟨_,meet,join⟩ := closed _ _ hx _ hy
  have repr (P) (h : P ∈ F (tag X)) : ∃ Z, tag Z = tag X ∧ parityWord c Z = P := by
    have pe := (cover P).mpr ⟨_,h⟩
    have pc : P.card % 2 = c.val := pe.resolve_left (by have := c.isLt; omega)
    obtain ⟨Z,hZ,_⟩ := (parityWord_iff c P).mp pc
    have hm := ht Z
    rw [hZ] at hm
    exact ⟨Z,uniq _ _ _ hm h,hZ⟩
  obtain ⟨U,tu,u⟩ := repr _ meet
  obtain ⟨V,tv,v⟩ := repr _ join
  exact ⟨⟨U,tu,(lift_lattice B).1 u⟩,⟨V,tv,(lift_lattice B).2 v⟩⟩

open Equiv Finset

theorem cube_labels {n d} (C : Coloring n) [DecidablePred (normal C)] (r : NormalBase C → Nat)
    (parts : ∀ B, Part ((flex C B.val).card+1) (baseSign B.val).val (r B))
    (capacity : (∑ B, r B) ≤ 2^d) : strictHost n d := by
  classical
  let e := Equiv.ofBijective _ (unpack_bijective C)
  let L := (B : NormalBase C) × Fin (r B)
  let f := fun B => (classify_cube B (parts B)).choose
  let tag (σ : Perm (Fin n)) : L := ⟨(e.symm σ).1, f (e.symm σ).1 (e.symm σ).2⟩
  have tagE (B : NormalBase C) (X) : tag (e ⟨B,X⟩) = ⟨B, f B X⟩ := by
    exact congrArg (fun u => (Sigma.mk u.1 (f u.1 u.2) : L)) (e.symm_apply_apply ⟨B,X⟩)
  have gr (B : NormalBase C) (X) : samePairs B.val (e ⟨B,X⟩) := by
    change samePairs _ (oriented _ B.val X)
    rw [active_swaps]
    exact oriented_pairs _ _
  apply strict_with_labels (colors C) tag
  · simpa [L,Fintype.card_sigma] using capacity
  · rintro σ τ ht
    obtain ⟨⟨B,X⟩,rfl⟩ := e.surjective σ
    obtain ⟨⟨D,Y⟩,rfl⟩ := e.surjective τ
    rw [tagE,tagE] at ht
    obtain rfl : B = D := congrArg Sigma.fst ht
    exact fun t j => ((gr B X t j).symm.trans (gr B Y t j))
  · rintro σ τ ht
    obtain ⟨⟨B,X⟩,rfl⟩ := e.surjective σ
    obtain ⟨⟨D,Y⟩,rfl⟩ := e.surjective τ
    rw [tagE,tagE] at ht
    obtain rfl : B = D := congrArg Sigma.fst ht
    have ht' : f B X = f B Y := Sigma.mk.inj_iff.mp ht |>.2 |> eq_of_heq
    obtain ⟨⟨U,tu,wu⟩,⟨V,tv,wv⟩⟩ := (classify_cube B (parts B)).choose_spec X Y ht'
    change f B U = f B X at tu
    change f B V = f B X at tv
    exact ⟨⟨e ⟨B,U⟩,by rw [tagE,tagE,tu],wu⟩,⟨e ⟨B,V⟩,by rw [tagE,tagE,tv],wv⟩⟩

theorem weighted_sum_cubes {n} (C : Coloring n) [DecidablePred (normal C)] (a : ℝ) :
    (∑ σ : Perm (Fin n), a^(flex C σ).card) =
      ∑ B : NormalBase C, (2*a)^(flex C B.val).card := by
  classical
  let e := Equiv.ofBijective _ (unpack_bijective C)
  have v (u : (B : NormalBase C) × Finset (Fin (flex C B.val).card)) :
      flex C (e u) = flex C u.1.val := by
    change flex C (oriented _ _ _) = _
    rw [active_swaps,flex_swaps]
  calc _ = ∑ u : (B : NormalBase C) × Finset (Fin (flex C B.val).card), a^(flex C u.1.val).card :=
            (Fintype.sum_equiv e _ _ (fun u => by rw [v])).symm
       _ = _ := by
         rw [Fintype.sum_sigma]
         apply Finset.sum_congr rfl
         intro B _
         simp [mul_pow]

open Finset Equiv

theorem upper_all {ε : ℝ} (he : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ n d : Nat,
    K*(n.factorial : ℝ)*((2+rate+ε)/4)^(n/2) ≤ (2 : ℝ)^d → projectHost n d true := by
  classical
  obtain ⟨k,hk,part⟩ := uniform_parts he
  let b := rate+ε
  have hb : 1 ≤ b := by dsimp [b]; linarith [rate_bounds.1]
  have hk0 : 0 ≤ k := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hkb : 0 ≤ k*b := mul_nonneg hk0 hb0
  refine ⟨k*b,one_le_mul_of_one_le_of_one_le hk hb,?_⟩
  intro n d cap
  obtain ⟨C,economy⟩ := economical_color n (b/2)
  let r := fun B : NormalBase C => (part ((flex C B.val).card+1)).choose
  have terms (B : NormalBase C) := (part ((flex C B.val).card+1)).choose_spec
  have bound (B : NormalBase C) : (r B : ℝ) ≤ k*b*b^(flex C B.val).card := by
    have ht := (terms B).2
    change (r B : ℝ) ≤ k*b^((flex C B.val).card+1) at ht
    rw [pow_succ] at ht
    linarith only [ht, show k * b ^ (flex C B.val).card * b = k*b*b^(flex C B.val).card by ring,
      show k * (b ^ (flex C B.val).card * b) = k*b*b^(flex C B.val).card by ring]
  apply strict_actual
  apply cube_labels C r
  · intro B
    exact part_parity (terms B).1 _ (baseSign B.val).isLt
  · have sumBound := Finset.sum_le_sum (s := univ) (fun B _ => bound B)
    rw [← Finset.mul_sum] at sumBound
    have eqn := weighted_sum_cubes C (b/2)
    rw [show 2*(b/2) = b by ring] at eqn
    rw [← eqn] at sumBound
    have e : (1+b/2)/2 = (2+rate+ε)/4 := by dsimp [b]; ring
    rw [e] at economy
    have combined := sumBound.trans (mul_le_mul_of_nonneg_left economy hkb)
    rw [← mul_assoc] at combined
    exact_mod_cast combined.trans cap

open Equiv Finset

theorem common_base {n} (C : Coloring n) (σ τ : Perm (Fin n)) (pairs : samePairs σ τ)
    (fixed : ∀ t : Fin (n/2), colorAt C σ t false = colorAt C τ t false →
      σ (rowPair n (t,false)) = τ (rowPair n (t,false))) : baseOf C σ = baseOf C τ := by
  classical
  obtain ⟨⟨B,x⟩,rfl⟩ := (unpack_bijective C).2 σ
  let I := x.map (indices (flex C B.val))
  have hI : I ⊆ flex C B.val := map_subset_indices _ _
  have es : unpack C ⟨B,x⟩ = oriented (rowPair n) B.val I := active_swaps _ _ _
  rw [es] at fixed pairs ⊢
  have hpair : samePairs B.val τ := fun t j => (oriented_pairs _ I t j).trans (pairs t j)
  obtain ⟨Y,rfl,_⟩ := all_oriented hpair
  have hY : Y ⊆ flex C B.val := by
    intro t ht
    by_contra ht'
    have ni : t ∉ I := fun h => ht' (hI h)
    have eqc : colorAt C B.val t false = colorAt C B.val t true := by
      by_contra e
      exact ht' ((flex_iff ..).mpr e)
    have eqn := fixed t (by simp [color_swaps,ht,ni,eqc])
    simp [oriented_at,ht,ni] at eqn
  rw [base_decode C B.val B.property I hI,base_decode C B.val B.property Y hY]

theorem extract_data {n d} (h : projectHost n d false) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port n → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, Selected G w I O C → ∃ σ, reads p C σ) ∧
      (∀ σ, ∃! C, Selected G w I O C ∧ reads p C σ) ∧
      ∀ σ τ X Y, Selected G w I O X → Selected G w I O Y → reads p X σ → reads p Y τ →
        X ∩ D = Y ∩ D → samePairs σ τ := by
  classical
  obtain ⟨N,G,w,p,D,S,I,O,hD,hb,_,sound,unique,uses⟩ := h
  dsimp only at sound unique uses
  have eN : (fun x y : Fin N => Classical.propDecidable (x = y)) = instDecidableEqFin N := Subsingleton.elim _ _
  have en : (fun x y : Fin n => Classical.propDecidable (x = y)) = instDecidableEqFin n := Subsingleton.elim _ _
  try rw [eN] at sound
  try rw [en] at sound
  try rw [eN] at unique
  try rw [en] at unique
  try rw [eN] at uses
  try rw [en] at uses
  refine ⟨N,G,w,p,D,S,I,O,hD,hb,sound,unique,?_⟩
  intro σ τ X Y hX hY rX rY eqn t j
  have iff_read (P : Finset (Fin N)) (π : Perm (Fin n)) (rd : reads p P π) :
      (∃ i : Fin n, i.val/2=t.val ∧ p (some (i,j)) ∈ P) ↔ ∃ b, π (rowPair n (t,b)) = j := by
    constructor
    · rintro ⟨i,hr,hi⟩
      obtain ⟨b,rfl⟩ := (rowPair_image n i t).mp hr
      exact ⟨b,(rd.1 _ _).mp hi⟩
    · rintro ⟨b,ev⟩
      exact ⟨_,(rowPair_image ..).mpr ⟨b,rfl⟩,(rd.1 _ _).mpr ev⟩
  exact (iff_read X σ rX).symm.trans ((uses X Y hX hY eqn t j).trans (iff_read Y τ rY))

open Equiv Finset

theorem lower_colors {n d} (host : projectHost n d false) :
    ∃ C : Coloring n, (∑ σ : Perm (Fin n), (rate/2)^(flex C σ).card) ≤ 2*(2 : ℝ)^d := by
  classical
  obtain ⟨N,G,w,p,D,S,I,O,hd,bip,sound,unique,group⟩ := extract_data host
  let C : Coloring n := fun t j => decide (p (some (rowPair n (t,false),j)) ∈ S)
  have same {σ τ X Y} (hx : Selected G w I O X) (hy : Selected G w I O Y)
      (rx : reads p X σ) (ry : reads p Y τ) (e : X ∩ D = Y ∩ D) : baseOf C σ = baseOf C τ := by
    apply common_base C _ _ (group σ τ X Y hx hy rx ry e)
    intro t eqn
    apply incompatible_row_fixed G w D S I O (fun i j => p (some (i,j))) bip _ e hx hy σ τ rx.1 ry.1 (rowPair n (t,false))
    · simpa [colorAt,C] using eqn
    · intro A ha
      obtain ⟨ρ,hρ⟩ := sound A ha
      exact ⟨ρ,hρ.1⟩
  let Z (B : NormalBase C) := D.powerset.filter (fun z =>
    ∃ σ X, Selected G w I O X ∧ reads p X σ ∧ X ∩ D = z ∧ baseOf C σ = B.val)
  have inside (B : NormalBase C) (x) :
      baseOf C (oriented (activeRows (flex C B.val)) B.val x) = B.val := by
    rw [active_swaps,base_decode C _ B.property _ (map_subset_indices _ _)]
  have cost (B : NormalBase C) : rate^(flex C B.val).card ≤ 2*((Z B).card : ℝ) := by
    apply cube_cost p (activeRows _) B.val G w D S I O (Z B) bip _ unique
    · intro x
      obtain ⟨A,⟨hs,hr⟩,_⟩ := unique (oriented (activeRows _) B.val x)
      exact ⟨A,hs,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,_,A,hs,hr,rfl,inside B x⟩,hr⟩
    · intro A hs hz
      obtain ⟨σ,hr⟩ := sound A hs
      obtain ⟨τ,Y,hy,ry,ey,by'⟩ := (mem_filter.mp hz).2
      have eb := (same hs hy hr ry ey.symm).trans by'
      obtain ⟨⟨T,x⟩,ex⟩ := (unpack_bijective C).2 σ
      have bt : T = B := Subtype.ext (by rw [← inside T x]; exact (congrArg (baseOf C) ex).trans eb)
      obtain rfl := bt
      exact ⟨x, by change reads p A (unpack C ⟨T,x⟩); rw [ex]; exact hr⟩
    · intro k
      have h := index_mem (flex C B.val) k
      have f := B.property _ h
      have g := (flex_iff C B.val _).mp h
      have q : colorAt C B.val (indices _ k) true = true := by cases e : colorAt C B.val (indices _ k) true <;> simp_all
      exact of_decide_eq_true q
  have disj : (↑(univ : Finset (NormalBase C)) : Set (NormalBase C)).PairwiseDisjoint Z := by
    intro B _ T _ ne
    apply Finset.disjoint_left.mpr
    intro z hb ht
    obtain ⟨σ,X,hx,rx,ex,bx⟩ := (mem_filter.mp hb).2
    obtain ⟨τ,Y,hy,ry,ey,by'⟩ := (mem_filter.mp ht).2
    exact ne (Subtype.ext (bx.symm.trans ((same hx hy rx ry (ex.trans ey.symm)).trans by')))
  have sub : univ.biUnion Z ⊆ D.powerset := by
    intro z hz
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hb).1
  have bound := card_le_card sub
  rw [Finset.card_biUnion disj,card_powerset] at bound
  have cap : (∑ B, ((Z B).card : ℝ)) ≤ (2 : ℝ)^d := by
    exact_mod_cast bound.trans (Nat.pow_le_pow_right (by decide) hd)
  refine ⟨C,?_⟩
  rw [weighted_sum_cubes C (rate/2),show 2*(rate/2) = rate by ring]
  have z := Finset.sum_le_sum (s := univ) (fun B _ => cost B)
  rw [← Finset.mul_sum] at z
  linarith

open Equiv Finset

theorem transport_pair {α : Type*} [DecidableEq α] (V : Finset α) {p q : α × α}
    (hp : p ∈ V.offDiag) (hq : q ∈ V.offDiag) :
    ∃ ρ : Perm α, ρ p.1=q.1 ∧ ρ p.2=q.2 ∧ ∀ z ∉ V, ρ z=z := by
  classical
  obtain ⟨pu,pv,pne⟩ := mem_offDiag.mp hp
  obtain ⟨qu,qv,qne⟩ := mem_offDiag.mp hq
  let s := Equiv.swap p.1 q.1
  have first : s p.1 = q.1 := swap_apply_left ..
  have sec : s p.2 ≠ q.1 := fun e => pne ((s.injective (e.trans first.symm)).symm)
  have sv : s p.2 ∈ V := by
    by_cases e : p.2 = q.1
    · rw [e]; simpa [s] using pu
    · simpa [s,Equiv.swap_apply_of_ne_of_ne pne.symm e] using pv
  refine ⟨Equiv.swap (s p.2) q.2 * s,?_,?_,?_⟩
  · rw [Perm.mul_apply,first,Equiv.swap_apply_of_ne_of_ne sec.symm qne]
  · simp [Perm.mul_apply]
  · intro z hz
    have n₁ : z ≠ p.1 := fun e => hz (e ▸ pu)
    have n₂ : z ≠ q.1 := fun e => hz (e ▸ qu)
    have n₃ : z ≠ s p.2 := fun e => hz (e ▸ sv)
    have n₄ : z ≠ q.2 := fun e => hz (e ▸ qv)
    change Equiv.swap (s p.2) q.2 (Equiv.swap p.1 q.1 z) = z
    rw [swap_apply_of_ne_of_ne n₁ n₂,swap_apply_of_ne_of_ne n₃ n₄]

def pairAt {α : Type*} (u v : α) (σ : Perm α) := (σ u,σ v)

def fixedPair {α : Type*} [DecidableEq α] (H : Finset (Perm α)) (u v : α) (p : α × α) :=
  H.filter (fun σ => pairAt u v σ = p)

theorem equal_fibers {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Perm α)) (u v : α)
    (stable : ∀ ρ : Perm α, (∀ z ∉ V, ρ z=z) → ∀ σ, σ ∈ H ↔ ρ*σ ∈ H)
    {p q : α × α} (hp : p ∈ V.offDiag) (hq : q ∈ V.offDiag) :
    (fixedPair H u v p).card = (fixedPair H u v q).card := by
  classical
  obtain ⟨ρ,h₁,h₂,hr⟩ := transport_pair V hp hq
  let e : Perm α ≃ Perm α := Equiv.mulLeft ρ
  have eapp (σ) : e σ = ρ*σ := rfl
  have ep (σ) : pairAt u v (e σ) = q ↔ pairAt u v σ = p := by
    change (ρ (σ u),ρ (σ v)) = q ↔ (σ u,σ v) = p
    rw [Prod.ext_iff,Prod.ext_iff]
    simp only
    rw [← h₁,← h₂]
    simp
  have eqn : (fixedPair H u v p).map e.toEmbedding = fixedPair H u v q := by
    apply Finset.ext
    intro τ
    obtain ⟨σ,rfl⟩ := e.surjective τ
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
    simp only [fixedPair,mem_filter]
    exact and_congr (stable ρ hr σ) (ep σ).symm
  rw [← eqn,card_map]

open Equiv Finset

noncomputable def rowWeight {α : Type*} (P : Nat → α × α → Bool) (a : ℝ)
    (row : Nat → Bool → α) (σ : Perm α) : Nat → ℝ
  | 0 => 1
  | k+1 => (if P k (pairAt (row k false) (row k true) σ) then a else 1) * rowWeight P a row σ k

theorem expose_exact {α : Type*} [DecidableEq α] (P : Nat → α × α → Bool) (a : ℝ)
    (row : Nat → Bool → α) (k : Nat) (V : Finset α) (H : Finset (Perm α))
    (distinct : ∀ i < k, ∀ j < k, ∀ b c, row i b = row j c → i=j ∧ b=c)
    (live : ∀ σ ∈ H, ∀ t < k, ∀ b, σ (row t b) ∈ V)
    (stable : ∀ ρ : Perm α, (∀ z ∉ V, ρ z=z) → ∀ σ, σ ∈ H ↔ ρ*σ ∈ H) :
    (∑ σ ∈ H, rowWeight P a row σ k) = (H.card : ℝ)*mean P a k V := by
  classical
  induction k generalizing V H with
  | zero => simp [rowWeight,mean]
  | succ k ih =>
    by_cases empty : H = ∅
    · simp [empty]
    obtain ⟨σ₀,h₀⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let u := row k false
    let v := row k true
    have uv : u ≠ v := fun e => Bool.false_ne_true ((distinct k (by omega) k (by omega) _ _ e).2)
    have img (σ) (hs : σ ∈ H) : pairAt u v σ ∈ V.offDiag :=
      mem_offDiag.mpr ⟨live σ hs k (by omega) false,live σ hs k (by omega) true,σ.injective.ne uv⟩
    let m := (fixedPair H u v (pairAt u v σ₀)).card
    have card (p) (hp : p ∈ V.offDiag) : (fixedPair H u v p).card = m :=
      equal_fibers V H u v stable hp (img _ h₀)
    have allcard := Finset.card_eq_sum_card_fiberwise img
    change H.card = ∑ p ∈ V.offDiag, (fixedPair H u v p).card at allcard
    have mass : H.card = V.offDiag.card * m := by
      rw [allcard,Finset.sum_congr rfl card]
      simp
    let step (p : α × α) := (if P k p then a else 1) * mean P a k ((V.erase p.1).erase p.2)
    have slice (p : α × α) (hp : p ∈ V.offDiag) :
        (∑ σ ∈ fixedPair H u v p, rowWeight P a row σ (k+1)) = (m : ℝ)*step p := by
      let B := fixedPair H u v p
      let T := (V.erase p.1).erase p.2
      have bs (π) : π ∈ B ↔ π ∈ H ∧ pairAt u v π = p := mem_filter
      have newLive : ∀ π ∈ B, ∀ t < k, ∀ b, π (row t b) ∈ T := by
        intro π hπ t ht b
        obtain ⟨hg,ep⟩ := (bs π).mp hπ
        have x : π u=p.1 := congrArg Prod.fst ep
        have y : π v=p.2 := congrArg Prod.snd ep
        have f (c) : row t b ≠ row k c := fun e => (Nat.ne_of_lt ht) (distinct t (by omega) k (by omega) _ _ e).1
        exact mem_erase.mpr ⟨y ▸ π.injective.ne (f true),mem_erase.mpr ⟨x ▸ π.injective.ne (f false), live π hg t (by omega) b⟩⟩
      have newStable : ∀ ρ : Perm α, (∀ z ∉ T, ρ z=z) → ∀ π, π ∈ B ↔ ρ*π ∈ B := by
        intro ρ hρ π
        have old : ∀ z ∉ V, ρ z=z := fun z hz => hρ z (fun h => hz (mem_of_mem_erase (mem_of_mem_erase h)))
        have l := hρ p.1 (by simp [T])
        have r := hρ p.2 (by simp [T])
        rw [bs,bs,← stable ρ old]
        apply and_congr_right
        intro _
        change (π u,π v) = p ↔ (ρ (π u),ρ (π v)) = p
        rw [Prod.ext_iff,Prod.ext_iff]
        simp only
        exact and_congr (by
          constructor
          · intro e; rw [e,l]
          · intro e; exact ρ.injective (e.trans l.symm)) (by
          constructor
          · intro e; rw [e,r]
          · intro e; exact ρ.injective (e.trans r.symm))
      have ih' := ih T B (fun i _ j _ => distinct i (by omega) j (by omega)) newLive newStable
      calc _ = ∑ σ ∈ B, (if P k p then a else 1)*rowWeight P a row σ k := by
                  apply Finset.sum_congr rfl
                  intro π hπ
                  change (if P k (pairAt u v π) then a else 1)*_ = _
                  rw [(bs π).mp hπ |>.2]
           _ = _ := by
                  rw [← Finset.mul_sum,ih']
                  change _ * (((fixedPair H u v p).card : ℝ) * mean P a k T) = _
                  rw [card p hp]
                  dsimp [step,T]
                  ring
    rw [← Finset.sum_fiberwise_of_maps_to img (fun σ => rowWeight P a row σ (k+1))]
    change (∑ p ∈ V.offDiag, ∑ σ ∈ fixedPair H u v p, rowWeight P a row σ (k+1)) = _
    rw [Finset.sum_congr rfl slice,← Finset.mul_sum,mass, Nat.cast_mul]
    have pos : (V.offDiag.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_,img _ h₀⟩).ne'
    change _ = _ * ((∑ p ∈ V.offDiag, step p)/(V.offDiag.card : ℝ))
    field_simp

open Equiv Finset

theorem rowWeight_product {α : Type*} (P : Nat → α × α → Bool) (a : ℝ)
    (row : Nat → Bool → α) (σ : Perm α) (k : Nat) :
    rowWeight P a row σ k = ∏ t : Fin k,
      (if P t.val (pairAt (row t.val false) (row t.val true) σ) then a else 1) := by
  induction k with
  | zero => simp [rowWeight]
  | succ k ih => rw [rowWeight,Fin.prod_univ_castSucc,ih]; exact mul_comm _ _

theorem count_lower {n : Nat} (C : Coloring n) (a : ℝ) (ha : 1/2 ≤ a) (ha' : a ≤ 1) :
    (n.factorial : ℝ)*(((1+a)/2)^(n/2)/((n/2+1 : Nat) : ℝ)) ≤
    ∑ σ : Perm (Fin n), a^(flex C σ).card := by
  classical
  by_cases hn : 0 < n
  · let q := n/2
    let row := fun t b => if h : t < q then rowPair n (⟨t,h⟩,b) else ⟨0,hn⟩
    let f := fun t (u : Fin n) => if h : t < q then C ⟨t,h⟩ u else false
    let P := fun t (z : Fin n × Fin n) => decide (f t z.1 ≠ f t z.2)
    have inj : ∀ i < q, ∀ j < q, ∀ b c, row i b=row j c → i=j ∧ b=c := by
      intro i hi j hj b c e
      simp only [row,dite_eq_left hi,dite_eq_left hj] at e
      obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp ((rowPair n).injective e)
      exact ⟨congrArg Fin.val e₁,e₂⟩
    have mass := expose_exact P a row q (univ : Finset (Fin n)) (univ : Finset (Perm (Fin n))) inj
      (by intros; exact mem_univ _) (by intros; simp)
    have val (σ : Perm (Fin n)) : rowWeight P a row σ q = a^(flex C σ).card := by
      rw [rowWeight_product]
      have h (t : Fin q) : (if P t.val (pairAt (row t.val false) (row t.val true) σ) then a else 1) =
          (if t ∈ flex C σ then a else 1) := by
        by_cases ht : t ∈ flex C σ
        · have ne := (flex_iff C σ t).mp ht
          simp [row,P,pairAt,f,t.isLt,ht,colorAt] at ne ⊢
          simp [ne]
        · have eq := not_ne_iff.mp (fun e => ht ((flex_iff C σ t).mpr e))
          simp [colorAt] at eq
          simp [row,P,pairAt,f,t.isLt,ht,eq]
      simp_rw [h]
      rw [← Finset.prod_filter]
      simp
    simp only [val,card_univ,Fintype.card_perm,Fintype.card_fin] at mass
    have avg := mean_lower P f (by intro k p h; exact of_decide_eq_true h) ha ha' q
      (univ : Finset (Fin n)) (by simp [q]; omega)
    rw [mass]
    exact mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg _)
  · obtain rfl : n = 0 := by omega
    simp [flex]

theorem lower_all {n d : Nat} (h : projectHost n d false) :
    (n.factorial : ℝ)*((2+rate)/4)^(n/2) ≤ 2*((n/2+1 : Nat) : ℝ)*(2 : ℝ)^d := by
  obtain ⟨C,cap⟩ := lower_colors h
  have ⟨lo,hi⟩ := rate_bounds
  have hr := (count_lower C (rate/2) (by linarith) (by linarith)).trans cap
  rw [show (1+rate/2)/2 = (2+rate)/4 by ring, ← mul_div_assoc] at hr
  have den : (0 : ℝ) < ((n/2+1 : Nat) : ℝ) := by positivity
  have e := (div_le_iff₀ den).mp hr
  linarith only [e,show 2*(2 : ℝ)^d*((n/2+1 : Nat) : ℝ) = 2*((n/2+1 : Nat) : ℝ)*2^d by ring]

def projectPart (m c r : Nat) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ F : Fin r → Finset (Finset (Fin m)),
    (∀ X : Finset (Fin m), (c = 2 ∨ X.card % 2 = c) ↔ ∃ i, X ∈ F i) ∧
    (∀ i j X, X ∈ F i → X ∈ F j → i = j) ∧
    ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i,
      X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i

noncomputable def projectRate : ℝ :=
  sInf {z : ℝ | ∃ m r : Nat, 0 < m ∧ projectPart m 2 r ∧ z = (r : ℝ)^(1/(m : ℝ))}

theorem projectPart_eq (m c r : Nat) : projectPart m c r = Part m c r := by
  unfold projectPart Part
  rw [show (fun x y : Fin m => Classical.propDecidable (x = y)) = instDecidableEqFin m from Subsingleton.elim _ _]

theorem projectRate_eq : projectRate = rate := by
  simp only [projectRate,projectPart_eq,rate,Roots]

theorem bounds_together :
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ n d : Nat,
    (projectHost n d false → (n.factorial : ℝ)*((2+projectRate)/4)^(n/2) ≤ 2*((n/2+1 : Nat) : ℝ)*(2 : ℝ)^d) ∧
    (K*(n.factorial : ℝ)*((2+projectRate+ε)/4)^(n/2) ≤ (2 : ℝ)^d → projectHost n d true) := by
  rw [projectRate_eq]
  intro ε hε
  obtain ⟨K,hK,upper⟩ := upper_all hε
  exact ⟨K,hK,fun n d => ⟨lower_all,upper n d⟩⟩

end PEqualNP.Outside.L_pcx_575.Aux

theorem PEqualNP.Outside.L_pcx_575 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let part := fun (m c r : Nat) =>
  ∃ F : Fin r → Finset (Finset (Fin m)),
    (∀ X : Finset (Fin m), (c = 2 ∨ X.card % 2 = c) ↔ ∃ i, X ∈ F i) ∧
    (∀ i j X, X ∈ F i → X ∈ F j → i = j) ∧
    ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i,
      X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i
let rate := sInf {z : ℝ | ∃ m r : Nat, 0 < m ∧ part m 2 r ∧ z = (r : ℝ)^(1/(m : ℝ))}
∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ n d : Nat,
  let q := n/2
  let V := Fin n
  let Port := Option (V × V)
  let host := fun (strict : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ ∀ e ∈ G, e.1 < e.2) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val / 2 = t.val ∧ p (some (i,j)) ∈ C
      (∀ C, sel C → ∃ σ, reads C σ) ∧ (∀ σ, ∃! C, sel C ∧ reads C σ) ∧
      ∀ C B, sel C → sel B → C ∩ D = B ∩ D →
        ∀ t j, used C t j ↔ used B t j
  (host false → (n.factorial : ℝ)*((2+rate)/4)^q ≤
    2*((q+1 : Nat) : ℝ)*(2 : ℝ)^d) ∧
    (K*(n.factorial : ℝ)*((2+rate+ε)/4)^q ≤ (2 : ℝ)^d → host true) := by
  exact PEqualNP.Outside.L_pcx_575.Aux.bounds_together
