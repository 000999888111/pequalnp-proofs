import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2683

theorem zeta_injective {ι R : Type} [DecidableEq ι] [AddCancelCommMonoid R]
    {f g : Finset ι → R}
    (h : ∀ S : Finset ι, (∑ U ∈ S.powerset, f U) = ∑ U ∈ S.powerset, g U) :
    f = g := by
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he := h S
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S),
      ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S)] at he
    have hs : (∑ U ∈ S.powerset.erase S, f U) = ∑ U ∈ S.powerset.erase S, g U :=
      Finset.sum_congr rfl fun U hU => ih U
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2, (Finset.mem_erase.mp hU).1⟩)
    exact add_left_cancel (hs ▸ he)

abbrev Load (h : Nat) := Fin h → Nat
abbrev Poly (p h : Nat) := AddMonoidAlgebra (ZMod p) (Load h)

noncomputable def mon {p h : Nat} (w : Load h) : Poly p h :=
  AddMonoidAlgebra.single w 1

theorem prod_mon {ι : Type} [DecidableEq ι] {p h : Nat}
    (D : Finset ι) (w : ι → Load h) :
    (∏ i ∈ D, mon (p := p) (w i)) = mon (∑ i ∈ D, w i) := by
  induction D using Finset.induction_on with
  | empty => simp [mon, AddMonoidAlgebra.one_def]
  | insert a D ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    simp [mon]

theorem subset_expansion {ι : Type} [DecidableEq ι] {p h : Nat}
    (D : Finset ι) (w : ι → Load h) :
    (∏ i ∈ D, (1 + mon (p := p) (w i))) =
      ∑ U ∈ D.powerset, mon (∑ i ∈ U, w i) := by
  simp_rw [add_comm (1 : Poly p h)]
  rw [Finset.prod_add]
  simp [prod_mon]

theorem normalized {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {p h : Nat} [Fact p.Prime] (D : Finset ι) (a : ι → κ) (k : ι → Nat)
    (u : κ → Load h) :
    (∏ i ∈ D, (1 + mon (p := p) (p ^ k i • u (a i)))) =
      ∏ s : κ, (1 + mon (u s)) ^ (∑ i ∈ D.filter (fun i => a i = s), p ^ k i) := by
  classical
  let : CharP (Poly p h) p := charP_of_injective_algebraMap' (ZMod p) p
  have frob (n : Nat) (w : Load h) :
      (1 + mon (p := p) w) ^ p ^ n = 1 + mon (p ^ n • w) := by
    rw [add_pow_char_pow]
    simp [mon]
  simp_rw [← frob]
  calc
    _ = ∏ s : κ, ∏ i ∈ D.filter (fun i => a i = s), (1 + mon (p := p) (u (a i))) ^ p ^ k i := by
      symm
      simpa using Finset.prod_fiberwise_eq_prod_filter D Finset.univ a
        (fun i => (1 + mon (p := p) (u (a i))) ^ p ^ k i)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro s _
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

noncomputable def gen {ι : Type} {p h : Nat}
    (D : Finset ι) (w : ι → Load h) : Poly p h :=
  ∏ i ∈ D, (1 + mon (w i))

theorem coeff_gen {ι : Type} [DecidableEq ι] {p h : Nat}
    (D : Finset ι) (w : ι → Load h) (b : Load h) :
    (gen (p := p) D w).coeff b =
      (((D.powerset.filter (fun U => (∑ i ∈ U, w i) = b)).card : Nat) : ZMod p) := by
  classical
  rw [gen, subset_expansion, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Nat.cast_one]

theorem add_load_iff {h : Nat} (x y b : Load h) (hy : y ≤ b) :
    x + y = b ↔ x = b - y := by
  constructor
  · intro he
    funext j
    have hj := congrFun he j
    change x j + y j = b j at hj
    change x j = b j - y j
    omega
  · intro he
    funext j
    have hj := congrFun he j
    have hj' := hy j
    change y j ≤ b j at hj'
    change x j = b j - y j at hj
    change x j + y j = b j
    omega

theorem obs_sum {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {p h : Nat}
    (D : Finset ι) (E : Finset κ) (w : ι → Load h) (v : κ → Load h)
    (b : Load h) :
    (((D.powerset ×ˢ E.powerset).filter
      (fun z => (∑ i ∈ z.1, w i) + (∑ i ∈ z.2, v i) = b)).card : ZMod p) =
    ∑ V ∈ E.powerset,
      if (∑ i ∈ V, v i) ≤ b then (gen (p := p) D w).coeff (b - (∑ i ∈ V, v i)) else 0 := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V _
  let y := ∑ i ∈ V, v i
  simp only [Nat.cast_one]
  change (∑ U ∈ D.powerset, if (∑ i ∈ U, w i) + y = b then (1 : ZMod p) else 0) =
    if y ≤ b then (gen D w).coeff (b - y) else 0
  by_cases hy : y ≤ b
  · rw [ite_eq_left hy, coeff_gen, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [add_load_iff _ y b hy, Nat.cast_one]
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro U _
    split_ifs with he
    · apply False.elim (hy ?_)
      intro j
      have hh := congrFun he j
      change (∑ i ∈ U, w i) j + y j = b j at hh
      change y j ≤ b j
      omega
    · rfl

theorem exact_power {ι : Type} [DecidableEq ι] {p : Nat}
    (k : ι → Nat) (n : Nat) (D : Finset ι)
    (hD : ∀ i ∈ D, k i ≤ n) (hSum : p ^ n ≤ ∑ i ∈ D, p ^ k i) :
    ∃ U ⊆ D, (∑ i ∈ U, p ^ k i) = p ^ n := by
  induction n generalizing D with
  | zero =>
    obtain ⟨i, hi⟩ : D.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hSum
      simp at hSum
    refine ⟨{i}, by simpa using hi, ?_⟩
    simp [Nat.eq_zero_of_le_zero (hD i hi)]
  | succ n ih =>
    by_cases hm : ∃ i ∈ D, k i = n + 1
    · obtain ⟨i, hi, hki⟩ := hm
      exact ⟨{i}, by simpa using hi, by simp [hki]⟩
    have hsmall : ∀ i ∈ D, k i ≤ n := by
      intro i hi
      have hn := hD i hi
      have hne : k i ≠ n + 1 := fun he => hm ⟨i, hi, he⟩
      omega
    have pack (z : Nat) (V : Finset ι) (hV : V ⊆ D)
        (hz : z * p ^ n ≤ ∑ i ∈ V, p ^ k i) :
        ∃ U ⊆ V, (∑ i ∈ U, p ^ k i) = z * p ^ n := by
      induction z generalizing V with
      | zero => exact ⟨∅, Finset.empty_subset _, by simp⟩
      | succ z iH =>
        rw [Nat.succ_mul] at hz ⊢
        obtain ⟨A, hA, eA⟩ := ih V (fun i hi => hsmall i (hV hi)) (by omega)
        have hrest : z * p ^ n ≤ ∑ i ∈ V \ A, p ^ k i := by
          have e := Finset.sum_sdiff (f := fun i => p ^ k i) hA
          omega
        obtain ⟨B, hB, eB⟩ := iH (V \ A) (Finset.sdiff_subset.trans hV) hrest
        have hab : Disjoint B A := Finset.disjoint_left.mpr fun _ hi ha =>
          (Finset.mem_sdiff.mp (hB hi)).2 ha
        refine ⟨B ∪ A, Finset.union_subset (hB.trans Finset.sdiff_subset) hA, ?_⟩
        rw [Finset.sum_union hab, eA, eB]
    simpa [pow_succ, Nat.mul_comm] using pack p D (fun _ h => h)
      (by simpa [pow_succ, Nat.mul_comm] using hSum)

noncomputable def reply {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {h : Nat}
    (p : Nat) (D : Finset ι) (E : Finset κ) (w : ι → Load h) (v : κ → Load h)
    (b : Load h) : Nat :=
  ((D.powerset ×ˢ E.powerset).filter
    (fun z => (∑ i ∈ z.1, w i) + (∑ i ∈ z.2, v i) = b)).card % p

theorem invisible {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {p h : Nat} [Fact p.Prime]
    (D : Finset ι) (j : Nat) (k : ι → Nat) (u : Load h) (v : κ → Load h) (b : Load h)
    (weights : (∑ i ∈ D, p ^ k i) = p ^ j)
    (miss : ¬∃ V : Finset κ, (p ^ j • u) + (∑ i ∈ V, v i) = b) :
    ∀ E : Finset κ, reply p D E (fun i => p ^ k i • u) v b =
      reply p ∅ E (fun i => p ^ k i • u) v b := by
  classical
  let : CharP (Poly p h) p := charP_of_injective_algebraMap' (ZMod p) p
  have frob (n : Nat) :
      (1 + mon (p := p) u) ^ p ^ n = 1 + mon (p ^ n • u) := by
    rw [add_pow_char_pow]
    simp [mon]
  have pol : gen (p := p) D (fun i => p ^ k i • u) = 1 + mon (p ^ j • u) := by
    rw [gen]
    simp_rw [← frob]
    rw [Finset.prod_pow_eq_pow_sum, weights]
  intro E
  unfold reply
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  rw [obs_sum, obs_sum, pol]
  apply Finset.sum_congr rfl
  intro V _
  by_cases hy : (∑ i ∈ V, v i) ≤ b
  · have hne : p ^ j • u ≠ b - (∑ i ∈ V, v i) := fun he =>
      miss ⟨V, (add_load_iff _ _ _ hy).2 he⟩
    simp only [ite_eq_left hy, gen, Finset.prod_empty, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right hne, add_zero]
  · simp [hy]

theorem reply_congr {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {p h : Nat}
    (D : Finset ι) (E : Finset κ) (w₁ w₂ : ι → Load h) (v : κ → Load h) (b : Load h)
    (hw : ∀ i ∈ D, w₁ i = w₂ i) :
    reply p D E w₁ v b = reply p D E w₂ v b := by
  classical
  unfold reply
  congr 2
  apply Finset.filter_congr
  intro z hz
  obtain ⟨hD, _⟩ := Finset.mem_product.mp hz
  rw [Finset.sum_congr rfl (fun i hi => hw i (Finset.mem_powerset.mp hD hi))]

theorem unseen_stock {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]
    {p h : Nat} [Fact p.Prime] (a : ι → σ) (k : ι → Nat) (u : σ → Load h)
    (v : κ → Load h) (b : Load h) (s : σ) (j : Nat)
    (stock : p ^ j ≤ ∑ i ∈ Finset.univ.filter (fun i => a i = s ∧ k i ≤ j), p ^ k i)
    (miss : ¬∃ V : Finset κ, p ^ j • u s + (∑ i ∈ V, v i) = b) :
    ∃ D : Finset ι, (∀ i ∈ D, a i = s) ∧
      (∑ i ∈ D.filter (fun i => a i = s), p ^ k i) = p ^ j ∧
      ∀ E : Finset κ, reply p D E (fun i => p ^ k i • u (a i)) v b =
        reply p ∅ E (fun i => p ^ k i • u (a i)) v b := by
  let U : Finset ι := Finset.univ.filter fun i => a i = s ∧ k i ≤ j
  obtain ⟨D, hD, wD⟩ := exact_power k j U (fun i hi => (Finset.mem_filter.mp hi).2.2) stock
  have same : ∀ i ∈ D, a i = s := fun i hi => (Finset.mem_filter.mp (hD hi)).2.1
  refine ⟨D, same, ?_, ?_⟩
  · rw [Finset.filter_eq_self.mpr same, wD]
  · intro E
    rw [reply_congr D E _ (fun i => p ^ k i • u s) v b (fun i hi => by rw [same i hi]),
      invisible D j k (u s) v b wD miss]
    exact reply_congr ∅ E _ _ v b (by simp)

theorem reply_observations {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {p h : Nat}
    (D D' : Finset ι) (w : ι → Load h) (v : κ → Load h) (b : Load h) :
    (∀ E : Finset κ, reply p D E w v b = reply p D' E w v b) ↔
      (∀ V : Finset κ, (∑ i ∈ V, v i) ≤ b →
        (gen (p := p) D w).coeff (b - (∑ i ∈ V, v i)) =
        (gen (p := p) D' w).coeff (b - (∑ i ∈ V, v i))) := by
  classical
  let f := fun V : Finset κ =>
    if (∑ i ∈ V, v i) ≤ b then (gen (p := p) D w).coeff (b - (∑ i ∈ V, v i)) else 0
  let g := fun V : Finset κ =>
    if (∑ i ∈ V, v i) ≤ b then (gen (p := p) D' w).coeff (b - (∑ i ∈ V, v i)) else 0
  have hh (E : Finset κ) :
      reply p D E w v b = reply p D' E w v b ↔
        (∑ V ∈ E.powerset, f V) = ∑ V ∈ E.powerset, g V := by
    unfold reply
    rw [← ZMod.natCast_eq_natCast_iff' _ _ p, obs_sum, obs_sum]
  constructor
  · intro eq V hV
    have e := congrFun (zeta_injective (fun E => (hh E).mp (eq E))) V
    simpa [f, g, hV] using e
  · intro eq E
    apply (hh E).mpr
    apply Finset.sum_congr rfl
    intro V _
    by_cases hV : (∑ i ∈ V, v i) ≤ b
    · simpa [f, g, hV] using eq V hV
    · simp [f, g, hV]

theorem encode_iff {A B T : Type} [Fintype A] [DecidableEq T]
    (f : A → T) (q : A → B → Nat) (d : Nat)
    (hq : ∀ a a' : A, (∀ b : B, q a b = q a' b) ↔ f a = f a') :
    (∃ enc : A → Fin d, ∃ dec : Fin d → B → Nat, ∀ a b, dec (enc a) b = q a b) ↔
      (Finset.univ.image f).card ≤ d := by
  classical
  let K : Finset T := Finset.univ.image f
  have existsRep (c : K) : ∃ a : A, f a = c.val := by
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp c.property
    exact ⟨a, he⟩
  let rep (c : K) := Classical.choose (existsRep c)
  have hrep (c : K) : f (rep c) = c.val := Classical.choose_spec (existsRep c)
  constructor
  · rintro ⟨enc, dec, h⟩
    have hi : Function.Injective (enc ∘ rep) := by
      intro c c' he
      apply Subtype.ext
      rw [← hrep c, ← hrep c']
      apply (hq _ _).mp
      intro b
      rw [← h (rep c) b, ← h (rep c') b]
      exact congrArg (fun i => dec i b) he
    simpa [K] using Fintype.card_le_of_injective (enc ∘ rep) hi
  · intro hd
    have hd' : Fintype.card K ≤ d := by simpa [K] using hd
    let code : K → Fin d := Fin.castLE hd' ∘ Fintype.equivFin K
    have code_inj : Function.Injective code :=
      (Fin.castLE_injective hd').comp (Fintype.equivFin K).injective
    let tag (a : A) : K := ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
    refine ⟨code ∘ tag, fun i b => if hi : ∃ c, code c = i
      then q (rep (Classical.choose hi)) b else 0, ?_⟩
    intro a b
    have hi : ∃ c, code c = code (tag a) := ⟨tag a, rfl⟩
    simp only [Function.comp_apply, dite_eq_left hi]
    have e : Classical.choose hi = tag a := code_inj (Classical.choose_spec hi)
    rw [e]
    exact (hq (rep (tag a)) a).mpr (hrep (tag a)) b

theorem fiber_product_card {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (a : I → S) (w : I → Nat) :
    let f := fun (D : Finset I) s => ∑ i ∈ D.filter (fun i => a i = s), w i
    (Finset.univ.image f).card = ∏ s, (Finset.univ.image (fun D => f D s)).card := by
  classical
  intro f
  rw [← Fintype.card_piFinset]
  congr 1
  ext h
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨D, rfl⟩ s
    exact ⟨D, rfl⟩
  · intro h
    choose W hW using h
    let V := Finset.univ.biUnion fun s => (W s).filter (fun i => a i = s)
    refine ⟨V, funext fun s => ?_⟩
    have hs : V.filter (fun i => a i = s) = (W s).filter (fun i => a i = s) := by
      ext i
      simp only [V, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨s', hi, ha⟩, hb⟩
        have e : s' = s := ha.symm.trans hb
        exact ⟨e ▸ hi, hb⟩
      · rintro ⟨hi, ha⟩
        exact ⟨⟨s, hi, ha⟩, ha⟩
    change (∑ i ∈ V.filter (fun i => a i = s), w i) = h s
    rw [hs]
    exact hW s

theorem primitive_power_inj {σ : Type} {p h : Nat} (hp : p.Prime) (u : σ → Load h)
    (hu : Function.Injective u) (hn : ∀ s, ∃ l, ¬p ∣ u s l)
    {s t : σ} {j k : Nat} (he : p ^ j • u s = p ^ k • u t) : j = k ∧ s = t := by
  wlog hk : j ≤ k generalizing j k s t
  · exact (this he.symm (by omega)).imp Eq.symm Eq.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hh : ∀ l, u s l = p ^ d * u t l := by
    intro l
    apply Nat.mul_left_cancel (pow_pos hp.pos j)
    have h := congrFun he l
    simp only [Pi.smul_apply, nsmul_eq_mul] at h
    change p ^ j * u s l = p ^ (j + d) * u t l at h
    rw [pow_add, Nat.mul_assoc] at h
    exact h
  have hz : d = 0 := by
    by_contra hd
    obtain ⟨l, hl⟩ := hn s
    apply hl
    rw [hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self p hd) _
  subst d
  refine ⟨by simp, hu ?_⟩
  funext l
  simpa using hh l

def degree {h : Nat} (w : Load h) : Nat := ∑ l, w l

theorem degree_add {h : Nat} (v w : Load h) : degree (v + w) = degree v + degree w := by
  simp [degree, Pi.add_apply, Finset.sum_add_distrib]

def High {p h : Nat} (d : Nat) (P : Poly p h) : Prop :=
  ∀ w, degree w < d → P.coeff w = 0

theorem high_mono {p h d e : Nat} {P : Poly p h} (hP : High e P) (hle : d ≤ e) : High d P :=
  fun w h => hP w (lt_of_lt_of_le h hle)

theorem high_zero {p h d : Nat} : High d (0 : Poly p h) := by
  intro w _
  simp

theorem high_any {p h : Nat} (P : Poly p h) : High 0 P :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem high_add {p h d : Nat} {P Q : Poly p h} (hP : High d P) (hQ : High d Q) :
    High d (P + Q) := by
  intro w hw
  simp [hP w hw, hQ w hw]

theorem high_neg {p h d : Nat} {P : Poly p h} (hP : High d P) : High d (-P) := by
  intro w hw
  simp [hP w hw]

theorem high_sub {p h d : Nat} {P Q : Poly p h} (hP : High d P) (hQ : High d Q) :
    High d (P - Q) := by
  simpa [sub_eq_add_neg] using high_add hP (high_neg hQ)

theorem high_mul {p h d e : Nat} {P Q : Poly p h} (hP : High d P) (hQ : High e Q) :
    High (d + e) (P * Q) := by
  classical
  intro w hw
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro b hb
  have hda : d ≤ degree a := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ha) (hP a (Nat.lt_of_not_ge h))
  have hdb : e ≤ degree b := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hb) (hQ b (Nat.lt_of_not_ge h))
  have hne : a + b ≠ w := by
    intro he
    have eq := congrArg degree he
    rw [degree_add] at eq
    omega
  simp [hne]

theorem high_mon {p h d : Nat} {w : Load h} (hw : d ≤ degree w) :
    High d (mon (p := p) w) := by
  classical
  intro v hv
  have hne : w ≠ v := by
    rintro rfl
    omega
  simp [mon, hne]

theorem approx_pow {p h d : Nat} (hd : 0 < d) {M : Poly p h}
    (hm : High d M) (n : Nat) :
    High (d + 1) ((1 + M) ^ n - (1 + (n : Poly p h) * M)) := by
  induction n with
  | zero => simpa using (high_zero (p := p) (h := h) (d := d + 1))
  | succ n ih =>
    have h₁ := high_mul ih (high_any (1 + M))
    have h₂ := high_mul (high_any (n : Poly p h)) (high_mul hm hm)
    have he : ((1 + M) ^ (n + 1) - (1 + (↑(n + 1) : Poly p h) * M)) =
        ((1 + M) ^ n - (1 + (n : Poly p h) * M)) * (1 + M) + (n : Poly p h) * (M * M) := by
      rw [pow_succ, Nat.cast_succ]
      ring
    rw [he]
    apply high_add (by simpa using h₁)
    exact high_mono h₂ (by omega)

theorem near_pow {p h : Nat} {M : Poly p h} (hm : High 1 M) (n : Nat) :
    High 1 ((1 + M) ^ n - 1) := by
  have h₁ := high_mono (approx_pow (by decide : 0 < 1) hm n) (by decide : 1 ≤ 1 + 1)
  have h₂ := high_mul (high_any (n : Poly p h)) hm
  have he : (1 + M) ^ n - 1 =
      ((1 + M) ^ n - (1 + (n : Poly p h) * M)) + (n : Poly p h) * M := by ring
  rw [he]
  exact high_add h₁ (by simpa using h₂)

theorem add_frob {p h : Nat} [Fact p.Prime] (w : Load h) (j : Nat) :
    (1 + mon (p := p) w) ^ p ^ j = 1 + mon (p ^ j • w) := by
  let : CharP (Poly p h) p := charP_of_injective_algebraMap' (ZMod p) p
  rw [add_pow_char_pow]
  simp [mon]

theorem power_diff {p h d : Nat} [Fact p.Prime] (hd : 0 < d)
    (w : Load h) (a j n : Nat) (hw : 1 ≤ degree w) (hs : d ≤ degree (p ^ j • w)) :
    High (d + 1) (((1 + mon (p := p) w) ^ (a + p ^ j * n) - (1 + mon w) ^ a) -
      (n : Poly p h) * mon (p ^ j • w)) := by
  let C : Poly p h := (1 + mon w) ^ a
  let M : Poly p h := mon (p ^ j • w)
  have hC : High 1 (C - 1) := near_pow (high_mon hw) a
  have hM : High d M := high_mon hs
  rw [pow_add, pow_mul, add_frob]
  change High (d + 1) (C * (1 + M)^n - C - (n : Poly p h) * M)
  have he : C * (1 + M)^n - C - (n : Poly p h) * M =
      C * ((1 + M)^n - (1 + (n : Poly p h) * M)) + (C - 1) * ((n : Poly p h) * M) := by ring
  rw [he]
  have h₁ := high_mul (high_any C) (approx_pow hd hM n)
  have h₂ := high_mul hC (high_mul (high_any (n : Poly p h)) hM)
  exact high_add (by simpa using h₁) (by simpa [Nat.add_comm] using h₂)

theorem high_sum {ι : Type} [DecidableEq ι] {p h d : Nat} {M : ι → Poly p h}
    (S : Finset ι) (hm : ∀ s ∈ S, High d (M s)) : High d (∑ s ∈ S, M s) := by
  intro w hw
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun s hs => hm s hs w hw

theorem aug_prod {ι : Type} [DecidableEq ι] {p h : Nat} {F : ι → Poly p h}
    (S : Finset ι) (hf : ∀ s ∈ S, High 1 (F s - 1)) :
    High 1 ((∏ s ∈ S, F s) - 1) := by
  induction S using Finset.induction_on with
  | empty => simpa using (high_zero (p := p) (h := h) (d := 1))
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have he : F a * (∏ s ∈ S, F s) - 1 =
        (F a - 1) * (∏ s ∈ S, F s) + ((∏ s ∈ S, F s) - 1) := by ring
    rw [he]
    apply high_add
    · simpa using high_mul (hf a (Finset.mem_insert_self _ _)) (high_any (∏ s ∈ S, F s))
    · exact ih fun s hs => hf s (Finset.mem_insert_of_mem hs)

theorem approx_prod {ι : Type} [DecidableEq ι] {p h d : Nat} {F G M : ι → Poly p h}
    (S : Finset ι) (hf : ∀ s ∈ S, High 1 (F s - 1)) (hg : ∀ s ∈ S, High 1 (G s - 1))
    (hm : ∀ s ∈ S, High d (M s))
    (he : ∀ s ∈ S, High (d + 1) (F s - G s - M s)) :
    High (d + 1) ((∏ s ∈ S, F s) - (∏ s ∈ S, G s) - (∑ s ∈ S, M s)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (high_zero (p := p) (h := h) (d := d + 1))
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    let P := ∏ s ∈ S, F s
    let Q := ∏ s ∈ S, G s
    let L := ∑ s ∈ S, M s
    have hx : F a * P - G a * Q - (M a + L) =
        (F a - G a - M a) * P + (P - Q - L) * G a +
          M a * (P - 1) + L * (G a - 1) := by ring
    change High (d + 1) (F a * P - G a * Q - (M a + L))
    rw [hx]
    have hs : ∀ s ∈ S, s ∈ insert a S := fun _ hs => Finset.mem_insert_of_mem hs
    have hP : High 1 (P - 1) := aug_prod S (fun s hs' => hf s (hs s hs'))
    have hL : High d L := high_sum S (fun s hs' => hm s (hs s hs'))
    have h₁ := high_mul (he a (Finset.mem_insert_self _ _)) (high_any P)
    have h₂ := high_mul (ih (fun s h => hf s (hs s h)) (fun s h => hg s (hs s h))
      (fun s h => hm s (hs s h)) (fun s h => he s (hs s h))) (high_any (G a))
    have h₃ := high_mul (hm a (Finset.mem_insert_self _ _)) hP
    have h₄ := high_mul hL (hg a (Finset.mem_insert_self _ _))
    exact high_add (high_add (high_add (by simpa using h₁) (by simpa [P, Q, L] using h₂)) h₃) h₄

theorem stocked_of_delta {ι σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    {p : Nat} (hp : p.Prime) (a : ι → σ) (k : ι → Nat) (s : σ)
    (A B : Finset ι) (j n : Nat) (hn : ¬p ∣ n)
    (he : (∑ i ∈ A.filter (fun i => a i = s), p ^ k i) =
      (∑ i ∈ B.filter (fun i => a i = s), p ^ k i) + p ^ j * n) :
    p ^ j ≤ ∑ i ∈ Finset.univ.filter (fun i => a i = s ∧ k i ≤ j), p ^ k i := by
  classical
  by_contra hs
  let low (D : Finset ι) :=
    ∑ i ∈ (D.filter (fun i => a i = s)).filter (fun i => k i ≤ j), p ^ k i
  let full (D : Finset ι) := ∑ i ∈ D.filter (fun i => a i = s), p ^ k i
  have trunc (D : Finset ι) (e : Nat) (he : j ≤ e) (he' : e ≤ j + 1) :
      full D % (p ^ e) = low D := by
    have h₀ : low D ≤ ∑ i ∈ Finset.univ.filter (fun i => a i = s ∧ k i ≤ j), p ^ k i := by
      unfold low
      apply Finset.sum_le_sum_of_subset
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1.2, hi.2⟩
    have hsmall : low D < p ^ e :=
      (lt_of_le_of_lt h₀ (lt_of_not_ge hs)).trans_le (Nat.pow_le_pow_right hp.pos he)
    let H := (D.filter (fun i => a i = s)).filter (fun i => ¬k i ≤ j)
    have hdiv : p ^ e ∣ ∑ i ∈ H, p ^ k i := by
      apply Finset.dvd_sum
      intro i hi
      apply pow_dvd_pow
      have hki := (Finset.mem_filter.mp hi).2
      omega
    have hsplit : low D + (∑ i ∈ H, p ^ k i) = full D := by
      exact Finset.sum_filter_add_sum_filter_not (D.filter (fun i => a i = s)) (fun i => k i ≤ j) _
    rw [← hsplit, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hsmall]
  have eq : full A = full B + p ^ j * n := by
    unfold full
    convert he using 2
  have hl : low A = low B := by
    rw [← trunc A j (by omega) (by omega), ← trunc B j (by omega) (by omega), eq]
    simp [Nat.add_mod]
  have hmod : full B ≡ full A [MOD p ^ (j + 1)] := by
    unfold Nat.ModEq
    rw [trunc A _ (by omega) le_rfl, trunc B _ (by omega) le_rfl, hl]
  have hle : full B ≤ full A := by rw [eq]; omega
  have hdiv := (Nat.modEq_iff_dvd' hle).mp hmod
  rw [eq, Nat.add_sub_cancel_left, pow_succ] at hdiv
  exact hn (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdiv)

theorem degree_pos {p h : Nat} {w : Load h} (hw : ∃ l, ¬p ∣ w l) :
    0 < degree w := by
  obtain ⟨l, hl⟩ := hw
  have hpos : 0 < w l := Nat.pos_of_ne_zero (fun h => hl (h ▸ dvd_zero p))
  exact hpos.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))

theorem degree_scale_pos {p h : Nat} (hp : p.Prime) {w : Load h} (hw : ∃ l, ¬p ∣ w l)
    (j : Nat) : 0 < degree (p ^ j • w) := by
  obtain ⟨l, hl⟩ := hw
  have hpos : 0 < w l := Nat.pos_of_ne_zero (fun h => hl (h ▸ dvd_zero p))
  have hx : 0 < (p ^ j • w) l := by
    simpa [Pi.smul_apply, nsmul_eq_mul] using Nat.mul_pos (pow_pos hp.pos j) hpos
  exact hx.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))

noncomputable def ofTotals {σ : Type} [Fintype σ] {p h : Nat}
    (u : σ → Load h) (A : σ → Nat) : Poly p h :=
  ∏ s, (1 + mon (u s)) ^ A s

theorem differing_coeff {σ : Type} [Fintype σ] {p h : Nat}
    (hp : p.Prime) (u : σ → Load h) (hu : Function.Injective u)
    (hprim : ∀ s, ∃ l, ¬p ∣ u s l) (A B : σ → Nat) (hne : A ≠ B) :
    ∃ s j n, (¬p ∣ n) ∧
      (A s = B s + p ^ j * n ∨ B s = A s + p ^ j * n) ∧
      (ofTotals (p := p) u A).coeff (p ^ j • u s) ≠
        (ofTotals (p := p) u B).coeff (p ^ j • u s) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have extract (s : σ) : ∃ j n : Nat, A s ≠ B s → (¬p ∣ n) ∧
      (if B s ≤ A s then A s = B s + p ^ j * n else B s = A s + p ^ j * n) := by
    by_cases hs : A s = B s
    · exact ⟨0, 0, fun hh => False.elim (hh hs)⟩
    by_cases hh : B s ≤ A s
    · have hsub : A s - B s ≠ 0 := by omega
      obtain ⟨j, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hsub p hp.ne_one
      refine ⟨j, n, fun _ => ⟨hn, ?_⟩⟩
      simp only [ite_eq_left hh]
      omega
    · have hsub : B s - A s ≠ 0 := by omega
      obtain ⟨j, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hsub p hp.ne_one
      refine ⟨j, n, fun _ => ⟨hn, ?_⟩⟩
      simp only [ite_eq_right hh]
      omega
  choose j n hex using extract
  let v (s : σ) : Load h := p ^ j s • u s
  let S := Finset.univ.filter (fun s => A s ≠ B s)
  have hS : S.Nonempty := by
    by_contra hh
    apply hne
    funext i
    by_contra h
    exact hh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image S (fun i => degree (v i)) hS
  have hAs : A s ≠ B s := (Finset.mem_filter.mp hs).2
  let d := degree (v s)
  have hd : 0 < d := degree_scale_pos hp (hprim s) (j s)
  have hbound (i : σ) (hi : A i ≠ B i) : d ≤ degree (v i) :=
    hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  let F (i : σ) : Poly p h := (1 + mon (u i)) ^ A i
  let G (i : σ) : Poly p h := (1 + mon (u i)) ^ B i
  let T (i : σ) : Poly p h := (n i : Poly p h) * mon (v i)
  let M (i : σ) : Poly p h := if A i = B i then 0 else if B i ≤ A i then T i else -T i
  have hT (i : σ) (hi : A i ≠ B i) : High d (T i) := by
    simpa using high_mul (high_any (n i : Poly p h)) (high_mon (p := p) (hbound i hi))
  have hM (i : σ) : High d (M i) := by
    by_cases hi : A i = B i
    · simpa [M, hi] using (high_zero (p := p) (h := h) (d := d))
    · by_cases hj : B i ≤ A i
      · simpa [M, hi, hj] using hT i hi
      · simpa [M, hi, hj] using high_neg (hT i hi)
  have hFG (i : σ) : High (d + 1) (F i - G i - M i) := by
    by_cases hi : A i = B i
    · simpa [F, G, M, hi] using (high_zero (p := p) (h := h) (d := d + 1))
    · have hw : 1 ≤ degree (u i) := degree_pos (hprim i)
      have hv : d ≤ degree (v i) := hbound i hi
      have hdlt := (hex i hi).2
      by_cases horder : B i ≤ A i
      · have eq : A i = B i + p ^ j i * n i := by simpa [horder] using hdlt
        have hr := power_diff (p := p) hd (u i) (B i) (j i) (n i) hw hv
        change High (d + 1) (((1 + mon (p := p) (u i)) ^ (B i + p ^ j i * n i) - G i) - T i) at hr
        rw [← eq] at hr
        simpa only [M, ite_eq_right hi, ite_eq_left horder] using hr
      · have eq : B i = A i + p ^ j i * n i := by simpa [horder] using hdlt
        have hr := power_diff (p := p) hd (u i) (A i) (j i) (n i) hw hv
        change High (d + 1) (((1 + mon (p := p) (u i)) ^ (A i + p ^ j i * n i) - F i) - T i) at hr
        rw [← eq] at hr
        change High (d + 1) (G i - F i - T i) at hr
        have er : F i - G i - (-T i) = -(G i - F i - T i) := by ring
        simpa only [M, ite_eq_right hi, ite_eq_right horder, er] using high_neg hr
  have hLead := approx_prod (F := F) (G := G) (M := M) Finset.univ
    (fun i _ => near_pow (high_mon (degree_pos (hprim i))) (A i))
    (fun i _ => near_pow (high_mon (degree_pos (hprim i))) (B i))
    (fun i _ => hM i) (fun i _ => hFG i)
  have hmono (i : σ) : (T i).coeff (v s) = if v i = v s then (n i : ZMod p) else 0 := by
    unfold T
    rw [AddMonoidAlgebra.coeff_natCast_mul]
    by_cases he : v i = v s <;> simp [mon, he]
  have hzero (i : σ) (hi : i ≠ s) : (M i).coeff (v s) = 0 := by
    by_cases he : A i = B i
    · simp [M, he]
    have hbad : v i ≠ v s := fun h => hi (primitive_power_inj hp u hu hprim h).2
    by_cases horder : B i ≤ A i <;> simp [M, he, horder, hmono, hbad]
  have hcast : (n s : ZMod p) ≠ 0 := fun he => (hex s hAs).1 ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hnonzero : (M s).coeff (v s) ≠ 0 := by
    by_cases horder : B s ≤ A s <;> simp [M, hAs, horder, hmono, hcast]
  have heq : (ofTotals (p := p) u A).coeff (v s) - (ofTotals (p := p) u B).coeff (v s) -
      (∑ i, (M i).coeff (v s)) = 0 := by
    simpa only [ofTotals, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] using hLead (v s) (Nat.lt_succ_self d)
  rw [Finset.sum_eq_single s (fun i _ hi => hzero i hi) (fun h => (h (Finset.mem_univ s)).elim)] at heq
  refine ⟨s, j s, n s, (hex s hAs).1, ?_, ?_⟩
  · by_cases horder : B s ≤ A s
    · exact Or.inl (by simpa [horder] using (hex s hAs).2)
    · exact Or.inr (by simpa [horder] using (hex s hAs).2)
  · intro hc
    rw [hc, sub_self, zero_sub, neg_eq_zero] at heq
    exact hnonzero heq

end PEqualNP.Outside.L_lib_2683

open PEqualNP.Outside.L_lib_2683 in
theorem PEqualNP.Outside.L_lib_2683 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p h t m r : Nat), p.Prime →
  ∀ (u : Fin t → Fin h → Nat) (a : Fin m → Fin t) (k : Fin m → Nat)
    (v : Fin r → Fin h → Nat) (b : Fin h → Nat),
  Function.Injective u → (∀ s, ∃ j, ¬p ∣ u s j) →
  let X := Finset (Fin m)
  let Y := Finset (Fin r)
  let total := fun (x : X) (s : Fin t) => ∑ i ∈ x.filter (fun i => a i = s), p^(k i)
  let right := fun (y : Y) (j : Fin h) => ∑ i ∈ y, v i j
  let hit := fun (x : X) (y : Y) => ∀ j,
    (∑ i ∈ x, p^(k i) * u (a i) j) + right y j = b j
  let count := fun (x : X) (y : Y) => (((x.powerset ×ˢ y.powerset).filter
    (fun z => hit z.1 z.2)).card % p)
  let stocked := fun (s : Fin t) (j : Nat) =>
    p^j ≤ ∑ i ∈ (Finset.univ.filter (fun i : Fin m => a i = s ∧ k i ≤ j)), p^(k i)
  let reaches := fun (s : Fin t) (j : Nat) => ∃ y : Y, ∀ l, p^j * u s l + right y l = b l
  let calibrated := ∀ s j, stocked s j → reaches s j
  let states := ∏ s : Fin t, (((Finset.univ : X).powerset).image (fun x => total x s)).card
  ((∀ x x' : X, (∀ y : Y, count x y = count x' y) ↔ total x = total x') ↔ calibrated) ∧
  (∀ s j, stocked s j → ¬ reaches s j → ∃ x : X,
    (∀ i ∈ x, a i = s) ∧ total x s = p^j ∧ ∀ y : Y, count x y = count ∅ y) ∧
  (calibrated → ∀ d : Nat, (∃ enc : X → Fin d, ∃ dec : Fin d → Y → Nat,
    ∀ x y, dec (enc x) y = count x y) ↔ states ≤ d)) := by
  intro p h t m r hp u a k v b hu hprim X Y total right hit count stocked reaches calibrated states
  classical
  let : Fact p.Prime := ⟨hp⟩
  let w : Fin m → Load h := fun i => p ^ k i • u (a i)
  let total₀ (D : X) (s : Fin t) := ∑ i ∈ D.filter (fun i => a i = s), p ^ k i
  have hTotal : total = total₀ := by
    funext D s
    unfold total total₀
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter]
  have bridge (D : X) (E : Y) : count D E = reply p D E w v b := by
    unfold count reply
    congr 2
    ext z
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    simp [hit, right, w, funext_iff, Finset.sum_apply, nsmul_eq_mul]
  have blind (s : Fin t) (j : Nat) (hs : stocked s j) (hm : ¬ reaches s j) :
      ∃ D : X, (∀ i ∈ D, a i = s) ∧ total D s = p ^ j ∧
        ∀ E : Y, count D E = count ∅ E := by
    have hmiss : ¬∃ V : Y, p ^ j • u s + (∑ i ∈ V, v i) = b := by
      rintro ⟨V, hV⟩
      apply hm
      refine ⟨V, ?_⟩
      intro l
      simpa [right, Finset.sum_apply, nsmul_eq_mul] using congrFun hV l
    have hs' : p ^ j ≤ ∑ i ∈ Finset.univ.filter (fun i => a i = s ∧ k i ≤ j), p ^ k i := by
      unfold stocked at hs
      convert hs using 2
      ext i
      simp only [Finset.mem_filter]
    obtain ⟨D, hD, ht, hb⟩ := unseen_stock a k u v b s j hs' hmiss
    refine ⟨D, hD, ?_, fun E => by simpa only [bridge] using hb E⟩
    rw [hTotal]
    exact ht
  have equal_reply (D D' : X) (he : total D = total D') :
      ∀ E : Y, count D E = count D' E := by
    have hh : gen (p := p) D w = gen D' w := by
      unfold gen w
      rw [normalized D a k u, normalized D' a k u]
      rw [hTotal] at he
      change (∏ s, (1 + mon (p := p) (u s)) ^ total₀ D s) =
        ∏ s, (1 + mon (p := p) (u s)) ^ total₀ D' s
      rw [he]
    intro E
    rw [bridge, bridge]
    exact (reply_observations D D' w v b).mpr (fun V _ => by rw [hh]) E
  have distinguish (hc : calibrated) (D D' : X)
      (h : ∀ E : Y, count D E = count D' E) : total D = total D' := by
    by_contra hne
    rw [hTotal] at hne
    obtain ⟨s, j, n, hnd, hdelta, hcoeff⟩ := differing_coeff hp u hu hprim (total₀ D) (total₀ D') hne
    have hStock : stocked s j := by
      have hs : p ^ j ≤ ∑ i ∈ Finset.univ.filter (fun i => a i = s ∧ k i ≤ j), p ^ k i := by
        rcases hdelta with ha | ha
        · exact stocked_of_delta hp a k s D D' j n hnd ha
        · exact stocked_of_delta hp a k s D' D j n hnd ha
      unfold stocked
      convert hs using 2
      ext i
      simp only [Finset.mem_filter]
    obtain ⟨V, hV⟩ := hc s j hStock
    have hload : (p ^ j • u s) + (∑ i ∈ V, v i) = b := by
      funext l
      simpa [right, Finset.sum_apply, nsmul_eq_mul] using hV l
    have hle : (∑ i ∈ V, v i) ≤ b := by
      intro l
      have hll := congrFun hload l
      change (p ^ j • u s) l + (∑ i ∈ V, v i) l = b l at hll
      change (∑ i ∈ V, v i) l ≤ b l
      omega
    have he : p ^ j • u s = b - (∑ i ∈ V, v i) :=
      (add_load_iff _ _ _ hle).1 hload
    have obs := (reply_observations D D' w v b).1 (fun E => by simpa only [bridge] using h E) V hle
    have gEq (U : X) : gen (p := p) U w = ofTotals u (total₀ U) := by
      unfold gen w ofTotals
      exact normalized U a k u
    rw [gEq, gEq, ← he] at obs
    exact hcoeff obs
  refine ⟨⟨?_, ?_⟩, blind, ?_⟩
  · intro discern s j hs
    by_contra hm
    obtain ⟨D, _, ht, hC⟩ := blind s j hs hm
    have ez : total (∅ : X) s = 0 := by
      rw [hTotal]
      unfold total₀
      apply Finset.sum_eq_zero
      intro i hi
      exact False.elim (Finset.notMem_empty i (Finset.mem_filter.mp hi).1)
    exact (pow_ne_zero _ hp.ne_zero) (ht.symm.trans ((congrFun ((discern D ∅).mp hC) s).trans ez))
  · intro hc D D'
    exact ⟨distinguish hc D D', equal_reply D D'⟩
  · intro hc d
    rw [encode_iff total count d (fun D D' => ⟨distinguish hc D D', equal_reply D D'⟩)]
    have he : (Finset.univ.image total).card = states := by
      unfold states
      have hUniv : (Finset.univ : Finset (Fin m)).powerset = (Finset.univ : Finset X) :=
        Finset.powerset_univ
      rw [hTotal, hUniv]
      convert fiber_product_card a (fun i => p ^ k i) using 2
      rename_i s _
      apply congrArg Finset.card
      ext n
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      apply exists_congr
      intro D
      unfold total₀
      constructor <;> intro hx <;> convert hx using 2
    rw [he]
