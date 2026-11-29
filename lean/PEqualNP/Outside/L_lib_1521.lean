import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1521

abbrev VV (d m : ℕ) := Fin d × Option (Fin m × Bool)

def cov {d m : ℕ} (X : Finset (VV d m)) : Prop := ∀ (i : Fin d) (j : Fin m),
  ((i,none) ∈ X ∨ (i,some (j,false)) ∈ X) ∧
  ((i,none) ∈ X ∨ (i,some (j,true)) ∈ X) ∧
  ((i,some (j,false)) ∈ X ∨ (i,some (j,true)) ∈ X)

def cst {d m : ℕ} (X : Finset (VV d m)) : ℕ := X.sum (fun v => if v.2.isNone then m else 1)

def sc {d m : ℕ} (X : Finset (VV d m)) (p : Fin d × Fin m) : ℕ :=
  (if (p.1, none) ∈ X then 1 else 0) + (if (p.1, some (p.2, false)) ∈ X then 1 else 0)
   + (if (p.1, some (p.2, true)) ∈ X then 1 else 0)

def E2 {d m : ℕ} (X : Finset (VV d m)) : Prop := ∀ p, sc X p = 2

def majD {d m : ℕ} (X Y Z : Finset (VV d m)) : Finset (VV d m) := (X ∩ Y) ∪ (Y ∩ Z) ∪ (Z ∩ X)

def mk {d m : ℕ} (T : Fin d → Bool) (w : Fin d → Fin m → Bool) : Finset (VV d m) :=
  Finset.univ.filter (fun v => (match v.2 with
    | none => T v.1
    | some q => (!T v.1 || q.2 == w v.1 q.1)) = true)

lemma mem_mk_none {d m : ℕ} (T : Fin d → Bool) (w : Fin d → Fin m → Bool) (i : Fin d) :
    (i, none) ∈ mk T w ↔ T i = true := by simp [mk]

lemma mem_mk_some {d m : ℕ} (T : Fin d → Bool) (w : Fin d → Fin m → Bool) (i : Fin d) (j : Fin m)
    (b : Bool) : (i, some (j, b)) ∈ mk T w ↔ (T i = false ∨ b = w i j) := by simp [mk]

lemma E2_mk {d m : ℕ} (T : Fin d → Bool) (w : Fin d → Fin m → Bool) : E2 (mk T w) := by
  intro p
  simp only [sc, mem_mk_none, mem_mk_some]
  cases T p.1 <;> cases w p.1 p.2 <;> simp

lemma cov_iff {d m : ℕ} (X : Finset (VV d m)) : cov X ↔ ∀ p, 2 ≤ sc X p := by
  constructor
  · intro h p
    obtain ⟨h1, h2, h3⟩ := h p.1 p.2
    unfold sc
    by_cases a : (p.1, (none : Option (Fin m × Bool))) ∈ X <;>
    by_cases b : (p.1, some (p.2, false)) ∈ X <;>
    by_cases c : (p.1, some (p.2, true)) ∈ X <;> simp_all
  · intro h i j
    have := h (i, j)
    unfold sc at this
    by_cases a : (i, (none : Option (Fin m × Bool))) ∈ X <;>
    by_cases b : (i, some (j, false)) ∈ X <;>
    by_cases c : (i, some (j, true)) ∈ X <;> simp_all

lemma cst_eq {d m : ℕ} (X : Finset (VV d m)) : cst X = ∑ p : Fin d × Fin m, sc X p := by
  unfold cst
  have h : ∑ v ∈ X, (if v.2.isNone then m else 1) =
      ∑ v, (if v ∈ X then (if v.2.isNone then m else 1) else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [sc, Option.isNone_none, Option.isNone_some, Fintype.sum_bool, Finset.sum_add_distrib]
  by_cases hc : (i, (none : Option (Fin m × Bool))) ∈ X
  · simp [hc]
    omega
  · simp [hc]
    omega

lemma opt_iff {d m : ℕ} (X : Finset (VV d m)) :
    (cov X ∧ ∀ Y : Finset (VV d m), cov Y → cst X ≤ cst Y) ↔ E2 X := by
  constructor
  · rintro ⟨hc, hm⟩
    have h1 := (cov_iff X).1 hc
    have h0 := E2_mk (d := d) (m := m) (fun _ => false) (fun _ _ => false)
    have h2 := hm _ ((cov_iff _).2 (fun p => (h0 p).ge))
    rw [cst_eq, cst_eq] at h2
    have hle : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin m)),
        sc (mk (fun _ => false) (fun _ _ => false)) p ≤ sc X p := fun p _ => by
      rw [h0 p]; exact h1 p
    have h3 := le_antisymm (Finset.sum_le_sum hle) h2
    have h4 := (Finset.sum_eq_sum_iff_of_le hle).1 h3
    intro p; rw [← h4 p (Finset.mem_univ _), h0 p]
  · intro h
    refine ⟨(cov_iff X).2 (fun p => (h p).ge), fun Y hY => ?_⟩
    rw [cst_eq, cst_eq]
    exact Finset.sum_le_sum (fun p _ => by rw [h p]; exact (cov_iff Y).1 hY p)

lemma ite_toNat (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) = (decide p).toNat := by
  by_cases h : p <;> simp [h]

lemma majB : ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 : Bool, a1.toNat + b1.toNat + c1.toNat = 2 →
    a2.toNat + b2.toNat + c2.toNat = 2 → a3.toNat + b3.toNat + c3.toNat = 2 → a1 = a2 → a1 = a3 →
    (a1 && a2 || a2 && a3 || a3 && a1).toNat + (b1 && b2 || b2 && b3 || b3 && b1).toNat
      + (c1 && c2 || c2 && c3 || c3 && c1).toNat = 2 := by decide

lemma dec_majD {d m : ℕ} (X Y Z : Finset (VV d m)) (v : VV d m) :
    decide (v ∈ majD X Y Z) = (decide (v ∈ X) && decide (v ∈ Y) || decide (v ∈ Y) && decide (v ∈ Z)
      || decide (v ∈ Z) && decide (v ∈ X)) := by
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> by_cases hz : v ∈ Z <;> simp [majD, hx, hy, hz]

lemma maj_E2 {d m : ℕ} (X Y Z : Finset (VV d m)) (hX : E2 X) (hY : E2 Y) (hZ : E2 Z)
    (hXY : ∀ i : Fin d, ((i, none) ∈ X ↔ (i, none) ∈ Y))
    (hXZ : ∀ i : Fin d, ((i, none) ∈ X ↔ (i, none) ∈ Z)) : E2 (majD X Y Z) := by
  intro p
  have h1 := hX p
  have h2 := hY p
  have h3 := hZ p
  have e1 : decide ((p.1, (none : Option (Fin m × Bool))) ∈ X) = decide ((p.1, none) ∈ Y) :=
    decide_eq_decide.2 (hXY p.1)
  have e2 : decide ((p.1, (none : Option (Fin m × Bool))) ∈ X) = decide ((p.1, none) ∈ Z) :=
    decide_eq_decide.2 (hXZ p.1)
  simp only [sc, ite_toNat] at h1 h2 h3 ⊢
  rw [dec_majD, dec_majD, dec_majD]
  exact majB _ _ _ _ _ _ _ _ _ h1 h2 h3 e1 e2

lemma leaves_of_noc {d m : ℕ} {X : Finset (VV d m)} (hX : E2 X) {i : Fin d}
    (hc : (i, none) ∉ X) (j : Fin m) (b : Bool) : (i, some (j, b)) ∈ X := by
  have := hX (i, j)
  simp only [sc] at this
  by_cases h0 : (i, some (j, false)) ∈ X <;> by_cases h1 : (i, some (j, true)) ∈ X <;>
    simp [hc, h0, h1] at this <;> cases b <;> assumption

lemma not_both {d m : ℕ} {X : Finset (VV d m)} (hX : E2 X) {i : Fin d}
    (hc : (i, none) ∈ X) (j : Fin m) : ¬((i, some (j, false)) ∈ X ∧ (i, some (j, true)) ∈ X) := by
  rintro ⟨h0, h1⟩
  have := hX (i, j)
  simp [sc, hc, h0, h1] at this

lemma fwd (d m r : ℕ) (hdm : d ≤ m) (F : Fin r → Finset (Finset (VV d m)))
    (hF : ∀ X, E2 X ↔ ∃ t, X ∈ F t)
    (hM : ∀ t, ∀ X ∈ F t, ∀ Y ∈ F t, ∀ Z ∈ F t, majD X Y Z ∈ F t) : 2 ^ d ≤ r := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have step1 : ∀ t (i : Fin d) (u u' : Fin m → Bool) (X1 X2 X3 : Finset (VV d m)),
      X1 ∈ F t → X2 ∈ F t → X3 ∈ F t → (i, none) ∉ X1 → (i, none) ∈ X2 → (i, none) ∈ X3 →
      (∀ j, (i, some (j, u j)) ∈ X2) → (∀ j, (i, some (j, u' j)) ∈ X3) → u = u' := by
    intro t i u u' X1 X2 X3 h1 h2 h3 c1 c2 c3 l2 l3
    funext j
    by_contra hne
    have hE1 := (hF X1).2 ⟨t, h1⟩
    have hEm := (hF _).2 ⟨t, hM t X1 h1 X2 h2 X3 h3⟩
    have hc : (i, none) ∈ majD X1 X2 X3 := by
      simp only [majD, Finset.mem_union, Finset.mem_inter]
      exact Or.inl (Or.inr ⟨c2, c3⟩)
    have ha : (i, some (j, u j)) ∈ majD X1 X2 X3 := by
      simp only [majD, Finset.mem_union, Finset.mem_inter]
      exact Or.inl (Or.inl ⟨leaves_of_noc hE1 c1 j _, l2 j⟩)
    have hb : (i, some (j, u' j)) ∈ majD X1 X2 X3 := by
      simp only [majD, Finset.mem_union, Finset.mem_inter]
      exact Or.inr ⟨l3 j, leaves_of_noc hE1 c1 j _⟩
    have nb := not_both hEm hc j
    revert ha hb hne nb
    cases u j <;> cases u' j <;> intro q1 q2 q3 q4 <;>
      first | exact q1 rfl | exact q4 ⟨q2, q3⟩ | exact q4 ⟨q3, q2⟩
  let B : Fin r → Fin d → Finset (Fin m → Bool) := fun t i => Finset.univ.filter (fun u =>
    (∃ X ∈ F t, (i, none) ∉ X) ∧ ∃ X ∈ F t, (i, none) ∈ X ∧ ∀ j, (i, some (j, u j)) ∈ X)
  have hB : ∀ t i, (B t i).card ≤ 1 := by
    intro t i
    rw [Finset.card_le_one]
    intro u hu u' hu'
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    obtain ⟨⟨X1, h1, c1⟩, X2, h2, c2, l2⟩ := hu
    obtain ⟨_, X3, h3, c3, l3⟩ := hu'
    exact step1 t i u u' X1 X2 X3 h1 h2 h3 c1 c2 c3 l2 l3
  have hw : ∀ i, ∃ w : Fin m → Bool, ∀ t, w ∉ B t i := by
    intro i
    by_contra hno
    have hall : ∀ w : Fin m → Bool, ∃ t, w ∈ B t i := fun w => by
      by_contra h
      exact hno ⟨w, fun t ht => h ⟨t, ht⟩⟩
    have hsub : (Finset.univ : Finset (Fin m → Bool)) ⊆ Finset.univ.biUnion (fun t => B t i) := by
      intro w _
      obtain ⟨t, ht⟩ := hall w
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, ht⟩
    have k1 := Finset.card_le_card hsub
    have k2 := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin r)) (fun t => B t i) 1
      (fun t _ => hB t i)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      mul_one] at k1 k2
    have k3 : 2 ^ d ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hdm
    omega
  choose w hw using hw
  have hopt : ∀ T : Fin d → Bool, ∃ t, mk T w ∈ F t := fun T => (hF _).1 (E2_mk T w)
  choose g hg using hopt
  have hcard : Fintype.card (Fin r) < Fintype.card (Fin d → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hlt
  obtain ⟨T, T', hne, hgT⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have key : ∀ T T' : Fin d → Bool, ∀ i, T i = true → T' i = false → g T = g T' → False := by
    intro T T' i h1 h2 hg'
    apply hw i (g T)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨mk T' w, by rw [hg']; exact hg T', by rw [mem_mk_none, h2]; simp⟩,
      mk T w, hg T, by rw [mem_mk_none]; exact h1, fun j => ?_⟩
    rw [mem_mk_some]
    exact Or.inr rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  cases h1 : T i <;> cases h2 : T' i
  · exact hi (h1.trans h2.symm)
  · exact key T' T i h2 h1 hgT.symm
  · exact key T T' i h1 h2 hgT
  · exact hi (h1.trans h2.symm)

lemma bwd (d m r : ℕ) (h : 2 ^ d ≤ r) : ∃ F : Fin r → Finset (Finset (VV d m)),
    (∀ X, E2 X ↔ ∃ t, X ∈ F t) ∧ ∀ t, ∀ X ∈ F t, ∀ Y ∈ F t, ∀ Z ∈ F t, majD X Y Z ∈ F t := by
  classical
  have hc : Fintype.card (Fin d → Bool) ≤ Fintype.card (Fin r) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let pat : Finset (VV d m) → (Fin d → Bool) := fun X i => decide ((i, none) ∈ X)
  refine ⟨fun t => Finset.univ.filter (fun X => E2 X ∧ e (pat X) = t), ?_, ?_⟩
  · intro X
    constructor
    · intro hX
      exact ⟨e (pat X), Finset.mem_filter.2 ⟨Finset.mem_univ _, hX, rfl⟩⟩
    · rintro ⟨t, ht⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ht.1
  · intro t X hX Y hY Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX hY hZ ⊢
    have pXY : pat X = pat Y := e.injective (hX.2.trans hY.2.symm)
    have pXZ : pat X = pat Z := e.injective (hX.2.trans hZ.2.symm)
    have eXY : ∀ i : Fin d, ((i, none) ∈ X ↔ (i, none) ∈ Y) := fun i => by
      have := congrFun pXY i
      simpa [pat] using this
    have eXZ : ∀ i : Fin d, ((i, none) ∈ X ↔ (i, none) ∈ Z) := fun i => by
      have := congrFun pXZ i
      simpa [pat] using this
    have pm : pat (majD X Y Z) = pat X := by
      funext i
      simp only [pat, majD, Finset.mem_union, Finset.mem_inter]
      rw [decide_eq_decide]
      have := eXY i
      have := eXZ i
      tauto
    exact ⟨maj_E2 X Y Z hX.1 hY.1 hZ.1 eXY eXZ, by rw [pm]; exact hX.2⟩

end PEqualNP.Outside.L_lib_1521

theorem PEqualNP.Outside.L_lib_1521 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d m r : Nat), d ≤ m →
let V := Fin d × Option (Fin m × Bool)
let cover := fun (X : Finset V) => ∀ (i : Fin d) (j : Fin m),
  ((i,none) ∈ X ∨ (i,some (j,false)) ∈ X) ∧
  ((i,none) ∈ X ∨ (i,some (j,true)) ∈ X) ∧
  ((i,some (j,false)) ∈ X ∨ (i,some (j,true)) ∈ X)
let cost := fun (X : Finset V) => X.sum (fun v => if v.2.isNone then m else 1)
let optimum := fun (X : Finset V) => cover X ∧ ∀ Y, cover Y → cost X ≤ cost Y
let maj := fun (X Y Z : Finset V) => (X ∩ Y) ∪ (Y ∩ Z) ∪ (Z ∩ X)
(∃ F : Fin r → Finset (Finset V),
  (∀ X, optimum X ↔ ∃ t, X ∈ F t) ∧
  ∀ t, ∀ X ∈ F t, ∀ Y ∈ F t, ∀ Z ∈ F t, maj X Y Z ∈ F t) ↔ 2^d ≤ r := by
  intro d m r hdm V cover cost optimum maj
  have hcost : ∀ X : Finset V, cost X = PEqualNP.Outside.L_lib_1521.cst X := by
    intro X
    exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> rfl)
  have hopt : ∀ X : Finset V, optimum X ↔ PEqualNP.Outside.L_lib_1521.E2 X := by
    intro X
    rw [← PEqualNP.Outside.L_lib_1521.opt_iff]
    exact and_congr Iff.rfl (forall_congr' fun Y => imp_congr Iff.rfl (by rw [hcost, hcost]))
  have hmaj : ∀ X Y Z : Finset V, maj X Y Z = PEqualNP.Outside.L_lib_1521.majD X Y Z := by
    intro X Y Z
    ext v
    simp only [maj, PEqualNP.Outside.L_lib_1521.majD, Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro ⟨F, hF, hM⟩
    apply PEqualNP.Outside.L_lib_1521.fwd d m r hdm F
    · intro X
      rw [← hopt]
      exact hF X
    · intro t X hX Y hY Z hZ
      rw [← hmaj]
      exact hM t X hX Y hY Z hZ
  · intro h
    obtain ⟨F, h1, h2⟩ := PEqualNP.Outside.L_lib_1521.bwd d m r h
    refine ⟨F, fun X => ?_, fun t X hX Y hY Z hZ => ?_⟩
    · rw [hopt]
      exact h1 X
    · rw [hmaj]
      exact h2 t X hX Y hY Z hZ
