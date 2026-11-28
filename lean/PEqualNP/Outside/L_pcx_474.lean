import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_474

theorem par1 {k : ℕ} [DecidableEq (Fin k)] (a : Fin k) (T : Finset (Fin k)) :
    ((({a} : Finset (Fin k)) ∩ T).card % 2 = 1 ↔ a ∈ T) := by
  by_cases ha : a ∈ T <;> simp [ha]

theorem par2 {k : ℕ} [DecidableEq (Fin k)] (a c : Fin k) (T : Finset (Fin k)) (hac : a ≠ c) :
    ((({a, c} : Finset (Fin k)) ∩ T).card % 2 = 1 ↔ ¬(a ∈ T ↔ c ∈ T)) := by
  by_cases ha : a ∈ T <;> by_cases hc : c ∈ T <;>
    simp [ha, hc, hac, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]

theorem par1' {k : ℕ} [DecidableEq (Fin k)] (a : Fin k) (x : Finset (Fin k)) :
    ((x ∩ {a}).card % 2 = 1 ↔ a ∈ x) := by
  rw [Finset.inter_comm]; exact par1 a x

theorem par2' {k : ℕ} [DecidableEq (Fin k)] (a c : Fin k) (x : Finset (Fin k)) (hac : a ≠ c) :
    ((x ∩ {a, c}).card % 2 = 1 ↔ ¬(a ∈ x ↔ c ∈ x)) := by
  rw [Finset.inter_comm]; exact par2 a c x hac

theorem K2 {k : ℕ} [DecidableEq (Fin k)] (x y z : Finset (Fin k)) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ T : Finset (Fin k), T.card ≤ 2 ∧
      ¬((x ∩ T).card % 2 = 1 ↔ (z ∩ T).card % 2 = 1) ∧
      ¬((y ∩ T).card % 2 = 1 ↔ (z ∩ T).card % 2 = 1) := by
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ x ↔ i ∈ z) := by
    by_contra hc; push Not at hc; exact hxz (Finset.ext hc)
  obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ y ↔ j ∈ z) := by
    by_contra hc; push Not at hc; exact hyz (Finset.ext hc)
  by_cases c1 : (i ∈ y ↔ i ∈ z)
  · by_cases c2 : (j ∈ x ↔ j ∈ z)
    · have hij : i ≠ j := by rintro rfl; exact hi c2
      refine ⟨{i, j}, Finset.card_le_two, ?_, ?_⟩
      · rw [par2' _ _ _ hij, par2' _ _ _ hij]; tauto
      · rw [par2' _ _ _ hij, par2' _ _ _ hij]; tauto
    · refine ⟨{j}, (Finset.card_singleton _).le.trans one_le_two, ?_, ?_⟩
      · rw [par1', par1']; exact c2
      · rw [par1', par1']; exact hj
  · refine ⟨{i}, (Finset.card_singleton _).le.trans one_le_two, ?_, ?_⟩
    · rw [par1', par1']; exact hi
    · rw [par1', par1']; exact c1

theorem pair {α : Type*} [DecidableEq α] (P X Y : Finset α) (h1 : ∀ T, T ∈ X → T ∉ Y → T ∈ P)
    (h2 : ∀ T, T ∈ Y → T ∉ X → T ∉ P) [DecidableEq (Finset α)] :
    ∀ U ∈ ({X, Y} : Finset (Finset α)), ∀ V ∈ ({X, Y} : Finset (Finset α)),
      ((U ∩ V) \ P) ∪ ((U ∪ V) ∩ P) ∈ ({X, Y} : Finset (Finset α)) ∧
      ((U ∪ V) \ P) ∪ ((U ∩ V) ∩ P) ∈ ({X, Y} : Finset (Finset α)) := by
  intro U hU V hV
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU hV ⊢
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> refine ⟨?_, ?_⟩
  all_goals first
    | (left; ext T; have := h1 T; have := h2 T
       simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
    | (right; ext T; have := h1 T; have := h2 T
       simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)

theorem no3core {a b c p tq px py pz : Prop} (htq : tq) (e1 : a ↔ tq ∧ px) (e2 : b ↔ tq ∧ py)
    (e3 : c ↔ tq ∧ pz) (ha : ¬(px ↔ py)) (hb : ¬(pz ↔ py))
    (q1 : (a → ¬b → p) ∧ (b → ¬a → ¬p)) (q2 : (b → ¬c → p) ∧ (c → ¬b → ¬p)) : False := by
  tauto

theorem chaincore {a b c p tq px py pz : Prop} (htq : tq) (e1 : a ↔ tq ∧ px) (e2 : b ↔ tq ∧ py)
    (e3 : c ↔ tq ∧ pz) (ha : ¬(px ↔ pz)) (hb : ¬(py ↔ pz))
    (key : c ↔ (a ∧ b) ∧ ¬p ∨ (a ∨ b) ∧ p) : False := by
  tauto

theorem leftcore {a b p : Prop} (key : a ↔ (a ∧ b) ∧ ¬p ∨ (a ∨ b) ∧ p) :
    (a → ¬b → p) ∧ (b → ¬a → ¬p) := by
  tauto

theorem rightcore {a b p : Prop} (key : b ↔ (a ∧ b) ∧ ¬p ∨ (a ∨ b) ∧ p) :
    (b → ¬a → p) ∧ (a → ¬b → ¬p) := by
  tauto

theorem padd {k : ℕ} [DecidableEq (Fin k)] (x T : Finset (Fin k)) (e : Fin k) (he : e ∉ T) :
    ((x ∩ insert e T).card % 2 = 1) ↔ ¬(e ∈ x ↔ (x ∩ T).card % 2 = 1) := by
  by_cases hx : e ∈ x
  · rw [Finset.inter_insert_of_mem hx, Finset.card_insert_of_notMem (by simp [he])]
    simp only [hx, true_iff]; omega
  · rw [Finset.inter_insert_of_notMem hx]; simp [hx]

theorem par3' {k : ℕ} [DecidableEq (Fin k)] (e f g : Fin k) (x : Finset (Fin k))
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ((x ∩ {e, f, g}).card % 2 = 1 ↔ (e ∈ x ↔ (f ∈ x ↔ g ∈ x))) := by
  rw [padd x _ e (by simp [hef, heg]), padd x _ f (by simp [hfg])]
  have : ((x ∩ {g}).card % 2 = 1 ↔ g ∈ x) := by
    by_cases hg : g ∈ x <;> simp [hg]
  rw [this]; tauto

theorem d1 {k : ℕ} [DecidableEq (Fin k)] (x y : Finset (Fin k)) (e : Fin k)
    (h : ¬(e ∈ x ↔ e ∈ y)) : ¬((x ∩ {e}).card % 2 = 1 ↔ (y ∩ {e}).card % 2 = 1) := by
  rw [par1', par1']; exact h

theorem d2 {k : ℕ} [DecidableEq (Fin k)] (x y : Finset (Fin k)) (e f : Fin k) (hef : e ≠ f)
    (h : ¬(e ∈ x ↔ e ∈ y) ↔ (f ∈ x ↔ f ∈ y)) :
    ¬((x ∩ {e, f}).card % 2 = 1 ↔ (y ∩ {e, f}).card % 2 = 1) := by
  rw [padd x _ e (by simp [hef]), padd y _ e (by simp [hef]), par1', par1']; tauto

theorem d3 {k : ℕ} [DecidableEq (Fin k)] (x y : Finset (Fin k)) (e f g : Fin k)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (h : ¬(e ∈ x ↔ e ∈ y) ↔ (¬(f ∈ x ↔ f ∈ y) ↔ ¬(g ∈ x ↔ g ∈ y))) :
    ¬((x ∩ {e, f, g}).card % 2 = 1 ↔ (y ∩ {e, f, g}).card % 2 = 1) := by
  rw [par3' e f g x hef heg hfg, par3' e f g y hef heg hfg]; tauto

theorem K3 {k : ℕ} [DecidableEq (Fin k)] (x y z w : Finset (Fin k)) (hxy : x ≠ y) (hzw : z ≠ w)
    (hxz : x ≠ z) (hyw : y ≠ w) :
    ∃ T : Finset (Fin k), T.card ≤ 3 ∧
      ¬((x ∩ T).card % 2 = 1 ↔ (y ∩ T).card % 2 = 1) ∧
      ¬((z ∩ T).card % 2 = 1 ↔ (w ∩ T).card % 2 = 1) ∧
      ¬((x ∩ T).card % 2 = 1 ↔ (z ∩ T).card % 2 = 1) := by
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
    by_contra hc; push Not at hc; exact hxy (Finset.ext hc)
  obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ z ↔ j ∈ w) := by
    by_contra hc; push Not at hc; exact hzw (Finset.ext hc)
  obtain ⟨l, hl⟩ : ∃ l, ¬(l ∈ x ↔ l ∈ z) := by
    by_contra hc; push Not at hc; exact hxz (Finset.ext hc)
  obtain ⟨m, hm⟩ : ∃ m, ¬(m ∈ y ↔ m ∈ w) := by
    by_contra hc; push Not at hc; exact hyw (Finset.ext hc)
  clear hxy hzw hxz hyw
  have hmodd : ¬(m ∈ x ↔ m ∈ y) ↔ (¬(m ∈ z ↔ m ∈ w) ↔ ¬(m ∈ x ↔ m ∈ z)) := by
    by_cases h1 : m ∈ x <;> by_cases h2 : m ∈ y <;> by_cases h3 : m ∈ z <;> by_cases h4 : m ∈ w <;>
      simp_all
  clear hm
  replace hi := eq_false hi
  replace hj := eq_false hj
  replace hl := eq_false hl
  (obtain am | am : ((m ∈ x ↔ m ∈ y) = True) ∨ ((m ∈ x ↔ m ∈ y) = False) := by by_cases hP : (m ∈ x ↔ m ∈ y) <;> simp [hP]) <;>
    (obtain cm | cm : ((m ∈ z ↔ m ∈ w) = True) ∨ ((m ∈ z ↔ m ∈ w) = False) := by by_cases hP : (m ∈ z ↔ m ∈ w) <;> simp [hP]) <;>
    (obtain dm | dm : ((m ∈ x ↔ m ∈ z) = True) ∨ ((m ∈ x ↔ m ∈ z) = False) := by by_cases hP : (m ∈ x ↔ m ∈ z) <;> simp [hP])
  · exfalso; simp [*] at hmodd
  · clear hl
    (obtain ci | ci : ((i ∈ z ↔ i ∈ w) = True) ∨ ((i ∈ z ↔ i ∈ w) = False) := by by_cases hP : (i ∈ z ↔ i ∈ w) <;> simp [hP]) <;>
    (obtain di | di : ((i ∈ x ↔ i ∈ z) = True) ∨ ((i ∈ x ↔ i ∈ z) = False) := by by_cases hP : (i ∈ x ↔ i ∈ z) <;> simp [hP]) <;>
    (obtain aj | aj : ((j ∈ x ↔ j ∈ y) = True) ∨ ((j ∈ x ↔ j ∈ y) = False) := by by_cases hP : (j ∈ x ↔ j ∈ y) <;> simp [hP]) <;>
    (obtain dj | dj : ((j ∈ x ↔ j ∈ z) = True) ∨ ((j ∈ x ↔ j ∈ z) = False) := by by_cases hP : (j ∈ x ↔ j ∈ z) <;> simp [hP]) <;>
    first | (refine ⟨(singleton i : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done)) | (refine ⟨(singleton j : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done)) | (have hne : m ≠ i := (by rintro rfl; simp_all); refine ⟨(insert m (singleton i) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne : m ≠ j := (by rintro rfl; simp_all); refine ⟨(insert m (singleton j) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne : i ≠ j := (by rintro rfl; simp_all); refine ⟨(insert i (singleton j) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne1 : m ≠ i := (by rintro rfl; simp_all); have hne2 : m ≠ j := (by rintro rfl; simp_all); have hne3 : i ≠ j := (by rintro rfl; simp_all); refine ⟨(insert m (insert i (singleton j)) : Finset _), Finset.card_le_three, d3 _ _ _ _ _ hne1 hne2 hne3 ?_, d3 _ _ _ _ _ hne1 hne2 hne3 ?_, d3 _ _ _ _ _ hne1 hne2 hne3 ?_⟩ <;> (simp [*]; done))
  · clear hj
    (obtain ci | ci : ((i ∈ z ↔ i ∈ w) = True) ∨ ((i ∈ z ↔ i ∈ w) = False) := by by_cases hP : (i ∈ z ↔ i ∈ w) <;> simp [hP]) <;>
    (obtain di | di : ((i ∈ x ↔ i ∈ z) = True) ∨ ((i ∈ x ↔ i ∈ z) = False) := by by_cases hP : (i ∈ x ↔ i ∈ z) <;> simp [hP]) <;>
    (obtain al | al : ((l ∈ x ↔ l ∈ y) = True) ∨ ((l ∈ x ↔ l ∈ y) = False) := by by_cases hP : (l ∈ x ↔ l ∈ y) <;> simp [hP]) <;>
    (obtain cl | cl : ((l ∈ z ↔ l ∈ w) = True) ∨ ((l ∈ z ↔ l ∈ w) = False) := by by_cases hP : (l ∈ z ↔ l ∈ w) <;> simp [hP]) <;>
    first | (refine ⟨(singleton i : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done)) | (refine ⟨(singleton l : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done)) | (have hne : m ≠ i := (by rintro rfl; simp_all); refine ⟨(insert m (singleton i) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne : m ≠ l := (by rintro rfl; simp_all); refine ⟨(insert m (singleton l) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne : i ≠ l := (by rintro rfl; simp_all); refine ⟨(insert i (singleton l) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne1 : m ≠ i := (by rintro rfl; simp_all); have hne2 : m ≠ l := (by rintro rfl; simp_all); have hne3 : i ≠ l := (by rintro rfl; simp_all); refine ⟨(insert m (insert i (singleton l)) : Finset _), Finset.card_le_three, d3 _ _ _ _ _ hne1 hne2 hne3 ?_, d3 _ _ _ _ _ hne1 hne2 hne3 ?_, d3 _ _ _ _ _ hne1 hne2 hne3 ?_⟩ <;> (simp [*]; done))
  · exfalso; simp [*] at hmodd
  · clear hi
    (obtain aj | aj : ((j ∈ x ↔ j ∈ y) = True) ∨ ((j ∈ x ↔ j ∈ y) = False) := by by_cases hP : (j ∈ x ↔ j ∈ y) <;> simp [hP]) <;>
    (obtain dj | dj : ((j ∈ x ↔ j ∈ z) = True) ∨ ((j ∈ x ↔ j ∈ z) = False) := by by_cases hP : (j ∈ x ↔ j ∈ z) <;> simp [hP]) <;>
    (obtain al | al : ((l ∈ x ↔ l ∈ y) = True) ∨ ((l ∈ x ↔ l ∈ y) = False) := by by_cases hP : (l ∈ x ↔ l ∈ y) <;> simp [hP]) <;>
    (obtain cl | cl : ((l ∈ z ↔ l ∈ w) = True) ∨ ((l ∈ z ↔ l ∈ w) = False) := by by_cases hP : (l ∈ z ↔ l ∈ w) <;> simp [hP]) <;>
    first | (refine ⟨(singleton j : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done)) | (refine ⟨(singleton l : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done)) | (have hne : m ≠ j := (by rintro rfl; simp_all); refine ⟨(insert m (singleton j) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne : m ≠ l := (by rintro rfl; simp_all); refine ⟨(insert m (singleton l) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne : j ≠ l := (by rintro rfl; simp_all); refine ⟨(insert j (singleton l) : Finset _), (Finset.card_le_two.trans (by norm_num)), d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_, d2 _ _ _ _ hne ?_⟩ <;> (simp [*]; done)) | (have hne1 : m ≠ j := (by rintro rfl; simp_all); have hne2 : m ≠ l := (by rintro rfl; simp_all); have hne3 : j ≠ l := (by rintro rfl; simp_all); refine ⟨(insert m (insert j (singleton l)) : Finset _), Finset.card_le_three, d3 _ _ _ _ _ hne1 hne2 hne3 ?_, d3 _ _ _ _ _ hne1 hne2 hne3 ?_, d3 _ _ _ _ _ hne1 hne2 hne3 ?_⟩ <;> (simp [*]; done))
  · exfalso; simp [*] at hmodd
  · exfalso; simp [*] at hmodd
  · (refine ⟨(singleton m : Finset _), (Finset.card_singleton _).le.trans (by norm_num), d1 _ _ _ ?_, d1 _ _ _ ?_, d1 _ _ _ ?_⟩ <;> (simp [*]; done))

theorem pwcore {a b c d p tq px py pz pw : Prop} (htq : tq) (e1 : a ↔ tq ∧ px) (e2 : b ↔ tq ∧ py)
    (e3 : c ↔ tq ∧ pz) (e4 : d ↔ tq ∧ pw) (ha : ¬(px ↔ py)) (hb : ¬(pz ↔ pw)) (hc : ¬(px ↔ pz))
    (q1 : (a → ¬b → p) ∧ (b → ¬a → ¬p)) (q2 : (c → ¬d → p) ∧ (d → ¬c → ¬p)) : False := by
  tauto

end PEqualNP.Outside.L_pcx_474

theorem PEqualNP.Outside.L_pcx_474 : (letI : ∀ H : Prop, Decidable H := Classical.propDecidable
∀ (k : Nat) (Q : Finset (Finset (Fin k))),
  (∀ T : Finset (Fin k), T.card ≤ 2 → T ∈ Q) →
  (∀ T ∈ Q, T.card ≤ 3) →
  let enc := fun (x : Finset (Fin k)) =>
    Q.filter (fun T => (x ∩ T).card % 2 = 1)
  let coverable := fun (A : Finset (Finset (Fin k))) (b : Nat) =>
    ∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
      P ⊆ Q ∧
      (∀ W, W ∈ A.image enc ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
        ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧
        ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j
  (∀ T : Finset (Fin k), T.card = 3 → T ∈ Q) ↔
    ∀ A : Finset (Finset (Fin k)), 2 ≤ A.card →
      ∀ b : Nat, coverable A b ↔ A.card ≤ b + 1) := by
  intro k Q h2 h3 enc coverable
  let _inst : ∀ H : Prop, Decidable H := Classical.propDecidable
  have enc_mem : ∀ x T, T ∈ enc x ↔ T ∈ Q ∧ (x ∩ T).card % 2 = 1 := by
    intro x T; exact Finset.mem_filter
  constructor
  · intro hall A hA b
    constructor
    · rintro ⟨P, F, hPQ, hcov, hcl⟩
      let R : Finset (Fin k) → Finset (Fin k) → Prop := fun x y =>
        x ≠ y ∧ ∀ T ∈ Q, (T ∈ enc x → T ∉ enc y → T ∈ P) ∧ (T ∈ enc y → T ∉ enc x → T ∉ P)
      have no3 : ∀ x y z, R x y → R y z → False := by
        rintro x y z ⟨hxy, r1⟩ ⟨hyz, r2⟩
        obtain ⟨T, hT, ha, hb⟩ := L_pcx_474.K2 x z y hxy (Ne.symm hyz)
        have hTQ := h2 T hT
        exact L_pcx_474.no3core hTQ (enc_mem x T) (enc_mem y T) (enc_mem z T) ha hb (r1 T hTQ) (r2 T hTQ)
      have chain : ∀ j, ∀ x ∈ A, ∀ y ∈ A, enc x ∈ F j → enc y ∈ F j → x ≠ y → R x y ∨ R y x := by
        intro j x hx y hy hxF hyF hxy
        have hM := (hcl j _ hxF _ hyF).1
        obtain ⟨z, hzA, hz⟩ := Finset.mem_image.mp ((hcov _).mpr ⟨j, hM⟩)
        have key : ∀ T, T ∈ enc z ↔ (T ∈ enc x ∧ T ∈ enc y) ∧ T ∉ P ∨ (T ∈ enc x ∨ T ∈ enc y) ∧ T ∈ P := by
          intro T; rw [hz]
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        by_cases hzx : z = x
        · left
          refine ⟨hxy, fun T _ => ?_⟩
          have := key T; rw [hzx] at this; exact L_pcx_474.leftcore this
        · by_cases hzy : z = y
          · right
            refine ⟨Ne.symm hxy, fun T _ => ?_⟩
            have := key T; rw [hzy] at this; exact L_pcx_474.rightcore this
          · exfalso
            obtain ⟨T, hT, ha, hb⟩ := L_pcx_474.K2 x y z (Ne.symm hzx) (Ne.symm hzy)
            have hTQ := h2 T hT
            exact L_pcx_474.chaincore hTQ (enc_mem x T) (enc_mem y T) (enc_mem z T) ha hb (key T)
      have hQ3 : ∀ T : Finset (Fin k), T.card ≤ 3 → T ∈ Q := by
        intro T hT
        rcases Nat.lt_or_ge T.card 3 with h | h
        · exact h2 T (Nat.lt_succ_iff.mp h)
        · exact hall T (le_antisymm hT h)
      have PW : ∀ x y z w, R x y → R z w → x = z ∨ y = w := by
        rintro x y z w ⟨n1, r1⟩ ⟨n2, r2⟩
        by_contra hc
        rw [not_or] at hc
        by_cases hyz : y = z
        · subst hyz; exact no3 x y w ⟨n1, r1⟩ ⟨n2, r2⟩
        by_cases hxw : x = w
        · subst hxw; exact no3 z x y ⟨n2, r2⟩ ⟨n1, r1⟩
        obtain ⟨T, hT, ha, hb, hd⟩ := L_pcx_474.K3 x y z w n1 n2 hc.1 hc.2
        have hTQ := hQ3 T hT
        exact L_pcx_474.pwcore hTQ (enc_mem x T) (enc_mem y T) (enc_mem z T) (enc_mem w T) ha hb hd
          (r1 T hTQ) (r2 T hTQ)
      have star : ∃ s, (∀ x y, R x y → x = s) ∨ (∀ x y, R x y → y = s) := by
        by_cases hex : ∃ x y, R x y
        · obtain ⟨x0, y0, r0⟩ := hex
          by_cases hall0 : ∀ x y, R x y → x = x0
          · exact ⟨x0, Or.inl hall0⟩
          · push Not at hall0
            obtain ⟨z, w, rzw, hz⟩ := hall0
            have hw : w = y0 := by
              rcases PW z w x0 y0 rzw r0 with h | h
              · exact absurd h hz
              · exact h
            refine ⟨y0, Or.inr fun u v ruv => ?_⟩
            rcases PW u v x0 y0 ruv r0 with h | h
            · rcases PW u v z w ruv rzw with h' | h'
              · exact absurd (h'.symm.trans h) hz
              · exact h'.trans hw
            · exact h
        · push Not at hex
          exact ⟨∅, Or.inl fun x y r => absurd r (hex x y)⟩
      obtain ⟨s, hs⟩ := star
      have hidx : ∀ x ∈ A, ∃ j, enc x ∈ F j := fun x hx =>
        (hcov _).mp (Finset.mem_image_of_mem enc hx)
      obtain ⟨x1, hx1⟩ : A.Nonempty := Finset.card_pos.mp (by linarith)
      obtain ⟨j0, _⟩ := hidx x1 hx1
      have : Nonempty (Fin b) := ⟨j0⟩
      choose! f hf using hidx
      have inj : Set.InjOn f (A.erase s) := by
        intro x hx x' hx' hfe
        by_contra hne
        have hx2 := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
        have hx2' := Finset.mem_erase.mp (Finset.mem_coe.mp hx')
        have hF' : enc x' ∈ F (f x) := by rw [hfe]; exact hf x' hx2'.2
        rcases chain (f x) x hx2.2 x' hx2'.2 (hf x hx2.2) hF' hne with r | r
        · rcases hs with h | h
          · exact hx2.1 (h _ _ r)
          · exact hx2'.1 (h _ _ r)
        · rcases hs with h | h
          · exact hx2'.1 (h _ _ r)
          · exact hx2.1 (h _ _ r)
      have hc := Finset.card_le_card_of_injOn f (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)) inj
      rw [Finset.card_univ, Fintype.card_fin] at hc
      by_cases hsA : s ∈ A
      · rw [← Finset.card_erase_add_one hsA]; exact Nat.succ_le_succ hc
      · rw [Finset.erase_eq_of_notMem hsA] at hc; exact hc.trans (Nat.le_succ b)
    · intro hle
      obtain ⟨x0, hx0⟩ : A.Nonempty := Finset.card_pos.mp (by linarith)
      let l := (A.erase x0).toList
      have hl : l.length ≤ b := by
        simp only [l, Finset.length_toList, Finset.card_erase_of_mem hx0]; exact Nat.sub_le_iff_le_add.mpr hle
      refine ⟨enc x0, fun j => {enc x0, enc (l.getD j x0)}, Finset.filter_subset _ _, ?_, ?_⟩
      · intro W
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases hyx : y = x0
          · exact ⟨⟨0, by linarith⟩, Or.inl (by rw [hyx])⟩
          · have hyl : y ∈ l := by simp [l, hyx, hy]
            obtain ⟨n, hn, hny⟩ := List.getElem_of_mem hyl
            refine ⟨⟨n, lt_of_lt_of_le hn hl⟩, Or.inr ?_⟩
            rw [List.getD_eq_getElem _ _ hn, hny]
        · rintro ⟨j, rfl | rfl⟩
          · exact ⟨x0, hx0, rfl⟩
          · refine ⟨l.getD j x0, ?_, rfl⟩
            by_cases hj : (j : ℕ) < l.length
            · have : l.getD j x0 ∈ l := by
                rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
              exact Finset.mem_of_mem_erase (Finset.mem_toList.mp this)
            · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; exact hx0
      · intro j
        exact L_pcx_474.pair (enc x0) (enc x0) (enc _) (fun T h1 _ => h1) (fun T _ h2 => h2)
  · intro H
    by_contra hne
    push Not at hne
    obtain ⟨T0, hT3, hTQ⟩ := hne
    obtain ⟨i, j, h, hij, hih, hjh, hT⟩ := Finset.card_eq_three.mp hT3
    subst hT
    have hcard : 4 ≤ ({∅, {i}, {h}, {h, j}} : Finset (Finset (Fin k))).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · intro hm
        have : j ∈ ({h} : Finset (Fin k)) := by
          rw [Finset.mem_singleton.mp hm]; simp
        exact hjh (Finset.mem_singleton.mp this)
      · intro hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hih (Finset.singleton_injective hm)
        · have : j ∈ ({i} : Finset (Fin k)) := by rw [hm]; simp
          exact hij (Finset.mem_singleton.mp this).symm
      · intro hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact Finset.singleton_ne_empty _ hm.symm
        · exact Finset.singleton_ne_empty _ hm.symm
        · have : h ∈ (∅ : Finset (Fin k)) := by rw [hm]; simp
          simp at this
    have hcov : coverable {∅, {i}, {h}, {h, j}} 2 := by
      refine ⟨Q.filter (fun T => h ∈ T ∧ j ∈ T),
        ![{enc ∅, enc {i}}, {enc {h}, enc {h, j}}], Finset.filter_subset _ _, ?_, ?_⟩
      · intro W
        simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · refine L_pcx_474.pair _ (enc ∅) (enc {i}) ?_ ?_
          · intro T hT _
            rw [enc_mem] at hT
            simp at hT
          · intro T hT _ hP
            rw [enc_mem, L_pcx_474.par1] at hT
            rw [Finset.mem_filter] at hP
            have hsub : ({i, j, h} : Finset (Fin k)) ⊆ T := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hT.2
              · exact hP.2.2
              · exact hP.2.1
            have := Finset.eq_of_subset_of_card_le hsub (by rw [hT3]; exact h3 T hT.1)
            exact hTQ (this ▸ hT.1)
        · refine L_pcx_474.pair _ (enc {h}) (enc {h, j}) ?_ ?_
          · intro T hT hT'
            rw [enc_mem, L_pcx_474.par1] at hT
            rw [enc_mem, L_pcx_474.par2 _ _ _ (Ne.symm hjh)] at hT'
            rw [Finset.mem_filter]
            refine ⟨hT.1, hT.2, ?_⟩
            by_contra hj
            exact hT' ⟨hT.1, fun hh => hj (hh.mp hT.2)⟩
          · intro T hT hT' hP
            rw [Finset.mem_filter] at hP
            rw [enc_mem, L_pcx_474.par1] at hT'
            exact hT' ⟨hP.1, hP.2.1⟩
    have := (H _ (by linarith) 2).mp hcov
    linarith
