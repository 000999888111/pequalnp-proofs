import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_7262
def Tv : ℕ := (11 * 1152921504606846976 + 454842647127241782)
def P : List ℕ := [30, 23, 27, 60, 63, 15, 12, 2, 20, 57, 54, 58, 48, 36, 46, 1, 35]
def W : List ℕ := [22, 26, 28, 31, 14, 3, 59, 62, 56, 44, 0, 52, 9, 34]
def C (x : Fin 6 → Bool) : ℕ := ∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0
def Q (p : ℕ) : Fin 6 → Bool := fun i => p.testBit i.val
def M (p q z : ℕ) : Bool := (List.range 6).all fun k => !decide (p.testBit k = q.testBit k) || decide (z.testBit k = p.testBit k)
def ok : Bool :=
  Nat.ble 17 P.length &&
  (P.all fun p => decide (C (Q p) = p) && Tv.testBit p) &&
  ((List.range P.length).all fun i => (List.range P.length).all fun j =>
    if i < j then W.any fun z => M (P.getD i 0) (P.getD j 0) z && !(Tv.testBit z) && decide (C (Q z) = z) else true)
theorem aT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all
theorem oT {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by cases a <;> cases b <;> simp_all
theorem hOk : ok = true := by decide +kernel
theorem lbF (T : ℕ) (hT : T = Tv) : ¬ (∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool,
    (Nat.testBit T (C x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  subst hT; rintro ⟨cv, hcd, hsp⟩
  rcases aT hOk with ⟨h1, hp⟩; rcases aT h1 with ⟨hl, hpt⟩
  have hl' : 17 ≤ P.length := of_decide_eq_true (by simpa [Nat.ble_eq] using hl)
  have hpa := List.all_eq_true.1 hpt; have hpr := List.all_eq_true.1 hp
  have hpk : ∀ a : Fin P.length, ∃ c ∈ cv, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if Q (P.get a) i then 1 else 0) := by
    intro a; rcases aT (hpa (P.get a) (List.get_mem _ _)) with ⟨hc, _⟩
    exact (hsp (Q (P.get a))).1 (by rwa [of_decide_eq_true hc])
  let f : Fin P.length → cv := fun a => ⟨Classical.choose (hpk a), (Classical.choose_spec (hpk a)).1⟩
  have inj : Function.Injective f := by
    intro a b hab; by_contra hne
    have heq : Classical.choose (hpk a) = Classical.choose (hpk b) := congrArg Subtype.val hab
    let c := Classical.choose (hpk a); have hm : c ∈ cv := (Classical.choose_spec (hpk a)).1
    have ha := (Classical.choose_spec (hpk a)).2
    have hb : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if Q (P.get b) i then 1 else 0) := by simpa [c, heq] using (Classical.choose_spec (hpk b)).2
    have chk : ∀ i j : ℕ, i < j → (hi : i < P.length) → (hj : j < P.length) →
        (∀ k : Fin 6, c k = (2 : Fin 3) ∨ c k = (if Q (P[i]) k then 1 else 0)) →
        (∀ k : Fin 6, c k = (2 : Fin 3) ∨ c k = (if Q (P[j]) k then 1 else 0)) → False := by
      intro i j hij hi hj hci hcj
      have hij' := List.all_eq_true.1 (hpr i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
      simp only [hij, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hij'
      rcases List.any_eq_true.1 hij' with ⟨z, _, hz⟩; rcases aT hz with ⟨hz1, hzc⟩; rcases aT hz1 with ⟨hzm, hzo⟩
      have hza := List.all_eq_true.1 hzm
      have hcz : ∀ k : Fin 6, c k = (2 : Fin 3) ∨ c k = (if Q z k then 1 else 0) := by
        intro k; rcases oT (hza k.val (List.mem_range.2 k.isLt)) with hn | he
        · have hnb : (P[i]).testBit k.val ≠ (P[j]).testBit k.val := by simpa using hn
          rcases hci k with h2 | hbi
          · exact Or.inl h2
          · rcases hcj k with h2 | hbj
            · exact Or.inl h2
            · exfalso; rw [hbi] at hbj; cases hpi : Q (P[i]) k <;> cases hpj : Q (P[j]) k
              · exact hnb (hpi.trans hpj.symm)
              · rw [hpi, hpj] at hbj; cases hbj
              · rw [hpi, hpj] at hbj; cases hbj
              · exact hnb (hpi.trans hpj.symm)
        · have hzk : Q z k = Q (P[i]) k := of_decide_eq_true he
          simpa [hzk] using hci k
      have htz := (hsp (Q z)).2 ⟨c, hm, hcz⟩; rw [of_decide_eq_true hzc] at htz; rw [htz] at hzo; simp at hzo
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact chk a.val b.val hlt a.isLt b.isLt ha hb
    · exact chk b.val a.val hgt b.isLt a.isLt hb ha
  have hle := Fintype.card_le_of_injective f inj; simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega
end PEqualNP.Outside.L_lib_7262
theorem PEqualNP.Outside.L_lib_7262 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1253553206 : Nat) + (3058691322 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by exact PEqualNP.Outside.L_lib_7262.lbF _ (by decide +kernel)
