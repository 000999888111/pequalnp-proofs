import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1641_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def inp {k : Nat} (F : Finset (Finset (Fin k))) (i : Fin k) : List Bool :=
  F.toList.map (fun A => decide (i ∈ A))

def legal (p : Nat) (C : Circuit) : Prop :=
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
  NestedCover.ReadsBack p C ∧ C.output < p + C.size

def fits {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) (s : Nat) : Prop :=
  ∃ P Q : Circuit,
    legal F.card P ∧ legal G.card Q ∧ P.size + Q.size ≤ s ∧
    P.eval (inp F r) = true ∧ Q.eval (inp G c) = true ∧
    ∀ e ∈ D, (P.eval (inp F e.1) && Q.eval (inp G e.2)) = t e

def pet {k : Nat} (r p : Fin k) : Finset (Fin k) := ((Finset.univ : Finset (Fin k)).erase r).erase p

def stock {k : Nat} (r p : Fin k) : Finset (Finset (Fin k)) :=
  (Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))) ∪
    ((pet r p).image (fun i => ({r, p, i} : Finset (Fin k))))

lemma inp_length {k : Nat} (F : Finset (Finset (Fin k))) (i : Fin k) : (inp F i).length = F.card := by
  simp [inp]

lemma wire_of_mem {k : Nat} (F : Finset (Finset (Fin k))) (A : Finset (Fin k)) (h : A ∈ F) :
    ∃ n, n < F.card ∧ ∀ i, (inp F i).getD n false = decide (i ∈ A) := by
  have hA : A ∈ F.toList := Finset.mem_toList.2 h
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hA
  refine ⟨n, by simpa using hn, fun i => ?_⟩
  simp [inp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

lemma mem_of_wire {k : Nat} (F : Finset (Finset (Fin k))) (n : Nat) (h : n < F.card) :
    ∃ A, A ∈ F ∧ ∀ i, (inp F i).getD n false = decide (i ∈ A) := by
  have hn : n < F.toList.length := by simpa using h
  refine ⟨F.toList[n], Finset.mem_toList.1 (List.getElem_mem hn), fun i => ?_⟩
  simp [inp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

lemma eval_size0 (C : Circuit) (h : C.size = 0) (x : List Bool) :
    C.eval x = x.getD C.output false := by
  have hg : C.gates = [] := List.length_eq_zero_iff.1 h
  simp [Circuit.eval, Circuit.wires, hg]

lemma legal_nil (p n : Nat) (h : n < p) : legal p ⟨[], n⟩ := by
  refine ⟨by simp, ?_, by simpa [Circuit.size] using h⟩
  intro j hj
  simp at hj

def orC (a b p : Nat) : Circuit := ⟨[⟨GateOp.or, [a, b]⟩], p⟩

lemma legal_orC (a b p : Nat) (ha : a < p) (hb : b < p) : legal p (orC a b p) := by
  refine ⟨by simp [orC], ?_, by simp [orC, Circuit.size]⟩
  intro j hj i hi
  have hj0 : j = 0 := by simpa [orC] using hj
  subst hj0
  simp [orC, NestedCover.gateAt] at hi
  omega

lemma eval_orC (a b p : Nat) (x : List Bool) (hx : x.length = p) :
    (orC a b p).eval x = (x.getD a false || x.getD b false) := by
  subst hx
  simp [orC, Circuit.eval, Circuit.wires, GateOp.eval]

lemma fits0_of {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n))
    (A : Finset (Fin m)) (B : Finset (Fin n)) (hA : A ∈ F) (hB : B ∈ G) (hr : r ∈ A) (hc : c ∈ B)
    (h : ∀ e ∈ D, (decide (e.1 ∈ A) && decide (e.2 ∈ B)) = t e) : fits F G r c t D 0 := by
  obtain ⟨a, ha, hav⟩ := wire_of_mem F A hA
  obtain ⟨b, hb, hbv⟩ := wire_of_mem G B hB
  refine ⟨⟨[], a⟩, ⟨[], b⟩, legal_nil _ _ ha, legal_nil _ _ hb, by simp [Circuit.size], ?_, ?_, ?_⟩
  · rw [eval_size0 _ rfl, hav]; simpa using hr
  · rw [eval_size0 _ rfl, hbv]; simpa using hc
  · intro e he
    rw [eval_size0 _ rfl, eval_size0 _ rfl, hav, hbv]
    exact h e he

lemma fits1_of {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n))
    (A A' : Finset (Fin m)) (B : Finset (Fin n)) (hA : A ∈ F) (hA' : A' ∈ F) (hB : B ∈ G)
    (hr : r ∈ A) (hc : c ∈ B)
    (h : ∀ e ∈ D, ((decide (e.1 ∈ A) || decide (e.1 ∈ A')) && decide (e.2 ∈ B)) = t e) :
    fits F G r c t D 1 := by
  obtain ⟨a, ha, hav⟩ := wire_of_mem F A hA
  obtain ⟨a', ha', hav'⟩ := wire_of_mem F A' hA'
  obtain ⟨b, hb, hbv⟩ := wire_of_mem G B hB
  refine ⟨orC a a' F.card, ⟨[], b⟩, legal_orC _ _ _ ha ha', legal_nil _ _ hb,
    by simp [Circuit.size, orC], ?_, ?_, ?_⟩
  · rw [eval_orC _ _ _ _ (inp_length F r), hav, hav']; simp [hr]
  · rw [eval_size0 _ rfl, hbv]; simpa using hc
  · intro e he
    rw [eval_orC _ _ _ _ (inp_length F e.1), eval_size0 _ rfl, hav, hav', hbv]
    exact h e he

lemma of_fits0 {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n))
    (h : fits F G r c t D 0) :
    ∃ A B, A ∈ F ∧ B ∈ G ∧ r ∈ A ∧ c ∈ B ∧
      ∀ e ∈ D, (decide (e.1 ∈ A) && decide (e.2 ∈ B)) = t e := by
  obtain ⟨P, Q, hP, hQ, hs, hr, hc, hD⟩ := h
  have hP0 : P.size = 0 := by omega
  have hQ0 : Q.size = 0 := by omega
  have hPo : P.output < F.card := by have := hP.2.2; omega
  have hQo : Q.output < G.card := by have := hQ.2.2; omega
  obtain ⟨A, hA, hAv⟩ := mem_of_wire F _ hPo
  obtain ⟨B, hB, hBv⟩ := mem_of_wire G _ hQo
  refine ⟨A, B, hA, hB, ?_, ?_, ?_⟩
  · rw [eval_size0 _ hP0, hAv] at hr; simpa using hr
  · rw [eval_size0 _ hQ0, hBv] at hc; simpa using hc
  · intro e he
    have := hD e he
    rw [eval_size0 _ hP0, eval_size0 _ hQ0, hAv, hBv] at this
    exact this

lemma mem_pet {k : Nat} (r p i : Fin k) : i ∈ pet r p ↔ i ≠ p ∧ i ≠ r := by
  simp [pet]

lemma card_pet {k : Nat} (r p : Fin (k + 2)) (h : r ≠ p) : (pet r p).card = k := by
  have hp : p ∈ (Finset.univ : Finset (Fin (k + 2))).erase r := by simp [Ne.symm h]
  rw [pet, Finset.card_erase_of_mem hp, Finset.card_erase_of_mem (Finset.mem_univ r)]
  simp

lemma single_mem {k : Nat} (r p i : Fin k) : ({i} : Finset (Fin k)) ∈ stock r p := by
  simp [stock]

lemma triple_mem {k : Nat} (r p i : Fin k) (h : i ∈ pet r p) :
    ({r, p, i} : Finset (Fin k)) ∈ stock r p := by
  unfold stock
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma stock_cases {k : Nat} (r p : Fin k) (hrp : r ≠ p) (A : Finset (Fin k)) (hA : A ∈ stock r p)
    (hr : r ∈ A) (hp : p ∈ A) : ∃ i, i ∈ pet r p ∧ A = {r, p, i} := by
  unfold stock at hA
  rcases Finset.mem_union.1 hA with h | h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    simp at hr hp
    exact absurd (hr.trans hp.symm) hrp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i, hi, rfl⟩

def tgt {m n : Nat} (r p : Fin m) (c q : Fin n) (e : Fin m × Fin n) : Bool :=
  decide (e = (p, c) ∨ e = (r, q))

def smp {m n : Nat} (r p : Fin m) (c q : Fin n) : Finset (Fin m × Fin n) :=
  insert (p, c) (insert (r, q) (pet r p ×ˢ pet c q))

lemma mem_smp {m n : Nat} (r p : Fin m) (c q : Fin n) (e : Fin m × Fin n) :
    e ∈ smp r p c q ↔ e = (p, c) ∨ e = (r, q) ∨
      ((e.1 ≠ p ∧ e.1 ≠ r) ∧ (e.2 ≠ q ∧ e.2 ≠ c)) := by
  simp [smp, mem_pet]

lemma card_smp {k l : Nat} (r p : Fin (k + 2)) (c q : Fin (l + 2)) (hrp : r ≠ p) (hcq : c ≠ q) :
    (smp r p c q).card = k * l + 2 := by
  unfold smp
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_product,
    card_pet r p hrp, card_pet c q hcq]
  · simp [mem_pet]
  · simp [mem_pet, Ne.symm hrp]

theorem main (k l : Nat) (hk : 0 < k) (hl : 0 < l) (r p : Fin (k + 2)) (c q : Fin (l + 2))
    (hrp : r ≠ p) (hcq : c ≠ q) :
    (smp r p c q).card = k * l + 2 ∧
      fits (stock r p) (stock c q) r c (tgt r p c q) (smp r p c q) 1 ∧
      ¬ fits (stock r p) (stock c q) r c (tgt r p c q) (smp r p c q) 0 ∧
      ∀ e ∈ smp r p c q,
        fits (stock r p) (stock c q) r c (tgt r p c q) ((smp r p c q).erase e) 0 := by
  have hpr : p ≠ r := Ne.symm hrp
  have hqc : q ≠ c := Ne.symm hcq
  obtain ⟨i0, hi0⟩ : (pet r p).Nonempty := Finset.card_pos.1 (by rw [card_pet r p hrp]; exact hk)
  obtain ⟨j0, hj0⟩ : (pet c q).Nonempty := Finset.card_pos.1 (by rw [card_pet c q hcq]; exact hl)
  have hi0' := (mem_pet _ _ _).1 hi0
  have hj0' := (mem_pet _ _ _).1 hj0
  refine ⟨card_smp r p c q hrp hcq, ?_, ?_, ?_⟩
  · refine fits1_of _ _ _ _ _ _ {r} {p} {c, q, j0} (single_mem _ _ _) (single_mem _ _ _)
      (triple_mem _ _ _ hj0) (by simp) (by simp) ?_
    rintro ⟨i, j⟩ he
    rcases (mem_smp _ _ _ _ _).1 he with h | h | ⟨⟨h1, h2⟩, h3, h4⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      simp [tgt]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      simp [tgt]
    · simp only [] at h1 h2 h3 h4
      simp [tgt, h1, h2]
  · intro hf
    obtain ⟨A, B, hA, hB, hrA, hcB, hD⟩ := of_fits0 _ _ _ _ _ _ hf
    have h1 := hD (p, c) ((mem_smp _ _ _ _ _).2 (Or.inl rfl))
    have h2 := hD (r, q) ((mem_smp _ _ _ _ _).2 (Or.inr (Or.inl rfl)))
    simp [tgt] at h1 h2
    obtain ⟨i, hi, rfl⟩ := stock_cases r p hrp A hA hrA h1.1
    obtain ⟨j, hj, rfl⟩ := stock_cases c q hcq B hB hcB h2.2
    have hi' := (mem_pet _ _ _).1 hi
    have hj' := (mem_pet _ _ _).1 hj
    have h3 := hD (i, j) ((mem_smp _ _ _ _ _).2 (Or.inr (Or.inr ⟨hi', hj'⟩)))
    simp [tgt, hi'.1, hi'.2] at h3
  · rintro ⟨i, j⟩ he
    rcases (mem_smp _ _ _ _ _).1 he with h | h | ⟨⟨h1, h2⟩, h3, h4⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      refine fits0_of _ _ _ _ _ _ {r} {c, q, j0} (single_mem _ _ _) (triple_mem _ _ _ hj0)
        (by simp) (by simp) ?_
      rintro ⟨a, b⟩ hab
      obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
      rcases (mem_smp _ _ _ _ _).1 hab with h | h | ⟨⟨h1, h2⟩, h3, h4⟩
      · exact absurd h hne
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        simp [tgt]
      · simp only [] at h1 h2 h3 h4
        simp [tgt, h1, h2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      refine fits0_of _ _ _ _ _ _ {r, p, i0} {c} (triple_mem _ _ _ hi0) (single_mem _ _ _)
        (by simp) (by simp) ?_
      rintro ⟨a, b⟩ hab
      obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
      rcases (mem_smp _ _ _ _ _).1 hab with h | h | ⟨⟨h1, h2⟩, h3, h4⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        simp [tgt]
      · exact absurd h hne
      · simp only [] at h1 h2 h3 h4
        simp [tgt, h1, h2, h4]
    · simp only [] at h1 h2 h3 h4
      refine fits0_of _ _ _ _ _ _ {r, p, i} {c, q, j} (triple_mem _ _ _ ((mem_pet _ _ _).2 ⟨h1, h2⟩))
        (triple_mem _ _ _ ((mem_pet _ _ _).2 ⟨h3, h4⟩)) (by simp) (by simp) ?_
      rintro ⟨a, b⟩ hab
      obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
      rcases (mem_smp _ _ _ _ _).1 hab with h | h | ⟨⟨h5, h6⟩, h7, h8⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        simp [tgt]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
        simp [tgt]
      · simp only [] at h5 h6 h7 h8
        have hne' : ¬ (a = i ∧ b = j) := fun h => hne (by rw [h.1, h.2])
        simp [tgt, h5, h6, h7, h8]
        tauto

end PEqualNP.Outside.L_lib_1641_aux

theorem PEqualNP.Outside.L_lib_1641 :
(let inputs := fun {k : Nat} (F : Finset (Finset (Fin k))) (i : Fin k) =>
  F.toList.map (fun A => decide (i ∈ A))
let legal := fun (p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack p C ∧ C.output < p + C.size
let fits := fun {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) (s : Nat) =>
  ∃ P Q : PEqualNP.CircuitLowerBounds.Circuit,
    legal F.card P ∧ legal G.card Q ∧ P.size + Q.size ≤ s ∧
    P.eval (inputs F r) = true ∧ Q.eval (inputs G c) = true ∧
    ∀ e ∈ D, h e (P.eval (inputs F e.1)) (Q.eval (inputs G e.2)) = t e
let stock := fun {k : Nat} (r p : Fin k) =>
  (Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))) ∪
    ((((Finset.univ : Finset (Fin k)).erase r).erase p).image
      (fun i => ({r, p, i} : Finset (Fin k))))
∀ (k l : Nat), 0 < k → 0 < l →
  ∀ (r p : Fin (k+2)) (c q : Fin (l+2)), r ≠ p → c ≠ q →
    ∃ (t : Fin (k+2) × Fin (l+2) → Bool)
      (D : Finset (Fin (k+2) × Fin (l+2))),
      D.card = k*l+2 ∧
      fits (stock r p) (stock c q) r c (fun _ a b => a && b) t D 1 ∧
      ¬ fits (stock r p) (stock c q) r c (fun _ a b => a && b) t D 0 ∧
      ∀ e ∈ D, fits (stock r p) (stock c q) r c (fun _ a b => a && b) t (D.erase e) 0) := by
  intro inputs legal fits stock k l hk hl r p c q hrp hcq
  exact ⟨PEqualNP.Outside.L_lib_1641_aux.tgt r p c q, PEqualNP.Outside.L_lib_1641_aux.smp r p c q,
    PEqualNP.Outside.L_lib_1641_aux.main k l hk hl r p c q hrp hcq⟩
