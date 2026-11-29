import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_61567

def wire (r c : Fin 5) (i : ℕ) : Bool := (oneEach r c).getD i false

lemma wireMissing (r c : Fin 5) (i : ℕ) (hi : 10 ≤ i) :
    wire r c i = false := by
  have hlen : (oneEach r c).length ≤ i := by simpa [oneEach] using hi
  simp [wire, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma wireBoth (i : ℕ) (h3 : wire 3 0 i = true) (h4 : wire 4 0 i = true) :
    wire 0 0 i = true := by
  by_cases hi : i < 10
  · interval_cases i <;> revert h3 h4 <;> decide
  · simp [wireMissing 3 0 i (Nat.le_of_not_lt hi)] at h3

lemma wireEither (i : ℕ) (h : wire 3 0 i = true) :
    wire 0 0 i = true ∨ wire 3 1 i = true := by
  by_cases hi : i < 10
  · interval_cases i <;> revert h <;> decide
  · simp [wireMissing 3 0 i (Nat.le_of_not_lt hi)] at h

lemma oneGate (g : Gate) (r c : Fin 5) (out : ℕ) :
    (Circuit.mk [g] out).eval (oneEach r c) =
      if out < 10 then wire r c out
      else if out = 10 then g.op.eval (g.inputs.map (wire r c)) else false := by
  have hlen : (oneEach r c).length = 10 := by simp [oneEach]
  by_cases hi : out < 10
  · simp [Circuit.eval, Circuit.wires, wire, List.getD_eq_getElem?_getD,
      List.getElem?_append, hlen, hi]
  · by_cases he : out = 10
    · subst out
      simp [Circuit.eval, Circuit.wires, List.getD_eq_getElem?_getD, hlen]
      rfl
    · have hsub : 1 ≤ out - 10 := by omega
      have hd (v : Bool) : [v][out - 10]? = none :=
        List.getElem?_eq_none (by simpa using hsub)
      simp [Circuit.eval, Circuit.wires, List.getD_eq_getElem?_getD,
        List.getElem?_append, hlen, hi, he, hd]

end PEqualNP.Outside.L_meta_61567

open PEqualNP.Outside.L_meta_61567

theorem PEqualNP.Outside.L_meta_61567 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 1 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1081344 (5 * i.val + j.val)) C) := by
  rintro ⟨⟨gates, out⟩, hm, _, hs, hr⟩
  have h30 : (Circuit.mk gates out).eval (oneEach (3 : Fin 5) (0 : Fin 5)) = true := hr 3 0
  have h40 : (Circuit.mk gates out).eval (oneEach (4 : Fin 5) (0 : Fin 5)) = true := hr 4 0
  have h00 : (Circuit.mk gates out).eval (oneEach (0 : Fin 5) (0 : Fin 5)) = false := hr 0 0
  have h31 : (Circuit.mk gates out).eval (oneEach (3 : Fin 5) (1 : Fin 5)) = false := hr 3 1
  cases gates with
  | nil =>
    change wire 3 0 out = true at h30
    change wire 4 0 out = true at h40
    change wire 0 0 out = false at h00
    have h := wireBoth out h30 h40
    simp [h00] at h
  | cons g tail =>
    have ht : tail = [] := by simpa [Circuit.size] using hs
    subst tail
    simp only [oneGate] at h30 h40 h00 h31
    by_cases hi : out < 10
    · simp only [ite_eq_left hi] at h30 h40 h00
      have h := wireBoth out h30 h40
      simp [h00] at h
    · simp only [ite_eq_right hi] at h30 h40 h00 h31
      have he : out = 10 := by
        by_contra hn
        simp [hn] at h30
      simp only [ite_eq_left he] at h30 h40 h00 h31
      have hop := (hm g (by simp)).1
      have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
      rcases hop' with ha | ho
      · simp only [ha, GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at h30 h40 h00
        have h : (g.inputs.map (wire 0 0)).all id = true := by
          simp only [List.all_eq_true, List.mem_map, id_eq]
          intro v hv
          obtain ⟨i, hi, rfl⟩ := hv
          exact wireBoth i (h30 _ ⟨i, hi, rfl⟩) (h40 _ ⟨i, hi, rfl⟩)
        simp [h] at h00
      · simp only [ho, GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at h30 h00 h31
        obtain ⟨v, ⟨i, hi, rfl⟩, hv⟩ := h30
        rcases wireEither i hv with hh | hh
        · have h : (g.inputs.map (wire 0 0)).any id = true := by
            simp only [List.any_eq_true, List.mem_map, id_eq]
            exact ⟨_, ⟨i, hi, rfl⟩, hh⟩
          simp [h] at h00
        · have h : (g.inputs.map (wire 3 1)).any id = true := by
            simp only [List.any_eq_true, List.mem_map, id_eq]
            exact ⟨_, ⟨i, hi, rfl⟩, hh⟩
          simp [h] at h31
