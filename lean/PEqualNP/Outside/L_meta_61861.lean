import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61861
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem len (gs : List Gate) (x : List Bool) : (gs.foldl stp x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, stp, ih]; omega

theorem getD_snoc (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false = if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem cone (N : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) (R : Finset ℕ) :
    ∃ R' : Finset ℕ, R'.card ≤ R.card + gs.length ∧ ∀ x y : List Bool, x.length = N → y.length = N →
      (∀ i ∈ R', x.getD i false = y.getD i false) →
      ∀ w ∈ R, (gs.foldl stp x).getD w false = (gs.foldl stp y).getD w false := by
  induction gs using List.reverseRecOn generalizing R with
  | nil => exact ⟨R, by simp, fun x y _ _ h => by simpa using h⟩
  | append_singleton gs g ih =>
    have hg' : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (by simp [h])
    have h2 : g.inputs.length ≤ 2 := hg g (by simp)
    let t := N + gs.length
    let R0 := if t ∈ R then R.erase t ∪ g.inputs.toFinset else R
    obtain ⟨R', hc, hR'⟩ := ih hg' R0
    refine ⟨R', ?_, ?_⟩
    · have : R0.card ≤ R.card + 1 := by
        simp only [R0]; split_ifs with ht
        · have := Finset.card_union_le (R.erase t) g.inputs.toFinset
          have := Finset.card_erase_of_mem ht
          have := List.toFinset_card_le g.inputs
          have : 0 < R.card := Finset.card_pos.2 ⟨t, ht⟩
          omega
        · omega
      simp; omega
    · intro x y hx hy hxy w hw
      have e := hR' x y hx hy hxy
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
      rw [getD_snoc, getD_snoc, len, len, hx, hy]
      split_ifs with h1 h3
      · exact e w (by simp only [R0]; split_ifs <;> simp_all; omega)
      · have ht : t ∈ R := by simp only [t]; rw [← h3]; exact hw
        congr 1
        refine List.map_congr_left fun i hi => e i ?_
        simp [R0, ht, hi]
      · rfl

theorem oe {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) :
    (oneEach u v).getD w false = true ↔ (w = u.val ∨ w = n + v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

def rowIndex (i : Fin 5) : Fin 10 := ⟨i.val,by omega⟩
def colIndex (i : Fin 5) : Fin 10 := ⟨5+i.val,by omega⟩
def tab (i j : Fin 5) := Nat.testBit 4328448 (5*i.val+j.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem hit : ∀ S : Finset (Fin 10), S.card≤5 →
    (∃ i j : Fin 5, rowIndex i∉S ∧ rowIndex j∉S ∧ ∃ k, tab i k≠tab j k) ∨
    (∃ i j : Fin 5, colIndex i∉S ∧ colIndex j∉S ∧ ∃ k, tab k i≠tab k j) := by decide +kernel

theorem noSmall (C : Circuit) (ops : FanInTwo C) (small : C.size≤4) (rep : Represents tab C) : False := by
  classical
  obtain ⟨R,bound,eq⟩ := cone 10 C.gates (fun g hg => (ops g hg).2) {C.output}
  let S := Finset.univ.filter (fun i : Fin 10 => i.val∈R)
  let emb : Fin 10 ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
  have sub : S.map emb ⊆ R := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
    exact (Finset.mem_filter.mp hi).2
  have card := Finset.card_le_card sub
  rw [Finset.card_map] at card
  simp only [Finset.card_singleton] at bound
  change C.gates.length≤4 at small
  have same (i j k l : Fin 5) (ok : ∀ w∈R,
      (w=i.val ∨ w=5+j.val) ↔ (w=k.val ∨ w=5+l.val)) : tab i j=tab k l := by
    have agree (w : Nat) (hw : w∈R) : (oneEach i j).getD w false=(oneEach k l).getD w false :=
      Bool.eq_iff_iff.mpr ((oe i j w).trans ((ok w hw).trans (oe k l w).symm))
    have h := eq _ _ (by simp [oneEach]) (by simp [oneEach]) agree C.output (by simp)
    exact (rep i j).symm.trans (h.trans (rep k l))
  rcases hit S (by omega) with ⟨i,j,h1,h2,k,diff⟩|⟨i,j,h1,h2,k,diff⟩
  · have ni : i.val∉R := by simpa [S,rowIndex] using h1
    have nj : j.val∉R := by simpa [S,rowIndex] using h2
    apply diff (same i k j k ?_)
    intro w hw
    have a : w≠i.val := fun e => ni (e ▸ hw)
    have b : w≠j.val := fun e => nj (e ▸ hw)
    simp [a,b]
  · have ni : 5+i.val∉R := by simpa [S,colIndex] using h1
    have nj : 5+j.val∉R := by simpa [S,colIndex] using h2
    apply diff (same k i k j ?_)
    intro w hw
    have a : w≠5+i.val := fun e => ni (e ▸ hw)
    have b : w≠5+j.val := fun e => nj (e ▸ hw)
    simp [a,b]

end PEqualNP.Outside.L_meta_61861
open PEqualNP.Outside.L_meta_61861 in
theorem PEqualNP.Outside.L_meta_61861 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4328448 (5 * i.val + j.val)) C)) := by
  rintro ⟨C,ops,_,size,rep⟩
  exact noSmall C ops size rep
