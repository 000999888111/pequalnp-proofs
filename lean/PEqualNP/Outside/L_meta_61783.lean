import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61783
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

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (gs.foldl stp x).getD i false = true → (gs.foldl stp y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa using hxy
  | append_singleton gs g ih =>
    have ih := ih fun g' h => hg g' (by simp [h])
    intro i
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
    rw [getD_snoc, getD_snoc, len, len, hl]
    split_ifs
    · exact ih i
    · rcases hg g (by simp) with h | h
      · simp only [h, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
        exact fun hh a ha => ih a (hh a ha)
      · simp only [h, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
        exact fun ⟨a, ha, hh⟩ => ⟨a, ha, ih a hh⟩
    · simp

theorem oe {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) :
    (oneEach u v).getD w false = true ↔ (w = u.val ∨ w = n + v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

theorem lb {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (hM : Monotone2 C)
    (hR : Represents A C) (K : Finset ℕ)
    (hK : ∀ k ∈ K, ∃ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), A u v = true ∧
      A u' v' = false ∧ (u.val = k ∨ u = u') ∧ (n + v.val = k ∨ v = v')) :
    K.card ≤ C.size + 1 := by
  obtain ⟨R', hc, hR'⟩ := cone (n + m) C.gates (fun g hg => (hM g hg).2) {C.output}
  have hsub : K ⊆ R' := by
    intro k hk
    by_contra hk'
    obtain ⟨u, v, u', v', h1, h2, h3, h4⟩ := hK k hk
    have e1 := hR u v
    have e2 := hR u' v'
    have hx : (oneEach u v).length = n + m := by simp [oneEach]
    have hyD : ∀ i, ((oneEach u v).set k false).getD i false =
        if i = k then false else (oneEach u v).getD i false := by
      intro i
      rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
      by_cases h : k = i
      · subst h; simp only [ite_true]; split_ifs <;> rfl
      · simp [h, Ne.symm h]
    have eq := hR' (oneEach u v) ((oneEach u v).set k false) hx (by simp [hx])
      (fun i hi => by
        rw [hyD]; split_ifs with h
        · exact absurd (h ▸ hi) hk'
        · rfl) _ (Finset.mem_singleton_self _)
    have := mono C.gates (fun g hg => by simpa using (hM g hg).1) ((oneEach u v).set k false)
      (oneEach u' v') (by simp [oneEach]) (fun i hi => by
        rw [hyD] at hi
        split_ifs at hi with h
        rw [oe] at hi ⊢
        rcases hi with rfl | rfl
        · rcases h3 with h3 | rfl
          · exact absurd h3 h
          · exact Or.inl rfl
        · rcases h4 with h4 | rfl
          · exact absurd h4 h
          · exact Or.inr rfl) C.output
    simp only [Circuit.eval, Circuit.wires] at e1 e2
    change (C.gates.foldl stp _).getD _ _ = _ at e1 e2
    rw [e1, h1] at eq
    rw [e2, h2] at this
    exact absurd (this eq.symm) (by simp)
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  simp only [Circuit.size]
  omega

def pins (g : Gate) := match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def fee (g : Gate) := if (pins g).length≤1 then 0 else 1
theorem pins_le (g : Gate) : (pins g).length≤g.inputs.length := by
  cases he : g.op <;> simp [pins,he]
theorem fee_lb (g : Gate) (arity : g.inputs.length≤2) : (pins g).length≤1+fee g := by
  have := pins_le g
  unfold fee
  split <;> omega

theorem pins_congr (g : Gate) (x y : List Bool)
    (h : ∀ i∈pins g, x.getD i false=y.getD i false) :
    g.op.eval (g.inputs.map (fun i => x.getD i false))=g.op.eval (g.inputs.map (fun i => y.getD i false)) := by
  by_cases hn : g.op=.not
  · cases e : g.inputs with
    | nil => simp [e]
    | cons a tl =>
      have ha := h a (by simp [pins,hn,e])
      simp only [hn,List.map_cons,GateOp.eval,List.headD_cons,ha]
  · have raw : pins g=g.inputs := by cases e : g.op <;> simp_all [pins]
    rw [raw] at h
    exact congrArg g.op.eval (List.map_congr_left h)
theorem fee_le (g : Gate) : fee g≤1 := by unfold fee; split <;> decide
theorem paid_le (gs : List Gate) : (gs.map fee).sum≤gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih => have := fee_le g; simp;omega
theorem paid_not (gs : List Gate) (g : Gate) (hg : g∈gs) (hn : g.op=.not) :
    (gs.map fee).sum < gs.length := by
  have zero : fee g=0 := by simp [fee,pins,hn]
  induction gs with
  | nil => contradiction
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with rfl|mem
    · have := paid_le gs; simp [zero];omega
    · have := ih mem; have := fee_le a; simp;omega
theorem paidCone (N : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) (R : Finset ℕ) :
    ∃ R' : Finset ℕ, R'.card ≤ R.card + (gs.map fee).sum ∧ ∀ x y : List Bool, x.length = N → y.length = N →
      (∀ i ∈ R', x.getD i false = y.getD i false) →
      ∀ w ∈ R, (gs.foldl stp x).getD w false = (gs.foldl stp y).getD w false := by
  induction gs using List.reverseRecOn generalizing R with
  | nil => exact ⟨R, by simp, fun x y _ _ h => by simpa using h⟩
  | append_singleton gs g ih =>
    have hg' : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (by simp [h])
    have h2 : g.inputs.length ≤ 2 := hg g (by simp)
    let t := N + gs.length
    let R0 := if t ∈ R then R.erase t ∪ (pins g).toFinset else R
    obtain ⟨R', hc, hR'⟩ := ih hg' R0
    refine ⟨R', ?_, ?_⟩
    · have : R0.card ≤ R.card + fee g := by
        simp only [R0]; split_ifs with ht
        · have := Finset.card_union_le (R.erase t) (pins g).toFinset
          have := Finset.card_erase_of_mem ht
          have := List.toFinset_card_le (pins g)
          have hx := pins_le g
          have hf := fee_lb g h2
          have : 0 < R.card := Finset.card_pos.2 ⟨t, ht⟩
          omega
        · omega
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero];omega
    · intro x y hx hy hxy w hw
      have e := hR' x y hx hy hxy
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
      rw [getD_snoc, getD_snoc, len, len, hx, hy]
      split_ifs with h1 h3
      · exact e w (by simp only [R0]; split_ifs <;> simp_all; omega)
      · have ht : t ∈ R := by simp only [t]; rw [← h3]; exact hw
        apply pins_congr g
        intro i hi
        apply e i
        simp [R0, ht, hi]
      · rfl

def rowIndex (i : Fin 5) : Fin 10 := ⟨i.val,by omega⟩
def colIndex (i : Fin 5) : Fin 10 := ⟨5+i.val,by omega⟩
def tab (i j : Fin 5) := Nat.testBit 2163744 (5*i.val+j.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem hit : ∀ S : Finset (Fin 10), S.card≤4 →
    (∃ i j : Fin 5, rowIndex i∉S ∧ rowIndex j∉S ∧ ∃ k, tab i k≠tab j k) ∨
    (∃ i j : Fin 5, colIndex i∉S ∧ colIndex j∉S ∧ ∃ k, tab k i≠tab k j) := by decide +kernel

theorem noSmall (C : Circuit) (ops : FanInTwo C) (small : C.size≤4) (rep : Represents tab C) (g : Gate) (hg : g∈C.gates) (op : g.op=.not) : False := by
  classical
  obtain ⟨R,bound,eq⟩ := paidCone 10 C.gates (fun g hg => (ops g hg).2) {C.output}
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
  have charge := paid_not C.gates g hg op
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
def necessary : Finset (Fin 10) := ([1, 2, 3, 4, 5, 6] : List (Fin 10)).toFinset
theorem forced (k : Fin 10) (mem : k∈necessary) : ∃ i j i' j' : Fin 5,
    tab i j=true ∧ tab i' j'=false ∧ (i.val=k.val ∨ i=i') ∧ (5+j.val=k.val ∨ j=j') := by
  revert k
  decide +kernel

theorem impossible (C : Circuit) (ops : FanInTwo C) (size : C.size≤4) (rep : Represents tab C) : False := by
  by_cases clean : ∀ g∈C.gates, g.op≠GateOp.not
  · have monoOps : Monotone2 C := by
      intro g hg
      obtain ⟨h,ar⟩ := ops g hg
      change g.op=.and ∨ g.op=.or ∨ g.op=.not at h
      exact ⟨h.elim Or.inl (fun b => Or.inr (b.resolve_right (clean g hg))),ar⟩
    let emb : Fin 10 ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
    have lo := lb tab C monoOps rep (necessary.map emb) (by
      intro k hk
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hk
      exact forced t ht)
    rw [Finset.card_map] at lo
    have count : necessary.card=6 := by decide +kernel
    omega
  · push Not at clean
    obtain ⟨g,hg,op⟩ := clean
    exact noSmall C ops size rep g hg op

end PEqualNP.Outside.L_meta_61783
open PEqualNP.Outside.L_meta_61783 in
theorem PEqualNP.Outside.L_meta_61783 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2163744 (5 * i.val + j.val)) C)) := by
  rintro ⟨C,ops,_,size,rep⟩
  exact impossible C ops size rep
