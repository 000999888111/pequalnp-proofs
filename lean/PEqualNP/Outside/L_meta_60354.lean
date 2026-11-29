import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60354_aux

noncomputable section

open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev W (n : Nat) := Finset (Fin n)
private abbrev bit0 {n : Nat} (i : Fin n) (x : W n) : Bool := decide (i ∈ x)
private abbrev neg0 {n : Nat} (i : Fin n) (x : W n) : Bool := !(bit0 i x)
private def raw0 (n : Nat) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (@bit0 n)
private def need0 (n : Nat) : Finset (W n → Bool) :=
  Finset.univ.image (@neg0 n)

private def keeps0 (n : Nat) (A : Finset (W n)) : Prop :=
  ∀ (S : W n) (p : Nat),
    let L := (raw0 n ∪ S.image (@neg0 n)).toList
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need0 n, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p

private def valid0 (n : Nat) (D : Nat) (w : W n → Nat) : Prop :=
  ∀ lost : W n → Nat, (∑ x, lost x) < D →
    keeps0 n (Finset.univ.filter (fun x => lost x < w x))

private lemma wires_foldl_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool,
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w = w ++ t ∧
      t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    simpa [List.foldl_cons, List.append_assoc] using ht

private lemma wires_getD_input (C : Circuit) (x : List Bool) (j : Nat) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  obtain ⟨t, ht, _⟩ := wires_foldl_prefix C.gates x
  change (C.gates.foldl _ x).getD j false = x.getD j false
  rw [ht]
  simp [List.getD, List.getElem?_append_left hj]

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  obtain ⟨t, ht, hl⟩ := wires_foldl_prefix C.gates x
  change (C.gates.foldl _ x).length = x.length + C.gates.length
  rw [ht, List.length_append, hl]

private lemma wires_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (w1 w2 : List Bool), w1.length = w2.length →
      (∀ j, w1.getD j false = true → w2.getD j false = true) →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1).length =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2).length ∧
      ∀ j, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1).getD j false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2).getD j false = true := by
  induction gs with
  | nil =>
    intro w1 w2 hlen hle
    exact ⟨hlen, hle⟩
  | cons g gs ih =>
    intro w1 w2 hlen hle
    have hg := hmono g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hmono g' (List.mem_cons_of_mem g hg')
    have heval : g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
        g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
      rcases hg.1 with hop | hop
      · rw [hop]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
        intro h b hb
        obtain ⟨i, hi, rfl⟩ := hb
        exact hle i (h _ ⟨i, hi, rfl⟩)
      · rw [hop]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        rintro ⟨_, ⟨i, hi, rfl⟩, htrue⟩
        exact ⟨w2.getD i false, ⟨i, hi, rfl⟩, hle i htrue⟩
    apply ih hgs
    · simp [hlen]
    · intro j hj
      by_cases hlt : j < w1.length
      · have hlt2 : j < w2.length := hlen ▸ hlt
        simp only [List.getD, List.getElem?_append_left hlt] at hj
        simp only [List.getD, List.getElem?_append_left hlt2]
        exact hle j (by simpa [List.getD, List.getElem?_append_left hlt] using hj)
      · by_cases heq : j = w1.length
        · subst heq
          have h1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun i => w1.getD i false) := by
            simp [List.getD]
          have h2 : (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun i => w2.getD i false) := by
            rw [hlen]; simp [List.getD]
          rw [h1] at hj
          rw [h2]
          exact heval hj
        · have hgt1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).length ≤ j := by
            simp; omega
          have hnone : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)])[j]? = none :=
            List.getElem?_eq_none hgt1
          have hfalse : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD j false = false := by
            rw [List.getD_eq_getElem?_getD, hnone]; rfl
          rw [hfalse] at hj
          exact absurd hj (by decide)

private lemma readsBack_append_gate (m : Nat) (gs : List Gate) (g : Gate)
    (hR : NestedCover.ReadsBack m ⟨gs, 0⟩)
    (hg : ∀ i ∈ g.inputs, i < m + gs.length) :
    NestedCover.ReadsBack m ⟨gs ++ [g], 0⟩ := by
  intro j hj i hi
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < gs.length
  · have hge : NestedCover.gateAt ⟨gs ++ [g], 0⟩ j = NestedCover.gateAt ⟨gs, 0⟩ j := by
      simp [NestedCover.gateAt, List.getD, List.getElem?_append_left hlt]
    rw [hge] at hi
    exact hR j hlt i hi
  · have hjeq : j = gs.length := by omega
    subst hjeq
    have hge : NestedCover.gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
      simp [NestedCover.gateAt, List.getD]
    rw [hge] at hi
    exact hg i hi

private lemma wires_append_gate (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.mk (gs ++ [g]) 0).wires x =
      (Circuit.mk gs 0).wires x ++
        [g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

private lemma build_fold_gate (m : Nat) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    ∀ (idxs : List Nat) (gs : List Gate) (acc : Nat),
      Monotone2 ⟨gs, 0⟩ →
      NestedCover.ReadsBack m ⟨gs, 0⟩ →
      acc < m + gs.length →
      (∀ k ∈ idxs, k < m + gs.length) →
      ∃ (gs' : List Gate) (out : Nat),
        Monotone2 ⟨gs', 0⟩ ∧
        NestedCover.ReadsBack m ⟨gs', 0⟩ ∧
        out < m + gs'.length ∧
        gs.length ≤ gs'.length ∧
        (∀ x : List Bool, x.length = m →
          (∀ j < m + gs.length, ((Circuit.mk gs' 0).wires x).getD j false =
            ((Circuit.mk gs 0).wires x).getD j false) ∧
          ((Circuit.mk gs' 0).wires x).getD out false =
            idxs.foldl (fun b k => op.eval [b, ((Circuit.mk gs 0).wires x).getD k false])
              (((Circuit.mk gs 0).wires x).getD acc false))
  | [], gs, acc, hM, hR, hacc, _ => by
    refine ⟨gs, acc, hM, hR, hacc, le_rfl, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
  | k :: rest, gs, acc, hM, hR, hacc, hidxs => by
    have hk : k < m + gs.length := hidxs k (List.mem_cons_self ..)
    let g : Gate := ⟨op, [acc, k]⟩
    let gs1 : List Gate := gs ++ [g]
    have hM1 : Monotone2 ⟨gs1, 0⟩ := by
      intro g' hg'
      rcases List.mem_append.mp hg' with h1 | h2
      · exact hM g' h1
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨hop, by simp [g]⟩
    have hR1 : NestedCover.ReadsBack m ⟨gs1, 0⟩ :=
      readsBack_append_gate m gs g hR (fun i hi => by simp [g] at hi; rcases hi with rfl | rfl <;> omega)
    have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
    have hacc1 : m + gs.length < m + gs1.length := by omega
    have hidxs1 : ∀ k' ∈ rest, k' < m + gs1.length := fun k' hk' => by
      have := hidxs k' (List.mem_cons_of_mem k hk'); omega
    obtain ⟨gs', out, hM', hR', hout, hle', heval'⟩ :=
      build_fold_gate m op hop rest gs1 (m + gs.length) hM1 hR1 hacc1 hidxs1
    refine ⟨gs', out, hM', hR', hout, by omega, ?_⟩
    intro x hxm
    obtain ⟨hpres', hval'⟩ := heval' x hxm
    have hlen_w : ((Circuit.mk gs 0).wires x).length = m + gs.length := by
      rw [wires_length, hxm]; rfl
    have hpres1 : ∀ j < m + gs.length,
        ((Circuit.mk gs1 0).wires x).getD j false = ((Circuit.mk gs 0).wires x).getD j false := by
      intro j hj
      rw [wires_append_gate]
      simp [List.getD, List.getElem?_append_left (hlen_w ▸ hj)]
    have hnew1 : ((Circuit.mk gs1 0).wires x).getD (m + gs.length) false =
        op.eval [((Circuit.mk gs 0).wires x).getD acc false, ((Circuit.mk gs 0).wires x).getD k false] := by
      rw [wires_append_gate, ← hlen_w]
      simp [g, List.getD]
    refine ⟨fun j hj => (hpres' j (by omega)).trans (hpres1 j hj), ?_⟩
    rw [hval', hnew1, List.foldl_cons]
    have hfold_congr : ∀ (l : List Nat) (b : Bool), (∀ r ∈ l, r < m + gs.length) →
        l.foldl (fun b r => op.eval [b, ((Circuit.mk gs1 0).wires x).getD r false]) b =
        l.foldl (fun b r => op.eval [b, ((Circuit.mk gs 0).wires x).getD r false]) b := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons r rs ih =>
        intro b hrl
        have hr := hrl r (List.mem_cons_self ..)
        simp only [List.foldl_cons, hpres1 r hr]
        exact ih _ (fun r' hr' => hrl r' (List.mem_cons_of_mem r hr'))
    exact hfold_congr rest _ (fun r hr => hidxs r (List.mem_cons_of_mem k hr))

private lemma foldl_and_eval (f : Nat → Bool) :
    ∀ (l : List Nat) (b : Bool),
      l.foldl (fun acc k => GateOp.and.eval [acc, f k]) b = (b && l.all f) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons k ks ih =>
    intro b
    rw [List.foldl_cons, ih]
    simp [GateOp.eval, Bool.and_assoc]

private lemma foldl_or_eval (f : Nat → Bool) :
    ∀ (l : List Nat) (b : Bool),
      l.foldl (fun acc k => GateOp.or.eval [acc, f k]) b = (b || l.any f) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons k ks ih =>
    intro b
    rw [List.foldl_cons, ih]
    simp [GateOp.eval, Bool.or_assoc]

private lemma list_all_congr_eq {α : Type*} (f g : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      list_all_congr_eq f g as (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma build_dnf_terms (m : Nat) (iTrue : Nat) (hiTrue : iTrue < m) :
    ∀ (terms : List (List Nat)) (gs : List Gate),
      Monotone2 ⟨gs, 0⟩ →
      NestedCover.ReadsBack m ⟨gs, 0⟩ →
      (∀ t ∈ terms, ∀ k ∈ t, k < m) →
      ∃ (gs' : List Gate) (outs : List Nat),
        Monotone2 ⟨gs', 0⟩ ∧
        NestedCover.ReadsBack m ⟨gs', 0⟩ ∧
        (∀ o ∈ outs, o < m + gs'.length) ∧
        gs.length ≤ gs'.length ∧
        (∀ x : List Bool, x.length = m →
          (∀ j < m + gs.length, ((Circuit.mk gs' 0).wires x).getD j false =
            ((Circuit.mk gs 0).wires x).getD j false) ∧
          outs.any (fun o => ((Circuit.mk gs' 0).wires x).getD o false) =
            terms.any (fun t => x.getD iTrue false && t.all (fun k => x.getD k false)))
  | [], gs, hM, hR, _ => by
    refine ⟨gs, [], hM, hR, by simp, le_rfl, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
  | t :: ts, gs, hM, hR, hts => by
    have ht : ∀ k ∈ t, k < m + gs.length := fun k hk => by
      have := hts t (List.mem_cons_self ..) k hk; omega
    obtain ⟨gs1, o1, hM1, hR1, ho1, hle1, heval1⟩ :=
      build_fold_gate m GateOp.and (Or.inl rfl) t gs iTrue hM hR (by omega) ht
    obtain ⟨gs2, outs2, hM2, hR2, houts2, hle2, heval2⟩ :=
      build_dnf_terms m iTrue hiTrue ts gs1 hM1 hR1 (fun t' ht' => hts t' (List.mem_cons_of_mem t ht'))
    refine ⟨gs2, o1 :: outs2, hM2, hR2, ?_, by omega, ?_⟩
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | h2
      · omega
      · exact houts2 o h2
    · intro x hxm
      obtain ⟨hpres1, hval1⟩ := heval1 x hxm
      obtain ⟨hpres2, hval2⟩ := heval2 x hxm
      refine ⟨fun j hj => (hpres2 j (by omega)).trans (hpres1 j hj), ?_⟩
      simp only [List.any_cons, hpres2 o1 ho1, hval1, hval2, foldl_and_eval]
      have hT : ((Circuit.mk gs 0).wires x).getD iTrue false = x.getD iTrue false :=
        wires_getD_input ⟨gs, 0⟩ x iTrue (hxm.symm ▸ hiTrue)
      have hK : t.all (fun k => ((Circuit.mk gs 0).wires x).getD k false) =
          t.all (fun k => x.getD k false) := by
        apply list_all_congr_eq
        intro k hk
        have hkm := hts t (List.mem_cons_self ..) k hk
        exact wires_getD_input ⟨gs, 0⟩ x k (hxm.symm ▸ hkm)
      rw [hT, hK]

private lemma keeps0_iff_pairs (n : Nat) (A : Finset (W n)) :
    keeps0 n A ↔ ∀ c : Fin n, ∃ u ∈ A, c ∉ u ∧ insert c u ∈ A := by
  constructor
  · intro hkeeps c
    by_contra hno
    push_neg at hno
    let S : W n := Finset.univ.erase c
    let L : List (W n → Bool) := (raw0 n ∪ S.image (@neg0 n)).toList
    have hmem_L : ∀ g : W n → Bool, g ∈ raw0 n ∪ S.image (@neg0 n) →
        ∃ idx < L.length, L.getD idx (fun _ => false) = g := by
      intro g hg
      have hmem : g ∈ L := Finset.mem_toList.mpr hg
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      exact ⟨idx, hidx, by simp [List.getD, List.getElem?_eq_getElem hidx, heq]⟩
    obtain ⟨iFalse, hiFalse, hFalse⟩ := hmem_L (fun _ => false) (by simp [raw0])
    obtain ⟨iTrue, hiTrue, hTrue⟩ := hmem_L (fun _ => true) (by simp [raw0])
    have hexBit : ∀ k : Fin n, ∃ idx < L.length, L.getD idx (fun _ => false) = bit0 k :=
      fun k => hmem_L (bit0 k) (by simp [raw0])
    have hexNeg : ∀ k : Fin n, k ≠ c → ∃ idx < L.length, L.getD idx (fun _ => false) = neg0 k :=
      fun k hne => hmem_L (neg0 k) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, by simp [S, hne], rfl⟩))
    let iBit : Fin n → Nat := fun k => (hexBit k).choose
    have hiBit_lt (k : Fin n) : iBit k < L.length := (hexBit k).choose_spec.1
    have hiBit_eq (k : Fin n) : L.getD (iBit k) (fun _ => false) = bit0 k := (hexBit k).choose_spec.2
    let iNeg : ∀ k : Fin n, k ≠ c → Nat := fun k hne => (hexNeg k hne).choose
    have hiNeg_lt (k : Fin n) (hne : k ≠ c) : iNeg k hne < L.length := (hexNeg k hne).choose_spec.1
    have hiNeg_eq (k : Fin n) (hne : k ≠ c) : L.getD (iNeg k hne) (fun _ => false) = neg0 k :=
      (hexNeg k hne).choose_spec.2
    let other : List (Fin n) := (Finset.univ.erase c).toList
    let termOf : W n → List Nat := fun u =>
      other.map (fun k => if h : k = c then iTrue else if k ∈ u then iBit k else iNeg k h)
    let uList : List (W n) := (A.filter (fun u => c ∉ u)).toList
    let terms : List (List Nat) := uList.map termOf
    have hterms_lt : ∀ t ∈ terms, ∀ idx ∈ t, idx < L.length := by
      intro t ht idx hidx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hidx
      split
      · exact hiTrue
      · split
        · exact hiBit_lt k
        · exact hiNeg_lt k ‹_›
    obtain ⟨gs1, outs, hM1, hR1, houts, _, heval1⟩ :=
      build_dnf_terms L.length iTrue hiTrue terms [] (by intro _ h; cases h) (by intro _ h; cases h) hterms_lt
    obtain ⟨gs2, out, hM2, hR2, hout, hle2, heval2⟩ :=
      build_fold_gate L.length GateOp.or (Or.inr rfl) outs gs1 iFalse hM1 hR1 (by omega) houts
    let C : Circuit := ⟨gs2, out⟩
    have hC_works : ∃ C1 : Circuit, Monotone2 C1 ∧ NestedCover.ReadsBack L.length C1 ∧
        C1.output < L.length + C1.size ∧ C1.size ≤ C.size ∧ ∀ f ∈ need0 n, ∃ j < L.length + C1.size,
          ∀ x ∈ A, (C1.wires (L.map (fun g => g x))).getD j false = f x := by
      refine ⟨C, hM2, hR2, hout, le_rfl, ?_⟩
      intro f hf
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
      by_cases hkc : k = c
      · subst hkc
        refine ⟨out, hout, ?_⟩
        intro x hxA
        have hlenx : (L.map (fun g => g x)).length = L.length := List.length_map _
        obtain ⟨_, hval1⟩ := heval1 (L.map (fun g => g x)) hlenx
        obtain ⟨_, hval2⟩ := heval2 (L.map (fun g => g x)) hlenx
        have hmap_getD : ∀ idx < L.length,
            (L.map (fun g => g x)).getD idx false = (L.getD idx (fun _ => false)) x := by
          intro idx hidx
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
        have hF : ((Circuit.mk gs1 0).wires (L.map (fun g => g x))).getD iFalse false = false := by
          rw [wires_getD_input ⟨gs1, 0⟩ _ iFalse (hlenx.symm ▸ hiFalse), hmap_getD iFalse hiFalse, hFalse]
        have hT : (L.map (fun g => g x)).getD iTrue false = true := by
          rw [hmap_getD iTrue hiTrue, hTrue]
        change ((Circuit.mk gs2 0).wires (L.map (fun g => g x))).getD out false = neg0 k x
        rw [hval2, foldl_or_eval, hF, Bool.false_or, hval1]
        have hterm_eval : ∀ u : W n,
            (termOf u).all (fun idx => (L.map (fun g => g x)).getD idx false) = true ↔
              ∀ r : Fin n, r ≠ k → (r ∈ x ↔ r ∈ u) := by
          intro u
          simp only [termOf, List.all_map, List.all_eq_true, Function.comp_def]
          constructor
          · intro hall r hrk
            have hrmem : r ∈ other := Finset.mem_toList.mpr (by simp [hrk])
            have h1 := hall r hrmem
            simp only [hrk, ↓reduceDIte] at h1
            by_cases hru : r ∈ u
            · simp only [hru, ↓reduceIte] at h1
              rw [hmap_getD (iBit r) (hiBit_lt r), hiBit_eq r] at h1
              have hrx : r ∈ x := by simpa [bit0] using h1
              exact ⟨fun _ => hru, fun _ => hrx⟩
            · simp only [hru, ↓reduceIte] at h1
              rw [hmap_getD (iNeg r hrk) (hiNeg_lt r hrk), hiNeg_eq r hrk] at h1
              have hrx : r ∉ x := by simpa [neg0, bit0] using h1
              exact ⟨fun h => absurd h hrx, fun h => absurd h hru⟩
          · intro hagree r hrmem
            have hrk : r ≠ k := (Finset.mem_erase.mp (Finset.mem_toList.mp hrmem)).1
            simp only [hrk, ↓reduceDIte]
            by_cases hru : r ∈ u
            · simp only [hru, ↓reduceIte]
              rw [hmap_getD (iBit r) (hiBit_lt r), hiBit_eq r]
              simp [bit0, (hagree r hrk).mpr hru]
            · simp only [hru, ↓reduceIte]
              rw [hmap_getD (iNeg r hrk) (hiNeg_lt r hrk), hiNeg_eq r hrk]
              have hrx : r ∉ x := fun h => hru ((hagree r hrk).mp h)
              simp [neg0, bit0, hrx]
        by_cases hkx : k ∈ x
        · have hnegF : neg0 k x = false := by simp [neg0, bit0, hkx]
          rw [hnegF]
          apply Bool.eq_false_iff.mpr
          intro htrue
          rw [List.any_eq_true] at htrue
          obtain ⟨t, ht, htv⟩ := htrue
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          have huA : u ∈ A ∧ k ∉ u := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
          rw [hT, Bool.true_and] at htv
          have hagree := (hterm_eval u).mp htv
          have hxeq : insert k u = x := by
            ext r
            by_cases hrk : r = k
            · subst hrk; simp [hkx]
            · simp [Finset.mem_insert, hrk, (hagree r hrk).symm]
          exact hno u huA.1 huA.2 (hxeq.symm ▸ hxA)
        · have hnegT : neg0 k x = true := by simp [neg0, bit0, hkx]
          rw [hnegT, List.any_eq_true]
          have hxu : x ∈ uList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hxA, hkx⟩)
          refine ⟨termOf x, List.mem_map.mpr ⟨x, hxu, rfl⟩, ?_⟩
          rw [hT, Bool.true_and]
          exact (hterm_eval x).mpr (fun _ _ => Iff.rfl)
      · refine ⟨iNeg k hkc, by have := hiNeg_lt k hkc; omega, ?_⟩
        intro x _
        have hlt := hiNeg_lt k hkc
        have hlenx : (L.map (fun g => g x)).length = L.length := List.length_map _
        rw [wires_getD_input C _ (iNeg k hkc) (hlenx.symm ▸ hlt)]
        have heq := hiNeg_eq k hkc
        simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.getD_some] at heq ⊢
        rw [heq]
        rfl
    have hS := ((hkeeps S C.size).mp hC_works).1 c
    simp [S] at hS
  · intro hpairs S p
    constructor
    · rintro ⟨C, hM, hR, _, hsz, hcomp⟩
      have hSall : ∀ i : Fin n, i ∈ S := by
        intro c
        by_contra hcS
        obtain ⟨u, huA, hcu, hiuA⟩ := hpairs c
        let L := (raw0 n ∪ S.image (@neg0 n)).toList
        let w1 := L.map (fun g => g u)
        let w2 := L.map (fun g => g (insert c u))
        have hlen : w1.length = w2.length := by simp [w1, w2]
        have hle : ∀ j, w1.getD j false = true → w2.getD j false = true := by
          intro j hj
          by_cases hlt : j < L.length
          · have hmem : L[j] ∈ raw0 n ∪ S.image (@neg0 n) := Finset.mem_toList.mp (List.getElem_mem hlt)
            have h1 : w1.getD j false = L[j] u := by
              simp [w1, List.getD, List.getElem?_eq_getElem hlt]
            have h2 : w2.getD j false = L[j] (insert c u) := by
              simp [w2, List.getD, List.getElem?_eq_getElem hlt]
            rw [h1] at hj
            rw [h2]
            simp only [raw0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ((heq | heq) | ⟨k, heq⟩) | ⟨k, hkS, heq⟩
            · rw [heq] at hj; cases hj
            · rw [heq]
            · rw [← heq] at hj ⊢
              by_cases hkc : k = c
              · subst hkc; simp [bit0]
              · simpa [bit0, hkc] using hj
            · rw [← heq] at hj ⊢
              have hkc : k ≠ c := fun h => hcS (h ▸ hkS)
              simpa [neg0, bit0, hkc] using hj
          · have hgt : w1.length ≤ j := by simp [w1]; omega
            have hfalse : w1.getD j false = false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt]; rfl
            rw [hfalse] at hj; exact absurd hj (by decide)
        obtain ⟨j, _, hjcomp⟩ := hcomp (neg0 c) (Finset.mem_image_of_mem _ (Finset.mem_univ c))
        have hmono := (wires_mono C.gates hM w1 w2 hlen hle).2 j
        have h1 : (C.wires w1).getD j false = true := by
          rw [hjcomp u huA]; simp [neg0, bit0, hcu]
        have h2 : (C.wires w2).getD j false = false := by
          rw [hjcomp (insert c u) hiuA]; simp [neg0, bit0]
        have h3 : (C.wires w2).getD j false = true := hmono h1
        rw [h2] at h3
        exact absurd h3 (by decide)
      have hSuniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hSall
      refine ⟨hSall, ?_⟩
      rw [hSuniv, Finset.card_univ, Fintype.card_fin]
      omega
    · rintro ⟨hSall, _⟩
      let L := (raw0 n ∪ S.image (@neg0 n)).toList
      have hLpos : 0 < L.length := by
        have hmem : (fun _ : W n => false) ∈ L := Finset.mem_toList.mpr (by simp [raw0])
        exact List.length_pos_of_mem hmem
      refine ⟨⟨[], 0⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · exact Nat.lt_of_lt_of_le hLpos (Nat.le_add_right _ _)
      · exact Nat.zero_le p
      · intro f hf
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
        have hmem : neg0 k ∈ L := Finset.mem_toList.mpr
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hSall k, rfl⟩))
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
        refine ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_⟩
        intro x _
        change (List.map (fun g => g x) L).getD j false = neg0 k x
        simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hj, heq, Option.map_some,
          Option.getD_some]

private lemma valid0_succ_iff_pairs (n : Nat) (w : W n → Nat) (d : Nat) :
    valid0 n (d + 1) w ↔
    ∀ c : Fin n, d < (Finset.univ.filter (fun u : W n => c ∉ u)).sum
      (fun u => min (w u) (w (insert c u))) := by
  have hsum_split (c : Fin n) (f : W n → Nat) :
      (∑ x : W n, f x) = (Finset.univ.filter (fun u : W n => c ∉ u)).sum (fun u => f u + f (insert c u)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : W n => c ∈ x) f, Nat.add_comm,
      Finset.sum_add_distrib]
    congr 1
    symm
    apply Finset.sum_nbij (fun u => insert c u)
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro u1 hu1 u2 hu2 h
      have h1 := Finset.erase_insert (Finset.mem_filter.mp hu1).2
      have h2 := Finset.erase_insert (Finset.mem_filter.mp hu2).2
      exact h1.symm.trans ((congrArg (fun s => s.erase c) h).trans h2)
    · intro x hx
      have hcx : c ∈ x := (Finset.mem_filter.mp hx).2
      exact ⟨x.erase c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase c x⟩,
        Finset.insert_erase hcx⟩
    · intro _ _; rfl
  constructor
  · intro hvalid c
    by_contra hle
    let lost : W n → Nat := fun x =>
      if c ∉ x then
        if w x ≤ w (insert c x) then w x else 0
      else
        if w (x.erase c) ≤ w x then 0 else w x
    have hcost : (∑ x : W n, lost x) =
        (Finset.univ.filter (fun u : W n => c ∉ u)).sum (fun u => min (w u) (w (insert c u))) := by
      rw [hsum_split c lost]
      apply Finset.sum_congr rfl
      intro u hu
      have hcu : c ∉ u := (Finset.mem_filter.mp hu).2
      have hcin : c ∈ insert c u := Finset.mem_insert_self _ _
      have her : (insert c u).erase c = u := Finset.erase_insert hcu
      dsimp only [lost]
      by_cases hcmp : w u ≤ w (insert c u)
      · simp [hcu, hcin, her, hcmp]
      · simp [hcu, hcin, her, hcmp, min_eq_right (le_of_not_ge hcmp)]
    have hlt : (∑ x : W n, lost x) < d + 1 := by rw [hcost]; omega
    have hk := (keeps0_iff_pairs n _).mp (hvalid lost hlt) c
    obtain ⟨u, hu, hcu, hiu⟩ := hk
    have h1 : lost u < w u := (Finset.mem_filter.mp hu).2
    have h2 : lost (insert c u) < w (insert c u) := (Finset.mem_filter.mp hiu).2
    have hcin : c ∈ insert c u := Finset.mem_insert_self _ _
    have her : (insert c u).erase c = u := Finset.erase_insert hcu
    dsimp only [lost] at h1 h2
    by_cases hcmp : w u ≤ w (insert c u)
    · simp [hcu, hcmp] at h1
    · simp [hcin, her, hcmp] at h2
  · intro hpairs lost hsum
    rw [keeps0_iff_pairs n]
    intro c
    by_contra hno
    push_neg at hno
    have hle : (Finset.univ.filter (fun u : W n => c ∉ u)).sum (fun u => min (w u) (w (insert c u))) ≤
        ∑ x : W n, lost x := by
      rw [hsum_split c lost]
      apply Finset.sum_le_sum
      intro u hu
      have hcu : c ∉ u := (Finset.mem_filter.mp hu).2
      by_cases h1 : lost u < w u
      · have hnot : insert c u ∉ Finset.univ.filter (fun x : W n => lost x < w x) :=
          hno u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hcu
        have h2 : ¬ lost (insert c u) < w (insert c u) := by simpa using hnot
        omega
      · omega
    have hgt := hpairs c
    omega

private lemma sum_over_W {n : Nat} (b : Fin n) (P : Nat)
    (row : Fin P ≃ {x : W n // b ∉ x}) (g : W n → Nat) :
    (∑ x : W n, g x) =
      ∑ j : Fin P, (g (row j).val + g (insert b (row j).val)) := by
  let lo := fun j : Fin P => (row j).val
  let hi := fun j : Fin P => insert b (lo j)
  have hsplit : (∑ x : W n, g x) =
      (Finset.univ.filter (fun x : W n => b ∉ x)).sum g +
      (Finset.univ.filter (fun x : W n => b ∈ x)).sum g := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : W n => b ∈ x) g]
    rw [Nat.add_comm]
  have hlo : (Finset.univ.filter (fun x : W n => b ∉ x)).sum g = ∑ j : Fin P, g (lo j) := by
    symm
    apply Finset.sum_nbij lo
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (row j).property⟩
    · intro j1 _ j2 _ h
      exact row.injective (Subtype.ext h)
    · intro x hx
      have hbx : b ∉ x := (Finset.mem_filter.mp hx).2
      exact ⟨row.symm ⟨x, hbx⟩, Finset.mem_univ _, by simp [lo]⟩
    · intro _ _; rfl
  have hhi : (Finset.univ.filter (fun x : W n => b ∈ x)).sum g = ∑ j : Fin P, g (hi j) := by
    symm
    apply Finset.sum_nbij hi
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro j1 _ j2 _ h
      have h1 : (insert b (lo j1)).erase b = lo j1 := Finset.erase_insert (row j1).property
      have h2 : (insert b (lo j2)).erase b = lo j2 := Finset.erase_insert (row j2).property
      exact row.injective (Subtype.ext (h1.symm.trans ((congrArg (fun s => s.erase b) h).trans h2)))
    · intro x hx
      have hbx : b ∈ x := (Finset.mem_filter.mp hx).2
      refine ⟨row.symm ⟨x.erase b, Finset.notMem_erase b x⟩, Finset.mem_univ _, ?_⟩
      simp [hi, lo, Finset.insert_erase hbx]
    · intro _ _; rfl
  rw [hsplit, hlo, hhi, Finset.sum_add_distrib]

private lemma after0_iff_card_le {n : Nat} (b : Fin n)
    (row : Fin (2 ^ (n - 1)) ≃ {x : W n // b ∉ x})
    (k : Nat) (a : Fin (2 ^ (n - 1)) → Nat) (Q : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)))
    (ha : ∀ j, a j ≤ k ∧ a j ≤ (Q j).card)
    (C : Fin (2 * k + 1) → Finset (Fin (2 ^ (n - 1))))
    (hfits : ∀ j : Fin (2 ^ (n - 1)),
      let I := Finset.univ.filter (fun i : Fin (2 * k + 1) => j ∈ C i)
      I ⊆ Q j ∧ I.card = a j)
    (i : Fin (2 * k + 1)) (d : Nat) :
    let lo := fun j : Fin (2 ^ (n - 1)) => (row j).val
    let hi := fun j : Fin (2 ^ (n - 1)) => insert b (lo j)
    let block := fun c : Finset (Fin (2 ^ (n - 1))) => c.image lo ∪ (Finset.univ \ c).image hi
    let M := ∑ j, a j
    valid0 n d (fun x => (Finset.univ.filter (fun h : Fin (2 * k + 1) => h ≠ i ∧ x ∈ block (C h))).card) ↔
      d ≤ M - (C i).card := by
  dsimp only
  let P := 2 ^ (n - 1)
  let K := 2 * k + 1
  let lo := fun j : Fin P => (row j).val
  let hi := fun j : Fin P => insert b (lo j)
  let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
  let M := ∑ j : Fin P, a j
  let w : W n → Nat := fun x => (Finset.univ.filter (fun h : Fin K => h ≠ i ∧ x ∈ block (C h))).card
  cases d with
  | zero =>
    constructor
    · intro _; exact Nat.zero_le _
    · intro _ lost hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ d0 =>
    rw [valid0_succ_iff_pairs n w d0]
    have hlo_inj : Function.Injective lo := fun j1 j2 h => row.injective (Subtype.ext h)
    have hhi_inj : Function.Injective hi := by
      intro j1 j2 h
      have h1 : (insert b (lo j1)).erase b = lo j1 := Finset.erase_insert (row j1).property
      have h2 : (insert b (lo j2)).erase b = lo j2 := Finset.erase_insert (row j2).property
      exact hlo_inj (h1.symm.trans ((congrArg (fun s => s.erase b) h).trans h2))
    have hlo_ne_hi (j1 j2 : Fin P) : lo j1 ≠ hi j2 := by
      intro h
      have h1 : b ∈ lo j1 := h ▸ Finset.mem_insert_self _ _
      exact (row j1).property h1
    have hlo_mem_block (c : Finset (Fin P)) (j : Fin P) : lo j ∈ block c ↔ j ∈ c := by
      simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j', hj', heq⟩ | ⟨j', _, heq⟩)
        · exact hlo_inj heq ▸ hj'
        · exact absurd heq.symm (hlo_ne_hi j j')
      · intro hj
        exact Or.inl ⟨j, hj, rfl⟩
    have hhi_mem_block (c : Finset (Fin P)) (j : Fin P) : hi j ∈ block c ↔ j ∉ c := by
      simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j', _, heq⟩ | ⟨j', hj', heq⟩)
        · exact absurd heq (hlo_ne_hi j' j)
        · exact hhi_inj heq ▸ hj'
      · intro hj
        exact Or.inr ⟨j, hj, rfl⟩
    have hw_lo (j : Fin P) : w (lo j) + (if j ∈ C i then 1 else 0) = a j := by
      let I := Finset.univ.filter (fun h : Fin K => j ∈ C h)
      have hIcard : I.card = a j := (hfits j).2
      have hset : Finset.univ.filter (fun h : Fin K => h ≠ i ∧ lo j ∈ block (C h)) = I.erase i := by
        ext h
        simp [I, hlo_mem_block, and_comm]
      change (Finset.univ.filter (fun h : Fin K => h ≠ i ∧ lo j ∈ block (C h))).card + _ = _
      rw [hset]
      by_cases hmem : j ∈ C i
      · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        have hce := Finset.card_erase_add_one hiI
        simp only [hmem, ↓reduceIte]
        omega
      · have hiI : i ∉ I := by simp [I, hmem]
        rw [Finset.erase_eq_of_notMem hiI]
        simp [hmem, hIcard]
    have hw_sum (j : Fin P) : w (lo j) + w (hi j) = 2 * k := by
      let S1 := Finset.univ.filter (fun h : Fin K => h ≠ i ∧ lo j ∈ block (C h))
      let S2 := Finset.univ.filter (fun h : Fin K => h ≠ i ∧ hi j ∈ block (C h))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        have a1 := (hlo_mem_block (C h) j).mp (Finset.mem_filter.mp h1).2.2
        have a2 := (hhi_mem_block (C h) j).mp (Finset.mem_filter.mp h2).2.2
        exact a2 a1
      have hunion : S1 ∪ S2 = Finset.univ.erase i := by
        ext h
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, hlo_mem_block, hhi_mem_block]
        tauto
      have hcard : S1.card + S2.card = (Finset.univ.erase i).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have herase : (Finset.univ.erase i).card = 2 * k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      exact hcard.trans herase
    have hw_lo_le_k (j : Fin P) : w (lo j) ≤ k := by
      have h1 := hw_lo j
      have h2 := (ha j).1
      omega
    have hw_lo_le_hi (j : Fin P) : w (lo j) ≤ w (hi j) := by
      have h1 := hw_lo_le_k j
      have h2 := hw_sum j
      omega
    have hsum_w_lo : (∑ j : Fin P, w (lo j)) = M - (C i).card := by
      have htot : (∑ j : Fin P, (w (lo j) + (if j ∈ C i then 1 else 0))) = ∑ j : Fin P, a j :=
        Finset.sum_congr rfl (fun j _ => hw_lo j)
      rw [Finset.sum_add_distrib] at htot
      have hci : (∑ j : Fin P, (if j ∈ C i then 1 else 0)) = (C i).card := by
        simp [Finset.sum_boole]
      rw [hci] at htot
      change (∑ j : Fin P, w (lo j)) = (∑ j : Fin P, a j) - (C i).card
      omega
    have hpair_b :
        (Finset.univ.filter (fun u : W n => b ∉ u)).sum (fun u => min (w u) (w (insert b u))) =
          M - (C i).card := by
      rw [← hsum_w_lo]
      symm
      apply Finset.sum_nbij lo
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (row j).property⟩
      · intro j1 _ j2 _ h; exact hlo_inj h
      · intro x hx
        exact ⟨row.symm ⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, by simp [lo]⟩
      · intro j _
        exact (min_eq_left (hw_lo_le_hi j)).symm
    constructor
    · intro hp
      have hb := hp b
      rw [hpair_b] at hb
      change d0 + 1 ≤ M - (C i).card
      omega
    · intro hle c
      change d0 + 1 ≤ M - (C i).card at hle
      have hd0_lt : d0 < M - (C i).card := by omega
      by_cases hcb : c = b
      · subst hcb; rw [hpair_b]; exact hd0_lt
      · let flipSet : Fin P → Finset (Fin n) := fun j =>
          if c ∈ lo j then (lo j).erase c else insert c (lo j)
        have hflip_not_b (j : Fin P) : b ∉ flipSet j := by
          dsimp only [flipSet]
          split
          · exact fun hb => (row j).property (Finset.mem_of_mem_erase hb)
          · simp [Ne.symm hcb]; exact (row j).property
        let τ : Fin P → Fin P := fun j => row.symm ⟨flipSet j, hflip_not_b j⟩
        have hlo_tau (j : Fin P) : lo (τ j) = flipSet j := by simp [lo, τ]
        have hinv (j : Fin P) : τ (τ j) = j := by
          apply hlo_inj
          rw [hlo_tau]
          dsimp only [flipSet]
          rw [hlo_tau]
          dsimp only [flipSet]
          by_cases hc : c ∈ lo j
          · simp [hc, Finset.notMem_erase, Finset.insert_erase hc]
          · simp [hc, Finset.erase_insert hc]
        have hswap (j : Fin P) : c ∈ lo (τ j) ↔ c ∉ lo j := by
          rw [hlo_tau]
          dsimp only [flipSet]
          by_cases hc : c ∈ lo j <;> simp [hc]
        have htau_ins (j : Fin P) (hnot : c ∉ lo j) :
            lo (τ j) = insert c (lo j) ∧ hi (τ j) = insert c (hi j) := by
          have h1 : lo (τ j) = insert c (lo j) := by simp [hlo_tau, flipSet, hnot]
          exact ⟨h1, by simp [hi, h1, Finset.insert_comm]⟩
        let J0 := Finset.univ.filter (fun j : Fin P => c ∉ lo j)
        let J1 := Finset.univ.filter (fun j : Fin P => c ∈ lo j)
        have hpair_c :
            (Finset.univ.filter (fun u : W n => c ∉ u)).sum (fun u => min (w u) (w (insert c u))) =
              ∑ j ∈ J0, (min (w (lo j)) (w (lo (τ j))) + min (w (hi j)) (w (hi (τ j)))) := by
          rw [Finset.sum_filter, sum_over_W b P row]
          have hconv : (∑ j : Fin P,
              ((if c ∉ lo j then min (w (lo j)) (w (insert c (lo j))) else 0) +
               (if c ∉ hi j then min (w (hi j)) (w (insert c (hi j))) else 0))) =
              ∑ j : Fin P, (if c ∉ lo j then
                min (w (lo j)) (w (lo (τ j))) + min (w (hi j)) (w (hi (τ j))) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            have hchi : c ∈ hi j ↔ c ∈ lo j := by simp [hi, hcb]
            by_cases hc : c ∈ lo j
            · simp [hc, hchi]
            · have ⟨h1, h2⟩ := htau_ins j hc
              simp [hc, hchi, h1, h2]
          exact hconv.trans (Finset.sum_filter (s := Finset.univ) (p := fun j : Fin P => c ∉ lo j) _).symm
        rw [hpair_c]
        have hstep : ∑ j ∈ J0, (w (lo j) + w (lo (τ j))) ≤
            ∑ j ∈ J0, (min (w (lo j)) (w (lo (τ j))) + min (w (hi j)) (w (hi (τ j)))) := by
          apply Finset.sum_le_sum
          intro j _
          have hx := hw_lo_le_k j
          have hy := hw_lo_le_k (τ j)
          have hsx := hw_sum j
          have hsy := hw_sum (τ j)
          omega
        have hJ1 : (∑ j ∈ J0, w (lo (τ j))) = ∑ j ∈ J1, w (lo j) := by
          apply Finset.sum_nbij τ
          · intro j hj
            have hnot : c ∉ lo j := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hswap j).mpr hnot⟩
          · intro j1 _ j2 _ h
            have := congrArg τ h; simpa [hinv] using this
          · intro j hj
            have hin : c ∈ lo j := (Finset.mem_filter.mp hj).2
            have hnot : c ∉ lo (τ j) := by
              intro h
              exact (hswap (τ j)).mp (by simpa [hinv] using hin) h
            exact ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, hinv j⟩
          · intro _ _; rfl
        have htot : (∑ j ∈ J0, (w (lo j) + w (lo (τ j)))) = M - (C i).card := by
          rw [Finset.sum_add_distrib, hJ1, ← hsum_w_lo]
          rw [Nat.add_comm]
          exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin P => c ∈ lo j) (fun j => w (lo j))
        omega

private def rdeg {P K : Nat} (J : Fin P → Finset (Fin K)) (i : Fin K) : Nat :=
  (Finset.univ.filter (fun j : Fin P => i ∈ J j)).card

private lemma sum_rdeg {P K : Nat} (J : Fin P → Finset (Fin K)) :
    (∑ i : Fin K, rdeg J i) = ∑ j : Fin P, (J j).card := by
  simp only [rdeg, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

private lemma augment_nodup {P K : Nat} (Q : Fin P → Finset (Fin K)) :
    ∀ (p : List (Fin P × Fin K)) (hp : p ≠ []) (J : Fin P → Finset (Fin K)),
      (∀ j, J j ⊆ Q j) →
      (p.map Prod.fst).Nodup →
      (p.map Prod.snd).Nodup →
      (∀ e ∈ p, e.2 ∈ Q e.1 ∧ e.2 ∉ J e.1) →
      (∀ r, (hr : r + 1 < p.length) → p[r].2 ∈ J p[r + 1].1) →
      ∃ J' : Fin P → Finset (Fin K),
        (∀ j, J' j ⊆ Q j) ∧
        (∀ j, (J' j).card = (J j).card + if j = (p.head hp).1 then 1 else 0) ∧
        (∀ i, rdeg J' i = rdeg J i + if i = (p.getLast hp).2 then 1 else 0) ∧
        (∀ j, j ∉ p.map Prod.fst → J' j = J j) ∧
        (∀ j i, i ∉ p.map Prod.snd → (i ∈ J' j ↔ i ∈ J j))
  | [], hp, _, _, _, _, _, _ => absurd rfl hp
  | [e], _, J, hsub, _, _, hfwd, _ => by
    have he := hfwd e (List.mem_singleton_self e)
    let J' : Fin P → Finset (Fin K) := fun j => if j = e.1 then insert e.2 (J j) else J j
    refine ⟨J', ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only [J']
      split
      · rename_i h; subst h; exact Finset.insert_subset he.1 (hsub _)
      · exact hsub j
    · intro j
      dsimp only [J']
      by_cases hj : j = e.1
      · subst hj; simp [Finset.card_insert_of_notMem he.2]
      · simp [hj]
    · intro i
      by_cases hi : i = e.2
      · subst hi
        have hfilt : Finset.univ.filter (fun j : Fin P => e.2 ∈ J' j) =
            insert e.1 (Finset.univ.filter (fun j : Fin P => e.2 ∈ J j)) := by
          ext j
          by_cases hj : j = e.1 <;> simp [J', hj]
        have hnot : e.1 ∉ Finset.univ.filter (fun j : Fin P => e.2 ∈ J j) := by
          simp [he.2]
        simp only [rdeg, hfilt, Finset.card_insert_of_notMem hnot, List.getLast_singleton, ↓reduceIte]
      · have hfilt : Finset.univ.filter (fun j : Fin P => i ∈ J' j) =
            Finset.univ.filter (fun j : Fin P => i ∈ J j) := by
          ext j
          by_cases hj : j = e.1 <;> simp [J', hj, hi]
        simp only [rdeg, hfilt, List.getLast_singleton, hi, ↓reduceIte, Nat.add_zero]
    · intro j hj
      have hne : j ≠ e.1 := by simpa using hj
      simp [J', hne]
    · intro j i hi
      have hne : i ≠ e.2 := by simpa using hi
      by_cases hj : j = e.1 <;> simp [J', hj, hne]
  | e0 :: e1 :: rest, hp, J, hsub, hL, hR, hfwd, hbwd => by
    let p' := e1 :: rest
    have hp' : p' ≠ [] := List.cons_ne_nil _ _
    have hLcons : e0.1 ∉ p'.map Prod.fst ∧ (p'.map Prod.fst).Nodup := List.nodup_cons.mp hL
    have hRcons : e0.2 ∉ p'.map Prod.snd ∧ (p'.map Prod.snd).Nodup := List.nodup_cons.mp hR
    have he0_not_L : e0.1 ∉ p'.map Prod.fst := hLcons.1
    have he0_not_R : e0.2 ∉ p'.map Prod.snd := hRcons.1
    have hL' : (p'.map Prod.fst).Nodup := hLcons.2
    have hR' : (p'.map Prod.snd).Nodup := hRcons.2
    have hne_01 : e0.1 ≠ e1.1 := fun h => he0_not_L (by simp [p', h])
    have hlast_eq : (e0 :: p').getLast hp = p'.getLast hp' := List.getLast_cons hp'
    have hne_last : e0.2 ≠ (p'.getLast hp').2 := by
      intro h
      apply he0_not_R
      rw [h]
      exact List.mem_map.mpr ⟨p'.getLast hp', List.getLast_mem hp', rfl⟩
    have he0_fwd := hfwd e0 (List.mem_cons_self ..)
    have hfwd' : ∀ e ∈ p', e.2 ∈ Q e.1 ∧ e.2 ∉ J e.1 :=
      fun e he => hfwd e (List.mem_cons_of_mem e0 he)
    have hbwd0 : e0.2 ∈ J e1.1 := by
      have := hbwd 0 (by simp)
      simpa using this
    have hbwd' : ∀ r, (hr : r + 1 < p'.length) → p'[r].2 ∈ J p'[r + 1].1 := by
      intro r hr
      have := hbwd (r + 1) (by simp [p'] at hr ⊢; omega)
      simpa [p'] using this
    obtain ⟨J1, h1sub, h1card, h1deg, h1outL, h1outR⟩ :=
      augment_nodup Q p' hp' J hsub hL' hR' hfwd' hbwd'
    have hJ1_e0 : J1 e0.1 = J e0.1 := h1outL e0.1 he0_not_L
    have he0_not_J1 : e0.2 ∉ J1 e0.1 := by rw [hJ1_e0]; exact he0_fwd.2
    have he0_in_J1_e1 : e0.2 ∈ J1 e1.1 := (h1outR e1.1 e0.2 he0_not_R).mpr hbwd0
    let J' : Fin P → Finset (Fin K) := fun j =>
      if j = e0.1 then insert e0.2 (J1 j)
      else if j = e1.1 then (J1 j).erase e0.2
      else J1 j
    refine ⟨J', ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only [J']
      split
      · rename_i h; subst h; exact Finset.insert_subset he0_fwd.1 (h1sub _)
      · split
        · exact (Finset.erase_subset _ _).trans (h1sub j)
        · exact h1sub j
    · intro j
      dsimp only [J', List.head_cons]
      by_cases h0 : j = e0.1
      · subst h0
        have hc1 := h1card e0.1
        simp only [p', List.head_cons, hne_01, ↓reduceIte, Nat.add_zero] at hc1
        simp [Finset.card_insert_of_notMem he0_not_J1, hc1]
      · by_cases h1 : j = e1.1
        · subst h1
          have hc1 := h1card e1.1
          simp only [p', List.head_cons, ↓reduceIte] at hc1
          have hce := Finset.card_erase_add_one he0_in_J1_e1
          simp only [h0, ↓reduceIte, Nat.add_zero]
          omega
        · have hc1 := h1card j
          simp only [p', List.head_cons, h1, ↓reduceIte, Nat.add_zero] at hc1
          simp [h0, h1, hc1]
    · intro i
      rw [hlast_eq]
      by_cases hi : i = e0.2
      · subst hi
        let S1 := Finset.univ.filter (fun j : Fin P => e0.2 ∈ J1 j)
        have hfilt : Finset.univ.filter (fun j : Fin P => e0.2 ∈ J' j) =
            insert e0.1 (S1.erase e1.1) := by
          ext j
          by_cases h0 : j = e0.1
          · subst h0; simp [J', hne_01]
          · by_cases h1 : j = e1.1
            · subst h1; simp [J', h0, S1]
            · simp [J', h0, h1, S1]
        have he1S1 : e1.1 ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0_in_J1_e1⟩
        have he0notS1 : e0.1 ∉ S1.erase e1.1 := by
          simp [S1, he0_not_J1]
        have hce := Finset.card_erase_add_one he1S1
        have hd1 := h1deg e0.2
        simp only [hne_last, ↓reduceIte, Nat.add_zero] at hd1 ⊢
        change (Finset.univ.filter (fun j : Fin P => e0.2 ∈ J' j)).card = rdeg J e0.2
        rw [hfilt, Finset.card_insert_of_notMem he0notS1, hce]
        exact hd1
      · have hfilt : Finset.univ.filter (fun j : Fin P => i ∈ J' j) =
            Finset.univ.filter (fun j : Fin P => i ∈ J1 j) := by
          ext j
          by_cases h0 : j = e0.1
          · subst h0; simp [J', hi]
          · by_cases h1 : j = e1.1
            · subst h1; simp [J', h0, hi]
            · simp [J', h0, h1]
        change (Finset.univ.filter (fun j : Fin P => i ∈ J' j)).card = _
        rw [hfilt]
        exact h1deg i
    · intro j hj
      have h0 : j ≠ e0.1 := fun h => hj (h ▸ List.mem_cons_self ..)
      have hnot' : j ∉ p'.map Prod.fst := fun h => hj (List.mem_cons_of_mem e0.1 h)
      have h1 : j ≠ e1.1 := fun h => hnot' (h ▸ List.mem_cons_self ..)
      simp [J', h0, h1, h1outL j hnot']
    · intro j i hi
      have h0 : i ≠ e0.2 := fun h => hi (h ▸ List.mem_cons_self ..)
      have hnot' : i ∉ p'.map Prod.snd := fun h => hi (List.mem_cons_of_mem e0.2 h)
      by_cases hj0 : j = e0.1
      · subst hj0; simp [J', h0, h1outR _ i hnot']
      · by_cases hj1 : j = e1.1
        · subst hj1; simp [J', hj0, h0, h1outR _ i hnot']
        · simp [J', hj0, hj1, h1outR j i hnot']

private def AltPath {P K : Nat} (a : Fin P → Nat) (Q : Fin P → Finset (Fin K))
    (J : Fin P → Finset (Fin K)) (p : List (Fin P × Fin K)) : Prop :=
  ∃ hp : p ≠ [],
    (J (p.head hp).1).card < a (p.head hp).1 ∧
    (∀ e ∈ p, e.2 ∈ Q e.1 ∧ e.2 ∉ J e.1) ∧
    (∀ r, (hr : r + 1 < p.length) → p[r].2 ∈ J p[r + 1].1)

private lemma exists_simple_alt_path {P K : Nat} (a : Fin P → Nat) (Q : Fin P → Finset (Fin K))
    (J : Fin P → Finset (Fin K)) (iEnd : Fin K)
    (hex : ∃ p : List (Fin P × Fin K), ∃ hp : p ≠ [], AltPath a Q J p ∧ (p.getLast hp).2 = iEnd) :
    ∃ p : List (Fin P × Fin K), ∃ hp : p ≠ [],
      AltPath a Q J p ∧ (p.getLast hp).2 = iEnd ∧
      (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup := by
  let Pred : Nat → Prop := fun m =>
    ∃ p : List (Fin P × Fin K), p.length = m ∧ ∃ hp : p ≠ [], AltPath a Q J p ∧ (p.getLast hp).2 = iEnd
  have hExM : ∃ m, Pred m := by
    obtain ⟨p, hp, hA, hE⟩ := hex
    exact ⟨p.length, p, rfl, hp, hA, hE⟩
  obtain ⟨p, hlen, hp, ⟨_, hhead, hfwd, hbwd⟩, hlast⟩ := Nat.find_spec hExM
  have hmin : ∀ p' : List (Fin P × Fin K), ∀ hp' : p' ≠ [],
      AltPath a Q J p' → (p'.getLast hp').2 = iEnd → p.length ≤ p'.length := by
    intro p' hp' hA' hE'
    rw [hlen]
    exact Nat.find_min' hExM ⟨p', rfl, hp', hA', hE'⟩
  have hnodupL : (p.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hcontra : ∀ (r s : Nat) (hrp : r < p.length) (hsp : s < p.length),
        r < s → p[r].1 = p[s].1 → False := by
      intro r s hrp hsp hlt hpeq
      let p' := p.take r ++ p.drop s
      have hlen_p' : p'.length = r + (p.length - s) := by simp [p', Nat.le_of_lt hrp]
      have hdrop_ne : p.drop s ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      have hp' : p' ≠ [] := by simp [p', hdrop_ne]
      have hget_lt : ∀ t, (ht : t < r) → p'[t]'(by omega) = p[t]'(by omega) := by
        intro t ht
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hget_ge : ∀ t, (ht1 : r ≤ t) → (ht2 : t < p'.length) →
          p'[t]'ht2 = p[s + (t - r)]'(by omega) := by
        intro t ht1 ht2
        rw [List.getElem_append_right (by simp; omega)]
        have htr : (p.take r).length = r := by simp [Nat.le_of_lt hrp]
        simp [htr]
      have hhead' : (p'.head hp').1 = (p.head hp).1 := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        by_cases hr0 : r = 0
        · subst hr0
          have := hget_ge 0 (Nat.le_refl 0) (by omega)
          simpa [hpeq] using congrArg Prod.fst this
        · have := hget_lt 0 (by omega)
          simpa using congrArg Prod.fst this
      have hlast' : p'.getLast hp' = p.getLast hp := by
        rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
      have hfwd' : ∀ e ∈ p', e.2 ∈ Q e.1 ∧ e.2 ∉ J e.1 := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hfwd e (List.mem_of_mem_take h1)
        · exact hfwd e (List.mem_of_mem_drop h2)
      have hbwd' : ∀ t, (ht : t + 1 < p'.length) → p'[t].2 ∈ J p'[t + 1].1 := by
        intro t ht
        by_cases h1 : t + 1 < r
        · rw [hget_lt t (by omega), hget_lt (t + 1) h1]
          exact hbwd t (by omega)
        · by_cases h2 : t + 1 = r
          · rw [hget_lt t (by omega), hget_ge (t + 1) (by omega) ht]
            have hidx : s + (t + 1 - r) = s := by omega
            have hb0 : p[t].2 ∈ J p[t + 1].1 := hbwd t (by omega)
            have hpr : p[t + 1]'(by omega) = p[r]'hrp := by congr 1
            simp only [hidx, ← hpeq]
            simpa [hpr] using hb0
          · rw [hget_ge t (by omega) (by omega), hget_ge (t + 1) (by omega) ht]
            have hidx : s + (t + 1 - r) = (s + (t - r)) + 1 := by omega
            have hb0 := hbwd (s + (t - r)) (by omega)
            have hp2 : p[s + (t + 1 - r)]'(by omega) = p[(s + (t - r)) + 1]'(by omega) := by congr 1
            simpa [hp2] using hb0
      have hle := hmin p' hp' ⟨hp', hhead' ▸ hhead, hfwd', hbwd'⟩ (by rw [hlast']; exact hlast)
      omega
    intro ⟨r, hr⟩ ⟨s, hs⟩ heq
    have hrp : r < p.length := by simpa using hr
    have hsp : s < p.length := by simpa using hs
    have hpeq : p[r].1 = p[s].1 := by simpa using heq
    by_contra hne
    have hne' : r ≠ s := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcontra r s hrp hsp hlt hpeq
    · exact hcontra s r hsp hrp hgt hpeq.symm
  have hnodupR : (p.map Prod.snd).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hcontra : ∀ (r s : Nat) (hrp : r < p.length) (hsp : s < p.length),
        r < s → p[r].2 = p[s].2 → False := by
      intro r s hrp hsp hlt hpeq
      let p' := p.take (r + 1) ++ p.drop (s + 1)
      have hlen_p' : p'.length = (r + 1) + (p.length - (s + 1)) := by
        simp [p', Nat.succ_le_of_lt hrp]
      have htake_ne : p.take (r + 1) ≠ [] := by simp [hp]
      have hp' : p' ≠ [] := by simp [p', htake_ne]
      have hget_lt : ∀ t, (ht : t < r + 1) → p'[t]'(by omega) = p[t]'(by omega) := by
        intro t ht
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hget_ge : ∀ t, (ht1 : r + 1 ≤ t) → (ht2 : t < p'.length) →
          p'[t]'ht2 = p[(s + 1) + (t - (r + 1))]'(by omega) := by
        intro t ht1 ht2
        rw [List.getElem_append_right (by simp; omega)]
        have htr : (p.take (r + 1)).length = r + 1 := by simp [Nat.succ_le_of_lt hrp]
        simp [htr]
      have hhead' : p'.head hp' = p.head hp := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        exact hget_lt 0 (Nat.zero_lt_succ r)
      have hlast' : (p'.getLast hp').2 = (p.getLast hp).2 := by
        by_cases hdrop : p.drop (s + 1) = []
        · have hs_end : s + 1 = p.length := by
            have := List.drop_eq_nil_iff.mp hdrop
            omega
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hidx1 : p'.length - 1 = r := by omega
          have hidx2 : p.length - 1 = s := by omega
          have hg := hget_lt r (Nat.lt_succ_self r)
          simpa [hidx1, hidx2, hpeq] using congrArg Prod.snd hg
        · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop]
      have hfwd' : ∀ e ∈ p', e.2 ∈ Q e.1 ∧ e.2 ∉ J e.1 := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hfwd e (List.mem_of_mem_take h1)
        · exact hfwd e (List.mem_of_mem_drop h2)
      have hbwd' : ∀ t, (ht : t + 1 < p'.length) → p'[t].2 ∈ J p'[t + 1].1 := by
        intro t ht
        by_cases h1 : t + 1 < r + 1
        · rw [hget_lt t (by omega), hget_lt (t + 1) h1]
          exact hbwd t (by omega)
        · by_cases h2 : t = r
          · rw [hget_lt t (by omega), hget_ge (t + 1) (by omega) ht]
            subst h2
            have hidx : (s + 1) + (t + 1 - (t + 1)) = s + 1 := by omega
            have hp2 : p[(s + 1) + (t + 1 - (t + 1))]'(by omega) = p[s + 1]'(by omega) := by congr 1
            rw [hpeq, hp2]
            exact hbwd s (by omega)
          · rw [hget_ge t (by omega) (by omega), hget_ge (t + 1) (by omega) ht]
            have hidx : (s + 1) + (t + 1 - (r + 1)) = ((s + 1) + (t - (r + 1))) + 1 := by omega
            have hp2 : p[(s + 1) + (t + 1 - (r + 1))]'(by omega) = p[((s + 1) + (t - (r + 1))) + 1]'(by omega) := by congr 1
            rw [hp2]
            exact hbwd ((s + 1) + (t - (r + 1))) (by omega)
      have hle := hmin p' hp' ⟨hp', hhead' ▸ hhead, hfwd', hbwd'⟩ (by rw [hlast']; exact hlast)
      omega
    intro ⟨r, hr⟩ ⟨s, hs⟩ heq
    have hrp : r < p.length := by simpa using hr
    have hsp : s < p.length := by simpa using hs
    have hpeq : p[r].2 = p[s].2 := by simpa using heq
    by_contra hne
    have hne' : r ≠ s := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcontra r s hrp hsp hlt hpeq
    · exact hcontra s r hsp hrp hgt hpeq.symm
  exact ⟨p, hp, ⟨hp, hhead, hfwd, hbwd⟩, hlast, hnodupL, hnodupR⟩

private lemma max_sub_cut {P K : Nat} (a : Fin P → Nat) (Q : Fin P → Finset (Fin K))
    (cap : Fin K → Nat) :
    ∃ (J : Fin P → Finset (Fin K)) (V : Finset (Fin K)),
      (∀ j, J j ⊆ Q j) ∧ (∀ j, (J j).card ≤ a j) ∧ (∀ i, rdeg J i ≤ cap i) ∧
      (∑ j : Fin P, (a j - (Q j \ V).card)) =
        ((∑ j : Fin P, a j) - (∑ j : Fin P, (J j).card)) + V.sum cap := by
  let Valid : (Fin P → Finset (Fin K)) → Prop := fun J =>
    (∀ j, J j ⊆ Q j) ∧ (∀ j, (J j).card ≤ a j) ∧ (∀ i, rdeg J i ≤ cap i)
  let Svalid := Finset.univ.filter Valid
  have hempty : (fun _ : Fin P => (∅ : Finset (Fin K))) ∈ Svalid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro j; exact Finset.empty_subset _
    · intro j; simp
    · intro i; simp [rdeg]
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image Svalid (fun J => ∑ j : Fin P, (J j).card) ⟨_, hempty⟩
  obtain ⟨hJsub, hJcard, hJdeg⟩ := (Finset.mem_filter.mp hJmem).2
  let ReachR : Fin K → Prop := fun i =>
    ∃ p : List (Fin P × Fin K), ∃ hp : p ≠ [], AltPath a Q J p ∧ (p.getLast hp).2 = i
  let ReachL : Fin P → Prop := fun j => (J j).card < a j ∨ ∃ i : Fin K, ReachR i ∧ i ∈ J j
  let V : Finset (Fin K) := Finset.univ.filter ReachR
  let L : Finset (Fin P) := Finset.univ.filter ReachL
  have hR_tight (i : Fin K) (hi : i ∈ V) : rdeg J i = cap i := by
    have hRi : ReachR i := (Finset.mem_filter.mp hi).2
    have hle := hJdeg i
    by_contra hne
    have hlt : rdeg J i < cap i := by omega
    obtain ⟨p, hp, ⟨_, hhead, hfwd, hbwd⟩, hlast, hnodL, hnodR⟩ :=
      exists_simple_alt_path a Q J i hRi
    obtain ⟨J', hsub', hcard', hdeg', _, _⟩ := augment_nodup Q p hp J hJsub hnodL hnodR hfwd hbwd
    have hvalid' : J' ∈ Svalid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub', ?_, ?_⟩
      · intro j
        rw [hcard' j]
        by_cases hj : j = (p.head hp).1
        · subst hj; simp; omega
        · simp [hj, hJcard j]
      · intro i'
        rw [hdeg' i']
        by_cases hi' : i' = (p.getLast hp).2
        · rw [hi', hlast]; simp; omega
        · simp [hi', hJdeg i']
    have hsum' : (∑ j : Fin P, (J' j).card) = (∑ j : Fin P, (J j).card) + 1 := by
      calc (∑ j : Fin P, (J' j).card)
          = ∑ j : Fin P, ((J j).card + if j = (p.head hp).1 then 1 else 0) :=
              Finset.sum_congr rfl (fun j _ => hcard' j)
        _ = (∑ j : Fin P, (J j).card) + ∑ j : Fin P, (if j = (p.head hp).1 then 1 else 0) :=
              Finset.sum_add_distrib
        _ = (∑ j : Fin P, (J j).card) + 1 := by simp
    have hlemax := hJmax J' hvalid'
    omega
  have hfwd_closed (j : Fin P) (hj : j ∈ L) (i : Fin K) (hiQ : i ∈ Q j) (hiJ : i ∉ J j) :
      i ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hj).2 with hlt | ⟨i0, ⟨p0, hp0, ⟨_, hhead0, hfwd0, hbwd0⟩, hlast0⟩, hi0J⟩
    · refine ⟨[(j, i)], List.cons_ne_nil _ _, ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, rfl⟩
      · simpa using hlt
      · intro e he; simp at he; subst he; exact ⟨hiQ, hiJ⟩
      · intro r hr; simp at hr
    · let p := p0 ++ [(j, i)]
      have hp : p ≠ [] := by simp [p]
      refine ⟨p, hp, ⟨hp, ?_, ?_, ?_⟩, ?_⟩
      · have : p.head hp = p0.head hp0 := List.head_append_of_ne_nil hp0
        rw [this]; exact hhead0
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hfwd0 e h1
        · simp at h2; subst h2; exact ⟨hiQ, hiJ⟩
      · intro r hr
        have hlenp : p.length = p0.length + 1 := by simp [p]
        by_cases h1 : r + 1 < p0.length
        · have g1 : p[r]'(by omega) = p0[r]'(by omega) := List.getElem_append_left (by omega)
          have g2 : p[r + 1]'hr = p0[r + 1]'h1 := List.getElem_append_left h1
          rw [g1, g2]; exact hbwd0 r h1
        · have hr_eq : r + 1 = p0.length := by omega
          have g1 : p[r]'(by omega) = p0[r]'(by omega) := List.getElem_append_left (by omega)
          have g2 : p[r + 1]'hr = (j, i) := by
            rw [List.getElem_append_right (by omega)]
            simp [hr_eq]
          rw [g1, g2]
          have hlast_idx : p0[r]'(by omega) = p0.getLast hp0 := by
            rw [List.getLast_eq_getElem]
            congr 1; omega
          rw [hlast_idx, hlast0]
          exact hi0J
      · simp [p]
  have hbwd_closed (j : Fin P) (i : Fin K) (hi : i ∈ V) (hij : i ∈ J j) : j ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, (Finset.mem_filter.mp hi).2, hij⟩⟩
  have hQ_sdiff_eq (j : Fin P) (hj : j ∈ L) : Q j \ V = J j \ V := by
    ext i
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hiQ, hiV⟩
      refine ⟨?_, hiV⟩
      by_contra hiJ
      exact hiV (hfwd_closed j hj i hiQ hiJ)
    · rintro ⟨hiJ, hiV⟩
      exact ⟨hJsub j hiJ, hiV⟩
  have hnotL_props (j : Fin P) (hj : j ∉ L) : (J j).card = a j ∧ Disjoint (J j) V := by
    have hnotR : ¬ ReachL j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine ⟨?_, ?_⟩
    · have hle := hJcard j
      have hnotlt : ¬ (J j).card < a j := fun h => hnotR (Or.inl h)
      omega
    · rw [Finset.disjoint_left]
      intro i hiJ hiV
      exact hj (hbwd_closed j i hiV hiJ)
  have hterm (j : Fin P) :
      a j - (Q j \ V).card = (a j - (J j).card) + (J j ∩ V).card := by
    by_cases hj : j ∈ L
    · rw [hQ_sdiff_eq j hj]
      have hpart : (J j ∩ V).card + (J j \ V).card = (J j).card := by
        rw [Nat.add_comm]
        exact Finset.card_sdiff_add_card_inter (J j) V
      have hle := hJcard j
      omega
    · obtain ⟨heq, hdisj⟩ := hnotL_props j hj
      have hinter : J j ∩ V = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      have hsub : J j ⊆ Q j \ V := by
        intro i hiJ
        exact Finset.mem_sdiff.mpr ⟨hJsub j hiJ, Finset.disjoint_left.mp hdisj hiJ⟩
      have hle : a j ≤ (Q j \ V).card := heq ▸ Finset.card_le_card hsub
      rw [hinter, Finset.card_empty, heq]
      omega
  have hsum_inter : (∑ j : Fin P, (J j ∩ V).card) = V.sum cap := by
    calc (∑ j : Fin P, (J j ∩ V).card)
        = ∑ j : Fin P, ∑ i ∈ V, (if i ∈ J j then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.card_filter]
            congr 1; ext i; simp [and_comm]
      _ = ∑ i ∈ V, ∑ j : Fin P, (if i ∈ J j then 1 else 0) := Finset.sum_comm
      _ = ∑ i ∈ V, rdeg J i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [rdeg, Finset.card_filter]
      _ = V.sum cap := Finset.sum_congr rfl (fun i hi => hR_tight i hi)
  have hsum_diff : (∑ j : Fin P, (a j - (J j).card)) =
      (∑ j : Fin P, a j) - (∑ j : Fin P, (J j).card) := by
    have h1 : (∑ j : Fin P, ((a j - (J j).card) + (J j).card)) = ∑ j : Fin P, a j :=
      Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hJcard j))
    rw [Finset.sum_add_distrib] at h1
    omega
  refine ⟨J, V, hJsub, hJcard, hJdeg, ?_⟩
  calc (∑ j : Fin P, (a j - (Q j \ V).card))
      = ∑ j : Fin P, ((a j - (J j).card) + (J j ∩ V).card) :=
          Finset.sum_congr rfl (fun j _ => hterm j)
    _ = (∑ j : Fin P, (a j - (J j).card)) + (∑ j : Fin P, (J j ∩ V).card) :=
          Finset.sum_add_distrib
    _ = ((∑ j : Fin P, a j) - (∑ j : Fin P, (J j).card)) + V.sum cap := by
          rw [hsum_diff, hsum_inter]

private lemma cycle_assign {P K : Nat} (hK : 0 < K)
    (a : Fin P → Nat) (ha : ∀ j, a j ≤ K) :
    let M := ∑ j : Fin P, a j
    ∃ C : Fin K → Finset (Fin P),
      (∀ j : Fin P, (Finset.univ.filter (fun i : Fin K => j ∈ C i)).card = a j) ∧
      (∀ i : Fin K, (C i).card ≤ (M + K - 1) / K) := by
  dsimp only
  let M := ∑ j : Fin P, a j
  let pref : Fin P → Nat := fun j => ∑ j' ∈ Finset.univ.filter (fun j' : Fin P => j'.val < j.val), a j'
  have hpref_mono : ∀ j1 j2 : Fin P, j1.val < j2.val → pref j1 + a j1 ≤ pref j2 := by
    intro j1 j2 hlt
    have hsub : insert j1 (Finset.univ.filter (fun j' : Fin P => j'.val < j1.val)) ⊆
        Finset.univ.filter (fun j' : Fin P => j'.val < j2.val) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | h
      · exact hlt
      · omega
    have hnot : j1 ∉ Finset.univ.filter (fun j' : Fin P => j'.val < j1.val) := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := a) hsub
    rw [Finset.sum_insert hnot] at hsum
    change pref j1 + a j1 ≤ pref j2
    dsimp only [pref]
    omega
  have hpref_end : ∀ j : Fin P, pref j + a j ≤ M := by
    intro j
    have hnot : j ∉ Finset.univ.filter (fun j' : Fin P => j'.val < j.val) := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := a)
      (Finset.subset_univ (insert j (Finset.univ.filter (fun j' : Fin P => j'.val < j.val))))
    rw [Finset.sum_insert hnot] at hsum
    dsimp only [pref, M]
    omega
  let C : Fin K → Finset (Fin P) := fun i =>
    Finset.univ.filter (fun j : Fin P => ∃ t < a j, (pref j + t) % K = i.val)
  refine ⟨C, ?_, ?_⟩
  · intro j
    let f : Fin (a j) → Fin K := fun t => ⟨(pref j + t.val) % K, Nat.mod_lt _ hK⟩
    have hf_inj : Function.Injective f := by
      intro t1 t2 heq
      have hmod : (pref j + t1.val) % K = (pref j + t2.val) % K := congrArg Fin.val heq
      apply Fin.ext
      have ht1 : t1.val < K := Nat.lt_of_lt_of_le t1.isLt (ha j)
      have ht2 : t2.val < K := Nat.lt_of_lt_of_le t2.isLt (ha j)
      have hq1 := Nat.div_add_mod (pref j + t1.val) K
      have hq2 := Nat.div_add_mod (pref j + t2.val) K
      by_contra hne
      have hdiff : K ∣ (if t1.val ≤ t2.val then t2.val - t1.val else t1.val - t2.val) := by
        by_cases hle : t1.val ≤ t2.val
        · simp only [hle, ↓reduceIte]
          have hqle : (pref j + t1.val) / K ≤ (pref j + t2.val) / K :=
            Nat.div_le_div_right (by omega)
          have hd : K * ((pref j + t2.val) / K - (pref j + t1.val) / K) = t2.val - t1.val := by
            rw [Nat.mul_sub]
            omega
          exact ⟨(pref j + t2.val) / K - (pref j + t1.val) / K, hd.symm⟩
        · simp only [hle, ↓reduceIte]
          have hqle : (pref j + t2.val) / K ≤ (pref j + t1.val) / K :=
            Nat.div_le_div_right (by omega)
          have hd : K * ((pref j + t1.val) / K - (pref j + t2.val) / K) = t1.val - t2.val := by
            rw [Nat.mul_sub]
            omega
          exact ⟨(pref j + t1.val) / K - (pref j + t2.val) / K, hd.symm⟩
      by_cases hle : t1.val ≤ t2.val
      · simp only [hle, ↓reduceIte] at hdiff
        have hpos : 0 < t2.val - t1.val := by omega
        have hleK := Nat.le_of_dvd hpos hdiff
        omega
      · simp only [hle, ↓reduceIte] at hdiff
        have hpos : 0 < t1.val - t2.val := by omega
        have hleK := Nat.le_of_dvd hpos hdiff
        omega
    have himg : Finset.univ.filter (fun i : Fin K => j ∈ C i) = Finset.univ.image f := by
      ext i
      simp only [C, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, hmod⟩
        exact ⟨⟨t, ht⟩, Fin.ext hmod⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t.val, t.isLt, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  · intro i
    let g : Fin P → Nat := fun j =>
      if h : ∃ t < a j, (pref j + t) % K = i.val then (pref j + h.choose) / K else 0
    have hmaps : Set.MapsTo g (C i) (Finset.range ((M + K - 1) / K)) := by
      intro j hj
      have hex : ∃ t < a j, (pref j + t) % K = i.val := (Finset.mem_filter.mp hj).2
      have hspec := hex.choose_spec
      have hm_lt : pref j + hex.choose < M := Nat.lt_of_lt_of_le (by omega) (hpref_end j)
      have hdiv_lt : (pref j + hex.choose) / K < (M + K - 1) / K := by
        have h1 : (pref j + hex.choose + K) / K = (pref j + hex.choose) / K + 1 :=
          Nat.add_div_right _ hK
        have h2 : (pref j + hex.choose + K) / K ≤ (M + K - 1) / K :=
          Nat.div_le_div_right (by omega)
        omega
      simp only [Finset.mem_coe, Finset.mem_range, g]
      rw [dif_pos hex]
      exact hdiv_lt
    have hinj : Set.InjOn g (C i) := by
      intro j1 hj1 j2 hj2 heq
      have hex1 : ∃ t < a j1, (pref j1 + t) % K = i.val := (Finset.mem_filter.mp hj1).2
      have hex2 : ∃ t < a j2, (pref j2 + t) % K = i.val := (Finset.mem_filter.mp hj2).2
      dsimp only [g] at heq
      rw [dif_pos hex1, dif_pos hex2] at heq
      have h1 := hex1.choose_spec
      have h2 := hex2.choose_spec
      have hm_eq : pref j1 + hex1.choose = pref j2 + hex2.choose := by
        have hd1 := Nat.div_add_mod (pref j1 + hex1.choose) K
        have hd2 := Nat.div_add_mod (pref j2 + hex2.choose) K
        rw [heq, h1.2] at hd1
        rw [h2.2] at hd2
        omega
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hpref_mono j1 j2 hlt; omega
      · have := hpref_mono j2 j1 hgt; omega
    calc (C i).card
        ≤ (Finset.range ((M + K - 1) / K)).card := Finset.card_le_card_of_injOn g hmaps hinj
      _ = (M + K - 1) / K := Finset.card_range _

private lemma main_core (n : Nat) (b : Fin n)
    (row : Fin (2 ^ (n - 1)) ≃ {x : W n // b ∉ x})
    (k : Nat) (a : Fin (2 ^ (n - 1)) → Nat) (Q : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)))
    (ha : ∀ j, a j ≤ k ∧ a j ≤ (Q j).card) :
    let P := 2 ^ (n - 1)
    let lo := fun j : Fin P => (row j).val
    let hi := fun j : Fin P => insert b (lo j)
    let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
    let K := 2 * k + 1
    let M := ∑ j, a j
    let fits := fun C : Fin K → Finset (Fin P) =>
      ∀ j : Fin P, let I := Finset.univ.filter (fun i : Fin K => j ∈ C i)
                   I ⊆ Q j ∧ I.card = a j
    let after := fun (C : Fin K → Finset (Fin P)) (i : Fin K) (d : Nat) =>
      valid0 n d (fun x => (Finset.univ.filter (fun h : Fin K => h ≠ i ∧ x ∈ block (C h))).card)
    (∀ (D : Fin K → Nat) (E : Nat),
      let base := ∑ i, (D i - M)
      ((∃ (C : Fin K → Finset (Fin P)) (q : Fin K → Nat),
        fits C ∧ (∑ i, q i) ≤ E ∧ ∀ i, after C i (D i - q i)) ↔
        ∀ V : Finset (Fin K),
          base + (∑ j, (a j - ((Q j) \ V).card)) ≤ E + V.sum (fun i => M - D i))) ∧
    ((∀ j, Q j = Finset.univ) → ∀ d : Nat,
      (∃ C : Fin K → Finset (Fin P), fits C ∧ ∀ i, after C i d) ↔
        d + (M + K - 1) / K ≤ M) := by
  dsimp only
  let P := 2 ^ (n - 1)
  let K := 2 * k + 1
  let M := ∑ j : Fin P, a j
  have hafter := fun C hC i d => after0_iff_card_le b row k a Q ha C hC i d
  have hsum_C : ∀ (C : Fin K → Finset (Fin P)),
      (∀ j : Fin P, (Finset.univ.filter (fun i : Fin K => j ∈ C i)).card = a j) →
      (∑ i : Fin K, (C i).card) = M := by
    intro C hC
    calc (∑ i : Fin K, (C i).card)
        = ∑ i : Fin K, ∑ j : Fin P, (if j ∈ C i then 1 else 0) := by
            apply Finset.sum_congr rfl; intro i _; simp [Finset.sum_boole]
      _ = ∑ j : Fin P, ∑ i : Fin K, (if j ∈ C i then 1 else 0) := Finset.sum_comm
      _ = ∑ j : Fin P, (Finset.univ.filter (fun i : Fin K => j ∈ C i)).card := by
            apply Finset.sum_congr rfl; intro j _; rw [Finset.card_filter]
      _ = M := Finset.sum_congr rfl (fun j _ => hC j)
  have hC_le_M : ∀ (C : Fin K → Finset (Fin P)),
      (∀ j : Fin P, (Finset.univ.filter (fun i : Fin K => j ∈ C i)).card = a j) →
      ∀ i : Fin K, (C i).card ≤ M := by
    intro C hC i
    rw [← hsum_C C hC]
    exact Finset.single_le_sum (f := fun h : Fin K => (C h).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  constructor
  · intro D E
    constructor
    · rintro ⟨C, q, hfits, hqE, haC⟩ V
      have hCi_le : ∀ i : Fin K, (C i).card ≤ M := hC_le_M C (fun j => (hfits j).2)
      have hcost_i : ∀ i : Fin K, (D i - M) + ((C i).card - (M - D i)) ≤ q i := by
        intro i
        have h1 : D i - q i ≤ M - (C i).card := (hafter C hfits i (D i - q i)).mp (haC i)
        have h2 := hCi_le i
        omega
      have hcost : (∑ i : Fin K, (D i - M)) + (∑ i : Fin K, ((C i).card - (M - D i))) ≤ E := by
        rw [← Finset.sum_add_distrib]
        exact (Finset.sum_le_sum (fun i _ => hcost_i i)).trans hqE
      have hpair_V : ∀ j : Fin P,
          a j - (Q j \ V).card ≤ (Finset.univ.filter (fun i : Fin K => i ∈ V ∧ j ∈ C i)).card := by
        intro j
        let I := Finset.univ.filter (fun i : Fin K => j ∈ C i)
        have hsub : I \ V ⊆ Q j \ V := Finset.sdiff_subset_sdiff (hfits j).1 (Finset.Subset.refl V)
        have hcard_sdiff : (I \ V).card ≤ (Q j \ V).card := Finset.card_le_card hsub
        have hsplit : (I \ V).card + (I ∩ V).card = I.card := Finset.card_sdiff_add_card_inter I V
        have hinter : I ∩ V = Finset.univ.filter (fun i : Fin K => i ∈ V ∧ j ∈ C i) := by
          ext i; simp [I, and_comm]
        have hI : I.card = a j := (hfits j).2
        rw [← hinter]
        omega
      have hsum_V : (∑ j : Fin P, (a j - (Q j \ V).card)) ≤ V.sum (fun i => (C i).card) := by
        calc (∑ j : Fin P, (a j - (Q j \ V).card))
            ≤ ∑ j : Fin P, (Finset.univ.filter (fun i : Fin K => i ∈ V ∧ j ∈ C i)).card :=
                Finset.sum_le_sum (fun j _ => hpair_V j)
          _ = ∑ j : Fin P, ∑ i ∈ V, (if j ∈ C i then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro j _
                rw [← Finset.card_filter]
                congr 1; ext i; simp
          _ = ∑ i ∈ V, ∑ j : Fin P, (if j ∈ C i then 1 else 0) := Finset.sum_comm
          _ = V.sum (fun i => (C i).card) := by
                apply Finset.sum_congr rfl; intro i _; simp [Finset.sum_boole]
      have hV_split : V.sum (fun i => (C i).card) ≤
          (∑ i : Fin K, ((C i).card - (M - D i))) + V.sum (fun i => M - D i) := by
        calc V.sum (fun i => (C i).card)
            ≤ V.sum (fun i => ((C i).card - (M - D i)) + (M - D i)) :=
                Finset.sum_le_sum (fun i _ => by omega)
          _ = V.sum (fun i => (C i).card - (M - D i)) + V.sum (fun i => M - D i) :=
                Finset.sum_add_distrib
          _ ≤ (∑ i : Fin K, ((C i).card - (M - D i))) + V.sum (fun i => M - D i) := by
                gcongr
                exact Finset.subset_univ V
      dsimp only [M, K, P] at hcost hsum_V hV_split ⊢
      omega
    · intro hcut
      obtain ⟨J, V, hJsub, hJcard, hJdeg, hduality⟩ := max_sub_cut a Q (fun i => M - D i)
      have hV := hcut V
      rw [hduality] at hV
      have hbudget : (∑ i : Fin K, (D i - M)) + (M - ∑ j : Fin P, (J j).card) ≤ E := by
        dsimp only [M, K, P] at hV ⊢
        omega
      have hex_I : ∀ j : Fin P, ∃ I : Finset (Fin K), J j ⊆ I ∧ I ⊆ Q j ∧ I.card = a j := by
        intro j
        have hle : a j - (J j).card ≤ (Q j \ J j).card := by
          rw [Finset.card_sdiff_of_subset (hJsub j)]
          have h1 := (ha j).2
          have h2 := hJcard j
          omega
        obtain ⟨Eset, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle
        have hdisj : Disjoint (J j) Eset :=
          Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
        refine ⟨J j ∪ Eset, Finset.subset_union_left,
          Finset.union_subset (hJsub j) (hEsub.trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hEcard]
        have := hJcard j
        omega
      let I : Fin P → Finset (Fin K) := fun j => (hex_I j).choose
      have hI_sup (j : Fin P) : J j ⊆ I j := (hex_I j).choose_spec.1
      have hI_sub (j : Fin P) : I j ⊆ Q j := (hex_I j).choose_spec.2.1
      have hI_card (j : Fin P) : (I j).card = a j := (hex_I j).choose_spec.2.2
      let C : Fin K → Finset (Fin P) := fun i => Finset.univ.filter (fun j : Fin P => i ∈ I j)
      have hfits : ∀ j : Fin P,
          let Ij := Finset.univ.filter (fun i : Fin K => j ∈ C i)
          Ij ⊆ Q j ∧ Ij.card = a j := by
        intro j
        have heq : Finset.univ.filter (fun i : Fin K => j ∈ C i) = I j := by
          ext i; simp [C]
        dsimp only
        rw [heq]
        exact ⟨hI_sub j, hI_card j⟩
      have hdeg_le (i : Fin K) : rdeg J i ≤ (C i).card := by
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_sup j (Finset.mem_filter.mp hj).2⟩
      have hexcess : (∑ i : Fin K, ((C i).card - (M - D i))) ≤ M - ∑ j : Fin P, (J j).card := by
        have h1 : (∑ i : Fin K, ((C i).card - (M - D i))) ≤ ∑ i : Fin K, ((C i).card - rdeg J i) :=
          Finset.sum_le_sum (fun i _ => by have := hJdeg i; omega)
        have h2 : (∑ i : Fin K, ((C i).card - rdeg J i)) + ∑ i : Fin K, rdeg J i =
            ∑ i : Fin K, (C i).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hdeg_le i))
        rw [sum_rdeg J, hsum_C C (fun j => (hfits j).2)] at h2
        dsimp only [M, K, P] at h1 h2 ⊢
        omega
      let q : Fin K → Nat := fun i => (D i - M) + ((C i).card - (M - D i))
      refine ⟨C, q, hfits, ?_, ?_⟩
      · have hqsum : (∑ i : Fin K, q i) =
            (∑ i : Fin K, (D i - M)) + (∑ i : Fin K, ((C i).card - (M - D i))) :=
          Finset.sum_add_distrib
        dsimp only [M, K, P] at hqsum hbudget hexcess ⊢
        omega
      · intro i
        apply (hafter C hfits i (D i - q i)).mpr
        have hleM := hC_le_M C (fun j => (hfits j).2) i
        dsimp only [q, M, K, P] at hleM ⊢
        omega
  · intro hQuniv d
    constructor
    · rintro ⟨C, hfits, haC⟩
      have hCsum := hsum_C C (fun j => (hfits j).2)
      have hCi : ∀ i : Fin K, d ≤ M - (C i).card := fun i => (hafter C hfits i d).mp (haC i)
      by_cases hd0 : d = 0
      · subst hd0
        change 0 + (M + K - 1) / K ≤ M
        simp only [Nat.zero_add]
        cases hM : M with
        | zero =>
          have : (0 + K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
          omega
        | succ m =>
          have hK1 : 1 ≤ K := by omega
          have h1 : m + 1 + K - 1 ≤ K * (m + 1) := by
            have h2 : m + K ≤ K * (m + 1) := by nlinarith
            omega
          exact Nat.div_le_of_le_mul h1
      · have hd_le_M : d ≤ M := by
          have := hCi ⟨0, by omega⟩
          omega
        have hC_le : ∀ i : Fin K, (C i).card ≤ M - d := by
          intro i
          have := hCi i
          omega
        have hM_le : M ≤ K * (M - d) := by
          calc M = ∑ i : Fin K, (C i).card := hCsum.symm
            _ ≤ ∑ _i : Fin K, (M - d) := Finset.sum_le_sum (fun i _ => hC_le i)
            _ = K * (M - d) := by simp
        have hdiv : (M + K - 1) / K ≤ M - d := by
          have hKpos : 0 < K := by omega
          by_cases hM0 : M = 0
          · omega
          · have hlt : M + K - 1 < K * (M - d + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
            have hdivlt : (M + K - 1) / K < M - d + 1 := by
              rw [Nat.div_lt_iff_lt_mul hKpos]
              linarith
            omega
        change d + (M + K - 1) / K ≤ M
        omega
    · intro hd
      change d + (M + K - 1) / K ≤ M at hd
      obtain ⟨C, hCcard, hCbound⟩ := cycle_assign (K := K) (by omega) a (fun j => by
        have := (ha j).1; omega)
      have hfits : ∀ j : Fin P,
          let I := Finset.univ.filter (fun i : Fin K => j ∈ C i)
          I ⊆ Q j ∧ I.card = a j := by
        intro j
        refine ⟨?_, hCcard j⟩
        rw [hQuniv j]
        exact Finset.subset_univ _
      refine ⟨C, hfits, ?_⟩
      intro i
      apply (hafter C hfits i d).mpr
      have hbi := hCbound i
      dsimp only [M, K, P] at hd hbi ⊢
      omega

private lemma decide_eq_any {P : Prop} (d1 d2 : Decidable P) :
    @decide P d1 = @decide P d2 := by
  by_cases h : P <;> simp [h]

private lemma valid_dec_iff (n : Nat) (D : Nat) (w1 w2 : W n → Nat) (hw : ∀ x, w1 x = w2 x) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W n) => !(bit i x)
      let raw : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let need := Finset.univ.image neg
      let keeps := fun A : Finset (W n) => ∀ (S : W n) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p
      ∀ lost : W n → Nat, (∑ x, lost x) < D →
        keeps (Finset.univ.filter (fun x => lost x < w1 x))) ↔
    valid0 n D w2 := by
  let F0 : (W n → Nat) → Finset (W n) := fun lost => Finset.univ.filter (fun x => lost x < w2 x)
  let L0 : W n → List (W n → Bool) := fun S => (raw0 n ∪ S.image (@neg0 n)).toList
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hbit : (fun (i : Fin n) (x : W n) => decide (i ∈ x)) = @bit0 n := by
    funext i x; exact decide_eq_any _ _
  have hneg : (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))) = @neg0 n := by
    funext i x; exact congrArg Bool.not (decide_eq_any _ _)
  have hneed : Finset.univ.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))) = need0 n := by
    ext f; simp [need0, hneg]
  have hL : ∀ S : W n,
      (({fun _ : W n => false, fun _ : W n => true} ∪
          Finset.univ.image (fun (i : Fin n) (x : W n) => decide (i ∈ x))) ∪
        S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList = L0 S := by
    intro S
    dsimp only [L0]
    apply congrArg Finset.toList
    ext f
    simp [raw0, hbit, hneg, or_assoc]
  have hfilt : ∀ lost : W n → Nat,
      Finset.univ.filter (fun x => lost x < w1 x) = F0 lost := by
    intro lost
    ext x
    simp [F0, hw x]
  dsimp only [valid0, keeps0]
  apply forall_congr'
  intro lost
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro S
  apply forall_congr'
  intro p
  rw [hL S, hneed, hfilt lost]

private lemma card_filter_eq {α : Type*} [Fintype α] (p q : α → Prop)
    (d1 : DecidablePred p) (d2 : DecidablePred q) (h : ∀ x, p x ↔ q x) :
    (@Finset.filter α p d1 Finset.univ).card = (@Finset.filter α q d2 Finset.univ).card := by
  congr 1; ext x; simp [h]

theorem main_bridge (n : Nat) :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k : Nat,
        let K := 2*k+1
        ∀ (a : Fin P → Nat) (Q : Fin P → Finset (Fin K)),
          (∀ j, a j ≤ k ∧ a j ≤ (Q j).card) →
          let M := ∑ j, a j
          let fits := fun C : Fin K → Finset (Fin P) =>
            ∀ j : Fin P, let I := Finset.univ.filter (fun i : Fin K => j ∈ C i)
                         I ⊆ Q j ∧ I.card = a j
          let after := fun (C : Fin K → Finset (Fin P)) (i : Fin K) (d : Nat) =>
            valid d (fun x => (Finset.univ.filter (fun h : Fin K => h ≠ i ∧ x ∈ block (C h))).card)
          (∀ (D : Fin K → Nat) (E : Nat),
            let base := ∑ i, (D i - M)
            ((∃ (C : Fin K → Finset (Fin P)) (q : Fin K → Nat),
              fits C ∧ (∑ i, q i) ≤ E ∧ ∀ i, after C i (D i-q i)) ↔
              ∀ V : Finset (Fin K),
                base + (∑ j, (a j - ((Q j) \ V).card)) ≤ E + V.sum (fun i => M-D i))) ∧
          ((∀ j, Q j = Finset.univ) → ∀ d : Nat,
            (∃ C : Fin K → Finset (Fin P), fits C ∧ ∀ i, after C i d) ↔
              d + (M+K-1)/K ≤ M) := by
  dsimp only
  intro b row k a Q ha
  have hcore := main_core n b row k a Q ha
  dsimp only at hcore
  let ins0 : W n → W n := fun s => insert b s
  let block0 : Finset (Fin (2 ^ (n - 1))) → Finset (W n) := fun c =>
    c.image (fun j => (row j).val) ∪ (Finset.univ \ c).image (fun j => ins0 (row j).val)
  let w0 : (Fin (2 * k + 1) → Finset (Fin (2 ^ (n - 1)))) → Fin (2 * k + 1) → W n → Nat :=
    fun C i x => (Finset.univ.filter (fun h : Fin (2 * k + 1) => h ≠ i ∧ x ∈ block0 (C h))).card
  let I0 : (Fin (2 * k + 1) → Finset (Fin (2 ^ (n - 1)))) → Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)) :=
    fun C j => Finset.univ.filter (fun i : Fin (2 * k + 1) => j ∈ C i)
  let fits0 : (Fin (2 * k + 1) → Finset (Fin (2 ^ (n - 1)))) → Prop := fun C =>
    ∀ j : Fin (2 ^ (n - 1)), I0 C j ⊆ Q j ∧ (I0 C j).card = a j
  let sdiff0 : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)) → Nat := fun j V => (Q j \ V).card
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hins : ∀ s : W n, insert b s = ins0 s := fun s => by ext z; simp [ins0]
  have hw_eq : ∀ (C : Fin (2 * k + 1) → Finset (Fin (2 ^ (n - 1)))) (i : Fin (2 * k + 1)) (x : W n),
      (Finset.univ.filter (fun h : Fin (2 * k + 1) => h ≠ i ∧
        x ∈ (C h).image (fun j => (row j).val) ∪
          (Finset.univ \ C h).image (fun j => insert b (row j).val))).card = w0 C i x := by
    intro C i x
    dsimp only [w0, block0]
    congr 1
    ext h
    simp [hins]
  have hfits_eq : ∀ C : Fin (2 * k + 1) → Finset (Fin (2 ^ (n - 1))),
      (∀ j : Fin (2 ^ (n - 1)),
        let I := Finset.univ.filter (fun i : Fin (2 * k + 1) => j ∈ C i)
        I ⊆ Q j ∧ I.card = a j) ↔ fits0 C := by
    intro C
    dsimp only [fits0]
    apply forall_congr'
    intro j
    have heq : (Finset.univ.filter (fun i : Fin (2 * k + 1) => j ∈ C i)) = I0 C j := by
      ext i; simp [I0]
    rw [heq]
  have hsdiff_eq : ∀ (j : Fin (2 ^ (n - 1))) (V : Finset (Fin (2 * k + 1))),
      (Q j \ V).card = sdiff0 j V := by
    intro j V
    dsimp only [sdiff0]
    congr 1
    ext i
    simp
  constructor
  · intro D E
    have hc := hcore.1 D E
    constructor
    · rintro ⟨C, q, hf, hq, haC⟩ V
      have hres := hc.mp ⟨C, q, (hfits_eq C).mp hf, hq,
        fun i => (valid_dec_iff n (D i - q i) _ _ (hw_eq C i)).mp (haC i)⟩ V
      simpa only [hsdiff_eq] using hres
    · intro h
      have h' : ∀ V : Finset (Fin (2 * k + 1)),
          (∑ i, (D i - ∑ j, a j)) + (∑ j, (a j - sdiff0 j V)) ≤ E + V.sum (fun i => (∑ j, a j) - D i) := by
        intro V
        simpa only [hsdiff_eq] using h V
      obtain ⟨C, q, hf, hq, haC⟩ := hc.mpr h'
      exact ⟨C, q, (hfits_eq C).mpr hf, hq,
        fun i => (valid_dec_iff n (D i - q i) _ _ (hw_eq C i)).mpr (haC i)⟩
  · intro hQ d
    have hc := hcore.2 hQ d
    constructor
    · rintro ⟨C, hf, haC⟩
      exact hc.mp ⟨C, (hfits_eq C).mp hf,
        fun i => (valid_dec_iff n d _ _ (hw_eq C i)).mp (haC i)⟩
    · intro hd
      obtain ⟨C, hf, haC⟩ := hc.mpr hd
      exact ⟨C, (hfits_eq C).mpr hf,
        fun i => (valid_dec_iff n d _ _ (hw_eq C i)).mpr (haC i)⟩

end

end PEqualNP.Outside.L_meta_60354_aux

open PEqualNP.Outside.L_meta_60354_aux in
theorem PEqualNP.Outside.L_meta_60354 : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k : Nat,
        let K := 2*k+1
        ∀ (a : Fin P → Nat) (Q : Fin P → Finset (Fin K)),
          (∀ j, a j ≤ k ∧ a j ≤ (Q j).card) →
          let M := ∑ j, a j
          let fits := fun C : Fin K → Finset (Fin P) =>
            ∀ j : Fin P, let I := Finset.univ.filter (fun i : Fin K => j ∈ C i)
                         I ⊆ Q j ∧ I.card = a j
          let after := fun (C : Fin K → Finset (Fin P)) (i : Fin K) (d : Nat) =>
            valid d (fun x => (Finset.univ.filter (fun h : Fin K => h ≠ i ∧ x ∈ block (C h))).card)
          (∀ (D : Fin K → Nat) (E : Nat),
            let base := ∑ i, (D i - M)
            ((∃ (C : Fin K → Finset (Fin P)) (q : Fin K → Nat),
              fits C ∧ (∑ i, q i) ≤ E ∧ ∀ i, after C i (D i-q i)) ↔
              ∀ V : Finset (Fin K),
                base + (∑ j, (a j - ((Q j) \ V).card)) ≤ E + V.sum (fun i => M-D i))) ∧
          ((∀ j, Q j = Finset.univ) → ∀ d : Nat,
            (∃ C : Fin K → Finset (Fin P), fits C ∧ ∀ i, after C i d) ↔
              d + (M+K-1)/K ≤ M) :=
  main_bridge
