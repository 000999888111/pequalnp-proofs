import PEqualNP.Defs
import Mathlib.Data.List.GetD

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_123002

abbrev Sample := Fin 21
abbrev Profile := Sample → Bool

def pair : Sample → Fin 7 × Fin 7 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),
    (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def input (p : Fin 7) (q : Sample) : Bool :=
  decide (p = (pair q).1 ∨ p = (pair q).2)

def target (l : Fin 7) (q : Sample) : Bool :=
  input l q || input (l + 1) q || input (l + 3) q

def Below (f g : Profile) : Prop := ∀ q, f q = true → g q = true

lemma below_trans {a b c : Profile} (ab : Below a b) (bc : Below b c) : Below a c :=
  fun q h => bc q (ab q h)

lemma below_refl (a : Profile) : Below a a := fun _ h => h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma or_witness : ∀ l m n : Fin 7, m ≠ l → n ≠ l →
    ∃ q : Sample, target l q = true ∧ target m q = false ∧ target n q = false := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma and_witness : ∀ l m n : Fin 7, m ≠ l → n ≠ l →
    ∃ q : Sample, target l q = false ∧ target m q = true ∧ target n q = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma input_other : ∀ l p : Fin 7, ∃ m : Fin 7, m ≠ l ∧ Below (input p) (target m) := by
  unfold Below
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma input_not_upper : ∀ l p : Fin 7, ¬ Below (target l) (input p) := by
  unfold Below
  decide

lemma another (l : Fin 7) : ∃ m : Fin 7, m ≠ l := by
  revert l
  decide

lemma target_nc (l : Fin 7) : (∃ q, target l q = true) ∧ (∃ q, target l q = false) := by
  obtain ⟨m, hm⟩ := another l
  obtain ⟨q, hq, _, _⟩ := or_witness l m m hm hm
  obtain ⟨r, hr, _, _⟩ := and_witness l m m hm hm
  exact ⟨⟨q, hq⟩, ⟨r, hr⟩⟩

lemma incomparable {l m : Fin 7} (h : l ≠ m) : ¬ Below (target l) (target m) := by
  obtain ⟨q, hl, hm, _⟩ := or_witness l m m (Ne.symm h) (Ne.symm h)
  intro hle
  simpa [hm] using hle q hl

lemma target_inj : Function.Injective target := by
  intro l m h
  by_contra hn
  exact incomparable hn (h ▸ below_refl (target l))

def Low (l : Fin 7) (f : Profile) : Prop :=
  Below f (target l) ∧ ∀ m, m ≠ l → ¬ Below f (target m)

def High (l : Fin 7) (f : Profile) : Prop :=
  Below (target l) f ∧ ∀ m, m ≠ l → ¬ Below (target m) f

def Marker (l : Fin 7) (f : Profile) : Prop := f ≠ target l ∧ (Low l f ∨ High l f)

def zeroP : Profile := fun _ => false
def oneP : Profile := fun _ => true

lemma target_not_const (l : Fin 7) : target l ≠ zeroP ∧ target l ≠ oneP := by
  obtain ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ := target_nc l
  constructor
  · intro h
    simp [zeroP, h] at hq
  · intro h
    simp [oneP, h] at hr

lemma marker_not_zero {l : Fin 7} : ¬ Marker l zeroP := by
  rintro ⟨_, hl | hh⟩
  · obtain ⟨m, hm⟩ := another l
    exact hl.2 m hm (by simp [Below, zeroP])
  · obtain ⟨⟨q, hq⟩, _⟩ := target_nc l
    exact Bool.false_ne_true (hh.1 q hq)

lemma marker_not_input {l p : Fin 7} : ¬ Marker l (input p) := by
  rintro ⟨_, hl | hh⟩
  · obtain ⟨m, hm, h⟩ := input_other l p
    exact hl.2 m hm h
  · exact input_not_upper l p hh.1

lemma marker_not_target {l m : Fin 7} : ¬ Marker l (target m) := by
  intro h
  by_cases he : l = m
  · subst m
    exact h.1 rfl
  · rcases h.2 with hl | hh
    · exact incomparable (Ne.symm he) hl.1
    · exact incomparable he hh.1

lemma marker_unique {l m : Fin 7} {f : Profile} (hl : Marker l f) (hm : Marker m f) : l = m := by
  by_contra hn
  rcases hl.2 with hl | hl <;> rcases hm.2 with hm | hm
  · exact hl.2 m (Ne.symm hn) hm.1
  · exact incomparable (Ne.symm hn) (below_trans hm.1 hl.1)
  · exact incomparable hn (below_trans hl.1 hm.1)
  · exact hl.2 m (Ne.symm hn) hm.1

lemma or_marker {l : Fin 7} {a b : Profile} (h : (fun q => a q || b q) = target l)
    (ha : a ≠ target l) (hb : b ≠ target l) : Marker l a ∨ Marker l b := by
  have ea (q) : (a q || b q) = target l q := congrFun h q
  have ale : Below a (target l) := by
    intro q hq
    simpa [hq] using (ea q).symm
  have ble : Below b (target l) := by
    intro q hq
    simpa [hq] using (ea q).symm
  classical
  by_cases hla : ∀ m, m ≠ l → ¬ Below a (target m)
  · exact Or.inl ⟨ha, Or.inl ⟨ale, hla⟩⟩
  by_cases hlb : ∀ m, m ≠ l → ¬ Below b (target m)
  · exact Or.inr ⟨hb, Or.inl ⟨ble, hlb⟩⟩
  push Not at hla hlb
  obtain ⟨m, hm, am⟩ := hla
  obtain ⟨n, hn, bn⟩ := hlb
  obtain ⟨q, hq, hmq, hnq⟩ := or_witness l m n hm hn
  have aq : a q = false := by
    cases he : a q
    · rfl
    · simpa [hmq] using am q he
  have bq : b q = false := by
    cases he : b q
    · rfl
    · simpa [hnq] using bn q he
  have e := ea q
  simp [aq, bq, hq] at e

lemma and_marker {l : Fin 7} {a b : Profile} (h : (fun q => a q && b q) = target l)
    (ha : a ≠ target l) (hb : b ≠ target l) : Marker l a ∨ Marker l b := by
  have ea (q) : (a q && b q) = target l q := congrFun h q
  have lea : Below (target l) a := by
    intro q hq
    have he := (ea q).trans hq
    cases ha : a q <;> simp_all
  have leb : Below (target l) b := by
    intro q hq
    have he := (ea q).trans hq
    cases hb : b q <;> simp_all
  classical
  by_cases hla : ∀ m, m ≠ l → ¬ Below (target m) a
  · exact Or.inl ⟨ha, Or.inr ⟨lea, hla⟩⟩
  by_cases hlb : ∀ m, m ≠ l → ¬ Below (target m) b
  · exact Or.inr ⟨hb, Or.inr ⟨leb, hlb⟩⟩
  push Not at hla hlb
  obtain ⟨m, hm, ma⟩ := hla
  obtain ⟨n, hn, nb⟩ := hlb
  obtain ⟨q, hq, hmq, hnq⟩ := and_witness l m n hm hn
  have e := ea q
  simp [ma q hmq, nb q hnq, hq] at e

def read (ws : List Profile) (i : ℕ) : Profile :=
  (List.ofFn input ++ ws).getD i zeroP

def gateProfile (ws : List Profile) (g : Gate) : Profile :=
  fun q => g.op.eval (g.inputs.map fun i => read ws i q)

def tally (gs : List Gate) : List Profile :=
  gs.foldl (fun ws g => ws ++ [gateProfile ws g]) []

lemma tally_append (gs : List Gate) (g : Gate) :
    tally (gs ++ [g]) = tally gs ++ [gateProfile (tally gs) g] := by
  simp [tally, List.foldl_append]

lemma tally_length (gs : List Gate) : (tally gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [tally_append, ih]

lemma read_cases (ws : List Profile) (i : ℕ) :
    read ws i = zeroP ∨ (∃ p : Fin 7, read ws i = input p) ∨ read ws i ∈ ws := by
  by_cases h : i < (List.ofFn input ++ ws).length
  · have hh : read ws i ∈ List.ofFn input ++ ws := by
      unfold read
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    rcases List.mem_append.mp hh with hi | hw
    · obtain ⟨p, hp⟩ := List.mem_ofFn.mp hi
      exact Or.inr (Or.inl ⟨p, hp.symm⟩)
    · exact Or.inr (Or.inr hw)
  · left
    exact List.getD_eq_default _ _ (Nat.le_of_not_gt h)

lemma target_read {ws : List Profile} {i : ℕ} {l : Fin 7}
    (h : read ws i = target l) : target l ∈ ws := by
  rcases read_cases ws i with hz | ⟨p, hp⟩ | hm
  · exact ((target_not_const l).1 (h.symm.trans hz)).elim
  · exact (input_not_upper l p (by rw [← hp, h]; exact below_refl _)).elim
  · rwa [h] at hm

lemma marker_read {ws : List Profile} {i : ℕ} {l : Fin 7}
    (h : Marker l (read ws i)) : read ws i ∈ ws := by
  rcases read_cases ws i with hz | ⟨p, hp⟩ | hm
  · exact (marker_not_zero (hz ▸ h)).elim
  · exact (marker_not_input (hp ▸ h)).elim
  · exact hm

lemma gate_marker {ws : List Profile} {g : Gate} {l : Fin 7}
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hlen : g.inputs.length ≤ 2)
    (hnew : gateProfile ws g = target l) (hold : target l ∉ ws) :
    ∃ f ∈ ws, Marker l f := by
  obtain ⟨op, ins⟩ := g
  have hn (i : ℕ) : read ws i ≠ target l := fun h => hold (target_read h)
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · rcases hop with ho | ho
    · change op = GateOp.and at ho
      subst op
      exact ((target_not_const l).2 hnew.symm).elim
    · change op = GateOp.or at ho
      subst op
      exact ((target_not_const l).1 hnew.symm).elim
  · rcases hop with ho | ho
    · change op = GateOp.and at ho
      subst op
      have hh : (fun q => read ws i q && true) = target l := hnew
      exact (hn i (by simpa using hh)).elim
    · change op = GateOp.or at ho
      subst op
      have hh : (fun q => read ws i q || false) = target l := hnew
      exact (hn i (by simpa using hh)).elim
  · have hmark : Marker l (read ws i) ∨ Marker l (read ws j) := by
      rcases hop with ho | ho
      · change op = GateOp.and at ho
        subst op
        apply and_marker _ (hn i) (hn j)
        have hh : (fun q => read ws i q && (read ws j q && true)) = target l := hnew
        simpa using hh
      · change op = GateOp.or at ho
        subst op
        apply or_marker _ (hn i) (hn j)
        have hh : (fun q => read ws i q || (read ws j q || false)) = target l := hnew
        simpa using hh
    rcases hmark with hm | hm
    · exact ⟨_, marker_read hm, hm⟩
    · exact ⟨_, marker_read hm, hm⟩
  · simp at hlen

lemma has_marker (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (l : Fin 7) (ht : target l ∈ tally gs) : ∃ f ∈ tally gs, Marker l f := by
  induction gs using List.reverseRecOn with
  | nil => simp [tally] at ht
  | append_singleton gs g ih =>
    rw [tally_append] at ht ⊢
    have hgprec : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
      fun x hx => hg x (List.mem_append_left _ hx)
    by_cases hprev : target l ∈ tally gs
    · obtain ⟨f, hf, hm⟩ := ih hgprec hprev
      exact ⟨f, List.mem_append_left _ hf, hm⟩
    · have hlast : gateProfile (tally gs) g = target l := by
        simpa [hprev, eq_comm] using ht
      have hgood := hg g (by simp)
      obtain ⟨f, hf, hm⟩ := gate_marker hgood.1 hgood.2 hlast hprev
      exact ⟨f, List.mem_append_left _ hf, hm⟩

lemma read_map (ws : List Profile) (i : ℕ) (q : Sample) :
    (List.ofFn (fun p => input p q) ++ ws.map (fun f => f q)).getD i false = read ws i q := by
  have hmm : (List.ofFn input ++ ws).map (fun f => f q) =
      List.ofFn (fun p => input p q) ++ ws.map (fun f => f q) := by
    simp
  rw [← hmm]
  exact List.getD_map _ zeroP (fun f => f q)

lemma wires_eq (gs : List Gate) (out : ℕ) (q : Sample) :
    Circuit.wires ⟨gs, out⟩ (List.ofFn (fun p => input p q)) =
      List.ofFn (fun p => input p q) ++ (tally gs).map (fun f => f q) := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires, tally]
  | append_singleton gs g ih =>
    change (gs ++ [g]).foldl _ _ = _
    rw [List.foldl_append]
    change
      Circuit.wires ⟨gs, out⟩ (List.ofFn (fun p => input p q)) ++
        [g.op.eval (g.inputs.map fun i =>
          (Circuit.wires ⟨gs, out⟩ (List.ofFn (fun p => input p q))).getD i false)] = _
    rw [ih, tally_append]
    have hr : (fun i =>
        (List.ofFn (fun p => input p q) ++ (tally gs).map (fun f => f q)).getD i false) =
        (fun i => read (tally gs) i q) := funext fun i => read_map (tally gs) i q
    simp only [hr, List.map_append, List.map_singleton, List.append_assoc, gateProfile]

lemma eval_eq (gs : List Gate) (out : ℕ) (q : Sample) :
    Circuit.eval ⟨gs, out⟩ (List.ofFn (fun p => input p q)) = read (tally gs) out q := by
  unfold Circuit.eval
  rw [wires_eq]
  exact read_map (tally gs) out q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma slice_ok : ∀ q : Sample,
    (Finset.univ.filter (fun p : Fin 7 => input p q = false)).card = 5 := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma target_ok : ∀ l : Fin 7, ∀ q : Sample,
    target l q = decide (∃ v ∈ (({0, 1, 3} : Finset (Fin 7)).image (fun u => u + l)), input v q = true) := by
  decide

lemma count_wires (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (ht : ∀ l, target l ∈ tally gs) : 14 ≤ gs.length := by
  classical
  choose mark hmem hmark using fun l => has_marker gs hg l (ht l)
  let bundle : Fin 7 ⊕ Fin 7 → Profile := Sum.elim target mark
  have hinj : Function.Injective bundle := by
    intro x y he
    cases x with
    | inl l =>
      cases y with
      | inl m => exact congrArg Sum.inl (target_inj he)
      | inr m =>
        change target l = mark m at he
        exact (marker_not_target (he ▸ hmark m)).elim
    | inr l =>
      cases y with
      | inl m =>
        change mark l = target m at he
        exact (marker_not_target (he ▸ hmark l)).elim
      | inr m =>
        change mark l = mark m at he
        exact congrArg Sum.inr (marker_unique (he ▸ hmark l) (hmark m))
  have hs : Finset.univ.image bundle ⊆ (tally gs).toFinset := by
    intro f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    simpa only [List.mem_toFinset] using
      (show bundle x ∈ tally gs from by cases x with
        | inl l => exact ht l
        | inr l => exact hmem l)
  calc
    14 = (Finset.univ.image bundle).card := by
      rw [Finset.card_image_of_injective _ hinj]
      decide
    _ ≤ (tally gs).toFinset.card := Finset.card_le_card hs
    _ ≤ (tally gs).length := List.toFinset_card_le _
    _ = gs.length := tally_length gs

end PEqualNP.Outside.L_meta_123002

theorem PEqualNP.Outside.L_meta_123002 :
    ¬ (∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 7 → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (w : Fin 7) (x : Fin 7 → Bool), ((Finset.univ.filter (fun p : Fin 7 => x p = false)).card = 4 ∨ (Finset.univ.filter (fun p : Fin 7 => x p = false)).card = 5) → PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ (({0, 1, 3} : Finset (Fin 7)).image (fun u => u + w)), x v = true)) ∧ gates.length ≤ 13) := by
  rintro ⟨gs, out, hg, heval, hlen⟩
  have ht (l : Fin 7) : L_meta_123002.target l ∈ L_meta_123002.tally gs := by
    apply L_meta_123002.target_read (i := out l)
    funext q
    rw [← L_meta_123002.eval_eq, L_meta_123002.target_ok]
    exact heval l (fun p => L_meta_123002.input p q) (Or.inr (L_meta_123002.slice_ok q))
  have h := L_meta_123002.count_wires gs hg ht
  omega
