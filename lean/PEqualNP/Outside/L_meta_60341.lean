import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60341_aux

open Finset

def prizeVal (K y : ℕ) : ℕ :=
  (if y < K / 2 then 1 else 0) + (if y < (K + 1) / 2 then 1 else 0)

lemma prizeVal_antitone (K : ℕ) : Antitone (prizeVal K) := by
  intro x y hxy
  unfold prizeVal
  split_ifs <;> omega

lemma min_add_loss (K x : ℕ) (hx : x ≤ K) :
    min x (K - x) + ((K / 2 - x) + (x - (K + 1) / 2)) = K / 2 := by
  omega

lemma loss_step (K y : ℕ) :
    ((K / 2 - (y + 1)) + ((y + 1) - (K + 1) / 2)) + prizeVal K y =
      ((K / 2 - y) + (y - (K + 1) / 2)) + 1 := by
  unfold prizeVal
  split_ifs <;> omega

lemma loss_add_sum (K a d : ℕ) :
    ((K / 2 - (a + d)) + ((a + d) - (K + 1) / 2)) +
        ∑ r ∈ Finset.range d, prizeVal K (a + r) =
      ((K / 2 - a) + (a - (K + 1) / 2)) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← add_assoc, show a + (d + 1) = (a + d) + 1 by omega]
    have hstep := loss_step K (a + d)
    omega

lemma min_add_sum_eq (K a d : ℕ) (h : a + d ≤ K) :
    min (a + d) (K - (a + d)) + ((K / 2 - a) + (a - (K + 1) / 2)) + d =
      K / 2 + ∑ r ∈ Finset.range d, prizeVal K (a + r) := by
  have h1 := min_add_loss K (a + d) h
  have h2 := loss_add_sum K a d
  omega

lemma pair_ineq (K x1 x2 : ℕ) (h1 : x1 ≤ K) (h2 : x2 ≤ K) :
    min x1 (K - x1) + min x2 (K - x2) ≤ min x1 x2 + min (K - x1) (K - x2) := by
  omega

lemma orderEmb_val_ge {t m : ℕ} (e : Fin m ↪o Fin t) (i : Fin m) : i.val ≤ (e i).val := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 : i ≤ (e ⟨i, by omega⟩).val := ih (by omega)
    have h2 : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by show i < i + 1; omega)
    have h3 : (e ⟨i, by omega⟩).val < (e ⟨i + 1, hi⟩).val := h2
    dsimp only; omega

lemma sum_antitone_subset_le_range {t : ℕ} (g : ℕ → ℕ) (hg : Antitone g)
    (S : Finset (Fin t)) :
    S.sum (fun r => g r.val) ≤ ∑ r ∈ Finset.range S.card, g r := by
  let e : Fin S.card ↪o Fin t := S.orderEmbOfFin rfl
  have himg : (Finset.univ : Finset (Fin S.card)).image (fun i => e i) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · intro hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hmem with ⟨i, hi⟩
      exact ⟨i, hi⟩
  calc
    S.sum (fun r => g r.val)
      = ((Finset.univ : Finset (Fin S.card)).image (fun i => e i)).sum (fun r => g r.val) := by
          rw [himg]
    _ = ∑ i : Fin S.card, g (e i).val :=
          Finset.sum_image (fun a _ b _ hab => e.injective hab)
    _ ≤ ∑ i : Fin S.card, g i.val :=
          Finset.sum_le_sum (fun i _ => hg (orderEmb_val_ge e i))
    _ = ∑ r ∈ Finset.range S.card, g r := by
          rw [Finset.sum_fin_eq_sum_range (fun i : Fin S.card => g i.val)]
          exact Finset.sum_congr rfl (fun r hr => by simp [Finset.mem_range.mp hr])

section SelfContainedKeeps

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih, List.length_append]
    simp; omega

private lemma wiresFrom_getD_prefix (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih _ (by rw [List.length_append]; simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (hle : ∀ k, w1.getD k false ≤ w2.getD k false) :
    ∀ k, (wiresFrom gs w1).getD k false ≤ (wiresFrom gs w2).getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hmono g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')
    have hval : g.op.eval (g.inputs.map fun i => w1.getD i false) ≤
        g.op.eval (g.inputs.map fun i => w2.getD i false) := by
      rcases hg with hop | hop
      · rw [hop]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, Bool.le_iff_imp]
        intro h1 b hb
        rcases hb with ⟨i, hi, rfl⟩
        have hbi : w1.getD i false = true := h1 _ ⟨i, hi, rfl⟩
        have := hle i
        rw [hbi] at this
        exact Bool.le_iff_imp.mp this rfl
      · rw [hop]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, Bool.le_iff_imp]
        rintro ⟨b, ⟨i, hi, rfl⟩, hbi⟩
        have := hle i
        rw [hbi] at this
        exact ⟨w2.getD i false, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp this rfl⟩
    rw [wiresFrom_cons, wiresFrom_cons]
    refine ih hgs _ _ (by simp [hlen]) (fun k => ?_)
    by_cases hk : k < w1.length
    · have hk2 : k < w2.length := hlen ▸ hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_append_left hk2]
      exact hle k
    · by_cases heq : k = w1.length
      · subst heq
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, hlen,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        simpa using hval
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega : (w1 ++ [_]).length ≤ k),
          List.getElem?_eq_none (by simp; omega : (w2 ++ [_]).length ≤ k)]
        exact le_rfl

private def appendFold (op : GateOp) (Llen : ℕ) : List Gate → ℕ → List ℕ → List Gate × ℕ
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let idx := Llen + gs.length
    appendFold op Llen (gs ++ [⟨op, [acc, w]⟩]) idx ws

private lemma appendFold_spec (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (Llen : ℕ) (gs : List Gate) (acc : ℕ) (ws : List ℕ)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hrb : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j)
    (hacc : acc < Llen + gs.length)
    (hws : ∀ w ∈ ws, w < Llen + gs.length) :
    let res := appendFold op Llen gs acc ws
    (∃ extra, res.1 = gs ++ extra) ∧
    (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    (∀ j < res.1.length, ∀ i ∈ (res.1.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j) ∧
    res.2 < Llen + res.1.length ∧
    ∀ inp : List Bool, inp.length = Llen →
      (wiresFrom res.1 inp).getD res.2 false =
        ws.foldl (fun b w => op.eval [b, (wiresFrom gs inp).getD w false])
          ((wiresFrom gs inp).getD acc false) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨⟨[], by simp [appendFold]⟩, hmono, hrb, hacc, fun inp _ => rfl⟩
  | cons w ws ih =>
    set gnew : Gate := ⟨op, [acc, w]⟩
    set gs' := gs ++ [gnew]
    set idx := Llen + gs.length
    have hmono' : ∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hmono g h1
      · rw [List.mem_singleton.mp h2]
        exact ⟨by rcases hop with rfl | rfl <;> simp [gnew], by simp [gnew]⟩
    have hrb' : ∀ j < gs'.length, ∀ i ∈ (gs'.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j := by
      intro j hj i hi
      by_cases hjlt : j < gs.length
      · have hget : gs'.getD j ⟨GateOp.and, []⟩ = gs.getD j ⟨GateOp.and, []⟩ := by
          simp only [gs', List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
        rw [hget] at hi
        exact hrb j hjlt i hi
      · have hjeq : j = gs.length := by simp only [gs', List.length_append, List.length_singleton] at hj; omega
        subst hjeq
        have hget : gs'.getD gs.length ⟨GateOp.and, []⟩ = gnew := by
          simp only [gs', List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hget] at hi
        simp only [gnew, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h <;> rw [h]
        · exact hacc
        · exact hws w (List.mem_cons_self ..)
    have hacc' : idx < Llen + gs'.length := by simp [idx, gs']
    have hws' : ∀ w' ∈ ws, w' < Llen + gs'.length := fun w' hw' => by
      have := hws w' (List.mem_cons_of_mem _ hw')
      simp only [gs', List.length_append, List.length_singleton]; omega
    obtain ⟨⟨extra, hextra⟩, hm, hr, hout, heval⟩ := ih gs' idx hmono' hrb' hacc' hws'
    refine ⟨⟨gnew :: extra, by simpa [appendFold, gs', List.append_assoc] using hextra⟩, hm, hr, hout, ?_⟩
    intro inp hinp
    change (wiresFrom (appendFold op Llen gs' idx ws).1 inp).getD (appendFold op Llen gs' idx ws).2 false = _
    rw [heval inp hinp]
    have hpref : ∀ k < Llen + gs.length, (wiresFrom gs' inp).getD k false = (wiresFrom gs inp).getD k false := by
      intro k hk
      rw [show gs' = gs ++ [gnew] from rfl, wiresFrom_append]
      exact wiresFrom_getD_prefix [gnew] (wiresFrom gs inp) k (by rw [wiresFrom_length, hinp]; exact hk)
    have hidx_val : (wiresFrom gs' inp).getD idx false =
        op.eval [(wiresFrom gs inp).getD acc false, (wiresFrom gs inp).getD w false] := by
      rw [show gs' = gs ++ [gnew] from rfl, wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
      have hlen : (wiresFrom gs inp).length = idx := by rw [wiresFrom_length, hinp]
      simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp [gnew]
    rw [hidx_val]
    have hfold_eq : ∀ (l : List ℕ) (b : Bool), (∀ x ∈ l, x < Llen + gs.length) →
        l.foldl (fun b x => op.eval [b, (wiresFrom gs' inp).getD x false]) b =
        l.foldl (fun b x => op.eval [b, (wiresFrom gs inp).getD x false]) b := by
      intro l
      induction l with
      | nil => intro b _; rfl
      | cons x xs ih2 =>
        intro b hxl
        simp only [List.foldl_cons]
        rw [hpref x (hxl x (List.mem_cons_self ..))]
        exact ih2 _ (fun y hy => hxl y (List.mem_cons_of_mem _ hy))
    exact hfold_eq ws _ (fun y hy => hws y (List.mem_cons_of_mem _ hy))

private lemma foldl_and_eq (l : List ℕ) (val : ℕ → Bool) (b : Bool) :
    l.foldl (fun acc w => GateOp.and.eval [acc, val w]) b =
      (b && l.all (fun w => val w)) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    cases b <;> cases val x <;> simp

open scoped Classical in
private lemma keeps_iff {n : ℕ} (A : Finset (Finset (Fin n))) :
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    (∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : Circuit,
        Monotone2 C ∧ ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
    ∀ j : Fin n, ∃ u ∈ A, j ∉ u ∧ insert j u ∈ A := by
  dsimp only
  let W := Finset (Fin n)
  let bit : Fin n → W → Bool := fun i x => decide (i ∈ x)
  let neg : Fin n → W → Bool := fun i x => !(bit i x)
  set raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  set need : Finset (W → Bool) := Finset.univ.image neg
  constructor
  · intro hkeeps j
    by_contra hno
    push_neg at hno
    set S : W := Finset.univ.erase j
    set L : List (W → Bool) := (raw ∪ S.image neg).toList
    have hmemL : ∀ f : W → Bool, f ∈ raw ∪ S.image neg →
        ∃ k < L.length, ∀ x : W, (L.map (fun g => g x)).getD k false = f x := by
      intro f hf
      have hfL : f ∈ L := Finset.mem_toList.mpr hf
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
      refine ⟨k, hk, fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]
    have hfalse_mem : (fun _ : W => false) ∈ raw ∪ S.image neg :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have htrue_mem : (fun _ : W => true) ∈ raw ∪ S.image neg :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hbit_mem : ∀ i : Fin n, bit i ∈ raw ∪ S.image neg := fun i =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hneg_mem : ∀ i : Fin n, i ≠ j → neg i ∈ raw ∪ S.image neg := fun i hij =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
    obtain ⟨kF, hkF, hkF_val⟩ := hmemL _ hfalse_mem
    obtain ⟨kT, hkT, hkT_val⟩ := hmemL _ htrue_mem
    let kBit : Fin n → ℕ := fun i => Classical.choose (hmemL _ (hbit_mem i))
    have hkBit_spec : ∀ i : Fin n, kBit i < L.length ∧ ∀ x, (L.map (fun g => g x)).getD (kBit i) false = bit i x :=
      fun i => Classical.choose_spec (hmemL _ (hbit_mem i))
    let kNeg : ∀ i : Fin n, i ≠ j → ℕ := fun i h => Classical.choose (hmemL _ (hneg_mem i h))
    have hkNeg_spec : ∀ (i : Fin n) (h : i ≠ j), kNeg i h < L.length ∧
        ∀ x, (L.map (fun g => g x)).getD (kNeg i h) false = neg i x :=
      fun i h => Classical.choose_spec (hmemL _ (hneg_mem i h))
    have hbuild_dnf : ∀ (xs : List W) (gs : List Gate),
        (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
        (∀ idx < gs.length, ∀ i ∈ (gs.getD idx ⟨GateOp.and, []⟩).inputs, i < L.length + idx) →
        ∃ (gs' : List Gate) (out : ℕ),
          (∃ extra, gs' = gs ++ extra) ∧
          (∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
          (∀ idx < gs'.length, ∀ i ∈ (gs'.getD idx ⟨GateOp.and, []⟩).inputs, i < L.length + idx) ∧
          out < L.length + gs'.length ∧
          ∀ z : W, (wiresFrom gs' (L.map (fun g => g z))).getD out false =
            xs.any (fun u => decide (∀ i : Fin n, i ≠ j → (i ∈ z ↔ i ∈ u))) := by
      intro xs
      induction xs with
      | nil =>
        intro gs hm hr
        refine ⟨gs, kF, ⟨[], by simp⟩, hm, hr, by omega, fun z => ?_⟩
        rw [wiresFrom_getD_prefix gs _ kF (by simp [hkF]), hkF_val z]
        rfl
      | cons u rest ih =>
        intro gs hm hr
        let litIdx : List ℕ := S.attach.toList.map (fun ⟨i, hi⟩ =>
          if i ∈ u then kBit i else kNeg i (Finset.mem_erase.mp hi).1)
        have hlit_lt : ∀ w ∈ litIdx, w < L.length + gs.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨⟨i, hi⟩, _, rfl⟩
          dsimp only
          split_ifs
          · have := (hkBit_spec i).1; omega
          · have := (hkNeg_spec i (Finset.mem_erase.mp hi).1).1; omega
        have hlit_val : ∀ z : W,
            litIdx.all (fun w => (wiresFrom gs (L.map (fun g => g z))).getD w false) =
              decide (∀ i : Fin n, i ≠ j → (i ∈ z ↔ i ∈ u)) := by
          intro z
          apply Bool.eq_iff_iff.mpr
          simp only [litIdx, List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_attach,
            forall_const, decide_eq_true_eq, Function.comp_def, Subtype.forall]
          constructor
          · intro hall i hij
            have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
            have h1 := hall i hiS
            by_cases hiu : i ∈ u
            · rw [if_pos hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkBit_spec i).1]),
                (hkBit_spec i).2 z] at h1
              simp only [bit, decide_eq_true_eq] at h1
              exact ⟨fun _ => hiu, fun _ => h1⟩
            · rw [if_neg hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkNeg_spec i hij).1]),
                (hkNeg_spec i hij).2 z] at h1
              simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not] at h1
              exact ⟨fun h => False.elim (h1 h), fun h => False.elim (hiu h)⟩
          · intro hiff i hiS
            have hij : i ≠ j := (Finset.mem_erase.mp hiS).1
            by_cases hiu : i ∈ u
            · rw [if_pos hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkBit_spec i).1]),
                (hkBit_spec i).2 z]
              simp only [bit, decide_eq_true_eq]
              exact (hiff i hij).mpr hiu
            · rw [if_neg hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkNeg_spec i hij).1]),
                (hkNeg_spec i hij).2 z]
              simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not]
              exact fun h => hiu ((hiff i hij).mp h)
        obtain ⟨⟨ex1, hex1⟩, hm1, hr1, hout1, hev1⟩ :=
          appendFold_spec GateOp.and (Or.inl rfl) L.length gs kT litIdx hm hr (by omega) hlit_lt
        set gs1 := (appendFold GateOp.and L.length gs kT litIdx).1
        set out1 := (appendFold GateOp.and L.length gs kT litIdx).2
        obtain ⟨gs2, out2, ⟨ex2, hex2⟩, hm2, hr2, hout2, hev2⟩ := ih gs1 hm1 hr1
        have hout1_lt2 : out1 < L.length + gs2.length := by
          rw [hex2, List.length_append]; omega
        obtain ⟨⟨ex3, hex3⟩, hm3, hr3, hout3, hev3⟩ :=
          appendFold_spec GateOp.or (Or.inr rfl) L.length gs2 out1 [out2] hm2 hr2 hout1_lt2
            (fun w hw => by rw [List.mem_singleton.mp hw]; exact hout2)
        refine ⟨(appendFold GateOp.or L.length gs2 out1 [out2]).1,
          (appendFold GateOp.or L.length gs2 out1 [out2]).2,
          ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
          hm3, hr3, hout3, fun z => ?_⟩
        rw [hev3 (L.map (fun g => g z)) (by simp)]
        simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, List.any_cons]
        have hv1 : (wiresFrom gs2 (L.map (fun g => g z))).getD out1 false =
            decide (∀ i : Fin n, i ≠ j → (i ∈ z ↔ i ∈ u)) := by
          rw [hex2, wiresFrom_append,
            wiresFrom_getD_prefix ex2 _ out1 (by rw [wiresFrom_length, List.length_map]; exact hout1)]
          have h := hev1 (L.map (fun g => g z)) (by simp)
          rw [foldl_and_eq, wiresFrom_getD_prefix gs _ kT (by simp [hkT]), hkT_val z,
            Bool.true_and, hlit_val z] at h
          exact h
        rw [hv1, hev2 z]
    let A0 : List W := (A.filter (fun u => j ∉ u)).toList
    obtain ⟨gs, out, _, hm, hr, hout, hev⟩ := hbuild_dnf A0 [] (by simp) (by simp)
    let C : Circuit := ⟨gs, out⟩
    have hRB : ReadsBack L.length C := by
      intro idx hidx i hi
      have hga : gateAt C idx = gs.getD idx ⟨GateOp.and, []⟩ := by
        simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [hga] at hi
      exact hr idx hidx i hi
    have hcomp : ∀ f ∈ need, ∃ idx < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD idx false = f x := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      by_cases hij : i = j
      · subst hij
        refine ⟨out, hout, fun z hzA => ?_⟩
        change (wiresFrom gs (L.map (fun g => g z))).getD out false = neg i z
        rw [hev z]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, A0, Finset.mem_toList, Finset.mem_filter,
          decide_eq_true_eq, neg, bit, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨u, ⟨huA, hiu⟩, hiff⟩
          intro hiz
          have heq : z = insert i u := by
            ext k
            by_cases hki : k = i
            · subst hki; exact iff_of_true hiz (Finset.mem_insert_self k u)
            · rw [hiff k hki]
              exact ⟨Finset.mem_insert_of_mem, fun h => (Finset.mem_insert.mp h).resolve_left hki⟩
          exact hno u huA hiu (heq ▸ hzA)
        · intro hiz
          exact ⟨z, ⟨hzA, hiz⟩, fun _ _ => Iff.rfl⟩
      · refine ⟨kNeg i hij, by have := (hkNeg_spec i hij).1; simp only [Circuit.size, C]; omega,
          fun z _ => ?_⟩
        change (wiresFrom gs (L.map (fun g => g z))).getD (kNeg i hij) false = neg i z
        rw [wiresFrom_getD_prefix gs _ _ (by simp [(hkNeg_spec i hij).1]), (hkNeg_spec i hij).2 z]
    have htrue := (hkeeps S C.size).mp ⟨C, hm, hRB, hout, le_rfl, hcomp⟩
    have hjS : j ∈ S := htrue.1 j
    exact (Finset.mem_erase.mp hjS).1 rfl
  · intro hexists S p
    set L : List (W → Bool) := (raw ∪ S.image neg).toList
    constructor
    · rintro ⟨C, hmono, _, _, _, hcomp⟩
      have hSall : ∀ i : Fin n, i ∈ S := by
        intro j
        by_contra hjS
        obtain ⟨u, huA, hju, hiuA⟩ := hexists j
        obtain ⟨k, _, hk⟩ := hcomp (neg j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hinp_le : ∀ m, (L.map (fun g => g u)).getD m false ≤
            (L.map (fun g => g (insert j u))).getD m false := by
          intro m
          by_cases hm : m < L.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
            have hmem : L[m] ∈ raw ∪ S.image neg := Finset.mem_toList.mp (List.getElem_mem hm)
            rcases Finset.mem_union.mp hmem with hraw | hneg
            · rcases Finset.mem_union.mp hraw with hc | hb
              · rcases Finset.mem_insert.mp hc with h | h
                · rw [h]
                · rw [Finset.mem_singleton.mp h]
              · rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
                rw [← hi]; simp only [bit, Bool.le_iff_imp, decide_eq_true_eq]
                exact fun h => Finset.mem_insert_of_mem h
            · rcases Finset.mem_image.mp hneg with ⟨i, hiS, hi⟩
              have hij : i ≠ j := fun h => hjS (h ▸ hiS)
              have hmem_ins : (i ∈ insert j u) ↔ (i ∈ u) := by simp [hij]
              rw [← hi]; simp only [neg, bit, hmem_ins]; exact le_rfl
          · simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega : (L.map (fun g => g u)).length ≤ m),
              List.getElem?_eq_none (by simp; omega : (L.map (fun g => g (insert j u))).length ≤ m)]
            exact le_rfl
        have hmono' : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
          intro g hg
          have h := (hmono g hg).1
          simpa using h
        have hwire_le := wiresFrom_mono C.gates hmono' _ _ (by simp) hinp_le k
        have h1 : (C.wires (L.map (fun g => g u))).getD k false = true := by
          rw [hk u huA]; simp [neg, bit, hju]
        have h2 : (C.wires (L.map (fun g => g (insert j u)))).getD k false = false := by
          rw [hk (insert j u) hiuA]
          have hmem : j ∈ insert j u := Finset.mem_insert_self j u
          show (!decide (j ∈ insert j u)) = false
          rw [decide_eq_true hmem]; rfl
        change (wiresFrom C.gates (L.map (fun g => g u))).getD k false = true at h1
        change (wiresFrom C.gates (L.map (fun g => g (insert j u)))).getD k false = false at h2
        rw [h1, h2] at hwire_le
        exact absurd (Bool.le_iff_imp.mp hwire_le rfl) (by decide)
      have hScard : S.card = n := by
        have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hSall
        rw [this, Finset.card_univ, Fintype.card_fin]
      exact ⟨hSall, by omega⟩
    · rintro ⟨hSall, _⟩
      have hLpos : 0 < L.length := by
        have hmem : (fun _ : W => false) ∈ L := Finset.mem_toList.mpr
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
        exact List.length_pos_of_mem hmem
      refine ⟨⟨[], 0⟩, fun _ hg => by simp at hg, fun j hj => by simp at hj,
        by simp [Circuit.size, hLpos], by simp [Circuit.size], ?_⟩
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      have hmem : neg i ∈ L := Finset.mem_toList.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hSall i)))
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨k, by simp [Circuit.size, hk], fun x _ => ?_⟩
      simp only [Circuit.wires, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]

end SelfContainedKeeps

open scoped Classical in
lemma valid_iff_sum_min {n : ℕ} (b : Fin n) (_hn : 2 ≤ n)
    (row : Fin (2 ^ (n - 1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (K D : ℕ) (w : Finset (Fin n) → ℕ)
    (hsumK : ∀ i : Fin (2 ^ (n - 1)), w (row i).val + w (insert b (row i).val) = K) :
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p
    (∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))) ↔
    D ≤ ∑ i : Fin (2 ^ (n - 1)), min (w (row i).val) (K - w (row i).val) := by
  dsimp only
  let P := 2 ^ (n - 1)
  set lo : Fin P → Finset (Fin n) := fun i => (row i).val
  set hi : Fin P → Finset (Fin n) := fun i => insert b (lo i)
  have hlo_nb : ∀ i : Fin P, b ∉ lo i := fun i => (row i).2
  have hhi_b : ∀ i : Fin P, b ∈ hi i := fun i => Finset.mem_insert_self b (lo i)
  have hlo_inj : Function.Injective lo := fun i j h => row.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := by
    intro i j h
    apply hlo_inj
    change insert b (lo i) = insert b (lo j) at h
    have h1 : (insert b (lo i)).erase b = lo i := Finset.erase_insert (hlo_nb i)
    have h2 : (insert b (lo j)).erase b = lo j := Finset.erase_insert (hlo_nb j)
    rw [← h1, ← h2, h]
  have hw_hi : ∀ i : Fin P, w (hi i) = K - w (lo i) := fun i => by
    have := hsumK i; change w (lo i) + w (hi i) = K at this; omega
  have hsumW : ∀ g : Finset (Fin n) → ℕ,
      (∑ x : Finset (Fin n), g x) = ∑ i : Fin P, (g (lo i) + g (hi i)) := by
    intro g
    set L0 := Finset.univ.filter (fun x : Finset (Fin n) => b ∉ x)
    set L1 := Finset.univ.filter (fun x : Finset (Fin n) => b ∈ x)
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : L0 ∪ L1 = Finset.univ := by
      ext x; simp only [L0, L1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hL0 : L0 = Finset.univ.image lo := by
      ext x
      simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨row.symm ⟨x, hx⟩, congrArg Subtype.val (row.apply_symm_apply ⟨x, hx⟩)⟩
      · rintro ⟨i, rfl⟩; exact hlo_nb i
    have hL1 : L1 = Finset.univ.image hi := by
      ext x
      simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        have hnb : b ∉ x.erase b := Finset.notMem_erase b x
        refine ⟨row.symm ⟨x.erase b, hnb⟩, ?_⟩
        change insert b (row (row.symm ⟨x.erase b, hnb⟩)).val = x
        rw [row.apply_symm_apply]
        exact Finset.insert_erase hx
      · rintro ⟨i, rfl⟩; exact hhi_b i
    rw [← hunion, Finset.sum_union hdisj, hL0, hL1,
      Finset.sum_image (fun a _ b _ h => hlo_inj h),
      Finset.sum_image (fun a _ b _ h => hhi_inj h),
      Finset.sum_add_distrib]
  have hsumW_j : ∀ (j : Fin n) (g : Finset (Fin n) → ℕ),
      (∑ x : Finset (Fin n), g x) =
        (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum (fun u => g u + g (insert j u)) := by
    intro j g
    set L0 := Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)
    set L1 := Finset.univ.filter (fun u : Finset (Fin n) => j ∈ u)
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : L0 ∪ L1 = Finset.univ := by
      ext x; simp only [L0, L1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hL1 : L1 = L0.image (fun u => insert j u) := by
      ext x
      simp only [L0, L1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x.erase j, Finset.notMem_erase j x, Finset.insert_erase hx⟩
      · rintro ⟨u, _, rfl⟩; exact Finset.mem_insert_self j u
    have hinj : Set.InjOn (fun u : Finset (Fin n) => insert j u) (↑L0 : Set (Finset (Fin n))) := by
      intro u1 h1 u2 h2 heq
      have h1' : j ∉ u1 := (Finset.mem_filter.mp h1).2
      have h2' : j ∉ u2 := (Finset.mem_filter.mp h2).2
      have := congrArg (fun s => s.erase j) heq
      rwa [Finset.erase_insert h1', Finset.erase_insert h2'] at this
    rw [← hunion, Finset.sum_union hdisj, hL1, Finset.sum_image hinj, Finset.sum_add_distrib]
  set M := ∑ i : Fin P, min (w (lo i)) (K - w (lo i))
  have hpair_b : (Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u)).sum
      (fun u => min (w u) (w (insert b u))) = M := by
    have hdom : Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u) = Finset.univ.image lo := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨row.symm ⟨x, hx⟩, congrArg Subtype.val (row.apply_symm_apply ⟨x, hx⟩)⟩
      · rintro ⟨i, rfl⟩; exact hlo_nb i
    rw [hdom, Finset.sum_image (fun i _ j _ h => hlo_inj h)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change min (w (lo i)) (w (hi i)) = min (w (lo i)) (K - w (lo i))
    rw [hw_hi i]
  have hM_le_pair : ∀ j : Fin n, M ≤ (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum
      (fun u => min (w u) (w (insert j u))) := by
    intro j
    by_cases hjb : j = b
    · subst hjb; rw [hpair_b]
    · let tog : Finset (Fin n) → Finset (Fin n) := fun u => if j ∈ u then u.erase j else insert j u
      have htog_nb : ∀ u, b ∉ u → b ∉ tog u := by
        intro u hu; dsimp only [tog]; split_ifs with hj
        · exact fun h => hu (Finset.mem_of_mem_erase h)
        · exact fun h => (Finset.mem_insert.mp h).elim (fun hbj => hjb hbj.symm) hu
      have htog_inv : ∀ u, tog (tog u) = u := by
        intro u; dsimp only [tog]
        by_cases hj : j ∈ u
        · rw [if_pos hj, if_neg (Finset.notMem_erase j u), Finset.insert_erase hj]
        · rw [if_neg hj, if_pos (Finset.mem_insert_self j u), Finset.erase_insert hj]
      let f : Fin P → Fin P := fun i => row.symm ⟨tog (lo i), htog_nb (lo i) (hlo_nb i)⟩
      have hfinv : Function.Involutive f := by
        intro i; apply hlo_inj
        change (row (row.symm ⟨tog (row (row.symm ⟨tog (lo i), _⟩)).val, _⟩)).val = lo i
        simp only [Equiv.apply_symm_apply, htog_inv]
      let fl : Equiv.Perm (Fin P) := hfinv.toPerm f
      have hlo_fl : ∀ i, lo (fl i) = tog (lo i) := fun i =>
        congrArg Subtype.val (row.apply_symm_apply ⟨tog (lo i), htog_nb (lo i) (hlo_nb i)⟩)
      have hmem : ∀ i, j ∈ lo (fl i) ↔ j ∉ lo i := by
        intro i; rw [hlo_fl i]; dsimp only [tog]
        by_cases hj : j ∈ lo i
        · rw [if_pos hj]; simp [hj]
        · rw [if_neg hj]; simp [hj]
      set S0 := Finset.univ.filter (fun i : Fin P => j ∉ lo i)
      set S1 := Finset.univ.filter (fun i : Fin P => j ∈ lo i)
      have hS_disj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hS_union : S0 ∪ S1 = Finset.univ := by
        ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hS1_eq : S1 = S0.image fl := by
        ext i
        simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi; refine ⟨fl i, ?_, hfinv i⟩
          have := hmem (fl i); rw [show fl (fl i) = i from hfinv i] at this; exact this.mp hi
        · rintro ⟨i0, hi0, rfl⟩; exact (hmem i0).mpr hi0
      have hM_split : M = ∑ i ∈ S0, (min (w (lo i)) (K - w (lo i)) +
          min (w (lo (fl i))) (K - w (lo (fl i)))) := by
        unfold M
        rw [← hS_union, Finset.sum_union hS_disj, hS1_eq,
          Finset.sum_image (fun a _ b _ h => fl.injective h), Finset.sum_add_distrib]
      have hR_split : (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum
          (fun u => min (w u) (w (insert j u))) =
          ∑ i ∈ S0, (min (w (lo i)) (w (lo (fl i))) + min (K - w (lo i)) (K - w (lo (fl i)))) := by
        have hsum_all := hsumW (fun u => if j ∉ u then min (w u) (w (insert j u)) else 0)
        rw [← Finset.sum_filter] at hsum_all
        rw [hsum_all]
        have hS0_sum : (∑ i : Fin P,
            ((if j ∉ lo i then min (w (lo i)) (w (insert j (lo i))) else 0) +
             (if j ∉ hi i then min (w (hi i)) (w (insert j (hi i))) else 0))) =
            ∑ i ∈ S0, (min (w (lo i)) (w (insert j (lo i))) +
              min (w (hi i)) (w (insert j (hi i)))) := by
          rw [← Finset.sum_subset (Finset.subset_univ S0)]
          · refine Finset.sum_congr rfl (fun i hiS0 => ?_)
            have hjlo : j ∉ lo i := (Finset.mem_filter.mp hiS0).2
            have hjhi : j ∉ hi i := fun h => (Finset.mem_insert.mp h).elim hjb hjlo
            rw [if_pos hjlo, if_pos hjhi]
          · intro i _ hiS0
            have hjlo : j ∈ lo i := by
              by_contra h; exact hiS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hjhi : j ∈ hi i := Finset.mem_insert_of_mem hjlo
            simp [hjlo, hjhi]
        rw [hS0_sum]
        refine Finset.sum_congr rfl (fun i hiS0 => ?_)
        have hjlo : j ∉ lo i := (Finset.mem_filter.mp hiS0).2
        have h1 : lo (fl i) = insert j (lo i) := by rw [hlo_fl i]; dsimp only [tog]; rw [if_neg hjlo]
        have h2 : hi (fl i) = insert j (hi i) := by
          change insert b (lo (fl i)) = insert j (insert b (lo i))
          rw [h1, Finset.insert_comm]
        rw [← h1, ← h2, hw_hi i, hw_hi (fl i)]
      rw [hM_split, hR_split]
      refine Finset.sum_le_sum (fun i _ => pair_ineq K (w (lo i)) (w (lo (fl i)))
        (by have := hsumK i; change w (lo i) + w (hi i) = K at this; omega)
        (by have := hsumK (fl i); change w (lo (fl i)) + w (hi (fl i)) = K at this; omega))
  have hvalid_simp : (∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
      (∀ (S : Finset (Fin n)) (p : Nat),
        let L := (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x))) ∪
          S.image (fun i x => !(decide (i ∈ x)))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ Finset.univ.image (fun i x => !(decide (i ∈ x))), ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p)) ↔
      ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
        ∀ j : Fin n, ∃ u : Finset (Fin n), j ∉ u ∧ lost u < w u ∧ lost (insert j u) < w (insert j u) := by
    constructor <;> intro h lost hlt
    · have hk := (keeps_iff (Finset.univ.filter (fun x => lost x < w x))).mp (h lost hlt)
      intro j
      obtain ⟨u, hu, hju, hiu⟩ := hk j
      exact ⟨u, hju, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hiu).2⟩
    · refine (keeps_iff (Finset.univ.filter (fun x => lost x < w x))).mpr (fun j => ?_)
      obtain ⟨u, hju, h1, h2⟩ := h lost hlt j
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hju,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  rw [hvalid_simp]
  constructor
  · intro hvalid
    by_contra hlt
    push_neg at hlt
    let lost : Finset (Fin n) → ℕ := fun u =>
      if b ∉ u then (if w u ≤ w (insert b u) then w u else 0)
      else (if w (u.erase b) ≤ w u then 0 else w u)
    have hsum_lost : (∑ x : Finset (Fin n), lost x) = M := by
      rw [hsumW_j b lost, ← hpair_b]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hbu : b ∉ u := (Finset.mem_filter.mp hu).2
      have hbi : b ∈ insert b u := Finset.mem_insert_self b u
      have her : (insert b u).erase b = u := Finset.erase_insert hbu
      dsimp only [lost]
      rw [if_pos hbu, if_neg (not_not.mpr hbi), her]
      by_cases hle : w u ≤ w (insert b u)
      · rw [if_pos hle, if_pos hle, add_zero, min_eq_left hle]
      · rw [if_neg hle, if_neg hle, zero_add, min_eq_right (le_of_not_ge hle)]
    obtain ⟨u, hbu, h1, h2⟩ := hvalid lost (hsum_lost.symm ▸ hlt) b
    have hbi : b ∈ insert b u := Finset.mem_insert_self b u
    have her : (insert b u).erase b = u := Finset.erase_insert hbu
    dsimp only [lost] at h1 h2
    rw [if_pos hbu] at h1
    rw [if_neg (not_not.mpr hbi), her] at h2
    by_cases hle : w u ≤ w (insert b u)
    · rw [if_pos hle] at h1; omega
    · rw [if_neg hle] at h2; omega
  · intro hDM lost hlt j
    by_contra hno
    push_neg at hno
    have hpair_le : (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum
        (fun u => min (w u) (w (insert j u))) ≤ ∑ x : Finset (Fin n), lost x := by
      rw [hsumW_j j lost]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hju : j ∉ u := (Finset.mem_filter.mp hu).2
      by_cases h1 : lost u < w u
      · have h2 := hno u hju h1; omega
      · omega
    have hjM := hM_le_pair j
    omega

open scoped Classical in
lemma exists_matching_of_mult {v t K a : ℕ} (hv2 : 2 ≤ v)
    (F : Finset (Finset (Fin v))) (hF2 : ∀ e ∈ F, e.card = 2)
    (m : Finset (Fin v) → ℕ) (ht : F.sum m = t) :
    let R := Fin v × Fin t
    let U := Sum R (Fin ((v - 2) * t))
    let slots := fun e : Finset U => Finset.univ.filter (fun z : R => Sum.inl z ∈ e)
    let prize := fun z : R => prizeVal K (a + z.2.val)
    ∃ Q : Finset (Finset U),
      (∀ x : U, ∃! e, e ∈ Q ∧ x ∈ e) ∧
      (∀ e ∈ Q, e.card = 2 ∧
        ((slots e).card = 1 ∨ ((slots e).card = 2 ∧ (slots e).image Prod.fst ∈ F))) ∧
      Q.sum (fun e => if (slots e).card = 2 then (slots e).sum prize else 0) =
        ∑ u : Fin v, ∑ r ∈ Finset.range ((F.filter (fun e => u ∈ e)).sum m), prizeVal K (a + r) := by
  dsimp only
  let R := Fin v × Fin t
  let U := Sum R (Fin ((v - 2) * t))
  let slots : Finset U → Finset R := fun e => Finset.univ.filter (fun z : R => Sum.inl z ∈ e)
  let prize : R → ℕ := fun z => prizeVal K (a + z.2.val)
  set deg : Fin v → ℕ := fun u => (F.filter (fun e => u ∈ e)).sum m
  set Ssig := F.sigma (fun e => Finset.range (m e))
  have hSsig_card : Ssig.card = t := by
    rw [Finset.card_sigma]
    simpa using ht
  let eS : Fin t ≃ Ssig := Fintype.equivOfCardEq (by simp [hSsig_card])
  let pick : Fin t → Finset (Fin v) := fun j => (eS j).1.1
  have hpick_mem : ∀ j : Fin t, pick j ∈ F := fun j => (Finset.mem_sigma.mp (eS j).2).1
  have hpick_count : ∀ e ∈ F, (Finset.univ.filter (fun j : Fin t => pick j = e)).card = m e := by
    intro e he
    have hbij : (Finset.univ.filter (fun j : Fin t => pick j = e)).image eS =
        (Finset.range (m e)).attach.image (fun r =>
          (⟨⟨e, r.1⟩, Finset.mem_sigma.mpr ⟨he, r.2⟩⟩ : Ssig)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_attach, Subtype.exists]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hr : (eS j).1.2 ∈ Finset.range (m e) := by
          have h := (Finset.mem_sigma.mp (eS j).2).2
          simpa [pick, hj] using h
        refine ⟨(eS j).1.2, hr, ?_⟩
        apply Subtype.ext
        exact Sigma.ext hj.symm (by simp [pick, hj])
      · rintro ⟨r, hr, rfl⟩
        refine ⟨eS.symm ⟨⟨e, r⟩, Finset.mem_sigma.mpr ⟨he, hr⟩⟩, ?_, eS.apply_symm_apply _⟩
        change (eS (eS.symm ⟨⟨e, r⟩, _⟩)).1.1 = e
        rw [eS.apply_symm_apply]
    have h1 := congrArg Finset.card hbij
    rw [Finset.card_image_of_injective _ eS.injective,
      Finset.card_image_of_injective] at h1
    · simpa using h1
    · intro r1 r2 h
      have h2 := congrArg (fun p : Ssig => p.1.2) h
      dsimp only at h2
      exact Subtype.ext h2
  have hocc_card : ∀ u : Fin v,
      (Finset.univ.filter (fun j : Fin t => u ∈ pick j)).card = deg u := by
    intro u
    have hpart : Finset.univ.filter (fun j : Fin t => u ∈ pick j) =
        (F.filter (fun e => u ∈ e)).biUnion (fun e => Finset.univ.filter (fun j : Fin t => pick j = e)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hu; exact ⟨pick j, ⟨hpick_mem j, hu⟩, rfl⟩
      · rintro ⟨e, ⟨_, hue⟩, rfl⟩; exact hue
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun e he => hpick_count e (Finset.mem_filter.mp he).1)
    · intro e1 _ e2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdeg_le : ∀ u : Fin v, deg u ≤ t := fun u => by
    rw [← hocc_card u]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hsum_deg : ∑ u : Fin v, deg u = 2 * t := by
    calc
      ∑ u : Fin v, deg u
        = ∑ u : Fin v, ∑ e ∈ F, if u ∈ e then m e else 0 :=
            Finset.sum_congr rfl (fun u _ => by simp [deg, Finset.sum_filter])
      _ = ∑ e ∈ F, ∑ u : Fin v, if u ∈ e then m e else 0 := Finset.sum_comm
      _ = ∑ e ∈ F, e.card * m e := by
            refine Finset.sum_congr rfl (fun e _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 2; ext u; simp
      _ = ∑ e ∈ F, 2 * m e := Finset.sum_congr rfl (fun e he => by rw [hF2 e he])
      _ = 2 * t := by rw [← Finset.mul_sum, ht]
  let slotVal : Fin v → Fin t → ℕ := fun u j =>
    (Finset.univ.filter (fun j' : Fin t => j' < j ∧ u ∈ pick j')).card
  have hslotVal_lt : ∀ u j, u ∈ pick j → slotVal u j < deg u := by
    intro u j huj
    rw [← hocc_card u]
    refine Finset.card_lt_card ⟨fun j' hj' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2.2⟩, ?_⟩
    intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩)
    exact lt_irrefl j (Finset.mem_filter.mp this).2.1
  have hslotVal_mono : ∀ u j1 j2, u ∈ pick j1 → u ∈ pick j2 → j1 < j2 → slotVal u j1 < slotVal u j2 := by
    intro u j1 j2 h1 h2 hlt
    refine Finset.card_lt_card ⟨fun j' hj' => by
        rcases (Finset.mem_filter.mp hj').2 with ⟨h', hu'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h' hlt, hu'⟩, ?_⟩
    intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩)
    exact lt_irrefl j1 (Finset.mem_filter.mp this).2.1
  have hslotVal_inj : ∀ u j1 j2, u ∈ pick j1 → u ∈ pick j2 → slotVal u j1 = slotVal u j2 → j1 = j2 := by
    intro u j1 j2 h1 h2 heq
    rcases lt_trichotomy j1 j2 with h | h | h
    · exact absurd heq (ne_of_lt (hslotVal_mono u j1 j2 h1 h2 h))
    · exact h
    · exact absurd heq (ne_of_gt (hslotVal_mono u j2 j1 h2 h1 h))
  have hslotVal_surj : ∀ u (r : Fin t), r.val < deg u →
      ∃ j : Fin t, u ∈ pick j ∧ slotVal u j = r.val := by
    intro u r hr
    set occ := Finset.univ.filter (fun j : Fin t => u ∈ pick j)
    have himg : occ.image (fun j => slotVal u j) = Finset.range (deg u) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (hslotVal_lt u j (Finset.mem_filter.mp hj).2)
      · rw [Finset.card_range, Finset.card_image_of_injOn, hocc_card u]
        intro j1 h1 j2 h2 heq
        exact hslotVal_inj u j1 j2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
    have hmem : r.val ∈ occ.image (fun j => slotVal u j) := himg.symm ▸ Finset.mem_range.mpr hr
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hval⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2, hval⟩
  let edgeOf : Fin t → Finset U := fun j =>
    (pick j).attach.image (fun u =>
      Sum.inl (u.1, ⟨slotVal u.1 j, lt_of_lt_of_le (hslotVal_lt u.1 j u.2) (hdeg_le u.1)⟩))
  have hedge_card : ∀ j : Fin t, (edgeOf j).card = 2 := by
    intro j
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hF2 (pick j) (hpick_mem j)]
    · intro u1 u2 h
      injection h with hp
      exact Subtype.ext (congrArg Prod.fst hp)
  have hslots_edge : ∀ j : Fin t, slots (edgeOf j) =
      (pick j).attach.image (fun u =>
        (u.1, ⟨slotVal u.1 j, lt_of_lt_of_le (hslotVal_lt u.1 j u.2) (hdeg_le u.1)⟩)) := by
    intro j
    ext z
    simp only [slots, edgeOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨u, hu, h⟩; injection h with h'; exact ⟨u, hu, h'⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  have hslots_edge_card : ∀ j : Fin t, (slots (edgeOf j)).card = 2 := by
    intro j
    rw [hslots_edge j, Finset.card_image_of_injective]
    · rw [Finset.card_attach, hF2 (pick j) (hpick_mem j)]
    · intro u1 u2 h; exact Subtype.ext (congrArg Prod.fst h)
  have hslots_edge_fst : ∀ j : Fin t, (slots (edgeOf j)).image Prod.fst = pick j := by
    intro j
    rw [hslots_edge j]
    ext u
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨z, ⟨u', hu', rfl⟩, rfl⟩; exact hu'
    · intro hu; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hedge_disj : ∀ j1 j2 : Fin t, j1 ≠ j2 → Disjoint (edgeOf j1) (edgeOf j2) := by
    intro j1 j2 hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u2, _, h⟩
    injection h with hp
    have hu : u1.1 = u2.1 := (congrArg Prod.fst hp).symm
    have hv : slotVal u1.1 j1 = slotVal u2.1 j2 := by
      have := congrArg (fun z : R => z.2.val) hp
      exact this.symm
    rw [← hu] at hv
    have hu2' : u1.1 ∈ pick j2 := hu ▸ u2.2
    exact hne (hslotVal_inj u1.1 j1 j2 u1.2 hu2' hv)
  have hedge_inj : Function.Injective edgeOf := by
    intro j1 j2 heq
    by_contra hne
    have hdisj := hedge_disj j1 j2 hne
    have hne_e : (edgeOf j1).Nonempty := Finset.card_pos.mp (by rw [hedge_card j1]; omega)
    rcases hne_e with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
  set Qreal := Finset.univ.image edgeOf
  set usedR : Finset R := Finset.univ.filter (fun z : R => z.2.val < deg z.1)
  set remR : Finset R := Finset.univ.filter (fun z : R => deg z.1 ≤ z.2.val)
  have husedR_card : usedR.card = 2 * t := by
    have hpart : usedR = Finset.univ.biUnion (fun u : Fin v =>
        (Finset.univ.filter (fun r : Fin t => r.val < deg u)).image (fun r => (u, r))) := by
      ext ⟨u, r⟩
      simp only [usedR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h; exact ⟨u, r, h, rfl⟩
      · rintro ⟨_, _, h, heq⟩; injection heq with h1 h2; subst h1; subst h2; exact h
    rw [hpart, Finset.card_biUnion]
    · rw [← hsum_deg]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
      have hbij : (Finset.univ.filter (fun r : Fin t => r.val < deg u)).image Fin.val =
          Finset.range (deg u) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk (hdeg_le u)⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hremR_card : remR.card = (v - 2) * t := by
    have hdisj : Disjoint usedR remR := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    have hunion : usedR ∪ remR = Finset.univ := by
      ext z; simp only [usedR, remR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge z.2.val (deg z.1))
    have htot : usedR.card + remR.card = v * t := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hsub : 2 * t + (v - 2) * t = v * t := by
      have : 2 + (v - 2) = v := by omega
      calc 2 * t + (v - 2) * t = (2 + (v - 2)) * t := by ring
        _ = v * t := by rw [this]
    omega
  let eRem : remR ≃ Fin ((v - 2) * t) := Fintype.equivOfCardEq (by simp [hremR_card])
  let dummyOf : remR → Finset U := fun z => {Sum.inl z.1, Sum.inr (eRem z)}
  have hdummy_card : ∀ z : remR, (dummyOf z).card = 2 := fun z =>
    Finset.card_pair (by intro h; cases h)
  have hslots_dummy : ∀ z : remR, slots (dummyOf z) = {z.1} := by
    intro z
    ext w
    simp only [slots, dummyOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · injection h
      · cases h
    · rintro rfl; exact Or.inl rfl
  have hslots_dummy_card : ∀ z : remR, (slots (dummyOf z)).card = 1 := fun z => by
    rw [hslots_dummy z, Finset.card_singleton]
  set Qdummy := (Finset.univ : Finset remR).image dummyOf
  have hQR_disj : Disjoint Qreal Qdummy := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨z, _, heq⟩
    have hc1 := hslots_edge_card j
    have hc2 := hslots_dummy_card z
    rw [heq] at hc2
    omega
  refine ⟨Qreal ∪ Qdummy, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl z =>
      by_cases hz : z.2.val < deg z.1
      · obtain ⟨j, hj_mem, hj_val⟩ := hslotVal_surj z.1 z.2 hz
        refine ⟨edgeOf j, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩, ?_⟩
        · refine Finset.mem_image.mpr ⟨⟨z.1, hj_mem⟩, Finset.mem_attach _ _, ?_⟩
          congr 1; exact Prod.ext rfl (Fin.ext hj_val)
        · rintro e ⟨heQ, hze⟩
          rcases Finset.mem_union.mp heQ with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨j', _, rfl⟩
            rcases Finset.mem_image.mp hze with ⟨u', _, hu'⟩
            injection hu' with hp
            have hu_eq : u'.1 = z.1 := congrArg Prod.fst hp
            have hv_eq : slotVal u'.1 j' = z.2.val := congrArg (fun w : R => w.2.val) hp
            rw [hu_eq] at hv_eq
            have hzj' : z.1 ∈ pick j' := hu_eq ▸ u'.2
            have hjj' : j' = j := hslotVal_inj z.1 j' j hzj' hj_mem (hv_eq.trans hj_val.symm)
            rw [hjj']
          · rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
            have hmem : z ∈ slots (dummyOf w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hze⟩
            rw [hslots_dummy w, Finset.mem_singleton] at hmem
            have hwge : deg z.1 ≤ z.2.val := hmem ▸ (Finset.mem_filter.mp w.2).2
            omega
      · have hzrem : z ∈ remR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        refine ⟨dummyOf ⟨z, hzrem⟩,
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Finset.mem_insert_self _ _⟩, ?_⟩
        rintro e ⟨heQ, hze⟩
        rcases Finset.mem_union.mp heQ with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hze with ⟨u, _, hu⟩
          injection hu with hp
          have hu_eq : u.1 = z.1 := congrArg Prod.fst hp
          have hv_eq : slotVal u.1 j = z.2.val := congrArg (fun w : R => w.2.val) hp
          have hlt := hslotVal_lt u.1 j u.2
          rw [hu_eq] at hv_eq hlt; rw [hv_eq] at hlt
          omega
        · rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
          have hmem : z ∈ slots (dummyOf w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hze⟩
          rw [hslots_dummy w, Finset.mem_singleton] at hmem
          have hw : w = ⟨z, hzrem⟩ := Subtype.ext hmem.symm
          rw [hw]
    | inr y =>
      set w := eRem.symm y
      refine ⟨dummyOf w,
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)), ?_⟩, ?_⟩
      · simp only [dummyOf, Finset.mem_insert, Finset.mem_singleton]
        right; rw [eRem.apply_symm_apply]
      · rintro e ⟨heQ, hye⟩
        rcases Finset.mem_union.mp heQ with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hye with ⟨_, _, h⟩
          cases h
        · rcases Finset.mem_image.mp h2 with ⟨w', _, rfl⟩
          rcases Finset.mem_insert.mp hye with h | h
          · cases h
          · rw [Finset.mem_singleton] at h
            injection h with hy'
            have hww' : w' = w := by
              apply eRem.injective
              rw [hy'.symm, eRem.apply_symm_apply]
            rw [hww']
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      exact ⟨hedge_card j, Or.inr ⟨hslots_edge_card j, by rw [hslots_edge_fst j]; exact hpick_mem j⟩⟩
    · rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩
      exact ⟨hdummy_card z, Or.inl (hslots_dummy_card z)⟩
  · rw [Finset.sum_union hQR_disj]
    have hD0 : Qdummy.sum (fun e => if (slots e).card = 2 then (slots e).sum prize else 0) = 0 := by
      refine Finset.sum_eq_zero (fun e he => ?_)
      rcases Finset.mem_image.mp he with ⟨z, _, rfl⟩
      rw [hslots_dummy_card z]; simp
    rw [hD0, add_zero]
    rw [Finset.sum_image (fun a _ b _ h => hedge_inj h)]
    have hR1 : (∑ j : Fin t, if (slots (edgeOf j)).card = 2 then (slots (edgeOf j)).sum prize else 0) =
        ∑ j : Fin t, (slots (edgeOf j)).sum prize :=
      Finset.sum_congr rfl (fun j _ => by rw [if_pos (hslots_edge_card j)])
    rw [hR1]
    have hpart_used : Finset.univ.biUnion (fun j : Fin t => slots (edgeOf j)) = usedR := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, usedR, Finset.mem_filter]
      constructor
      · rintro ⟨j, hj⟩
        rw [hslots_edge j] at hj
        rcases Finset.mem_image.mp hj with ⟨u, _, hu⟩
        have hu1 : u.1 = z.1 := congrArg Prod.fst hu
        have hu2 : slotVal u.1 j = z.2.val := congrArg (fun w : R => w.2.val) hu
        have hlt := hslotVal_lt u.1 j u.2
        rw [hu1] at hu2 hlt; rw [hu2] at hlt
        exact hlt
      · intro hlt
        obtain ⟨j, hj_mem, hj_val⟩ := hslotVal_surj z.1 z.2 hlt
        refine ⟨j, ?_⟩
        rw [hslots_edge j]
        refine Finset.mem_image.mpr ⟨⟨z.1, hj_mem⟩, Finset.mem_attach _ _, ?_⟩
        exact Prod.ext rfl (Fin.ext hj_val)
    have hdisj_slots : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)) : Set (Fin t))
        (fun j => slots (edgeOf j)) := by
      intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact Finset.disjoint_left.mp (hedge_disj j1 j2 hne)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.sum_biUnion hdisj_slots, hpart_used]
    have hpart2 : usedR = Finset.univ.biUnion (fun u : Fin v =>
        (Finset.univ.filter (fun r : Fin t => r.val < deg u)).image (fun r => (u, r))) := by
      ext ⟨u, r⟩
      simp only [usedR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h; exact ⟨u, r, h, rfl⟩
      · rintro ⟨_, _, h, heq⟩; injection heq with h1 h2; subst h1; subst h2; exact h
    rw [hpart2, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
      have hbij : (Finset.univ.filter (fun r : Fin t => r.val < deg u)).image Fin.val =
          Finset.range (deg u) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk (hdeg_le u)⟩, hk, rfl⟩
      rw [← hbij, Finset.sum_image (fun a _ b _ h => Fin.ext h)]
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm

open scoped Classical in
lemma mult_of_matching {v t K a : ℕ} (hv2 : 2 ≤ v)
    (F : Finset (Finset (Fin v))) (hF2 : ∀ e ∈ F, e.card = 2)
    (Q : Finset (Finset (Sum (Fin v × Fin t) (Fin ((v - 2) * t)))))
    (hpart : ∀ x : Sum (Fin v × Fin t) (Fin ((v - 2) * t)), ∃! e, e ∈ Q ∧ x ∈ e)
    (hQ : ∀ e ∈ Q, e.card = 2 ∧
      ((Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).card = 1 ∨
        ((Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).card = 2 ∧
          (Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).image Prod.fst ∈ F))) :
    ∃ m : Finset (Fin v) → ℕ, F.sum m = t ∧
      Q.sum (fun e =>
        if (Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).card = 2
        then (Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).sum
          (fun z => prizeVal K (a + z.2.val))
        else 0) ≤
      ∑ u : Fin v, ∑ r ∈ Finset.range ((F.filter (fun e => u ∈ e)).sum m), prizeVal K (a + r) := by
  let R := Fin v × Fin t
  let U := Sum R (Fin ((v - 2) * t))
  let slots : Finset U → Finset R := fun e => Finset.univ.filter (fun z : R => Sum.inl z ∈ e)
  let dummies : Finset U → Finset (Fin ((v - 2) * t)) := fun e => Finset.univ.filter (fun y => Sum.inr y ∈ e)
  let prize : R → ℕ := fun z => prizeVal K (a + z.2.val)
  have he_split : ∀ e : Finset U, (slots e).card + (dummies e).card = e.card := by
    intro e
    have hdisj : Disjoint ((slots e).image Sum.inl) ((dummies e).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h
    have hunion : (slots e).image Sum.inl ∪ (dummies e).image Sum.inr = e := by
      ext x
      simp only [slots, dummies, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases x with
      | inl z =>
        constructor
        · rintro (⟨_, h, h2⟩ | ⟨_, _, h⟩)
          · injection h2 with hz; exact hz ▸ h
          · cases h
        · intro h; exact Or.inl ⟨z, h, rfl⟩
      | inr y =>
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, h, h2⟩)
          · cases h
          · injection h2 with hy; exact hy ▸ h
        · intro h; exact Or.inr ⟨y, h, rfl⟩
    conv_rhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hQ_disj : Set.PairwiseDisjoint (↑Q : Set (Finset U)) id := by
    intro e1 h1 e2 h2 hne
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hpart x with ⟨e, _, huniq⟩
    exact hne ((huniq e1 ⟨h1, hx1⟩).trans (huniq e2 ⟨h2, hx2⟩).symm)
  have hQ_slots_disj : Set.PairwiseDisjoint (↑Q : Set (Finset U)) slots := by
    intro e1 h1 e2 h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact Finset.disjoint_left.mp (hQ_disj h1 h2 hne)
      (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
  have hQ_dum_disj : Set.PairwiseDisjoint (↑Q : Set (Finset U)) dummies := by
    intro e1 h1 e2 h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact Finset.disjoint_left.mp (hQ_disj h1 h2 hne)
      (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  have hbiU_slots : Q.biUnion slots = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, slots, Finset.mem_filter, true_and]
    rcases hpart (Sum.inl z) with ⟨e, ⟨heQ, hze⟩, _⟩
    exact ⟨e, heQ, hze⟩
  have hbiU_dum : Q.biUnion dummies = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, dummies, Finset.mem_filter, true_and]
    rcases hpart (Sum.inr y) with ⟨e, ⟨heQ, hye⟩, _⟩
    exact ⟨e, heQ, hye⟩
  set Q1 := Q.filter (fun e => (slots e).card = 1)
  set Q2 := Q.filter (fun e => (slots e).card = 2)
  have hQ12_disj : Disjoint Q1 Q2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hQ12_union : Q1 ∪ Q2 = Q := by
    ext e
    simp only [Q1, Q2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro he
      rcases (hQ e he).2 with h1 | ⟨h2, _⟩
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
  have hsum_slots : Q1.card + 2 * Q2.card = v * t := by
    have h1 : Q.sum (fun e => (slots e).card) = v * t := by
      rw [← Finset.card_biUnion hQ_slots_disj, hbiU_slots, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← hQ12_union, Finset.sum_union hQ12_disj] at h1
    have s1 : Q1.sum (fun e => (slots e).card) = Q1.card := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const, smul_eq_mul, mul_one]
    have s2 : Q2.sum (fun e => (slots e).card) = 2 * Q2.card := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_dum : Q1.card = (v - 2) * t := by
    have h1 : Q.sum (fun e => (dummies e).card) = (v - 2) * t := by
      rw [← Finset.card_biUnion hQ_dum_disj, hbiU_dum, Finset.card_univ, Fintype.card_fin]
    rw [← hQ12_union, Finset.sum_union hQ12_disj] at h1
    have s1 : Q1.sum (fun e => (dummies e).card) = Q1.card := by
      have : ∀ e ∈ Q1, (dummies e).card = 1 := fun e he => by
        have hc := (hQ e (Finset.mem_filter.mp he).1).1
        have hs := (Finset.mem_filter.mp he).2
        have hsp := he_split e
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have s2 : Q2.sum (fun e => (dummies e).card) = 0 := by
      refine Finset.sum_eq_zero (fun e he => ?_)
      have hc := (hQ e (Finset.mem_filter.mp he).1).1
      have hs := (Finset.mem_filter.mp he).2
      have hsp := he_split e
      omega
    omega
  have hQ2_card : Q2.card = t := by
    have hsub : (v - 2) * t + 2 * t = v * t := by
      have : (v - 2) + 2 = v := by omega
      calc (v - 2) * t + 2 * t = ((v - 2) + 2) * t := by ring
        _ = v * t := by rw [this]
    omega
  let m : Finset (Fin v) → ℕ := fun f => (Q2.filter (fun e => (slots e).image Prod.fst = f)).card
  have hQ2_inF : ∀ e ∈ Q2, (slots e).image Prod.fst ∈ F := by
    intro e he
    rcases (hQ e (Finset.mem_filter.mp he).1).2 with h1 | ⟨_, hf⟩
    · have h2 : (slots e).card = 2 := (Finset.mem_filter.mp he).2
      exact absurd (h1.symm.trans h2) (by decide)
    · exact hf
  have hFm : F.sum m = t := by
    rw [← hQ2_card]
    have hpart2 : Q2 = F.biUnion (fun f => Q2.filter (fun e => (slots e).image Prod.fst = f)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro he; exact ⟨(slots e).image Prod.fst, hQ2_inF e he, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    conv_rhs => rw [hpart2]
    rw [Finset.card_biUnion]
    intro f1 _ f2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  refine ⟨m, hFm, ?_⟩
  have hQ_sum_eq : Q.sum (fun e => if (slots e).card = 2 then (slots e).sum prize else 0) =
      Q2.sum (fun e => (slots e).sum prize) := by
    rw [← Finset.sum_filter]
  rw [hQ_sum_eq]
  have hQ2_slots_disj : Set.PairwiseDisjoint (↑Q2 : Set (Finset U)) slots :=
    hQ_slots_disj.subset (by exact_mod_cast Finset.filter_subset _ Q)
  rw [← Finset.sum_biUnion hQ2_slots_disj]
  set covered := Q2.biUnion slots
  have hcov_part : covered = Finset.univ.biUnion (fun u : Fin v =>
      (Finset.univ.filter (fun r : Fin t => (u, r) ∈ covered)).image (fun r => (u, r))) := by
    ext ⟨u, r⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨u, r, h, rfl⟩
    · rintro ⟨_, _, h, heq⟩; exact heq ▸ h
  rw [hcov_part, Finset.sum_biUnion]
  · refine Finset.sum_le_sum (fun u _ => ?_)
    rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    set Su := Finset.univ.filter (fun r : Fin t => (u, r) ∈ covered)
    have hSu_card : Su.card = (F.filter (fun e => u ∈ e)).sum m := by
      have h1 : Su.card = (Q2.filter (fun e => u ∈ (slots e).image Prod.fst)).card := by
        have hSu_eq : Su.image (fun r => (u, r)) = Q2.biUnion (fun e => (slots e).filter (fun z => z.1 = u)) := by
          ext ⟨u', r⟩
          simp only [Su, covered, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion]
          constructor
          · rintro ⟨r', ⟨e, he, hze⟩, heq⟩
            injection heq with hu' hr'
            subst hu'; subst hr'
            exact ⟨e, he, hze, rfl⟩
          · rintro ⟨e, he, hze, rfl⟩
            exact ⟨r, ⟨e, he, hze⟩, rfl⟩
        have hdisj_u : Set.PairwiseDisjoint (↑Q2 : Set (Finset U))
            (fun e => (slots e).filter (fun z => z.1 = u)) := by
          intro e1 h1 e2 h2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact Finset.disjoint_left.mp (hQ2_slots_disj h1 h2 hne)
            (Finset.mem_filter.mp hz1).1 (Finset.mem_filter.mp hz2).1
        rw [← Finset.card_image_of_injective Su (f := fun r => (u, r)) (fun a b h => congrArg Prod.snd h),
          hSu_eq, Finset.card_biUnion hdisj_u]
        have hterm : ∀ e ∈ Q2, ((slots e).filter (fun z => z.1 = u)).card =
            if u ∈ (slots e).image Prod.fst then 1 else 0 := by
          intro e he
          have hcard2 : (slots e).card = 2 := (Finset.mem_filter.mp he).2
          have hfst2 : ((slots e).image Prod.fst).card = 2 := hF2 _ (hQ2_inF e he)
          have hinj_fst : Set.InjOn Prod.fst (↑(slots e) : Set R) := by
            have := Finset.card_image_iff.mp (hfst2.trans hcard2.symm)
            exact this
          split_ifs with hu
          · rcases Finset.mem_image.mp hu with ⟨z0, hz0, rfl⟩
            have hsing : (slots e).filter (fun z => z.1 = z0.1) = {z0} := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hz, hfst⟩; exact hinj_fst hz hz0 hfst
              · rintro rfl; exact ⟨hz0, rfl⟩
            rw [hsing, Finset.card_singleton]
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z hz hzu
            exact hu (Finset.mem_image.mpr ⟨z, hz, hzu⟩)
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1]
      have hpart_u : Q2.filter (fun e => u ∈ (slots e).image Prod.fst) =
          (F.filter (fun f => u ∈ f)).biUnion (fun f => Q2.filter (fun e => (slots e).image Prod.fst = f)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨he, hu⟩; exact ⟨(slots e).image Prod.fst, ⟨hQ2_inF e he, hu⟩, he, rfl⟩
        · rintro ⟨f, ⟨_, huf⟩, he, rfl⟩; exact ⟨he, huf⟩
      rw [hpart_u, Finset.card_biUnion]
      intro f1 _ f2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hSu_card]
    exact sum_antitone_subset_le_range (fun r => prizeVal K (a + r))
      (fun x y hxy => prizeVal_antitone K (by omega)) Su
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

open scoped Classical in
lemma main_equiv (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2 ^ (n - 1))
    (row : Fin (2 ^ (n - 1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (hF2 : ∀ e ∈ F, e.card = 2) (K D : ℕ) :
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p
    let valid := fun (D : Nat) (w : W → Nat) =>
      ∀ lost : W → Nat, (∑ x, lost x) < D →
        keeps (Finset.univ.filter (fun x => lost x < w x))
    let P := 2 ^ (n - 1)
    let lo := fun i : Fin P => (row i).val
    let hi := fun i : Fin P => insert b (lo i)
    let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
    let real := fun e : Finset (Fin v) =>
      Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
    let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
    let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
    let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
      ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
        valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
    works F K D ↔
      ∃ a l t : Nat, a + l + t = K ∧ (0 < t → F.Nonempty) ∧
        let k := K / 2
        let h := (K + 1) / 2
        let R := Fin v × Fin t
        let U := Sum R (Fin ((v - 2) * t))
        let slots := fun e : Finset U => Finset.univ.filter (fun z : R => Sum.inl z ∈ e)
        let prize := fun z : R => (if a + z.2.val < k then 1 else 0 : Nat) +
          (if a + z.2.val < h then 1 else 0 : Nat)
        ∃ Q : Finset (Finset U),
          (∀ x : U, ∃! e, e ∈ Q ∧ x ∈ e) ∧
          (∀ e ∈ Q, e.card = 2 ∧
            ((slots e).card = 1 ∨ ((slots e).card = 2 ∧ (slots e).image Prod.fst ∈ F))) ∧
          D + (P - v) * ((k - (a + l)) + ((a + l) - h)) + 2 * t + v * ((k - a) + (a - h)) ≤
            k * P + Q.sum (fun e => if (slots e).card = 2 then (slots e).sum prize else 0) := by
  dsimp only
  let P := 2 ^ (n - 1)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 : n - 1 = 0 := by omega
    have hP1 : P = 1 := by simp [P, h0]
    omega
  set lo : Fin P → Finset (Fin n) := fun i => (row i).val
  set hi : Fin P → Finset (Fin n) := fun i => insert b (lo i)
  let block : Finset (Fin P) → Finset (Finset (Fin n)) := fun s =>
    s.image lo ∪ (Finset.univ \ s).image hi
  let real : Finset (Fin v) → Finset (Fin P) := fun e =>
    Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
  set guard : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
  set typesF : Finset (Finset (Fin P)) := F.image real ∪ {Finset.univ, guard}
  have hlo_nb : ∀ i : Fin P, b ∉ lo i := fun i => (row i).2
  have hhi_b : ∀ i : Fin P, b ∈ hi i := fun i => Finset.mem_insert_self b (lo i)
  have hlo_inj : Function.Injective lo := fun i j h => row.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := by
    intro i j h; apply hlo_inj
    change insert b (lo i) = insert b (lo j) at h
    have h1 : (insert b (lo i)).erase b = lo i := Finset.erase_insert (hlo_nb i)
    have h2 : (insert b (lo j)).erase b = lo j := Finset.erase_insert (hlo_nb j)
    rw [← h1, ← h2, h]
  have hmem_block_lo : ∀ s i, lo i ∈ block s ↔ i ∈ s := by
    intro s i
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, _, h⟩)
      · exact hlo_inj h ▸ hj
      · exact False.elim (hlo_nb i (h ▸ hhi_b j))
    · intro hi'; exact Or.inl ⟨i, hi', rfl⟩
  have hmem_block_hi : ∀ s i, hi i ∈ block s ↔ i ∉ s := by
    intro s i
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, _, h⟩ | ⟨j, hj, h⟩)
      · exact False.elim (hlo_nb j (h.symm ▸ hhi_b i))
      · exact hhi_inj h ▸ hj
    · intro hi'; exact Or.inr ⟨i, hi', rfl⟩
  have hreal_inj : Set.InjOn real (↑F : Set (Finset (Fin v))) := by
    intro e1 _ e2 _ heq
    ext u
    have hi : (⟨u.val, lt_trans u.2 hvP⟩ : Fin P) ∈ real e1 ↔
        (⟨u.val, lt_trans u.2 hvP⟩ : Fin P) ∈ real e2 := by rw [heq]
    simp only [real, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    constructor
    · intro hu1
      rcases hi.mp ⟨u, hu1, rfl⟩ with ⟨u2, hu2, hval⟩
      exact (Fin.ext hval) ▸ hu2
    · intro hu2
      rcases hi.mpr ⟨u, hu2, rfl⟩ with ⟨u1, hu1, hval⟩
      exact (Fin.ext hval) ▸ hu1
  have huniv_ne_guard : (Finset.univ : Finset (Fin P)) ≠ guard := by
    intro h
    have h0 : (⟨0, lt_trans hv hvP⟩ : Fin P) ∈ guard := h ▸ Finset.mem_univ _
    have := (Finset.mem_filter.mp h0).2
    dsimp only at this; omega
  have huniv_not_real : (Finset.univ : Finset (Fin P)) ∉ F.image real := by
    intro h
    rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    have hvmem : (⟨v, hvP⟩ : Fin P) ∈ real e := he ▸ Finset.mem_univ _
    rcases (Finset.mem_filter.mp hvmem).2 with ⟨u, _, hu⟩
    dsimp only at hu; have := u.2; omega
  have hguard_not_real : guard ∉ F.image real := by
    intro h
    rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    have hvmem : (⟨v, hvP⟩ : Fin P) ∈ real e :=
      he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rcases (Finset.mem_filter.mp hvmem).2 with ⟨u, _, hu⟩
    dsimp only at hu; have := u.2; omega
  have hsum_types : ∀ f : Finset (Fin P) → ℕ,
      typesF.sum f = f Finset.univ + f guard + F.sum (fun e => f (real e)) := by
    intro f
    have hdisj : Disjoint (F.image real) {Finset.univ, guard} := by
      rw [Finset.disjoint_right]
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact huniv_not_real
      · rw [Finset.mem_singleton.mp h]; exact hguard_not_real
    rw [show typesF = F.image real ∪ {Finset.univ, guard} from rfl,
      Finset.sum_union hdisj, Finset.sum_pair huniv_ne_guard,
      Finset.sum_image hreal_inj]
    omega
  have hM_formula : ∀ (af : Finset (Fin P) → ℕ), typesF.sum af = K →
      let a := af Finset.univ
      let l := af guard
      let t := F.sum (fun e => af (real e))
      let w := fun x => typesF.sum (fun s => if x ∈ block s then af s else 0)
      a + l + t = K ∧
      (∀ i : Fin P, w (lo i) + w (hi i) = K) ∧
      (∑ i : Fin P, min (w (lo i)) (K - w (lo i))) +
          (P - v) * ((K / 2 - (a + l)) + ((a + l) - (K + 1) / 2)) + 2 * t +
          v * ((K / 2 - a) + (a - (K + 1) / 2)) =
        (K / 2) * P + ∑ u : Fin v, ∑ r ∈ Finset.range
          ((F.filter (fun e => u ∈ e)).sum (fun e => af (real e))), prizeVal K (a + r) := by
    intro af hK
    dsimp only
    set a := af Finset.univ
    set l := af guard
    set t := F.sum (fun e => af (real e))
    set w := fun x => typesF.sum (fun s => if x ∈ block s then af s else 0)
    have halt : a + l + t = K := by have := hsum_types af; omega
    have hw_sum : ∀ i : Fin P, w (lo i) + w (hi i) = K := by
      intro i
      simp only [w, hmem_block_lo, hmem_block_hi]
      rw [← Finset.sum_add_distrib]
      have : ∀ s ∈ typesF, (if i ∈ s then af s else 0) + (if i ∉ s then af s else 0) = af s := by
        intro s _; by_cases h : i ∈ s <;> simp [h]
      rw [Finset.sum_congr rfl this, hK]
    have hw_lo_hi : ∀ i : Fin P, v ≤ i.val → w (lo i) = a + l := by
      intro i hi_ge
      simp only [w, hmem_block_lo, hsum_types]
      have h1 : i ∈ (Finset.univ : Finset (Fin P)) := Finset.mem_univ i
      have h2 : i ∈ guard := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ge⟩
      have h3 : F.sum (fun e => if i ∈ real e then af (real e) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun e _ => ?_)
        have hnot : i ∉ real e := by
          intro hm; rcases (Finset.mem_filter.mp hm).2 with ⟨u, _, hu⟩; have := u.2; omega
        rw [if_neg hnot]
      rw [if_pos h1, if_pos h2, h3, add_zero]
    have hw_lo_lt : ∀ (u : Fin v),
        w (lo ⟨u.val, lt_trans u.2 hvP⟩) = a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)) := by
      intro u
      set i : Fin P := ⟨u.val, lt_trans u.2 hvP⟩
      simp only [w, hmem_block_lo, hsum_types]
      have h1 : i ∈ (Finset.univ : Finset (Fin P)) := Finset.mem_univ i
      have h2 : i ∉ guard := by
        intro hm; have := (Finset.mem_filter.mp hm).2; dsimp only [i] at this; have := u.2; omega
      have h3 : F.sum (fun e => if i ∈ real e then af (real e) else 0) =
          (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hiff : i ∈ real e ↔ u ∈ e := by
          simp only [real, Finset.mem_filter, Finset.mem_univ, true_and, i]
          constructor
          · rintro ⟨u', hu', hval⟩; exact (Fin.ext hval) ▸ hu'
          · intro hu; exact ⟨u, hu, rfl⟩
        by_cases h : u ∈ e <;> simp [hiff, h]
      rw [if_pos h1, if_neg h2, add_zero, h3]
    refine ⟨halt, hw_sum, ?_⟩
    set Slt := Finset.univ.filter (fun i : Fin P => i.val < v)
    have hdisj_g : Disjoint Slt guard := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    have hunion_g : Slt ∪ guard = Finset.univ := by
      ext i; simp only [Slt, guard, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge i.val v)
    have hSlt_bij : Slt = (Finset.univ : Finset (Fin v)).image (fun u : Fin v => (⟨u.val, lt_trans u.2 hvP⟩ : Fin P)) := by
      ext i
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨u, rfl⟩; exact u.2
    have hSlt_card : Slt.card = v := by
      rw [hSlt_bij, Finset.card_image_of_injective]
      · simp
      · intro a1 a2 h; exact Fin.ext (by simpa using congrArg Fin.val h)
    have hguard_card : guard.card = P - v := by
      have htot : Slt.card + guard.card = P := by
        rw [← Finset.card_union_of_disjoint hdisj_g, hunion_g, Finset.card_univ, Fintype.card_fin]
      omega
    have hM_split : (∑ i : Fin P, min (w (lo i)) (K - w (lo i))) =
        (∑ u : Fin v, min (a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)))
            (K - (a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e))))) +
        (P - v) * min (a + l) (K - (a + l)) := by
      rw [← hunion_g, Finset.sum_union hdisj_g]
      congr 1
      · rw [hSlt_bij, Finset.sum_image (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hw_lo_lt u]
      · have : guard.sum (fun i => min (w (lo i)) (K - w (lo i))) =
            guard.sum (fun _ => min (a + l) (K - (a + l))) :=
          Finset.sum_congr rfl (fun i hi => by rw [hw_lo_hi i (Finset.mem_filter.mp hi).2])
        rw [this, Finset.sum_const, hguard_card, smul_eq_mul]
    have hsum_deg : (∑ u : Fin v, (F.filter (fun e => u ∈ e)).sum (fun e => af (real e))) = 2 * t := by
      calc
        ∑ u : Fin v, (F.filter (fun e => u ∈ e)).sum (fun e => af (real e))
          = ∑ u : Fin v, ∑ e ∈ F, if u ∈ e then af (real e) else 0 :=
              Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_filter])
        _ = ∑ e ∈ F, ∑ u : Fin v, if u ∈ e then af (real e) else 0 := Finset.sum_comm
        _ = ∑ e ∈ F, e.card * af (real e) := by
              refine Finset.sum_congr rfl (fun e _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 2; ext u; simp
        _ = ∑ e ∈ F, 2 * af (real e) := Finset.sum_congr rfl (fun e he => by rw [hF2 e he])
        _ = 2 * t := by rw [← Finset.mul_sum]
    have hpart1 : (P - v) * min (a + l) (K - (a + l)) +
        (P - v) * ((K / 2 - (a + l)) + ((a + l) - (K + 1) / 2)) = (P - v) * (K / 2) := by
      rw [← mul_add, min_add_loss K (a + l) (by omega)]
    have hpart2 : (∑ u : Fin v, min (a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)))
            (K - (a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e))))) +
        v * ((K / 2 - a) + (a - (K + 1) / 2)) + 2 * t =
        v * (K / 2) + ∑ u : Fin v, ∑ r ∈ Finset.range
          ((F.filter (fun e => u ∈ e)).sum (fun e => af (real e))), prizeVal K (a + r) := by
      have hterm : ∀ u : Fin v,
          min (a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)))
              (K - (a + (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)))) +
            ((K / 2 - a) + (a - (K + 1) / 2)) +
            (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)) =
          K / 2 + ∑ r ∈ Finset.range ((F.filter (fun e => u ∈ e)).sum (fun e => af (real e))),
            prizeVal K (a + r) := by
        intro u
        have hle : (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)) ≤ t :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ F)
        exact min_add_sum_eq K a _ (by omega)
      have hsum_all := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin v))) rfl (fun u _ => hterm u)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hsum_deg] at hsum_all
      rw [mul_add]; exact hsum_all
    have hPsplit : (P - v) * (K / 2) + v * (K / 2) = (K / 2) * P := by
      have : (P - v) + v = P := by omega
      calc (P - v) * (K / 2) + v * (K / 2) = ((P - v) + v) * (K / 2) := by ring
        _ = P * (K / 2) := by rw [this]
        _ = (K / 2) * P := by ring
    rw [hM_split]
    omega
  constructor
  · rintro ⟨af, hK, hval⟩
    obtain ⟨halt, hw_sum, hMeq⟩ := hM_formula af hK
    dsimp only at halt hw_sum hMeq
    set a := af Finset.univ
    set l := af guard
    set t := F.sum (fun e => af (real e))
    have hDM : D ≤ ∑ i : Fin P, min (typesF.sum (fun s => if lo i ∈ block s then af s else 0))
        (K - typesF.sum (fun s => if lo i ∈ block s then af s else 0)) :=
      (valid_iff_sum_min b hn2 row K D _ hw_sum).mp hval
    have ht_nonempty : 0 < t → F.Nonempty := by
      intro htpos
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : t = 0 := by simp [t, hempty]
      omega
    by_cases hv2 : 2 ≤ v
    · obtain ⟨Q, hQpart, hQedge, hQsum⟩ :=
        exists_matching_of_mult (K := K) (a := a) hv2 F hF2 (fun e => af (real e)) rfl
      refine ⟨a, l, t, halt, ht_nonempty, Q, hQpart, hQedge, ?_⟩
      change D + (P - v) * ((K / 2 - (a + l)) + ((a + l) - (K + 1) / 2)) + 2 * t +
          v * ((K / 2 - a) + (a - (K + 1) / 2)) ≤
        (K / 2) * P + Q.sum (fun e =>
          if (Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).card = 2
          then (Finset.univ.filter (fun z : Fin v × Fin t => Sum.inl z ∈ e)).sum
            (fun z => prizeVal K (a + z.2.val))
          else 0)
      rw [hQsum]
      omega
    · have hv1 : v = 1 := by omega
      have hFemp : F = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]; intro he
        have hc := hF2 e he
        have hle : e.card ≤ 1 := by
          calc e.card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ e
            _ = 1 := by simp [hv1]
        omega
      have ht0 : t = 0 := by simp [t, hFemp]
      refine ⟨a, l, 0, by omega, fun h => by omega, ∅, ?_, by simp, ?_⟩
      · intro x
        cases x with
        | inl z => exact absurd z.2.2 (by omega)
        | inr y => exact absurd y.2 (by simp)
      · have hzero : (∑ u : Fin v, ∑ r ∈ Finset.range
            ((F.filter (fun e => u ∈ e)).sum (fun e => af (real e))), prizeVal K (a + r)) = 0 := by
          simp [hFemp]
        rw [ht0, hzero] at hMeq
        change D + (P - v) * ((K / 2 - (a + l)) + ((a + l) - (K + 1) / 2)) + 2 * 0 +
            v * ((K / 2 - a) + (a - (K + 1) / 2)) ≤ (K / 2) * P + (∅ : Finset _).sum _
        simp only [Finset.sum_empty, mul_zero, add_zero] at hMeq ⊢
        omega
  · rintro ⟨a, l, t, halt, ht_ne, Q, hQpart, hQedge, hQineq⟩
    by_cases hv2 : 2 ≤ v
    · obtain ⟨m, hFm, hQle⟩ := mult_of_matching (K := K) (a := a) hv2 F hF2 Q hQpart hQedge
      let af : Finset (Fin P) → ℕ := fun s =>
        if s = Finset.univ then a
        else if s = guard then l
        else if h : ∃ e ∈ F, real e = s then m (Classical.choose h) else 0
      have haf_univ : af Finset.univ = a := dif_pos rfl
      have haf_guard : af guard = l := by
        dsimp only [af]; rw [if_neg huniv_ne_guard.symm, if_pos rfl]
      have haf_real : ∀ e ∈ F, af (real e) = m e := by
        intro e he
        have h1 : real e ≠ Finset.univ := fun h => huniv_not_real (h ▸ Finset.mem_image_of_mem real he)
        have h2 : real e ≠ guard := fun h => hguard_not_real (h ▸ Finset.mem_image_of_mem real he)
        dsimp only [af]
        rw [if_neg h1, if_neg h2]
        have hex : ∃ e' ∈ F, real e' = real e := ⟨e, he, rfl⟩
        rw [dif_pos hex]
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = e := hreal_inj hspec.1 he hspec.2
        rw [heq]
      have hK : typesF.sum af = K := by
        rw [hsum_types af, haf_univ, haf_guard, Finset.sum_congr rfl haf_real, hFm, halt]
      obtain ⟨_, hw_sum, hMeq⟩ := hM_formula af hK
      dsimp only at hMeq
      refine ⟨af, hK, (valid_iff_sum_min b hn2 row K D _ hw_sum).mpr ?_⟩
      rw [haf_univ, haf_guard] at hMeq
      have hsum_eq : F.sum (fun e => af (real e)) = t := by
        rw [Finset.sum_congr rfl haf_real, hFm]
      have hdeg_eq : ∀ u : Fin v,
          (F.filter (fun e => u ∈ e)).sum (fun e => af (real e)) = (F.filter (fun e => u ∈ e)).sum m :=
        fun u => Finset.sum_congr rfl (fun e he => haf_real e (Finset.mem_filter.mp he).1)
      simp_rw [hsum_eq, hdeg_eq] at hMeq
      have hQineq' : D + (P - v) * ((K / 2 - (a + l)) + ((a + l) - (K + 1) / 2)) + 2 * t +
          v * ((K / 2 - a) + (a - (K + 1) / 2)) ≤
          (K / 2) * P + ∑ u : Fin v, ∑ r ∈ Finset.range ((F.filter (fun e => u ∈ e)).sum m),
            prizeVal K (a + r) := le_trans hQineq (Nat.add_le_add_left hQle _)
      change D ≤ ∑ i : Fin P, min (typesF.sum (fun s => if lo i ∈ block s then af s else 0))
          (K - typesF.sum (fun s => if lo i ∈ block s then af s else 0))
      omega
    · have hv1 : v = 1 := by omega
      have hFemp : F = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]; intro he
        have hc := hF2 e he
        have hle : e.card ≤ 1 := by
          calc e.card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ e
            _ = 1 := by simp [hv1]
        omega
      have ht0 : t = 0 := by
        by_contra h
        have := ht_ne (by omega)
        rw [hFemp] at this
        exact Finset.not_nonempty_empty this
      subst ht0
      have hQ0 : Q = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]; intro he
        have hc := (hQedge e he).1
        have hne : e.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨x, _⟩
        cases x with
        | inl z => exact absurd z.2.2 (by omega)
        | inr y => exact absurd y.2 (by simp)
      let af : Finset (Fin P) → ℕ := fun s =>
        if s = Finset.univ then a else if s = guard then l else 0
      have haf_univ : af Finset.univ = a := if_pos rfl
      have haf_guard : af guard = l := by
        dsimp only [af]; rw [if_neg huniv_ne_guard.symm, if_pos rfl]
      have hK : typesF.sum af = K := by
        rw [hsum_types af, haf_univ, haf_guard, hFemp, Finset.sum_empty]; omega
      obtain ⟨_, hw_sum, hMeq⟩ := hM_formula af hK
      dsimp only at hMeq
      refine ⟨af, hK, (valid_iff_sum_min b hn2 row K D _ hw_sum).mpr ?_⟩
      rw [haf_univ, haf_guard, hFemp] at hMeq
      simp only [Finset.sum_empty, Finset.filter_empty, Finset.range_zero, Finset.sum_const_zero,
        mul_zero, add_zero] at hMeq
      have hQineq' : D + (P - v) * ((K / 2 - (a + l)) + ((a + l) - (K + 1) / 2)) + 2 * 0 +
          v * ((K / 2 - a) + (a - (K + 1) / 2)) ≤ (K / 2) * P + 0 := by
        simpa [hQ0] using hQineq
      change D ≤ ∑ i : Fin P, min (typesF.sum (fun s => if lo i ∈ block s then af s else 0))
          (K - typesF.sum (fun s => if lo i ∈ block s then af s else 0))
      omega

end PEqualNP.Outside.L_meta_60341_aux

open PEqualNP.Outside.L_meta_60341_aux in
theorem PEqualNP.Outside.L_meta_60341 :
∀ n : Nat,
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

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
        ∀ K D : Nat, works F K D ↔
          ∃ a l t : Nat, a+l+t = K ∧ (0 < t → F.Nonempty) ∧
            let k := K/2
            let h := (K+1)/2
            let R := Fin v × Fin t
            let U := Sum R (Fin ((v-2)*t))
            let slots := fun e : Finset U => Finset.univ.filter (fun z : R => Sum.inl z ∈ e)
            let prize := fun z : R => (if a+z.2.val < k then 1 else 0 : Nat) +
              (if a+z.2.val < h then 1 else 0 : Nat)
            ∃ Q : Finset (Finset U),
              (∀ x : U, ∃! e, e ∈ Q ∧ x ∈ e) ∧
              (∀ e ∈ Q, e.card = 2 ∧
                ((slots e).card = 1 ∨ ((slots e).card = 2 ∧ (slots e).image Prod.fst ∈ F))) ∧
              D + (P-v)*((k-(a+l))+((a+l)-h)) + 2*t + v*((k-a)+(a-h)) ≤
                k*P + Q.sum (fun e => if (slots e).card = 2 then (slots e).sum prize else 0) := by
  intro n
  dsimp only
  intro v b hv hvP row F hF2 K D
  convert main_equiv n v b hv hvP row F hF2 K D
