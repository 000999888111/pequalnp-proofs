import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137849_aux

def H (m g : ℕ) : Bool := !(Nat.beq (m &&& g) 0)
def dl (m g : ℕ) : ℕ := m ^^^ (m &&& g)
def Sb (A a : ℕ) : Prop := ∀ i, A.testBit i = true → a.testBit i = true

theorem H_iff (m g : ℕ) : H m g = true ↔ ∃ i, m.testBit i = true ∧ g.testBit i = true := by
  unfold H
  constructor
  · intro h
    have h0 : m &&& g ≠ 0 := by
      intro h1; rw [h1] at h; simp at h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
    rw [Nat.testBit_land, Bool.and_eq_true] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, h1, h2⟩
    have h0 : m &&& g ≠ 0 := by
      intro h3
      have : (m &&& g).testBit i = true := by rw [Nat.testBit_land, h1, h2]; rfl
      rw [h3] at this; simp at this
    have : Nat.beq (m &&& g) 0 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.eq_of_beq_eq_true h)
    rw [this]; rfl

theorem H_mono {A a g g' : ℕ} (h : Sb A a) (hg : Sb g g') (hh : H A g = true) : H a g' = true := by
  rw [H_iff] at *
  obtain ⟨i, h1, h2⟩ := hh
  exact ⟨i, h i h1, hg i h2⟩

theorem Sb_dl {A a g : ℕ} (h : Sb A a) (hh : H A g = false) : Sb A (dl a g) := by
  intro i hi
  have : g.testBit i = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have := (H_iff A g).2 ⟨i, hi, hc⟩
    rw [hh] at this; exact Bool.noConfusion this
  unfold dl
  rw [Nat.testBit_xor, Nat.testBit_land, h i hi, this]; rfl

theorem Sb_refl (a : ℕ) : Sb a a := fun _ h => h

def gt (A B w g : ℕ) : ℕ := bif H A g && H B g then g ||| w else g

theorem Sb_gt {A B a b w g g' : ℕ} (hA : Sb A a) (hB : Sb B b) (hg : Sb g g') :
    Sb (gt A B w g) (gt a b w g') := by
  intro i hi
  unfold gt at *
  cases h : (H A g && H B g) with
  | false =>
    rw [h] at hi
    cases (H a g' && H b g') with
    | false => exact hg i hi
    | true => simp only [Bool.cond_true, Nat.testBit_lor, hg i hi, Bool.true_or]
  | true =>
    rw [h] at hi
    rw [Bool.and_eq_true] at h
    rw [H_mono hA hg h.1, H_mono hB hg h.2]
    simp only [Bool.and_self, Bool.cond_true, Nat.testBit_lor, Bool.or_eq_true] at hi ⊢
    exact hi.imp (hg i) id

theorem gt_comm (A B w g : ℕ) : gt A B w g = gt B A w g := by
  unfold gt; rw [Bool.and_comm]

def acc (A0 B0 A1 B1 A2 B2 O U : ℕ) : Bool :=
  H O (gt A2 B2 1024 (gt A1 B1 512 (gt A0 B0 256 U)))

def frc (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem frc_eq (n : ℕ) (f : ℕ → Bool) : frc n f = f n := by cases n <;> rfl

def nok (A0 B0 A1 B1 A2 B2 O : ℕ) : List ℕ → Bool
  | [] => false
  | U :: t => frc (gt A0 B0 256 U) fun g => frc (gt A1 B1 512 g) fun g =>
      bif H O (gt A2 B2 1024 g) then nok A0 B0 A1 B1 A2 B2 O t else true

theorem nok_spec {A0 B0 A1 B1 A2 B2 O : ℕ} : ∀ {ps : List ℕ}, nok A0 B0 A1 B1 A2 B2 O ps = true →
    ∃ U ∈ ps, acc A0 B0 A1 B1 A2 B2 O U = false
  | [], h => Bool.noConfusion h
  | U :: t, h => by
    simp only [nok, frc_eq] at h
    cases hc : H O (gt A2 B2 1024 (gt A1 B1 512 (gt A0 B0 256 U))) with
    | false => exact ⟨U, List.mem_cons_self, hc⟩
    | true =>
      rw [hc] at h
      obtain ⟨V, hV, h2⟩ := nok_spec (ps := t) h
      exact ⟨V, List.mem_cons_of_mem _ hV, h2⟩

def br (a b g : ℕ) (K : ℕ → ℕ → Bool → Bool) : Bool :=
  bif H a g && H b g then
    (frc (dl a g) fun a' => K a' b false) &&
      ((Nat.beq a b || (frc (dl b g) fun b' => K a b' false)) && K a b true)
  else K a b false

theorem br_sound {a b g : ℕ} {K : ℕ → ℕ → Bool → Bool} {R : ℕ → ℕ → Prop}
    (hR : ∀ A B, R A B → R B A)
    (hK : ∀ a b v, K a b v = true → ∀ A B, Sb A a → Sb B b → (H A g && H B g) = v → R A B → False)
    (h : br a b g K = true) : ∀ A B, Sb A a → Sb B b → R A B → False := by
  intro A B hA hB hr
  unfold br at h
  simp only [frc_eq] at h
  cases hab : (H a g && H b g) with
  | false =>
    rw [hab] at h
    refine hK a b false h A B hA hB ?_ hr
    by_contra hc
    rw [Bool.not_eq_false, Bool.and_eq_true] at hc
    rw [H_mono hA (Sb_refl g) hc.1, H_mono hB (Sb_refl g) hc.2] at hab
    exact Bool.noConfusion hab
  | true =>
    rw [hab] at h
    simp only [Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases hA0 : H A g with
    | false => exact hK _ _ _ h1 A B (Sb_dl hA hA0) hB (by rw [hA0]; rfl) hr
    | true =>
      cases hB0 : H B g with
      | false =>
        rcases h2 with h2 | h2
        · have hab' := Nat.eq_of_beq_eq_true h2
          subst hab'
          exact hK _ _ _ h1 B A (Sb_dl hB hB0) hA (by rw [hB0]; rfl) (hR _ _ hr)
        · exact hK _ _ _ h2 A B hA (Sb_dl hB hB0) (by rw [hA0, hB0]; rfl) hr
      | true => exact hK _ _ _ h3 A B hA hB (by rw [hA0, hB0]; rfl) hr

def srch (ps : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _, _, _ => false
  | I :: t, a0, b0, a1, b1, a2, b2, o =>
    br a0 b0 I fun a0 b0 v0 => frc (bif v0 then I ||| 256 else I) fun g1 => frc (dl o g1) fun o =>
      nok a0 b0 a1 b1 a2 b2 o ps ||
    br a1 b1 g1 fun a1 b1 v1 => frc (bif v1 then g1 ||| 512 else g1) fun g2 => frc (dl o g2) fun o =>
      nok a0 b0 a1 b1 a2 b2 o ps ||
    br a2 b2 g2 fun a2 b2 v2 => frc (bif v2 then g2 ||| 1024 else g2) fun g3 => frc (dl o g3) fun o =>
      nok a0 b0 a1 b1 a2 b2 o ps || srch ps t a0 b0 a1 b1 a2 b2 o

theorem Sb_lor (g w : ℕ) : Sb g (g ||| w) := by
  intro i h; rw [Nat.testBit_lor, h]; rfl

theorem Sb_step (A B w g : ℕ) : Sb g (gt A B w g) := by
  unfold gt; cases (H A g && H B g)
  · exact Sb_refl g
  · exact Sb_lor g w

theorem Hf {O g g' : ℕ} (h : Sb g g') (hh : H O g' = false) : H O g = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [H_mono (Sb_refl O) h hc] at hh; exact Bool.noConfusion hh

def Good (ps ns : List ℕ) (O A0 B0 A1 B1 A2 B2 : ℕ) : Prop :=
  (∀ U ∈ ps, acc A0 B0 A1 B1 A2 B2 O U = true) ∧ (∀ I ∈ ns, acc A0 B0 A1 B1 A2 B2 O I = false)

theorem nok_no {ps ns : List ℕ} {a0 b0 a1 b1 a2 b2 o A0 B0 A1 B1 A2 B2 O : ℕ}
    (h : nok a0 b0 a1 b1 a2 b2 o ps = true) (h0 : Sb A0 a0) (h0' : Sb B0 b0) (h1 : Sb A1 a1)
    (h1' : Sb B1 b1) (h2 : Sb A2 a2) (h2' : Sb B2 b2) (ho : Sb O o)
    (hg : Good ps ns O A0 B0 A1 B1 A2 B2) : False := by
  obtain ⟨U, hU, hf⟩ := nok_spec h
  have := hg.1 U hU
  unfold acc at this hf
  rw [H_mono ho (Sb_gt h2 h2' (Sb_gt h1 h1' (Sb_gt h0 h0' (Sb_refl U)))) this] at hf
  exact Bool.noConfusion hf

theorem srch_sound (ps : List ℕ) : ∀ (ns : List ℕ) (a0 b0 a1 b1 a2 b2 o : ℕ),
    srch ps ns a0 b0 a1 b1 a2 b2 o = true → ∀ A0 B0 A1 B1 A2 B2 O, Sb A0 a0 → Sb B0 b0 → Sb A1 a1 →
    Sb B1 b1 → Sb A2 a2 → Sb B2 b2 → Sb O o → Good ps ns O A0 B0 A1 B1 A2 B2 → False
  | [], _, _, _, _, _, _, _, h => Bool.noConfusion h
  | I :: t, a0, b0, a1, b1, a2, b2, o, h => by
    intro A0 B0 A1 B1 A2 B2 O h0 h0' h1 h1' h2 h2' ho hg
    unfold srch at h
    refine br_sound (R := fun A0 B0 => Good ps (I :: t) O A0 B0 A1 B1 A2 B2)
      ?_ ?_ h A0 B0 h0 h0' hg
    · intro A B hr
      unfold Good acc at *
      simpa only [gt_comm B A] using hr
    clear h h0 h0' hg A0 B0 a0 b0
    intro a0 b0 v0 h A0 B0 h0 h0' hv0 hg
    simp only [frc_eq, Bool.or_eq_true] at h
    have hI := hg.2 I List.mem_cons_self
    unfold acc at hI
    have e0 : (bif v0 then I ||| 256 else I) = gt A0 B0 256 I := by unfold gt; rw [hv0]
    rw [e0] at h
    have ho1 : Sb O (dl o (gt A0 B0 256 I)) :=
      Sb_dl ho (Hf (Sb_step _ _ _ _) (Hf (Sb_step _ _ _ _) hI))
    rcases h with h | h
    · exact nok_no h h0 h0' h1 h1' h2 h2' ho1 hg
    refine br_sound (R := fun A1 B1 => Good ps (I :: t) O A0 B0 A1 B1 A2 B2)
      ?_ ?_ h A1 B1 h1 h1' hg
    · intro A B hr
      unfold Good acc at *
      simpa only [gt_comm B A] using hr
    clear h h1 h1' hg hI A1 B1 a1 b1
    intro a1 b1 v1 h A1 B1 h1 h1' hv1 hg
    simp only [frc_eq, Bool.or_eq_true] at h
    have hI := hg.2 I List.mem_cons_self
    unfold acc at hI
    have e1 : (bif v1 then gt A0 B0 256 I ||| 512 else gt A0 B0 256 I) =
        gt A1 B1 512 (gt A0 B0 256 I) := by
      show _ = bif H A1 (gt A0 B0 256 I) && H B1 (gt A0 B0 256 I) then _ else _
      rw [hv1]
    rw [e1] at h
    have ho2 : Sb O (dl (dl o (gt A0 B0 256 I)) (gt A1 B1 512 (gt A0 B0 256 I))) :=
      Sb_dl ho1 (Hf (Sb_step _ _ _ _) hI)
    rcases h with h | h
    · exact nok_no h h0 h0' h1 h1' h2 h2' ho2 hg
    refine br_sound (R := fun A2 B2 => Good ps (I :: t) O A0 B0 A1 B1 A2 B2)
      ?_ ?_ h A2 B2 h2 h2' hg
    · intro A B hr
      unfold Good acc at *
      simpa only [gt_comm B A] using hr
    clear h h2 h2' hg hI A2 B2 a2 b2
    intro a2 b2 v2 h A2 B2 h2 h2' hv2 hg
    simp only [frc_eq, Bool.or_eq_true] at h
    have hI := hg.2 I List.mem_cons_self
    unfold acc at hI
    have e2 : (bif v2 then gt A1 B1 512 (gt A0 B0 256 I) ||| 1024 else gt A1 B1 512 (gt A0 B0 256 I)) =
        gt A2 B2 1024 (gt A1 B1 512 (gt A0 B0 256 I)) := by
      show _ = bif H A2 (gt A1 B1 512 (gt A0 B0 256 I)) && H B2 (gt A1 B1 512 (gt A0 B0 256 I))
        then _ else _
      rw [hv2]
    rw [e2] at h
    have ho3 := Sb_dl ho2 hI
    rcases h with h | h
    · exact nok_no h h0 h0' h1 h1' h2 h2' ho3 hg
    exact srch_sound ps t _ _ _ _ _ _ _ h A0 B0 A1 B1 A2 B2 O h0 h0' h1 h1' h2 h2' ho3
      ⟨hg.1, fun J hJ => hg.2 J (List.mem_cons_of_mem _ hJ)⟩

open PEqualNP.AndCount AndCountCircuit

theorem side_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v v' : Fin k → Bool) (h : ∀ j, j < i → v j = v' j) :
    sideTrue U B F i v = sideTrue U B F i v' := by
  unfold sideTrue
  refine decide_eq_decide.2 (or_congr Iff.rfl (exists_congr fun j => and_congr_right fun _ => ?_))
  exact and_congr_right fun hj => by rw [h j hj]

theorem fuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) : ∀ (d e : ℕ) (i : Fin C.size),
    i.val < d → i.val < e → gateValFuel C U d i = gateValFuel C U e i
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, e + 1, i, h1, h2 => by
    have hh : ∀ j, j < i → gateValFuel C U d j = gateValFuel C U e j := fun j hj =>
      fuel_eq C U d e j (by have : j.val < i.val := hj; omega) (by have : j.val < i.val := hj; omega)
    unfold gateValFuel
    rw [side_congr _ _ _ _ _ _ hh, side_congr U (C.rightVars i) _ _ _ _ hh]

theorem gate_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have : C.gateVal U i = gateValFuel C U (C.size + 1) i :=
    fuel_eq C U _ _ i i.isLt (Nat.lt_succ_of_lt i.isLt)
  rw [this]; rfl

open Classical in
noncomputable def sm {k : ℕ} (B : Finset (Fin 8)) (F : Finset (Fin k)) (i : ℕ) : ℕ :=
  Nat.ofBits (n := 11) fun j => decide ((∃ v ∈ B, v.val = j.val) ∨ ∃ g ∈ F, 8 + g.val = j.val ∧ g.val < i)

theorem sm_bit {k : ℕ} (hk : k ≤ 3) (B : Finset (Fin 8)) (F : Finset (Fin k)) (i j : ℕ) :
    (sm B F i).testBit j = true ↔ ((∃ v ∈ B, v.val = j) ∨ ∃ g ∈ F, 8 + g.val = j ∧ g.val < i) := by
  unfold sm
  by_cases hj : j < 11
  · rw [Nat.testBit_ofBits_lt _ _ hj, decide_eq_true_iff]
  · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_lt hj)]
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro (⟨v, _, hv⟩ | ⟨g, _, hg, _⟩)
      · have := v.isLt; omega
      · have := g.isLt; omega

def St (C : AndCountCircuit 8) (S : Finset (Fin 8)) (k g : ℕ) : Prop :=
  ∀ j, g.testBit j = true ↔ ((∃ v ∈ S, v.val = j) ∨
    ∃ i : Fin C.size, 8 + i.val = j ∧ i.val < k ∧ C.gateVal S i = true)

theorem H_side {C : AndCountCircuit 8} (hk : C.size ≤ 3) {S : Finset (Fin 8)} {g : ℕ} {i : Fin C.size}
    (h : St C S i.val g) (B : Finset (Fin 8)) (F : Finset (Fin C.size)) :
    H (sm B F i.val) g = sideTrue S B F i (C.gateVal S) := by
  rw [Bool.eq_iff_iff, H_iff]
  unfold sideTrue
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [sm_bit hk] at h1; rw [h j] at h2
    rcases h1 with ⟨v, hv, e⟩ | ⟨f, hf, e, hl⟩ <;> rcases h2 with ⟨w, hw, e'⟩ | ⟨f', e', hl', hv'⟩
    · exact Or.inl ⟨v, hv, by rwa [Fin.ext (e.trans e'.symm)]⟩
    · have := v.isLt; omega
    · have := w.isLt; omega
    · have : f = f' := Fin.ext (by omega)
      exact Or.inr ⟨f, hf, hl, by rw [this]; exact hv'⟩
  · rintro (⟨v, hv, hS⟩ | ⟨f, hf, hl, hv⟩)
    · exact ⟨v.val, (sm_bit hk _ _ _ _).2 (Or.inl ⟨v, hv, rfl⟩), (h _).2 (Or.inl ⟨v, hS, rfl⟩)⟩
    · exact ⟨8 + f.val, (sm_bit hk _ _ _ _).2 (Or.inr ⟨f, hf, rfl, hl⟩), (h _).2 (Or.inr ⟨f, rfl, hl, hv⟩)⟩

open Classical in
noncomputable def gl (C : AndCountCircuit 8) (i : ℕ) : ℕ :=
  if h : i < C.size then sm (C.leftVars ⟨i, h⟩) (C.leftGates ⟨i, h⟩) i else 0
open Classical in
noncomputable def gr (C : AndCountCircuit 8) (i : ℕ) : ℕ :=
  if h : i < C.size then sm (C.rightVars ⟨i, h⟩) (C.rightGates ⟨i, h⟩) i else 0

theorem St_step {C : AndCountCircuit 8} (hk : C.size ≤ 3) {S : Finset (Fin 8)} {g i : ℕ}
    (h : St C S i g) : St C S (i + 1) (gt (gl C i) (gr C i) (2 ^ (8 + i)) g) := by
  intro j
  by_cases hi : i < C.size
  · have e : (H (gl C i) g && H (gr C i) g) = C.gateVal S ⟨i, hi⟩ := by
      rw [gate_eq, gl, gr, dif_pos hi, dif_pos hi]
      rw [← H_side (i := ⟨i, hi⟩) hk h, ← H_side (i := ⟨i, hi⟩) hk h]
    unfold gt
    rw [e]
    cases hv : C.gateVal S ⟨i, hi⟩ with
    | false =>
      show g.testBit j = true ↔ _
      rw [h j]
      refine or_congr Iff.rfl (exists_congr fun f => and_congr_right fun _ => ?_)
      constructor
      · exact fun ⟨a, b⟩ => ⟨Nat.lt_succ_of_lt a, b⟩
      · rintro ⟨a, b⟩
        refine ⟨lt_of_le_of_ne (Nat.lt_succ_iff.1 a) ?_, b⟩
        intro hf
        have : f = ⟨i, hi⟩ := Fin.ext hf
        rw [this, hv] at b; exact Bool.noConfusion b
    | true =>
      show (g ||| 2 ^ (8 + i)).testBit j = true ↔ _
      rw [Nat.testBit_lor, Bool.or_eq_true, h j, Nat.testBit_two_pow, decide_eq_true_iff]
      constructor
      · rintro ((h1 | ⟨f, a, b, c⟩) | h2)
        · exact Or.inl h1
        · exact Or.inr ⟨f, a, Nat.lt_succ_of_lt b, c⟩
        · exact Or.inr ⟨⟨i, hi⟩, h2, Nat.lt_succ_self i, hv⟩
      · rintro (h1 | ⟨f, a, b, c⟩)
        · exact Or.inl (Or.inl h1)
        · by_cases hf : f.val = i
          · exact Or.inr (by omega)
          · exact Or.inl (Or.inr ⟨f, a, by omega, c⟩)
  · have e : gl C i = 0 := by rw [gl, dif_neg hi]
    have : H 0 g = false := by unfold H; rw [Nat.zero_and]; rfl
    unfold gt
    rw [e, this]
    show g.testBit j = true ↔ _
    rw [h j]
    refine or_congr Iff.rfl (exists_congr fun f => and_congr_right fun _ => and_congr_left fun _ => ?_)
    have := f.isLt; omega

def fs (m : ℕ) : Finset (Fin 8) := Finset.univ.filter fun v => m.testBit v.val = true

theorem eval_acc {C : AndCountCircuit 8} (hk : C.size ≤ 3) {m : ℕ} (hm : m < 256) :
    acc (gl C 0) (gr C 0) (gl C 1) (gr C 1) (gl C 2) (gr C 2) (sm C.outVars C.outGates 3) m =
      C.eval (fs m) := by
  have h0 : St C (fs m) 0 m := by
    intro j
    constructor
    · intro hj
      have hj8 : j < 8 := by
        by_contra hc
        have : m < 2 ^ j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_of_not_lt hc))
        rw [Nat.testBit_lt_two_pow this] at hj; exact Bool.noConfusion hj
      exact Or.inl ⟨⟨j, hj8⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨_, _, h, _⟩)
      · exact (Finset.mem_filter.1 hv).2
      · exact absurd h (Nat.not_lt_zero _)
  have h3 := St_step hk (St_step hk (St_step hk h0))
  unfold acc
  rw [Bool.eq_iff_iff, H_iff]
  unfold AndCountCircuit.eval
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [sm_bit hk] at h1
    have h2 := (h3 j).1 h2
    rcases h1 with ⟨v, hv, e⟩ | ⟨f, hf, e, hl⟩ <;> rcases h2 with ⟨w, hw, e'⟩ | ⟨f', e', hl', hv'⟩
    · exact Or.inl ⟨v, hv, by rwa [Fin.ext (e.trans e'.symm)]⟩
    · have := v.isLt; omega
    · have := w.isLt; omega
    · have : f = f' := Fin.ext (by omega)
      exact Or.inr ⟨f, hf, by rw [this]; exact hv'⟩
  · rintro (⟨v, hv, hS⟩ | ⟨f, hf, hv⟩)
    · exact ⟨v.val, (sm_bit hk _ _ _ _).2 (Or.inl ⟨v, hv, rfl⟩), (h3 _).2 (Or.inl ⟨v, hS, rfl⟩)⟩
    · have hl : f.val < 3 := lt_of_lt_of_le f.isLt hk
      exact ⟨8 + f.val, (sm_bit hk _ _ _ _).2 (Or.inr ⟨f, hf, rfl, hl⟩), (h3 _).2 (Or.inr ⟨f, rfl, hl, hv⟩)⟩

theorem sm_Sb {k : ℕ} (hk : k ≤ 3) (B : Finset (Fin 8)) (F : Finset (Fin k)) (i : ℕ) (hi : i ≤ 3) :
    Sb (sm B F i) (2 ^ (8 + i) - 1) := by
  intro j hj
  rw [sm_bit hk] at hj
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  rcases hj with ⟨v, _, e⟩ | ⟨f, _, e, hl⟩
  · have := v.isLt; omega
  · omega

theorem gl_Sb {C : AndCountCircuit 8} (hk : C.size ≤ 3) (i : ℕ) (hi : i ≤ 3) : Sb (gl C i) (2 ^ (8 + i) - 1) := by
  unfold gl; split
  · exact sm_Sb hk _ _ _ hi
  · intro j hj; rw [Nat.zero_testBit] at hj; exact Bool.noConfusion hj
theorem gr_Sb {C : AndCountCircuit 8} (hk : C.size ≤ 3) (i : ℕ) (hi : i ≤ 3) : Sb (gr C i) (2 ^ (8 + i) - 1) := by
  unfold gr; split
  · exact sm_Sb hk _ _ _ hi
  · intro j hj; rw [Nat.zero_testBit] at hj; exact Bool.noConfusion hj

def R8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
theorem mem_R8 : ∀ v : Fin 8, v ∈ R8 := by decide

def mis (M m : ℕ) : Bool := Nat.blt m 256 && R8.all fun v =>
  m.testBit v.val != R8.any fun a => m.testBit a.val && M.testBit (8 * v.val + a.val)

def outs (o : ℕ) : List ℕ → ℕ
  | [] => o
  | I :: t => outs (dl o I) t

def chk (M : ℕ) (ns ps : List ℕ) : Bool :=
  ns.all (mis M) &&
  (ps.all (fun U => ns.any fun I => R8.any fun u => !I.testBit u.val && Nat.beq U (I ||| 2 ^ u.val)) &&
    frc (outs 2047 ns) fun o => srch ps ns 255 255 511 511 1023 1023 o)

theorem outs_Sb {A0 B0 A1 B1 A2 B2 O : ℕ} : ∀ (ns : List ℕ) (o : ℕ), Sb O o →
    (∀ I ∈ ns, acc A0 B0 A1 B1 A2 B2 O I = false) → Sb O (outs o ns)
  | [], _, h, _ => h
  | I :: t, o, h, hh => outs_Sb t _ (Sb_dl h (Hf (Sb_step _ _ _ _) (Hf (Sb_step _ _ _ _)
      (Hf (Sb_step _ _ _ _) (hh I List.mem_cons_self))))) fun J hJ => hh J (List.mem_cons_of_mem _ hJ)

theorem main (adj : Fin 8 → Fin 8 → Prop) (M : ℕ) (ns ps : List ℕ)
    (hadj : ∀ a b : Fin 8, adj a b ↔ M.testBit (8 * a.val + b.val) = true)
    (hc : chk M ns ps = true) : ¬ ∃ C : AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧
      ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
        C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true := by
  rintro ⟨C, -, hk, hC⟩
  unfold chk at hc
  simp only [Bool.and_eq_true, frc_eq] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have mem : ∀ (m : ℕ) (v : Fin 8), v ∈ fs m ↔ m.testBit v.val = true := by
    intro m v; unfold fs; simp
  have key : ∀ I ∈ ns, I < 256 ∧ C.eval (fs I) = false ∧
      ∀ u : Fin 8, u ∉ fs I → C.eval (insert u (fs I)) = true := by
    intro I hI
    have hm := List.all_eq_true.1 c1 I hI
    unfold mis at hm
    rw [Bool.and_eq_true] at hm
    have hv : ∀ v : Fin 8, I.testBit v.val = true ↔ ¬ ∃ a ∈ fs I, adj v a := by
      intro v
      have h1 := List.all_eq_true.1 hm.2 v (mem_R8 v)
      have h2 : (R8.any fun a => I.testBit a.val && M.testBit (8 * v.val + a.val)) = true ↔
          ∃ a ∈ fs I, adj v a := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨a, _, ha⟩
          rw [Bool.and_eq_true] at ha
          exact ⟨a, (mem _ _).2 ha.1, (hadj _ _).2 ha.2⟩
        · rintro ⟨a, ha, hb⟩
          exact ⟨a, mem_R8 a, by rw [(mem _ _).1 ha, (hadj _ _).1 hb]; rfl⟩
      rw [← h2]
      revert h1
      cases I.testBit v.val <;> cases (R8.any fun a => I.testBit a.val && M.testBit (8 * v.val + a.val)) <;> decide
    refine ⟨by have h := hm.1; rwa [Nat.blt_eq] at h, hC (fs I) ⟨?_, ?_⟩⟩
    · intro a ha b hb hab
      exact (hv a).1 ((mem _ _).1 ha) ⟨b, hb, hab⟩
    · intro u hu
      by_contra hcc
      exact hu ((mem _ _).2 ((hv u).2 hcc))
  have hneg : ∀ I ∈ ns, acc (gl C 0) (gr C 0) (gl C 1) (gr C 1) (gl C 2) (gr C 2)
      (sm C.outVars C.outGates 3) I = false := by
    intro I hI
    rw [eval_acc hk (key I hI).1]; exact (key I hI).2.1
  refine srch_sound ps ns _ _ _ _ _ _ _ c3 (gl C 0) (gr C 0) (gl C 1) (gr C 1) (gl C 2) (gr C 2)
    (sm C.outVars C.outGates 3) (gl_Sb hk 0 (by omega)) (gr_Sb hk 0 (by omega)) (gl_Sb hk 1 (by omega))
    (gr_Sb hk 1 (by omega)) (gl_Sb hk 2 (by omega)) (gr_Sb hk 2 (by omega))
    (outs_Sb ns _ (sm_Sb hk _ _ 3 (le_refl 3)) hneg) ⟨?_, hneg⟩
  intro U hU
  obtain ⟨I, hI, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 c2 U hU)
  obtain ⟨u, _, h3⟩ := List.any_eq_true.1 h2
  rw [Bool.and_eq_true] at h3
  have hUe := Nat.eq_of_beq_eq_true h3.2
  have hu : u ∉ fs I := by
    rw [mem]; intro h; rw [h] at h3; exact Bool.noConfusion h3.1
  have hlt : U < 256 := by
    rw [hUe]
    exact Nat.or_lt_two_pow (n := 8) (key I hI).1 (Nat.pow_lt_pow_right (by omega) u.isLt)
  have hins : fs U = insert u (fs I) := by
    ext v
    rw [Finset.mem_insert, mem, mem, hUe, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_iff, or_comm]
    exact or_congr ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩ Iff.rfl
  rw [eval_acc hk hlt, hins]
  exact (key I hI).2.2 u hu

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
theorem hadj : ∀ a b : Fin 8, ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)) ↔ Nat.testBit 8975276767805796622 (8 * a.val + b.val) = true := by decide +kernel

end PEqualNP.Outside.L_meta_137849_aux

theorem PEqualNP.Outside.L_meta_137849 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro h
  exact PEqualNP.Outside.L_meta_137849_aux.main _ 8975276767805796622 [130, 97, 129, 81, 20, 14, 40] [21, 22, 28, 41, 42, 44, 52, 56, 84, 104, 131, 133, 134, 137, 138, 145, 146, 148, 161, 162, 168, 193, 194, 15, 30, 46, 78, 83, 85, 89, 99, 101, 105, 113, 142, 209, 225]
    PEqualNP.Outside.L_meta_137849_aux.hadj (by decide +kernel) h
