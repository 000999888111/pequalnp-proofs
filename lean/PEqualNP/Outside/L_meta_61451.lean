import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61451

private abbrev Pt := Fin 5 × Fin 5
private abbrev S := Set Pt
private abbrev G := S × S × Bool
private abbrev Inputs := List (Set (Fin 5))

private def tab (i j : Fin 5) : Bool :=
  Nat.testBit 25831617 (5 * i.val + j.val)

private def target : S :=
  {p | tab p.1 p.2 = true}

private def free : Set S :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
       (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

private def result (g : G) : S :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

private def step (A : Set S) (g : G) : Set S :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = result g}

private def rel (D : Finset S) (p q : Pt) : Prop :=
  ∀ t ∈ D, p ∈ t → q ∈ t

private def entails (D E : Finset S) : Prop :=
  ∀ p q : Pt, rel D p q → rel E p q

private theorem entails_trans {D E F : Finset S}
    (h₁ : entails D E) (h₂ : entails E F) :
    entails D F := by
  intro p q h
  exact h₂ p q (h₁ p q h)

private def replace [DecidableEq S] (s a b : S)
    (D : Finset S) : Finset S :=
  if s ∈ D then insert a (insert b (D.erase s)) else D

private theorem replace_card [DecidableEq S]
    (s a b : S) (D : Finset S) :
    (replace s a b D).card ≤ D.card + 1 := by
  unfold replace
  split
  · rename_i hs
    have h₁ :
        (insert b (D.erase s)).card ≤ (D.erase s).card + 1 :=
      Finset.card_insert_le _ _
    have h₂ :
        (insert a (insert b (D.erase s))).card ≤
          (insert b (D.erase s)).card + 1 :=
      Finset.card_insert_le _ _
    have h₃ : (D.erase s).card = D.card - 1 :=
      Finset.card_erase_of_mem hs
    have h₄ : 0 < D.card :=
      Finset.card_pos.mpr ⟨s, hs⟩
    omega
  · omega

private theorem replace_union [DecidableEq S]
    (s a b : S) (L R : Finset S) (hs : s ∈ L ∪ R) :
    replace s a b L ∪ replace s a b R =
      replace s a b (L ∪ R) := by
  ext x
  by_cases hL : s ∈ L <;> by_cases hR : s ∈ R <;>
    by_cases hx : x = s <;>
    simp_all [replace, Finset.mem_erase] <;> tauto

private theorem replace_nonempty [DecidableEq S]
    (s a b : S) (D : Finset S) (hD : D.Nonempty) :
    (replace s a b D).Nonempty := by
  by_cases hs : s ∈ D
  · exact ⟨a, by simp [replace, hs]⟩
  · simpa [replace, hs] using hD

private theorem replace_entails [DecidableEq S]
    (g : G) (D : Finset S) :
    entails (replace (result g) g.1 g.2.1 D) D := by
  intro p q hp x hx hpx
  by_cases hs : result g ∈ D
  · by_cases he : x = result g
    · subst x
      have ha := hp g.1 (by simp [replace, hs])
      have hb := hp g.2.1 (by simp [replace, hs])
      cases hg : g.2.2 <;>
        simp [result, hg] at hpx ⊢ <;> aesop
    · exact hp x (by simp [replace, hs, he, hx]) hpx
  · exact hp x (by simp [replace, hs, hx]) hpx

private theorem replace_disjoint [DecidableEq S]
    (s a b : S) (L R : Finset S)
    (hd : Disjoint L R)
    (he : (replace s a b L ∪ replace s a b R).card =
      (L ∪ R).card + 1) :
    Disjoint (replace s a b L) (replace s a b R) := by
  have hsum : (L ∪ R).card = L.card + R.card :=
    Finset.card_union_of_disjoint hd
  have hsum' :
      (replace s a b L).card + (replace s a b R).card ≤
        L.card + R.card + 1 := by
    by_cases hs : s ∈ L
    · have hn : s ∉ R := fun hr =>
        (Finset.disjoint_left.mp hd) hs hr
      have h := replace_card s a b L
      have hR : replace s a b R = R := by
        simp [replace, hn]
      rw [hR]
      omega
    · have h := replace_card s a b R
      have hL : replace s a b L = L := by
        simp [replace, hs]
      rw [hL]
      omega
  have hi := Finset.card_union_add_card_inter
    (replace s a b L) (replace s a b R)
  apply Finset.disjoint_left.mpr
  intro x hxL hxR
  have hp :
      0 < (replace s a b L ∩ replace s a b R).card :=
    Finset.card_pos.mpr
      ⟨x, Finset.mem_inter.mpr ⟨hxL, hxR⟩⟩
  omega

set_option maxHeartbeats 5000000 in
private theorem trace [DecidableEq S] (gs : List G)
    (L R : Finset S)
    (h : ∀ t ∈ L ∪ R, t ∈ gs.foldl step free) :
    ∃ U V : Finset S,
      (∀ t ∈ U ∪ V, t ∈ free) ∧
      entails U L ∧ entails V R ∧
      (U ∪ V).card ≤ (L ∪ R).card + gs.length ∧
      (Disjoint L R →
        (U ∪ V).card = (L ∪ R).card + gs.length →
        Disjoint U V) ∧
      (L.Nonempty → U.Nonempty) ∧
      (R.Nonempty → V.Nonempty) := by
  classical
  induction gs using List.reverseRecOn generalizing L R with
  | nil =>
    refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h
    · exact fun _ _ hp => hp
    · exact fun _ _ hp => hp
    · simp
    · exact fun hd _ => hd
    · exact fun hn => hn
    · exact fun hn => hn
  | append_singleton gs g ih =>
    rw [List.foldl_append] at h
    change ∀ t ∈ L ∪ R, t ∈ step (gs.foldl step free) g at h
    by_cases hall : ∀ t ∈ L ∪ R, t ∈ gs.foldl step free
    · obtain ⟨U, V, hf, hu, hv, hc, hd, hnU, hnV⟩ :=
        ih L R hall
      refine ⟨U, V, hf, hu, hv, ?_, ?_, hnU, hnV⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro _ he
        simp only [List.length_append, List.length_singleton] at he
        omega
    · push_neg at hall
      obtain ⟨t, ht, htn⟩ := hall
      have hx := h t ht
      change t ∈ gs.foldl step free ∨
        (g.1 ∈ gs.foldl step free ∧
         g.2.1 ∈ gs.foldl step free ∧ t = result g) at hx
      rcases hx with hx | ⟨ha, hb, he⟩
      · exact (htn hx).elim
      · subst t
        let L' := replace (result g) g.1 g.2.1 L
        let R' := replace (result g) g.1 g.2.1 R
        have heq : L' ∪ R' =
            replace (result g) g.1 g.2.1 (L ∪ R) :=
          replace_union (result g) g.1 g.2.1 L R ht
        have hav : ∀ x ∈ L' ∪ R', x ∈ gs.foldl step free := by
          intro x hx
          rw [heq] at hx
          simp only [replace, ht, if_true, Finset.mem_insert,
            Finset.mem_erase] at hx
          rcases hx with rfl | rfl | ⟨hne, hx⟩
          · exact ha
          · exact hb
          · have hy := h x hx
            change x ∈ gs.foldl step free ∨
              (g.1 ∈ gs.foldl step free ∧
               g.2.1 ∈ gs.foldl step free ∧ x = result g) at hy
            rcases hy with hy | ⟨_, _, hy⟩
            · exact hy
            · exact (hne hy).elim
        have hrep : (L' ∪ R').card ≤ (L ∪ R).card + 1 := by
          rw [heq]
          exact replace_card (result g) g.1 g.2.1 (L ∪ R)
        obtain ⟨U, V, hf, hu, hv, hc, hd, hnU, hnV⟩ :=
          ih L' R' hav
        refine ⟨U, V, hf,
          entails_trans hu (replace_entails g L),
          entails_trans hv (replace_entails g R),
          ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · intro hdis he
          simp only [List.length_append, List.length_singleton] at he
          have he₁ : (L' ∪ R').card = (L ∪ R).card + 1 := by
            omega
          have he₂ : (U ∪ V).card = (L' ∪ R').card + gs.length := by
            omega
          exact hd
            (replace_disjoint (result g) g.1 g.2.1 L R hdis he₁)
            he₂
        · intro hn
          exact hnU (replace_nonempty (result g) g.1 g.2.1 L hn)
        · intro hn
          exact hnV (replace_nonempty (result g) g.1 g.2.1 R hn)

private def rowRel (r : Inputs) (i j : Fin 5) : Prop :=
  ∀ a ∈ r, i ∈ a → j ∈ a

private theorem rowRel_refl (r : Inputs) (i : Fin 5) :
    rowRel r i i := by
  intro a _ h
  exact h

private theorem rowRel_nil (i j : Fin 5) :
    rowRel [] i j ↔ True := by
  simp [rowRel]

private theorem rowRel_cons (a : Set (Fin 5)) (r : Inputs)
    (i j : Fin 5) :
    rowRel (a :: r) i j ↔ (i ∈ a → j ∈ a) ∧ rowRel r i j := by
  constructor
  · intro h
    exact ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩
  · rintro ⟨ha, hr⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hr b hb

private theorem rowRel_append (r s : Inputs) (i j : Fin 5) :
    rowRel (r ++ s) i j ↔ rowRel r i j ∧ rowRel s i j := by
  constructor
  · intro h
    exact ⟨
      fun a ha => h a (List.mem_append.mpr (Or.inl ha)),
      fun a ha => h a (List.mem_append.mpr (Or.inr ha))⟩
  · rintro ⟨hr, hs⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hr a ha
    · exact hs a ha

private theorem splitList (l : List S)
    (h : ∀ t ∈ l, t ∈ free) :
    ∃ r c : Inputs,
      r.length + c.length = l.length ∧
      ∀ p q : Pt,
        rowRel r p.1 q.1 → rowRel c p.2 q.2 →
        ∀ t ∈ l, p ∈ t → q ∈ t := by
  induction l with
  | nil =>
    refine ⟨[], [], rfl, ?_⟩
    intro p q hp hq t ht
    simp at ht
  | cons t ts ih =>
    obtain ⟨r, c, hlen, hm⟩ :=
      ih (fun x hx => h x (by simp [hx]))
    have hf := h t (by simp)
    change (∃ a : Set (Fin 5), t = {p : Pt | p.1 ∈ a}) ∨
      (∃ a : Set (Fin 5), t = {p : Pt | p.2 ∈ a}) at hf
    rcases hf with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨a :: r, c, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro p q hp hq z hz hzp
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp a (by simp) hzp
        · exact hm p q (fun x hx => hp x (by simp [hx])) hq z hz hzp
    · refine ⟨r, b :: c, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro p q hp hq z hz hzp
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hq b (by simp) hzp
        · exact hm p q hp (fun x hx => hq x (by simp [hx])) z hz hzp

private theorem splitSupport (D : Finset S)
    (h : ∀ t ∈ D, t ∈ free) :
    ∃ r c : Inputs,
      r.length + c.length = D.card ∧
      ∀ p q : Pt,
        rowRel r p.1 q.1 → rowRel c p.2 q.2 → rel D p q := by
  obtain ⟨r, c, hlen, hm⟩ := splitList D.toList (by
    intro t ht
    exact h t (by simpa using ht))
  refine ⟨r, c, ?_, ?_⟩
  · simpa using hlen
  · intro p q hp hq t ht hpt
    exact hm p q hp hq t (by simpa using ht) hpt

private def allF (n : Nat) (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

private def anyF (n : Nat) (f : Fin n → Bool) : Bool :=
  (List.finRange n).any f

private theorem allF_true (n : Nat) (f : Fin n → Bool) :
    allF n f = true ↔ ∀ i, f i = true := by
  simp [allF, List.all_eq_true]

private theorem anyF_true (n : Nat) (f : Fin n → Bool) :
    anyF n f = true ↔ ∃ i, f i = true := by
  simp [anyF, List.any_eq_true]

private theorem band_true (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem bor_true (a b : Bool) :
    (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private theorem beq_true (a b : Bool) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bnotand_true (a b : Bool) :
    (!(a && b)) = true ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

private theorem bfalse_true :
    (false = true) ↔ False := by
  decide

private def bimp (a b : Bool) : Bool :=
  if a then b else true

private theorem bimp_true (a b : Bool) :
    bimp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private def allB (f : Bool → Bool) : Bool :=
  f false && f true

private theorem allB_true (f : Bool → Bool) :
    allB f = true ↔ ∀ b, f b = true := by
  rw [allB, band_true]
  constructor
  · intro h b
    cases b
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h false, h true⟩

private theorem tab_sym :
    ∀ i j : Fin 5, tab i j = tab j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem row_witness :
    ∀ i j : Fin 5, i ≠ j →
      ∃ k : Fin 5, tab i k = true ∧ tab j k = false := by
  have h :
      allF 5 (fun i =>
        allF 5 (fun j =>
          bimp (!(i == j))
            (anyF 5 (fun k => tab i k && !(tab j k))))) = true := by
    decide
  intro i j hij
  have h₁ := (allF_true _ _).mp h i
  have h₂ := (allF_true _ _).mp h₁ j
  have h₃ : (!(i == j)) = true := by
    simp [hij]
  have h₄ := (bimp_true _ _).mp h₂ h₃
  obtain ⟨k, hk⟩ := (anyF_true _ _).mp h₄
  have hh := (band_true _ _).mp hk
  refine ⟨k, hh.1, ?_⟩
  cases he : tab j k <;> simp_all

private def anti (r : Inputs) : Prop :=
  ∀ i j : Fin 5, rowRel r i j → i = j

private theorem antichains (r c : Inputs)
    (hm : ∀ p q : Pt,
      rowRel r p.1 q.1 → rowRel c p.2 q.2 →
      p ∈ target → q ∈ target) :
    anti r ∧ anti c := by
  constructor
  · intro i j hr
    by_contra hn
    obtain ⟨k, hi, hj⟩ := row_witness i j hn
    have hh : tab j k = true :=
      hm (i, k) (j, k) hr (rowRel_refl c k) hi
    rw [hj] at hh
    contradiction
  · intro i j hc
    by_contra hn
    obtain ⟨k, hi, hj⟩ := row_witness i j hn
    have hi' : tab k i = true := (tab_sym k i).trans hi
    have hj' : tab k j = false := (tab_sym k j).trans hj
    have hh : tab k j = true :=
      hm (k, i) (k, j) (rowRel_refl r k) hc hi'
    rw [hj'] at hh
    contradiction

private def code (a b c d : Bool) : Fin 16 :=
  ⟨(if a then 1 else 0) +
    (if b then 2 else 0) +
    (if c then 4 else 0) +
    (if d then 8 else 0), by
      cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

private def proj (side : Bool) (k : Fin 5)
    (x y : Fin 16) : Bool :=
  let m := if side then 16 - 2 ^ k.val else 2 ^ k.val - 1
  ((x.val &&& m) &&& y.val) == (x.val &&& m)

private abbrev inc (k : Fin 5) (x y : Fin 16) : Prop :=
  proj false k x y = false ∧ proj false k y x = false

private def incB (k : Fin 5) (x y : Fin 16) : Bool :=
  (proj false k x y == false) &&
  (proj false k y x == false)

private theorem incB_true (k : Fin 5) (x y : Fin 16) :
    incB k x y = true ↔ inc k x y := by
  simp only [incB, inc, band_true, beq_true]

private def lowBits (k : Fin 5)
    (a b c d e f g h : Bool) : Bool :=
  bimp (decide (0 < k.val)) (bimp a e) &&
    (bimp (decide (1 < k.val)) (bimp b f) &&
      (bimp (decide (2 < k.val)) (bimp c g) &&
        bimp (decide (3 < k.val)) (bimp d h)))

private def highBits (k : Fin 5)
    (a b c d e f g h : Bool) : Bool :=
  bimp (decide (k.val ≤ 0)) (bimp a e) &&
    (bimp (decide (k.val ≤ 1)) (bimp b f) &&
      (bimp (decide (k.val ≤ 2)) (bimp c g) &&
        bimp (decide (k.val ≤ 3)) (bimp d h)))

private def codeTest (k : Fin 5)
    (a b c d e f g h : Bool) : Bool :=
  (proj false k (code a b c d) (code e f g h) ==
    lowBits k a b c d e f g h) &&
  (proj true k (code a b c d) (code e f g h) ==
    highBits k a b c d e f g h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem codeTest_ok (k : Fin 5) (a b c d : Bool) :
    allB (fun e => allB (fun f => allB (fun g =>
      allB (fun h => codeTest k a b c d e f g h)))) = true := by
  fin_cases k <;> cases a <;> cases b <;> cases c <;>
    cases d <;> decide

private theorem codeSpec :
    ∀ (k : Fin 5) (a b c d e f g h : Bool),
      (proj false k (code a b c d) (code e f g h) = true ↔
        (0 < k.val → a = true → e = true) ∧
        (1 < k.val → b = true → f = true) ∧
        (2 < k.val → c = true → g = true) ∧
        (3 < k.val → d = true → h = true)) ∧
      (proj true k (code a b c d) (code e f g h) = true ↔
        (k.val ≤ 0 → a = true → e = true) ∧
        (k.val ≤ 1 → b = true → f = true) ∧
        (k.val ≤ 2 → c = true → g = true) ∧
        (k.val ≤ 3 → d = true → h = true)) := by
  intro k a b c d e f g h
  have hh := codeTest_ok k a b c d
  simp only [allB_true, codeTest, band_true, beq_true] at hh
  obtain ⟨hl, hr⟩ := hh e f g h
  constructor
  · rw [hl]
    simp only [lowBits, band_true, bimp_true, decide_eq_true_eq]
  · rw [hr]
    simp only [highBits, band_true, bimp_true, decide_eq_true_eq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem proj_join_table (k : Fin 5) (x : Fin 16) :
    allF 16 (fun y =>
      proj false 4 x y ==
        (proj false k x y && proj true k x y)) = true := by
  fin_cases k <;> fin_cases x <;> decide

private theorem proj_join :
    ∀ (k : Fin 5) (x y : Fin 16),
      proj false 4 x y = true ↔
        proj false k x y = true ∧ proj true k x y = true := by
  intro k x y
  have hh := (allF_true _ _).mp (proj_join_table k x) y
  have he := (beq_true _ _).mp hh
  rw [he, band_true]

private noncomputable def codeFor
    (a b c d : Set (Fin 5)) (i : Fin 5) : Fin 16 := by
  classical
  exact code (decide (i ∈ a)) (decide (i ∈ b))
    (decide (i ∈ c)) (decide (i ∈ d))

private theorem code_projection
    (a b c d : Set (Fin 5)) (k : Fin 5) (i j : Fin 5) :
    (proj false k (codeFor a b c d i) (codeFor a b c d j) = true ↔
      rowRel ([a, b, c, d].take k.val) i j) ∧
    (proj true k (codeFor a b c d i) (codeFor a b c d j) = true ↔
      rowRel ([a, b, c, d].drop k.val) i j) := by
  classical
  unfold codeFor
  have hh := codeSpec k
    (decide (i ∈ a)) (decide (i ∈ b))
    (decide (i ∈ c)) (decide (i ∈ d))
    (decide (j ∈ a)) (decide (j ∈ b))
    (decide (j ∈ c)) (decide (j ∈ d))
  constructor
  · rw [hh.1]
    fin_cases k <;>
      norm_num [rowRel_cons, rowRel_nil, List.take, decide_eq_true_eq]
  · rw [hh.2]
    fin_cases k <;>
      norm_num [rowRel_cons, rowRel_nil, List.drop, decide_eq_true_eq]

private theorem four_list {α : Type} (l : List α)
    (h : l.length = 4) :
    ∃ a b c d : α, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, l⟩
  · simp at h
  rcases l with _ | ⟨b, l⟩
  · simp at h
  rcases l with _ | ⟨c, l⟩
  · simp at h
  rcases l with _ | ⟨d, l⟩
  · simp at h
  rcases l with _ | ⟨e, l⟩
  · exact ⟨a, b, c, d, rfl⟩
  · simp at h <;> omega

private theorem take_left' {α : Type} (r s : List α) :
    (r ++ s).take r.length = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [ih]

private theorem drop_left' {α : Type} (r s : List α) :
    (r ++ s).drop r.length = s := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [ih]

private theorem codePair (r s : Inputs)
    (h : (r ++ s).length = 4) :
    ∃ (f : Fin 5 → Fin 16) (k : Fin 5),
      k.val = r.length ∧
      ∀ i j : Fin 5,
        (proj false k (f i) (f j) = true ↔ rowRel r i j) ∧
        (proj true k (f i) (f j) = true ↔ rowRel s i j) := by
  obtain ⟨a, b, c, d, he⟩ := four_list (r ++ s) h
  let k : Fin 5 := ⟨r.length, by
    simp only [List.length_append] at h
    omega⟩
  refine ⟨codeFor a b c d, k, rfl, ?_⟩
  intro i j
  have ht : ([a, b, c, d] : Inputs).take k.val = r := by
    change ([a, b, c, d] : Inputs).take r.length = r
    rw [← he]
    exact take_left' r s
  have hd : ([a, b, c, d] : Inputs).drop k.val = s := by
    change ([a, b, c, d] : Inputs).drop r.length = s
    rw [← he]
    exact drop_left' r s
  simpa only [ht, hd] using code_projection a b c d k i j

private theorem false_of_not_true (b : Bool) (h : b ≠ true) :
    b = false := by
  cases b <;> simp_all

private theorem inc_of_rel (k : Fin 5) (f : Fin 5 → Fin 16)
    (r : Inputs) (ha : anti r)
    (hp : ∀ i j : Fin 5,
      proj false k (f i) (f j) = true ↔ rowRel r i j) :
    ∀ i j : Fin 5, i ≠ j → inc k (f i) (f j) := by
  intro i j hn
  constructor
  · apply false_of_not_true
    intro h
    exact hn (ha i j ((hp i j).mp h))
  · apply false_of_not_true
    intro h
    exact hn (ha j i ((hp j i).mp h)).symm

private def smallTable (k : Fin 5) (a : Fin 16) : Bool :=
  bimp (decide (k.val < 4)) <|
    allF 16 fun b =>
      bimp (incB k a b) <|
        allF 16 fun c =>
          bimp (incB k a c) <|
            bimp (incB k b c) <|
              allF 16 fun d =>
                bimp (incB k a d) <|
                  bimp (incB k b d) <|
                    bimp (incB k c d) false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
private theorem smallTable_ok (k : Fin 5) (a : Fin 16) :
    smallTable k a = true := by
  fin_cases k <;> fin_cases a <;> decide

private theorem small_check (k : Fin 5) (a : Fin 16) :
    k.val < 4 →
    ∀ b : Fin 16, inc k a b →
    ∀ c : Fin 16, inc k a c → inc k b c →
    ∀ d : Fin 16, inc k a d → inc k b d → inc k c d →
    False := by
  simpa only [smallTable, bimp_true, decide_eq_true_eq,
    allF_true, incB_true, bfalse_true] using smallTable_ok k a

private theorem anti_length (r : Inputs) (ha : anti r) :
    4 ≤ r.length := by
  by_contra hn
  have hlt : r.length < 4 := by omega
  let s : Inputs := List.replicate (4 - r.length) ∅
  have hlen : (r ++ s).length = 4 := by
    simp only [List.length_append, s, List.length_replicate]
    omega
  obtain ⟨f, k, hk, hp⟩ := codePair r s hlen
  have hi := inc_of_rel k f r ha (fun i j => (hp i j).1)
  have hk' : k.val < 4 := by omega
  exact small_check k (f 0) hk'
    (f 1) (hi 0 1 (by decide))
    (f 2) (hi 0 2 (by decide)) (hi 1 2 (by decide))
    (f 3) (hi 0 3 (by decide)) (hi 1 3 (by decide))
      (hi 2 3 (by decide))

private theorem support_lower (D : Finset S)
    (hf : ∀ t ∈ D, t ∈ free)
    (hm : ∀ p q : Pt, rel D p q → p ∈ target → q ∈ target) :
    8 ≤ D.card := by
  obtain ⟨r, c, hlen, hs⟩ := splitSupport D hf
  obtain ⟨hr, hc⟩ := antichains r c
    (fun p q hp hq => hm p q (hs p q hp hq))
  have hr' := anti_length r hr
  have hc' := anti_length c hc
  omega

private theorem gate_lower (gs : List G)
    (ht : target ∈ gs.foldl step free) :
    7 ≤ gs.length := by
  classical
  let L : Finset S := {target}
  let R : Finset S := ∅
  have hav : ∀ t ∈ L ∪ R, t ∈ gs.foldl step free := by
    intro t ht'
    have he : t = target := by simpa [L, R] using ht'
    simpa [he] using ht
  obtain ⟨U, V, hf, hu, hv, hc, hd, hnU, hnV⟩ :=
    trace gs L R hav
  have hm : ∀ p q : Pt,
      rel (U ∪ V) p q → p ∈ target → q ∈ target := by
    intro p q hp hpt
    exact hu p q
      (fun t ht' => hp t (Finset.mem_union.mpr (Or.inl ht')))
      target (by simp [L]) hpt
  have hlow := support_lower (U ∪ V)
    (fun t ht' => hf t ht') hm
  have hc' : (U ∪ V).card ≤ 1 + gs.length := by
    simpa [L, R] using hc
  omega

private def blocked (mode side : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) (i j : Fin 5) : Bool :=
  (tab i j == !mode) &&
    anyF 5 (fun a =>
      (tab a j == mode) &&
        (if mode then proj side k (f a) (f i)
          else proj side k (f i) (f a)))

private theorem blocked_spec (mode side : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) (i j : Fin 5) :
    blocked mode side k f i j = true ↔
      tab i j = !mode ∧
      ∃ a : Fin 5, tab a j = mode ∧
        (if mode then proj side k (f a) (f i)
          else proj side k (f i) (f a)) = true := by
  simp only [blocked, band_true, beq_true, anyF_true]

private abbrev rowOK (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) : Prop :=
  ∀ i j : Fin 5,
    ¬ (blocked mode false k f i j = true ∧
       blocked mode true k f i j = true)

private def rowOKB (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) : Bool :=
  allF 5 (fun i => allF 5 (fun j =>
    !(blocked mode false k f i j &&
      blocked mode true k f i j)))

private theorem rowOKB_true (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) :
    rowOKB mode k f = true ↔ rowOK mode k f := by
  simp only [rowOKB, allF_true, bnotand_true, rowOK]

private def five (a b c d e : Fin 16) (i : Fin 5) : Fin 16 :=
  if i.val = 0 then a
  else if i.val = 1 then b
  else if i.val = 2 then c
  else if i.val = 3 then d
  else e

private def profile (mode : Bool) (k : Fin 5)
    (n : Fin 4) : Nat × Nat :=
  if k.val = 0 then
    (if mode then 7722814 else 25831617, 0)
  else if k.val = 4 then
    (0, if mode then 7722814 else 25831617)
  else if k.val = 1 then
    if n.val = 0 then (2474814, 5248000)
    else if n.val = 1 then (4478782, 3244032)
    else if n.val = 2 then (7427614, 295200)
    else (7704862, 17952)
  else if k.val = 2 then
    if n.val = 0 then (2179614, 5543200)
    else if n.val = 1 then (3261984, 4460830)
    else if n.val = 2 then (4460830, 3261984)
    else (5543200, 2179614)
  else
    if n.val = 0 then (17952, 7704862)
    else if n.val = 1 then (295200, 7427614)
    else if n.val = 2 then (3244032, 4478782)
    else (5248000, 2474814)

private def profileValid (mode : Bool) (k : Fin 5)
    (n : Fin 4) : Bool :=
  if k.val = 0 ∨ k.val = 4 then n.val == 0 else mode

private abbrev matchesProfile (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) (n : Fin 4) : Prop :=
  ∀ i j : Fin 5,
    blocked mode false k f i j =
      Nat.testBit (profile mode k n).1 (5 * i.val + j.val) ∧
    blocked mode true k f i j =
      Nat.testBit (profile mode k n).2 (5 * i.val + j.val)

private def matchesB (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) (n : Fin 4) : Bool :=
  allF 5 (fun i => allF 5 (fun j =>
    (blocked mode false k f i j ==
      Nat.testBit (profile mode k n).1 (5 * i.val + j.val)) &&
    (blocked mode true k f i j ==
      Nat.testBit (profile mode k n).2 (5 * i.val + j.val))))

private theorem matchesB_true (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) (n : Fin 4) :
    matchesB mode k f n = true ↔ matchesProfile mode k f n := by
  simp only [matchesB, allF_true, band_true, beq_true, matchesProfile]

private def classTable (mode : Bool) (k : Fin 5)
    (a : Fin 16) : Bool :=
  allF 16 fun b =>
    bimp (incB 4 a b) <|
      allF 16 fun c =>
        bimp (incB 4 a c) <|
          bimp (incB 4 b c) <|
            allF 16 fun d =>
              bimp (incB 4 a d) <|
                bimp (incB 4 b d) <|
                  bimp (incB 4 c d) <|
                    allF 16 fun e =>
                      bimp (incB 4 a e) <|
                        bimp (incB 4 b e) <|
                          bimp (incB 4 c e) <|
                            bimp (incB 4 d e) <|
                              bimp (rowOKB mode k (five a b c d e)) <|
                                anyF 4 fun n =>
                                  profileValid mode k n &&
                                    matchesB mode k (five a b c d e) n

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000000 in
private theorem classTable_ok (mode : Bool) (k : Fin 5)
    (a : Fin 16) :
    classTable mode k a = true := by
  cases mode <;> fin_cases k <;> fin_cases a <;> decide

private theorem classCheck (mode : Bool) (k : Fin 5)
    (a : Fin 16) :
    ∀ b : Fin 16, inc 4 a b →
    ∀ c : Fin 16, inc 4 a c → inc 4 b c →
    ∀ d : Fin 16, inc 4 a d → inc 4 b d → inc 4 c d →
    ∀ e : Fin 16, inc 4 a e → inc 4 b e →
      inc 4 c e → inc 4 d e →
    rowOK mode k (five a b c d e) →
    ∃ n : Fin 4,
      profileValid mode k n = true ∧
      matchesProfile mode k (five a b c d e) n := by
  simpa only [classTable, allF_true, bimp_true, incB_true,
    rowOKB_true, anyF_true, band_true, matchesB_true]
    using classTable_ok mode k a

private theorem rowProfile (mode : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16)
    (hi : ∀ i j : Fin 5, i ≠ j → inc 4 (f i) (f j))
    (hok : rowOK mode k f) :
    ∃ n : Fin 4,
      profileValid mode k n = true ∧ matchesProfile mode k f n := by
  have he : five (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
    funext i
    fin_cases i <;> rfl
  have hok' : rowOK mode k (five (f 0) (f 1) (f 2) (f 3) (f 4)) := by
    rw [he]
    exact hok
  have hh := classCheck mode k (f 0)
    (f 1) (hi 0 1 (by decide))
    (f 2) (hi 0 2 (by decide)) (hi 1 2 (by decide))
    (f 3) (hi 0 3 (by decide)) (hi 1 3 (by decide))
      (hi 2 3 (by decide))
    (f 4) (hi 0 4 (by decide)) (hi 1 4 (by decide))
      (hi 2 4 (by decide)) (hi 3 4 (by decide))
    hok'
  simpa only [he] using hh

private def crossTable (mode : Bool) (k l : Fin 5)
    (n m : Fin 4) : Bool :=
  bimp (profileValid mode k n) <|
    bimp (profileValid mode l m) <|
      bimp (decide (0 < k.val + l.val)) <|
        bimp (decide (k.val + l.val < 8)) <|
          anyF 5 fun i =>
            anyF 5 fun j =>
              (Nat.testBit (profile mode k n).1
                  (5 * i.val + j.val) ||
                Nat.testBit (profile mode l m).1
                  (5 * j.val + i.val)) &&
              (Nat.testBit (profile mode k n).2
                  (5 * i.val + j.val) ||
                Nat.testBit (profile mode l m).2
                  (5 * j.val + i.val))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
private theorem crossTable_ok (mode : Bool) (k l : Fin 5) :
    allF 4 (fun n => allF 4 (fun m =>
      crossTable mode k l n m)) = true := by
  cases mode <;> fin_cases k <;> fin_cases l <;> decide

private theorem crossCheck :
    ∀ (mode : Bool) (k l : Fin 5) (n m : Fin 4),
      profileValid mode k n = true →
      profileValid mode l m = true →
      0 < k.val + l.val →
      k.val + l.val < 8 →
      ∃ i j : Fin 5,
        (Nat.testBit (profile mode k n).1
            (5 * i.val + j.val) = true ∨
         Nat.testBit (profile mode l m).1
            (5 * j.val + i.val) = true) ∧
        (Nat.testBit (profile mode k n).2
            (5 * i.val + j.val) = true ∨
         Nat.testBit (profile mode l m).2
            (5 * j.val + i.val) = true) := by
  intro mode k l
  simpa only [allF_true, crossTable, bimp_true,
    decide_eq_true_eq, anyF_true, band_true, bor_true]
    using crossTable_ok mode k l

private theorem blocked_forces (mode side : Bool) (k : Fin 5)
    (f : Fin 5 → Fin 16) (F : Fin 5 → Fin 5 → Prop)
    (hm : ∀ i u j : Fin 5,
      proj side k (f i) (f u) = true → F i j → F u j)
    (h₀ : mode = false → ∀ i j : Fin 5, F i j → tab i j = true)
    (h₁ : mode = true → ∀ i j : Fin 5, tab i j = true → F i j)
    (i j : Fin 5) (h : blocked mode side k f i j = true) :
    F i j ↔ mode = true := by
  obtain ⟨hij, u, hu, hp⟩ := (blocked_spec mode side k f i j).mp h
  cases mode with
  | false =>
    constructor
    · intro hF
      have hFu := hm i u j (by simpa using hp) hF
      have hh := h₀ rfl u j hFu
      rw [hu] at hh
      contradiction
    · intro hh
      contradiction
  | true =>
    constructor
    · intro _
      rfl
    · intro _
      exact hm u i j (by simpa using hp) (h₁ rfl u j hu)

set_option maxHeartbeats 5000000 in
private theorem rootImpossible
    (rl rr cl cr : Inputs) (A B : S) (mode : Bool)
    (hlenR : (rl ++ rr).length = 4)
    (hlenC : (cl ++ cr).length = 4)
    (hantiR : anti (rl ++ rr))
    (hantiC : anti (cl ++ cr))
    (hleft : 0 < rl.length + cl.length)
    (hright : 0 < rr.length + cr.length)
    (hA : ∀ p q : Pt,
      rowRel rl p.1 q.1 → rowRel cl p.2 q.2 →
      p ∈ A → q ∈ A)
    (hB : ∀ p q : Pt,
      rowRel rr p.1 q.1 → rowRel cr p.2 q.2 →
      p ∈ B → q ∈ B)
    (ht : target = (if mode then A ∩ B else A ∪ B)) :
    False := by
  obtain ⟨fr, kr, hkr, hfr⟩ := codePair rl rr hlenR
  obtain ⟨fc, kc, hkc, hfc⟩ := codePair cl cr hlenC
  have hfullR : ∀ i j : Fin 5,
      proj false 4 (fr i) (fr j) = true ↔ rowRel (rl ++ rr) i j := by
    intro i j
    rw [proj_join kr (fr i) (fr j), (hfr i j).1, (hfr i j).2,
      rowRel_append]
  have hfullC : ∀ i j : Fin 5,
      proj false 4 (fc i) (fc j) = true ↔ rowRel (cl ++ cr) i j := by
    intro i j
    rw [proj_join kc (fc i) (fc j), (hfc i j).1, (hfc i j).2,
      rowRel_append]
  have hir := inc_of_rel 4 fr (rl ++ rr) hantiR hfullR
  have hic := inc_of_rel 4 fc (cl ++ cr) hantiC hfullC
  have hA₀ : mode = false →
      ∀ i j : Fin 5, (i, j) ∈ A → tab i j = true := by
    intro hm i j hp
    change (i, j) ∈ target
    rw [ht, hm]
    exact Or.inl hp
  have hB₀ : mode = false →
      ∀ i j : Fin 5, (i, j) ∈ B → tab i j = true := by
    intro hm i j hp
    change (i, j) ∈ target
    rw [ht, hm]
    exact Or.inr hp
  have hA₁ : mode = true →
      ∀ i j : Fin 5, tab i j = true → (i, j) ∈ A := by
    intro hm i j hp
    change (i, j) ∈ target at hp
    rw [ht, hm] at hp
    exact hp.1
  have hB₁ : mode = true →
      ∀ i j : Fin 5, tab i j = true → (i, j) ∈ B := by
    intro hm i j hp
    change (i, j) ∈ target at hp
    rw [ht, hm] at hp
    exact hp.2
  have hRA (i j : Fin 5)
      (h : blocked mode false kr fr i j = true) :
      ((i, j) ∈ A ↔ mode = true) :=
    blocked_forces mode false kr fr
      (fun i j => (i, j) ∈ A)
      (fun i u j hp =>
        hA (i, j) (u, j) ((hfr i u).1.mp hp) (rowRel_refl cl j))
      hA₀ hA₁ i j h
  have hRB (i j : Fin 5)
      (h : blocked mode true kr fr i j = true) :
      ((i, j) ∈ B ↔ mode = true) :=
    blocked_forces mode true kr fr
      (fun i j => (i, j) ∈ B)
      (fun i u j hp =>
        hB (i, j) (u, j) ((hfr i u).2.mp hp) (rowRel_refl cr j))
      hB₀ hB₁ i j h
  have hCA (i j : Fin 5)
      (h : blocked mode false kc fc i j = true) :
      ((j, i) ∈ A ↔ mode = true) :=
    blocked_forces mode false kc fc
      (fun i j => (j, i) ∈ A)
      (fun i u j hp =>
        hA (j, i) (j, u) (rowRel_refl rl j) ((hfc i u).1.mp hp))
      (fun hm i j hp => (tab_sym i j).trans (hA₀ hm j i hp))
      (fun hm i j hp => hA₁ hm j i ((tab_sym j i).trans hp))
      i j h
  have hCB (i j : Fin 5)
      (h : blocked mode true kc fc i j = true) :
      ((j, i) ∈ B ↔ mode = true) :=
    blocked_forces mode true kc fc
      (fun i j => (j, i) ∈ B)
      (fun i u j hp =>
        hB (j, i) (j, u) (rowRel_refl rr j) ((hfc i u).2.mp hp))
      (fun hm i j hp => (tab_sym i j).trans (hB₀ hm j i hp))
      (fun hm i j hp => hB₁ hm j i ((tab_sym j i).trans hp))
      i j h
  have clash (i j : Fin 5)
      (hl : blocked mode false kr fr i j = true ∨
        blocked mode false kc fc j i = true)
      (hr : blocked mode true kr fr i j = true ∨
        blocked mode true kc fc j i = true) : False := by
    have hact : tab i j = !mode := by
      rcases hl with h | h
      · exact ((blocked_spec mode false kr fr i j).mp h).1
      · exact (tab_sym i j).trans
          ((blocked_spec mode false kc fc j i).mp h).1
    have ha := hl.elim (hRA i j) (hCA j i)
    have hb := hr.elim (hRB i j) (hCB j i)
    cases mode with
    | false =>
      have hp : (i, j) ∈ target := by
        simpa [target] using hact
      rw [ht] at hp
      change (i, j) ∈ A ∨ (i, j) ∈ B at hp
      rcases hp with hp | hp
      · have hh := ha.mp hp
        contradiction
      · have hh := hb.mp hp
        contradiction
    | true =>
      have hp : (i, j) ∈ target := by
        rw [ht]
        exact ⟨ha.mpr rfl, hb.mpr rfl⟩
      change tab i j = true at hp
      have hn : tab i j = false := by simpa using hact
      rw [hn] at hp
      contradiction
  have hokR : rowOK mode kr fr := by
    intro i j h
    exact clash i j (Or.inl h.1) (Or.inl h.2)
  have hokC : rowOK mode kc fc := by
    intro i j h
    exact clash j i (Or.inr h.1) (Or.inr h.2)
  obtain ⟨nr, hvr, hmr⟩ := rowProfile mode kr fr hir hokR
  obtain ⟨nc, hvc, hmc⟩ := rowProfile mode kc fc hic hokC
  have hlenR' : rl.length + rr.length = 4 := by
    simpa using hlenR
  have hlenC' : cl.length + cr.length = 4 := by
    simpa using hlenC
  have hkpos : 0 < kr.val + kc.val := by omega
  have hklt : kr.val + kc.val < 8 := by omega
  obtain ⟨i, j, hl, hr⟩ :=
    crossCheck mode kr kc nr nc hvr hvc hkpos hklt
  apply clash i j
  · rw [(hmr i j).1, (hmc j i).1]
    exact hl
  · rw [(hmr i j).2, (hmc j i).2]
    exact hr

set_option maxHeartbeats 5000000 in
theorem noProgram (gs : List G) :
    gs.length ≤ 7 → target ∈ gs.foldl step free → False := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro hlen ht
    have hh := gate_lower [] ht
    simp at hh
  | append_singleton pre g ih =>
    intro hlen ht
    have hmin := gate_lower (pre ++ [g]) ht
    simp only [List.length_append, List.length_singleton] at hlen hmin
    have hp6 : pre.length = 6 := by omega
    rw [List.foldl_append] at ht
    change target ∈ step (pre.foldl step free) g at ht
    have hn : target ∉ pre.foldl step free := by
      intro hh
      have hlow := gate_lower pre hh
      omega
    change target ∈ pre.foldl step free ∨
      (g.1 ∈ pre.foldl step free ∧
       g.2.1 ∈ pre.foldl step free ∧ target = result g) at ht
    rcases ht with ht | ⟨ha, hb, ht⟩
    · exact hn ht
    · let L : Finset S := {g.1}
      let R : Finset S := {g.2.1}
      have hav : ∀ t ∈ L ∪ R, t ∈ pre.foldl step free := by
        intro t ht'
        have hh : t = g.1 ∨ t = g.2.1 := by
          simpa [L, R] using ht'
        rcases hh with rfl | rfl <;> assumption
      obtain ⟨U, V, hf, hu, hv, hc, hd, hnU, hnV⟩ :=
        trace pre L R hav
      have hmA (p q : Pt) (hp : rel U p q) :
          p ∈ g.1 → q ∈ g.1 :=
        hu p q hp g.1 (by simp [L])
      have hmB (p q : Pt) (hp : rel V p q) :
          p ∈ g.2.1 → q ∈ g.2.1 :=
        hv p q hp g.2.1 (by simp [R])
      have hm : ∀ p q : Pt,
          rel (U ∪ V) p q → p ∈ target → q ∈ target := by
        intro p q hp hpt
        have hma := hmA p q
          (fun t ht' => hp t (Finset.mem_union.mpr (Or.inl ht')))
        have hmb := hmB p q
          (fun t ht' => hp t (Finset.mem_union.mpr (Or.inr ht')))
        rw [ht] at hpt ⊢
        cases hg : g.2.2 <;>
          simp [result, hg] at hpt ⊢ <;> aesop
      have hlow := support_lower (U ∪ V)
        (fun t ht' => hf t ht') hm
      have hab : g.1 ≠ g.2.1 := by
        intro he
        have hh : L ∪ R = L := by simp [L, R, he]
        rw [hh] at hc
        have hL : L.card = 1 := by simp [L]
        omega
      have hdis : Disjoint L R := by
        apply Finset.disjoint_left.mpr
        intro t htL htR
        have heL : t = g.1 := by simpa [L] using htL
        have heR : t = g.2.1 := by simpa [R] using htR
        exact hab (heL.symm.trans heR)
      have htwo : (L ∪ R).card = 2 := by
        rw [Finset.card_union_of_disjoint hdis]
        simp [L, R]
      have heq : (U ∪ V).card = (L ∪ R).card + pre.length := by
        omega
      have hUV := hd hdis heq
      have hsum : U.card + V.card = 8 := by
        rw [← Finset.card_union_of_disjoint hUV]
        omega
      have hposU : 0 < U.card :=
        Finset.card_pos.mpr (hnU (by simp [L]))
      have hposV : 0 < V.card :=
        Finset.card_pos.mpr (hnV (by simp [R]))
      obtain ⟨rl, cl, hlenL, hsL⟩ := splitSupport U
        (fun t ht' => hf t (Finset.mem_union.mpr (Or.inl ht')))
      obtain ⟨rr, cr, hlenR, hsR⟩ := splitSupport V
        (fun t ht' => hf t (Finset.mem_union.mpr (Or.inr ht')))
      have hA : ∀ p q : Pt,
          rowRel rl p.1 q.1 → rowRel cl p.2 q.2 →
          p ∈ g.1 → q ∈ g.1 := by
        intro p q hp hq
        exact hmA p q (hsL p q hp hq)
      have hB : ∀ p q : Pt,
          rowRel rr p.1 q.1 → rowRel cr p.2 q.2 →
          p ∈ g.2.1 → q ∈ g.2.1 := by
        intro p q hp hq
        exact hmB p q (hsR p q hp hq)
      have hM : ∀ p q : Pt,
          rowRel (rl ++ rr) p.1 q.1 →
          rowRel (cl ++ cr) p.2 q.2 →
          p ∈ target → q ∈ target := by
        intro p q hp hq hpt
        obtain ⟨hrl, hrr⟩ := (rowRel_append rl rr p.1 q.1).mp hp
        obtain ⟨hcl, hcr⟩ := (rowRel_append cl cr p.2 q.2).mp hq
        have hma := hA p q hrl hcl
        have hmb := hB p q hrr hcr
        rw [ht] at hpt ⊢
        cases hg : g.2.2 <;>
          simp [result, hg] at hpt ⊢ <;> aesop
      obtain ⟨har, hac⟩ := antichains (rl ++ rr) (cl ++ cr) hM
      have harlen := anti_length (rl ++ rr) har
      have haclen := anti_length (cl ++ cr) hac
      simp only [List.length_append] at harlen haclen
      have hr4 : (rl ++ rr).length = 4 := by
        simp only [List.length_append]
        omega
      have hc4 : (cl ++ cr).length = 4 := by
        simp only [List.length_append]
        omega
      have hleft : 0 < rl.length + cl.length := by omega
      have hright : 0 < rr.length + cr.length := by omega
      exact rootImpossible rl rr cl cr g.1 g.2.1 g.2.2
        hr4 hc4 har hac hleft hright hA hB ht

end PEqualNP.Outside.L_meta_61451

theorem PEqualNP.Outside.L_meta_61451 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
 gs.length ≤ 7 ∧
 {p : Fin 5 × Fin 5 | Nat.testBit 25831617 (5 * p.1.val + p.2.val) = true} ∈
   gs.foldl
     (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
       A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
     {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, ht⟩
  exact PEqualNP.Outside.L_meta_61451.noProgram gs hlen ht
