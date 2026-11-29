import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61337_aux

abbrev Leaf := Bool × Set (Fin 5)

def side : Bool → Fin 5 × Fin 5 → Fin 5
  | false, p => p.1
  | true, p => p.2

def Dom (G : List Leaf) (p q : Fin 5 × Fin 5) : Prop :=
  ∀ l ∈ G, side l.1 p ∈ l.2 → side l.1 q ∈ l.2

def Good (G : List Leaf) (S : Set (Fin 5 × Fin 5)) : Prop :=
  ∀ p q, Dom G p q → p ∈ S → q ∈ S

lemma good_inter {G : List Leaf} {S1 S2 : Set (Fin 5 × Fin 5)} (h1 : Good G S1) (h2 : Good G S2) :
    Good G (S1 ∩ S2) :=
  fun p q hd hp => ⟨h1 p q hd hp.1, h2 p q hd hp.2⟩

lemma good_union {G : List Leaf} {S1 S2 : Set (Fin 5 × Fin 5)} (h1 : Good G S1) (h2 : Good G S2) :
    Good G (S1 ∪ S2) :=
  fun p q hd hp => hp.elim (fun h => Or.inl (h1 p q hd h)) (fun h => Or.inr (h2 p q hd h))

def step (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) :
    Set (Set (Fin 5 × Fin 5)) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def A0 : Set (Set (Fin 5 × Fin 5)) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def Inv (A : Set (Set (Fin 5 × Fin 5))) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (Ss : Fin m → Set (Fin 5 × Fin 5)), (∀ t, Ss t ∈ A) →
    ∃ G : List Leaf, G.length ≤ k + m ∧ ∀ t, Good G (Ss t)

lemma leaf_good {S : Set (Fin 5 × Fin 5)} (hS : S ∈ A0) :
    ∃ l : Leaf, ∀ G : List Leaf, l ∈ G → Good G S := by
  rcases hS with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨(false, a), fun G hl p q hd hp => hd _ hl hp⟩
  · exact ⟨(true, a), fun G hl p q hd hp => hd _ hl hp⟩

lemma inv_A0 : Inv A0 0 := by
  intro m Ss hS
  choose l hl using fun t => leaf_good (hS t)
  exact ⟨List.ofFn l, by simp, fun t => hl t _ (List.mem_ofFn.2 ⟨t, rfl⟩)⟩

lemma inv_step {A : Set (Set (Fin 5 × Fin 5))} {k : ℕ} (h : Inv A k)
    (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) : Inv (step A g) (k + 1) := by
  classical
  intro m Ss hS
  by_cases hall : ∀ t, Ss t ∈ A
  · obtain ⟨G, hG, hG'⟩ := h m Ss hall
    exact ⟨G, by omega, hG'⟩
  · simp only [not_forall] at hall
    obtain ⟨t0, ht0⟩ := hall
    have h0 := hS t0
    simp only [step, Set.mem_union, Set.mem_ofPred_eq] at h0
    obtain ⟨hX, hY, -⟩ := h0.resolve_left ht0
    let Ss' : Fin (m + 1) → Set (Fin 5 × Fin 5) :=
      Fin.cons g.2.1 (fun t => if Ss t ∈ A then Ss t else g.1)
    have hS' : ∀ t, Ss' t ∈ A := by
      intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [Ss', hY]
      · by_cases ht : Ss t ∈ A
        · simp [Ss', ht]
        · simp [Ss', ht, hX]
    obtain ⟨G, hG, hG'⟩ := h (m + 1) Ss' hS'
    have gY : Good G g.2.1 := by simpa [Ss'] using hG' 0
    have gX : Good G g.1 := by simpa [Ss', ht0] using hG' t0.succ
    refine ⟨G, by omega, fun t => ?_⟩
    by_cases ht : Ss t ∈ A
    · simpa [Ss', ht] using hG' t.succ
    · have h1 := hS t
      simp only [step, Set.mem_union, Set.mem_ofPred_eq] at h1
      obtain ⟨-, -, h2⟩ := h1.resolve_left ht
      rw [h2]
      split
      · exact good_inter gX gY
      · exact good_union gX gY

lemma inv_fold (gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool)) :
    ∀ (A : Set (Set (Fin 5 × Fin 5))) (k : ℕ), Inv A k → Inv (gs.foldl step A) (k + gs.length) := by
  induction gs with
  | nil => intro A k h; simpa using h
  | cons g gs ih =>
    intro A k h
    have := ih (step A g) (k + 1) (inv_step h g)
    rw [List.foldl_cons, List.length_cons, show k + (gs.length + 1) = k + 1 + gs.length by omega]
    exact this

def T : Set (Fin 5 × Fin 5) := {p | Nat.testBit 31239361 (5 * p.1.val + p.2.val) = true}

def er : Fin 4 → Fin 5 := ![1, 2, 3, 4]

def ec : Fin 4 → Fin 5 := ![0, 1, 2, 3]

lemma rowBool : ∀ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool, ∃ i i' : Fin 4, ∃ j : Fin 5,
    Nat.testBit 31239361 (5 * (er i).val + j.val) = true ∧
    Nat.testBit 31239361 (5 * (er i').val + j.val) = false ∧
    (![a0, a1, a2, a3] i = true → ![a0, a1, a2, a3] i' = true) ∧
    (![b0, b1, b2, b3] i = true → ![b0, b1, b2, b3] i' = true) ∧
    (![c0, c1, c2, c3] i = true → ![c0, c1, c2, c3] i' = true) := by
  decide +kernel

lemma colBool : ∀ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool, ∃ j j' : Fin 4, ∃ i : Fin 5,
    Nat.testBit 31239361 (5 * i.val + (ec j).val) = true ∧
    Nat.testBit 31239361 (5 * i.val + (ec j').val) = false ∧
    (![a0, a1, a2, a3] j = true → ![a0, a1, a2, a3] j' = true) ∧
    (![b0, b1, b2, b3] j = true → ![b0, b1, b2, b3] j' = true) ∧
    (![c0, c1, c2, c3] j = true → ![c0, c1, c2, c3] j' = true) := by
  decide +kernel

lemma vec4 (x : Fin 4 → Bool) : ![x 0, x 1, x 2, x 3] = x := by
  funext i
  fin_cases i <;> rfl

lemma rowFun (x y z : Fin 4 → Bool) : ∃ i i' : Fin 4, ∃ j : Fin 5,
    Nat.testBit 31239361 (5 * (er i).val + j.val) = true ∧
    Nat.testBit 31239361 (5 * (er i').val + j.val) = false ∧
    (x i = true → x i' = true) ∧ (y i = true → y i' = true) ∧ (z i = true → z i' = true) := by
  have h := rowBool (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) (z 0) (z 1) (z 2) (z 3)
  rwa [vec4 x, vec4 y, vec4 z] at h

lemma colFun (x y z : Fin 4 → Bool) : ∃ j j' : Fin 4, ∃ i : Fin 5,
    Nat.testBit 31239361 (5 * i.val + (ec j).val) = true ∧
    Nat.testBit 31239361 (5 * i.val + (ec j').val) = false ∧
    (x j = true → x j' = true) ∧ (y j = true → y j' = true) ∧ (z j = true → z j' = true) := by
  have h := colBool (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) (z 0) (z 1) (z 2) (z 3)
  rwa [vec4 x, vec4 y, vec4 z] at h

lemma rowKey (A1 A2 A3 : Set (Fin 5)) : ∃ i i' j : Fin 5,
    (i ∈ A1 → i' ∈ A1) ∧ (i ∈ A2 → i' ∈ A2) ∧ (i ∈ A3 → i' ∈ A3) ∧ (i, j) ∈ T ∧ (i', j) ∉ T := by
  classical
  obtain ⟨i, i', j, hin, hout, h1, h2, h3⟩ := rowFun (fun i => decide (er i ∈ A1))
    (fun i => decide (er i ∈ A2)) (fun i => decide (er i ∈ A3))
  simp only [decide_eq_true_eq] at h1 h2 h3
  refine ⟨er i, er i', j, h1, h2, h3, hin, fun hm => ?_⟩
  have h' : Nat.testBit 31239361 (5 * (er i').val + j.val) = true := hm
  rw [hout] at h'
  exact Bool.false_ne_true h'

lemma colKey (B1 B2 B3 : Set (Fin 5)) : ∃ j j' i : Fin 5,
    (j ∈ B1 → j' ∈ B1) ∧ (j ∈ B2 → j' ∈ B2) ∧ (j ∈ B3 → j' ∈ B3) ∧ (i, j) ∈ T ∧ (i, j') ∉ T := by
  classical
  obtain ⟨j, j', i, hin, hout, h1, h2, h3⟩ := colFun (fun j => decide (ec j ∈ B1))
    (fun j => decide (ec j ∈ B2)) (fun j => decide (ec j ∈ B3))
  simp only [decide_eq_true_eq] at h1 h2 h3
  refine ⟨ec j, ec j', i, h1, h2, h3, hin, fun hm => ?_⟩
  have h' : Nat.testBit 31239361 (5 * i.val + (ec j').val) = true := hm
  rw [hout] at h'
  exact Bool.false_ne_true h'

lemma split3 {α : Type} (L : List α) (d : α) (h : L.length ≤ 3) :
    ∀ a ∈ L, a = L.getD 0 d ∨ a = L.getD 1 d ∨ a = L.getD 2 d := by
  match L, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | [_, _, _], _ => simp
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

lemma split_len (G : List Leaf) :
    (G.filter (fun l => !l.1)).length + (G.filter (fun l => l.1)).length = G.length := by
  induction G with
  | nil => rfl
  | cons l G ih =>
    cases hb : l.1 <;> simp [hb] <;> omega

lemma noGood (G : List Leaf) (hG : G.length ≤ 7) (hT : Good G T) : False := by
  have hs := split_len G
  rcases (show (G.filter (fun l => !l.1)).length ≤ 3 ∨ (G.filter (fun l => l.1)).length ≤ 3 by omega)
    with hr | hc
  · have hR : ((G.filter (fun l => !l.1)).map Prod.snd).length ≤ 3 := by simpa using hr
    obtain ⟨i, i', j, h1, h2, h3, hin, hout⟩ := rowKey
      (((G.filter (fun l => !l.1)).map Prod.snd).getD 0 Set.univ)
      (((G.filter (fun l => !l.1)).map Prod.snd).getD 1 Set.univ)
      (((G.filter (fun l => !l.1)).map Prod.snd).getD 2 Set.univ)
    refine hout (hT (i, j) (i', j) ?_ hin)
    rintro ⟨b, a⟩ hl
    cases b with
    | true => exact id
    | false =>
      have ha : a ∈ (G.filter (fun l => !l.1)).map Prod.snd :=
        List.mem_map.2 ⟨(false, a), List.mem_filter.2 ⟨hl, rfl⟩, rfl⟩
      rcases split3 _ Set.univ hR a ha with e | e | e <;> rw [e]
      · exact h1
      · exact h2
      · exact h3
  · have hC : ((G.filter (fun l => l.1)).map Prod.snd).length ≤ 3 := by simpa using hc
    obtain ⟨j, j', i, h1, h2, h3, hin, hout⟩ := colKey
      (((G.filter (fun l => l.1)).map Prod.snd).getD 0 Set.univ)
      (((G.filter (fun l => l.1)).map Prod.snd).getD 1 Set.univ)
      (((G.filter (fun l => l.1)).map Prod.snd).getD 2 Set.univ)
    refine hout (hT (i, j) (i, j') ?_ hin)
    rintro ⟨b, a⟩ hl
    cases b with
    | false => exact id
    | true =>
      have ha : a ∈ (G.filter (fun l => l.1)).map Prod.snd :=
        List.mem_map.2 ⟨(true, a), List.mem_filter.2 ⟨hl, rfl⟩, rfl⟩
      rcases split3 _ Set.univ hC a ha with e | e | e <;> rw [e]
      · exact h1
      · exact h2
      · exact h3

end PEqualNP.Outside.L_meta_61337_aux

open PEqualNP.Outside.L_meta_61337_aux in
theorem PEqualNP.Outside.L_meta_61337 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31239361 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, hT⟩
  obtain ⟨G, hG, hG'⟩ := inv_fold gs A0 0 inv_A0 1 (fun _ => T) (fun _ => hT)
  exact noGood G (by omega) (hG' 0)
