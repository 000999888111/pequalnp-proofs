import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Basic

namespace PEqualNP.Outside.L_meta_61281

def stepOp {α : Type} (A : Set (Set α)) (g : Set α × Set α × Bool) : Set (Set α) :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

lemma foldl_stepOp_preserves_imp {α : Type} (p1 p2 : α) (gs : List (Set α × Set α × Bool)) :
    ∀ {A : Set (Set α)}, (∀ u ∈ A, p1 ∈ u → p2 ∈ u) →
      ∀ u ∈ gs.foldl stepOp A, p1 ∈ u → p2 ∈ u := by
  induction gs with
  | nil => intro A h; exact h
  | cons g gs ih =>
    intro A h
    apply ih
    intro u hu hp1
    rcases g with ⟨g1, g2, b⟩
    rcases hu with huA | ⟨h1, h2, rfl⟩
    · exact h u huA hp1
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union] at hp1 ⊢
        rcases hp1 with h1p | h2p
        · exact Or.inl (h g1 h1 h1p)
        · exact Or.inr (h g2 h2 h2p)
      · simp only [↓reduceIte, Set.mem_inter_iff] at hp1 ⊢
        exact ⟨h g1 h1 hp1.1, h g2 h2 hp1.2⟩

lemma exists_leaf_finset {α : Type} (A : Set (Set α)) (gs : List (Set α × Set α × Bool)) :
    ∀ Out : Finset (Set α), (∀ u ∈ Out, u ∈ gs.foldl stepOp A) →
      ∃ L : Finset (Set α),
        (∀ u ∈ L, u ∈ A) ∧
        L.card ≤ Out.card + gs.length ∧
        (∀ u ∈ Out, u ∈ gs.foldl stepOp (L : Set (Set α))) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro Out hOut
    exact ⟨Out, hOut, by simp, fun u hu => hu⟩
  | append_singleton gs g ih =>
    intro Out hOut
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hOut
    let P := gs.foldl stepOp A
    let w : Set α := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    by_cases hcase : w ∈ Out ∧ g.1 ∈ P ∧ g.2.1 ∈ P ∧ w ∉ P
    · rcases hcase with ⟨hwOut, hg1P, hg2P, hwnP⟩
      let Out' : Finset (Set α) := insert g.1 (insert g.2.1 (Out.erase w))
      have hOut'_P : ∀ u ∈ Out', u ∈ P := by
        intro u hu
        simp only [Out', Finset.mem_insert, Finset.mem_erase] at hu
        rcases hu with rfl | rfl | ⟨hne, huOut⟩
        · exact hg1P
        · exact hg2P
        · rcases hOut u huOut with huP | ⟨_, _, heq⟩
          · exact huP
          · exact absurd heq hne
      obtain ⟨L, hLA, hLcard, hLcomp⟩ := ih Out' hOut'_P
      refine ⟨L, hLA, ?_, ?_⟩
      · have hc1 : Out'.card ≤ (Out.erase w).card + 2 := by
          dsimp [Out']
          have ha := Finset.card_insert_le g.1 (insert g.2.1 (Out.erase w))
          have hb := Finset.card_insert_le g.2.1 (Out.erase w)
          omega
        have hc2 : (Out.erase w).card + 1 = Out.card := Finset.card_erase_add_one hwOut
        rw [List.length_append, List.length_singleton]
        omega
      · intro u huOut
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases huw : u = w
        · subst huw
          have h1 : g.1 ∈ gs.foldl stepOp (L : Set (Set α)) :=
            hLcomp g.1 (Finset.mem_insert_self _ _)
          have h2 : g.2.1 ∈ gs.foldl stepOp (L : Set (Set α)) :=
            hLcomp g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact Or.inr ⟨h1, h2, rfl⟩
        · have hu' : u ∈ Out' :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, huOut⟩))
          exact Or.inl (hLcomp u hu')
    · have hOut_P : ∀ u ∈ Out, u ∈ P := by
        intro u hu
        rcases hOut u hu with huP | ⟨hg1, hg2, rfl⟩
        · exact huP
        · by_contra hwnP
          exact hcase ⟨hu, hg1, hg2, hwnP⟩
      obtain ⟨L, hLA, hLcard, hLcomp⟩ := ih Out hOut_P
      refine ⟨L, hLA, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · intro u hu
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Or.inl (hLcomp u hu)

lemma cube_incomp : ∀ c : Fin 3 → Bool,
    (Finset.univ.filter (fun d : Fin 3 → Bool =>
      ¬ (∀ i, d i = true → c i = true) ∧ ¬ (∀ i, c i = true → d i = true))).card ≤ 3 := by
  decide +kernel

lemma four_le {ι : Type} [Fintype ι] (M : Fin 5 → Fin 5 → Bool) (z : Fin 5)
    (hinc : ∀ a, a ≠ z → ¬ (∀ y, M a y = true → M z y = true) ∧
      ¬ (∀ y, M z y = true → M a y = true))
    (hdist : ∀ a b, (∀ y, M a y = true → M b y = true) →
      (∀ y, M b y = true → M a y = true) → a = b)
    (sig : Fin 5 → ι → Bool)
    (hsig : ∀ a b, (∀ i, sig a i = true → sig b i = true) →
      ∀ y, M a y = true → M b y = true) :
    4 ≤ Fintype.card ι := by
  classical
  by_contra hlt
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin 3) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let s : Fin 5 → Fin 3 → Bool := fun a j => decide (∃ i, e i = j ∧ sig a i = true)
  have hs : ∀ a i, s a (e i) = true ↔ sig a i = true := by
    intro a i
    simp only [s, decide_eq_true_eq]
    constructor
    · rintro ⟨i', hi', h⟩
      rw [e.injective hi'] at h
      exact h
    · intro h
      exact ⟨i, rfl, h⟩
  have hle : ∀ a b, (∀ j, s a j = true → s b j = true) → ∀ y, M a y = true → M b y = true := by
    intro a b h
    apply hsig
    intro i hi
    exact (hs b i).mp (h (e i) ((hs a i).mpr hi))
  have hinj : Function.Injective s := by
    intro a b h
    exact hdist a b (hle a b (fun j hj => h ▸ hj)) (hle b a (fun j hj => h.symm ▸ hj))
  have hsub : (Finset.univ.erase z).image s ⊆
      Finset.univ.filter (fun d : Fin 3 → Bool =>
        ¬ (∀ i, d i = true → s z i = true) ∧ ¬ (∀ i, s z i = true → d i = true)) := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have haz : a ≠ z := (Finset.mem_erase.mp ha).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h
      exact (hinc a haz).1 (hle a z h)
    · intro h
      exact (hinc a haz).2 (hle z a h)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, Fintype.card_fin] at h1
  have h2 := cube_incomp (s z)
  omega

def tab (x y : Fin 5) : Bool := Nat.testBit 27727969 (5 * x.val + y.val)

lemma row_inc : ∀ a : Fin 5, a ≠ 4 → ¬ (∀ y, tab a y = true → tab 4 y = true) ∧
    ¬ (∀ y, tab 4 y = true → tab a y = true) := by
  decide +kernel

lemma row_dist : ∀ a b : Fin 5, (∀ y, tab a y = true → tab b y = true) →
    (∀ y, tab b y = true → tab a y = true) → a = b := by
  decide +kernel

lemma col_inc : ∀ a : Fin 5, a ≠ 0 → ¬ (∀ x, tab x a = true → tab x 0 = true) ∧
    ¬ (∀ x, tab x 0 = true → tab x a = true) := by
  decide +kernel

lemma col_dist : ∀ a b : Fin 5, (∀ x, tab x a = true → tab x b = true) →
    (∀ x, tab x b = true → tab x a = true) → a = b := by
  decide +kernel

lemma main_proof :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 6 ∧
      {p : Fin 5 × Fin 5 | tab p.1 p.2 = true} ∈
        gs.foldl stepOp
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  classical
  rintro ⟨gs, hlen, hR⟩
  obtain ⟨L, hLfree, hLcard, hLR⟩ :=
    exists_leaf_finset _ gs {{p : Fin 5 × Fin 5 | tab p.1 p.2 = true}} (by
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      exact hR)
  rw [Finset.card_singleton] at hLcard
  have hR_L := hLR _ (Finset.mem_singleton_self _)
  let P : Set (Fin 5 × Fin 5) → Prop := fun u => ∃ a : Set (Fin 5), u = {p | p.1 ∈ a}
  let LX := L.filter P
  let LY := L.filter (fun u => ¬ P u)
  have hsplit : LX.card + LY.card = L.card :=
    Finset.card_filter_add_card_filter_not (s := L) P
  have hY : ∀ u ∈ L, ¬ P u → ∃ a : Set (Fin 5), u = {p | p.2 ∈ a} := by
    intro u hu hn
    rcases hLfree u hu with h | h
    · exact absurd h hn
    · exact h
  have hX4 : 4 ≤ Fintype.card LX := by
    refine four_le tab 4 row_inc row_dist (fun x u => decide ((x, (0 : Fin 5)) ∈ u.1)) ?_
    intro a b hab y h
    have := foldl_stepOp_preserves_imp (a, y) (b, y) gs (A := (L : Set _)) (by
      intro u hu hmem
      by_cases hp : P u
      · have hm : u ∈ LX := Finset.mem_filter.mpr ⟨hu, hp⟩
        have h' := hab ⟨u, hm⟩
        simp only [decide_eq_true_eq] at h'
        obtain ⟨c, hc⟩ := hp
        rw [hc] at hmem h' ⊢
        exact h' hmem
      · obtain ⟨c, hc⟩ := hY u hu hp
        rw [hc] at hmem ⊢
        exact hmem) _ hR_L h
    exact this
  have hY4 : 4 ≤ Fintype.card LY := by
    refine four_le (fun y x => tab x y) 0 col_inc col_dist
      (fun y u => decide (((0 : Fin 5), y) ∈ u.1)) ?_
    intro a b hab x h
    have := foldl_stepOp_preserves_imp (x, a) (x, b) gs (A := (L : Set _)) (by
      intro u hu hmem
      by_cases hp : P u
      · obtain ⟨c, hc⟩ := hp
        rw [hc] at hmem ⊢
        exact hmem
      · have hm : u ∈ LY := Finset.mem_filter.mpr ⟨hu, hp⟩
        have h' := hab ⟨u, hm⟩
        simp only [decide_eq_true_eq] at h'
        obtain ⟨c, hc⟩ := hY u hu hp
        rw [hc] at hmem h' ⊢
        exact h' hmem) _ hR_L h
    exact this
  rw [Fintype.card_coe] at hX4 hY4
  omega

end PEqualNP.Outside.L_meta_61281

theorem PEqualNP.Outside.L_meta_61281 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27727969 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :=
  PEqualNP.Outside.L_meta_61281.main_proof
