import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Basic

namespace PEqualNP.Outside.L_lib_3083

def stepOp {α : Type} (A : Set (Set α)) (g : Set α × Set α × Bool) : Set (Set α) :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

lemma foldl_stepOp_mono_init {α : Type} (gs : List (Set α × Set α × Bool)) :
    ∀ {A B : Set (Set α)}, A ⊆ B → gs.foldl stepOp A ⊆ gs.foldl stepOp B := by
  induction gs with
  | nil => intro A B h; exact h
  | cons g gs ih =>
    intro A B h
    apply ih
    intro u hu
    rcases hu with huA | ⟨h1, h2, rfl⟩
    · exact Or.inl (h huA)
    · exact Or.inr ⟨h h1, h h2, rfl⟩

lemma foldl_stepOp_sub_self {α : Type} (gs : List (Set α × Set α × Bool)) (A : Set (Set α)) :
    A ⊆ gs.foldl stepOp A := by
  induction gs generalizing A with
  | nil => exact Set.Subset.rfl
  | cons g gs ih =>
    exact Set.Subset.trans Set.subset_union_left (ih (stepOp A g))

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

def bwt {α : Type} [Fintype α] (f : α → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f i = true)).card

lemma bwt_not {α : Type} [Fintype α] (f : α → Bool) :
    bwt (fun i => !f i) + bwt f = Fintype.card α := by
  classical
  dsimp [bwt]
  have heq : (Finset.univ.filter (fun i : α => (!f i) = true)).card =
      (Finset.univ.filter (fun i : α => ¬(f i = true))).card :=
    congrArg Finset.card (by ext i; cases f i <;> simp)
  rw [heq, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun i : α => f i = true)

lemma mono_inj_bwt_le {α β : Type} [Fintype α] [Fintype β]
    (f : (α → Bool) → (β → Bool))
    (hinj : Function.Injective f)
    (hmono : ∀ u v : α → Bool, (∀ i, u i = true → v i = true) → ∀ j, f u j = true → f v j = true) :
    ∀ n : ℕ, ∀ u : α → Bool, bwt u = n → n ≤ bwt (f u) := by
  classical
  intro n
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ n ih =>
    intro u hu
    have hne : (Finset.univ.filter (fun i : α => u i = true)).Nonempty := by
      rw [← Finset.card_pos, ← bwt]; omega
    obtain ⟨k, hk⟩ := hne
    have huk : u k = true := (Finset.mem_filter.mp hk).2
    let u' : α → Bool := fun i => if i = k then false else u i
    have hu'_le : ∀ i, u' i = true → u i = true := by
      intro i hi
      dsimp [u'] at hi
      by_cases hik : i = k
      · simp [hik] at hi
      · simp [hik] at hi; exact hi
    have hu'_ne : u' ≠ u := by
      intro heq
      have := congrFun heq k
      simp [u', huk] at this
    have hu'_wt : bwt u' = n := by
      have herase : Finset.univ.filter (fun i : α => u' i = true) =
          (Finset.univ.filter (fun i : α => u i = true)).erase k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      have hcard := Finset.card_erase_add_one hk
      dsimp [bwt] at hu ⊢
      rw [herase]; omega
    have hfu_sub : Finset.univ.filter (fun j : β => f u' j = true) ⊆
        Finset.univ.filter (fun j : β => f u j = true) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono u' u hu'_le j (Finset.mem_filter.mp hj).2⟩
    have hfu_ssub : Finset.univ.filter (fun j : β => f u' j = true) ⊂
        Finset.univ.filter (fun j : β => f u j = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hfu_sub, ?_⟩
      intro heq
      apply hu'_ne
      apply hinj
      funext j
      have hiff : f u' j = true ↔ f u j = true := by
        have h1 : j ∈ Finset.univ.filter (fun j : β => f u' j = true) ↔
            j ∈ Finset.univ.filter (fun j : β => f u j = true) := by rw [heq]
        simpa using h1
      cases h1 : f u' j <;> cases h2 : f u j <;> simp_all
    have hlt : bwt (f u') < bwt (f u) := Finset.card_lt_card hfu_ssub
    have hih := ih u' hu'_wt
    omega

lemma cube_mono_card_and_atoms {ι K : Type} [Fintype ι] [Fintype K]
    (sig : (ι → Bool) → (K → Bool))
    (hmono : ∀ x1 x2 : ι → Bool,
      (∀ k : K, sig x1 k = true → sig x2 k = true) →
      (∀ i : ι, x1 i = true → x2 i = true)) :
    Fintype.card ι ≤ Fintype.card K ∧
    (Fintype.card K = Fintype.card ι →
      ∃ pi : K → ι, Function.Bijective pi ∧
        ∀ k : K, ∀ x : ι → Bool, sig x k = true ↔ x (pi k) = true) := by
  classical
  have hinj : Function.Injective sig := by
    intro x1 x2 heq
    funext i
    have h1 := hmono x1 x2 (fun k hk => heq ▸ hk) i
    have h2 := hmono x2 x1 (fun k hk => heq.symm ▸ hk) i
    cases hx1 : x1 i <;> cases hx2 : x2 i <;> simp_all
  have hcard_le : Fintype.card ι ≤ Fintype.card K := by
    have hle := Fintype.card_le_of_injective sig hinj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool] at hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
  refine ⟨hcard_le, ?_⟩
  intro hcard_eq
  have hcard_types : Fintype.card (ι → Bool) = Fintype.card (K → Bool) := by
    rw [Fintype.card_fun, Fintype.card_fun, hcard_eq]
  have hbij : Function.Bijective sig :=
    (Fintype.bijective_iff_injective_and_card sig).mpr ⟨hinj, hcard_types⟩
  let e : (ι → Bool) ≃ (K → Bool) := Equiv.ofBijective sig hbij
  let inv : (K → Bool) → (ι → Bool) := e.symm
  have hinv_mono : ∀ u v : K → Bool, (∀ k, u k = true → v k = true) →
      ∀ i, inv u i = true → inv v i = true := by
    intro u v huv i hi
    apply hmono (inv u) (inv v) _ i hi
    intro k hk
    have hu : sig (inv u) = u := e.apply_symm_apply u
    have hv : sig (inv v) = v := e.apply_symm_apply v
    rw [hu] at hk; rw [hv]
    exact huv k hk
  have hwt_ge : ∀ u : K → Bool, bwt u ≤ bwt (inv u) :=
    fun u => mono_inj_bwt_le inv e.symm.injective hinv_mono (bwt u) u rfl
  let invDual : (K → Bool) → (ι → Bool) := fun u i => !(inv (fun k => !(u k)) i)
  have hdual_inj : Function.Injective invDual := by
    intro u v heq
    have h1 : inv (fun k => !(u k)) = inv (fun k => !(v k)) := by
      funext i
      have hi := congrFun heq i
      dsimp [invDual] at hi
      cases ha : inv (fun k => !(u k)) i <;> cases hb : inv (fun k => !(v k)) i <;> simp_all
    have h2 := e.symm.injective h1
    funext k
    have hk := congrFun h2 k
    cases ha : u k <;> cases hb : v k <;> simp_all
  have hdual_mono : ∀ u v : K → Bool, (∀ k, u k = true → v k = true) →
      ∀ i, invDual u i = true → invDual v i = true := by
    intro u v huv i hi
    dsimp [invDual] at hi ⊢
    have hle : ∀ k, !(v k) = true → !(u k) = true := by
      intro k hk
      cases hu : u k <;> cases hv : v k
      · rfl
      · simp [hv] at hk
      · have hvk := huv k hu; rw [hv] at hvk; cases hvk
      · simp [hv] at hk
    have hcontra := hinv_mono (fun k => !(v k)) (fun k => !(u k)) hle i
    cases ha : inv (fun k => !(u k)) i <;> cases hb : inv (fun k => !(v k)) i <;> simp_all
  have hwt_eq : ∀ u : K → Bool, bwt (inv u) = bwt u := by
    intro u
    have h1 := hwt_ge u
    have h2 := mono_inj_bwt_le invDual hdual_inj hdual_mono (bwt (fun k => !(u k))) (fun k => !(u k)) rfl
    have hnot_u := bwt_not u
    have hnot_inv := bwt_not (inv u)
    have hinvDual_eq : invDual (fun k => !(u k)) = fun i => !(inv u i) := by
      funext i; dsimp [invDual]
      have : (fun k => !!(u k)) = u := by funext k; simp
      rw [this]
    rw [hinvDual_eq] at h2
    rw [hcard_eq] at hnot_u
    omega
  let ek (k : K) : K → Bool := fun k' => decide (k' = k)
  have hek_wt : ∀ k : K, bwt (ek k) = 1 := by
    intro k
    have hf : Finset.univ.filter (fun k' : K => ek k k' = true) = {k} := by
      ext k'; simp [ek]
    simp [bwt, hf]
  have hatom : ∀ k : K, ∃ i : ι, inv (ek k) = fun i' => decide (i' = i) := by
    intro k
    have hcard1 : (Finset.univ.filter (fun i : ι => inv (ek k) i = true)).card = 1 := by
      have := hwt_eq (ek k)
      rw [hek_wt k] at this
      exact this
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨i, ?_⟩
    funext i'
    have hiff : inv (ek k) i' = true ↔ i' = i := by
      have hm : i' ∈ Finset.univ.filter (fun j : ι => inv (ek k) j = true) ↔ i' ∈ ({i} : Finset ι) := by
        rw [hi]
      simpa using hm
    cases h : inv (ek k) i' <;> by_cases heq : i' = i <;> simp_all
  let pi : K → ι := fun k => (hatom k).choose
  have hpi_spec : ∀ k : K, inv (ek k) = fun i' => decide (i' = pi k) :=
    fun k => (hatom k).choose_spec
  have hpi_inj : Function.Injective pi := by
    intro k1 k2 heq
    have h1 : inv (ek k1) = inv (ek k2) := by rw [hpi_spec k1, hpi_spec k2, heq]
    have h2 := e.symm.injective h1
    have h3 := congrFun h2 k1
    simp [ek] at h3
    exact h3
  have hpi_bij : Function.Bijective pi :=
    (Fintype.bijective_iff_injective_and_card pi).mpr ⟨hpi_inj, hcard_eq⟩
  refine ⟨pi, hpi_bij, ?_⟩
  intro k x
  let u := sig x
  have hinvu : inv u = x := e.symm_apply_apply x
  let Su : Finset K := Finset.univ.filter (fun k' => u k' = true)
  let Sx : Finset ι := Finset.univ.filter (fun i => x i = true)
  have hsub : Su.image pi ⊆ Sx := by
    intro i hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hi
    have huk' : u k' = true := (Finset.mem_filter.mp hk').2
    have hle : ∀ k0, ek k' k0 = true → u k0 = true := by
      intro k0 hk0
      simp only [ek, decide_eq_true_eq] at hk0
      subst hk0; exact huk'
    have hxi : x (pi k') = true := by
      rw [← hinvu]
      apply hinv_mono (ek k') u hle (pi k')
      rw [hpi_spec k']; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
  have hcard_img : (Su.image pi).card = Sx.card := by
    rw [Finset.card_image_of_injective _ hpi_inj]
    have := hwt_eq u
    rw [hinvu] at this
    exact this.symm
  have heq_sets : Su.image pi = Sx := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
  constructor
  · intro hk
    have hmem : pi k ∈ Sx := heq_sets ▸ Finset.mem_image_of_mem pi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    exact (Finset.mem_filter.mp hmem).2
  · intro hxk
    have hmem : pi k ∈ Su.image pi := heq_sets.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩
    obtain ⟨k', hk', hpi_eq⟩ := Finset.mem_image.mp hmem
    have hkk' : k' = k := hpi_inj hpi_eq
    subst hkk'
    exact (Finset.mem_filter.mp hk').2

lemma restrict_tight_circuit {α β : Type} (emb : β → α) (L : Finset (Set α))
    (gs : List (Set α × Set α × Bool)) :
    let isNC : Set β → Prop := fun s => s ≠ ∅ ∧ s ≠ Set.univ
    let L_var : Finset (Set α) := L.filter (fun u => isNC (emb ⁻¹' u))
    let Base : Set (Set β) := {s | ∃ u ∈ L_var, s = emb ⁻¹' u} ∪ {∅, Set.univ}
    ∀ Out : Finset (Set α),
      (∀ u ∈ Out, u ∈ gs.foldl stepOp (L : Set (Set α))) →
      L.card = Out.card + gs.length →
      (∀ L' : Finset (Set α), L' ⊆ L → (∀ u ∈ Out, u ∈ gs.foldl stepOp (L' : Set (Set α))) → L.card ≤ L'.card) →
      ∃ gs_b : List (Set β × Set β × Bool),
        gs_b.length + (Out.filter (fun u => isNC (emb ⁻¹' u))).card ≤ L_var.card ∧
        (∀ u ∈ Out, emb ⁻¹' u ∈ gs_b.foldl stepOp Base) := by
  classical
  intro isNC L_var Base
  induction gs using List.reverseRecOn with
  | nil =>
    intro Out hOut hTight _
    have hsub : Out ⊆ L := fun u hu => hOut u hu
    have heq : Out = L := Finset.eq_of_subset_of_card_le hsub (by simp at hTight; omega)
    subst heq
    refine ⟨[], by simp [L_var], ?_⟩
    intro u hu
    by_cases hnc : isNC (emb ⁻¹' u)
    · exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨hu, hnc⟩, rfl⟩
    · right
      dsimp [isNC] at hnc
      by_cases h0 : emb ⁻¹' u = ∅
      · exact Or.inl h0
      · exact Or.inr (by tauto)
  | append_singleton gs g ih =>
    intro Out hOut hTight hMin
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hOut
    let P := gs.foldl stepOp (L : Set (Set α))
    let w : Set α := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    have hnot_all_P : ¬ (∀ u ∈ Out, u ∈ P) := by
      intro hall
      obtain ⟨L', hL'sub, hL'card, hL'comp⟩ := exists_leaf_finset (L : Set (Set α)) gs Out hall
      have hsub : L' ⊆ L := fun u hu => hL'sub u hu
      have hcomp : ∀ u ∈ Out, u ∈ (gs ++ [g]).foldl stepOp (L' : Set (Set α)) := by
        intro u hu
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Or.inl (hL'comp u hu)
      have hge := hMin L' hsub hcomp
      rw [List.length_append, List.length_singleton] at hTight
      omega
    have hcase : w ∈ Out ∧ g.1 ∈ P ∧ g.2.1 ∈ P ∧ w ∉ P := by
      by_contra hnc
      apply hnot_all_P
      intro u hu
      rcases hOut u hu with huP | ⟨hg1, hg2, rfl⟩
      · exact huP
      · by_contra hwnP
        exact hnc ⟨hu, hg1, hg2, hwnP⟩
    rcases hcase with ⟨hwOut, hg1P, hg2P, hwnP⟩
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
    have hMin' : ∀ L' : Finset (Set α), L' ⊆ L →
        (∀ u ∈ Out', u ∈ gs.foldl stepOp (L' : Set (Set α))) → L.card ≤ L'.card := by
      intro L' hL'sub hL'comp
      apply hMin L' hL'sub
      intro u huOut
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases huw : u = w
      · subst huw
        exact Or.inr ⟨hL'comp g.1 (Finset.mem_insert_self _ _),
          hL'comp g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), rfl⟩
      · exact Or.inl (hL'comp u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, huOut⟩))))
    have hOut'_card_ge : Out.card + 1 ≤ Out'.card := by
      obtain ⟨L', hL'sub, hL'card, hL'comp⟩ := exists_leaf_finset (L : Set (Set α)) gs Out' hOut'_P
      have hge := hMin' L' (fun u hu => hL'sub u hu) hL'comp
      rw [List.length_append, List.length_singleton] at hTight
      omega
    have herase_card : (Out.erase w).card + 1 = Out.card := Finset.card_erase_add_one hwOut
    have hOut'_card_le : Out'.card ≤ (Out.erase w).card + 2 := by
      dsimp [Out']
      have ha := Finset.card_insert_le g.1 (insert g.2.1 (Out.erase w))
      have hb := Finset.card_insert_le g.2.1 (Out.erase w)
      omega
    have hOut'_card : Out'.card = Out.card + 1 := by omega
    have hTight' : L.card = Out'.card + gs.length := by
      rw [List.length_append, List.length_singleton] at hTight; omega
    have hg1_ne_g2 : g.1 ≠ g.2.1 := by
      intro heq
      have hle : Out'.card ≤ (Out.erase w).card + 1 := by
        dsimp [Out']; rw [heq, Finset.insert_idem]
        exact Finset.card_insert_le _ _
      omega
    have hg1_nmem : g.1 ∉ Out.erase w := by
      intro hmem
      have hle : Out'.card ≤ (Out.erase w).card + 1 := by
        dsimp [Out']
        have h1 : g.1 ∈ insert g.2.1 (Out.erase w) := Finset.mem_insert_of_mem hmem
        rw [Finset.insert_eq_of_mem h1]
        exact Finset.card_insert_le _ _
      omega
    have hg2_nmem : g.2.1 ∉ Out.erase w := by
      intro hmem
      have hle : Out'.card ≤ (Out.erase w).card + 1 := by
        dsimp [Out']
        rw [Finset.insert_eq_of_mem hmem]
        exact Finset.card_insert_le _ _
      omega
    obtain ⟨gs_b, hgsb_len, hgsb_comp⟩ := ih Out' hOut'_P hTight' hMin'
    have hnc_erase : (Out.filter (fun u => isNC (emb ⁻¹' u))).card ≤
        ((Out.erase w).filter (fun u => isNC (emb ⁻¹' u))).card + (if isNC (emb ⁻¹' w) then 1 else 0) := by
      have hsub : Out.filter (fun u => isNC (emb ⁻¹' u)) ⊆
          if isNC (emb ⁻¹' w) then insert w ((Out.erase w).filter (fun u => isNC (emb ⁻¹' u)))
          else (Out.erase w).filter (fun u => isNC (emb ⁻¹' u)) := by
        intro u hu
        have huO := (Finset.mem_filter.mp hu).1
        have hunc := (Finset.mem_filter.mp hu).2
        by_cases hncw : isNC (emb ⁻¹' w)
        · rw [ite_eq_left hncw]
          by_cases huw : u = w
          · subst huw; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huw, huO⟩, hunc⟩)
        · rw [ite_eq_right hncw]
          have huw : u ≠ w := fun h => hncw (h ▸ hunc)
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huw, huO⟩, hunc⟩
      have hle := Finset.card_le_card hsub
      by_cases hncw : isNC (emb ⁻¹' w)
      · rw [ite_eq_left hncw] at hle ⊢
        have := Finset.card_insert_le w ((Out.erase w).filter (fun u => isNC (emb ⁻¹' u)))
        omega
      · rw [ite_eq_right hncw] at hle ⊢; omega
    have hnc_Out' : (Out'.filter (fun u => isNC (emb ⁻¹' u))).card =
        ((Out.erase w).filter (fun u => isNC (emb ⁻¹' u))).card +
        (if isNC (emb ⁻¹' g.1) then 1 else 0) + (if isNC (emb ⁻¹' g.2.1) then 1 else 0) := by
      have hf1 : Out'.filter (fun u => isNC (emb ⁻¹' u)) =
          (if isNC (emb ⁻¹' g.1) then insert g.1 else id)
            ((if isNC (emb ⁻¹' g.2.1) then insert g.2.1 else id)
              ((Out.erase w).filter (fun u => isNC (emb ⁻¹' u)))) := by
        ext u
        by_cases h1 : isNC (emb ⁻¹' g.1) <;> by_cases h2 : isNC (emb ⁻¹' g.2.1) <;>
          simp only [Out', Finset.mem_filter, Finset.mem_insert, ite_true, ite_false, id_eq, h1, h2]
        · constructor
          · rintro ⟨rfl | rfl | hu, hnc⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hu, hnc⟩)
          · rintro (rfl | rfl | ⟨hu, hnc⟩)
            · exact ⟨Or.inl rfl, h1⟩
            · exact ⟨Or.inr (Or.inl rfl), h2⟩
            · exact ⟨Or.inr (Or.inr hu), hnc⟩
        · constructor
          · rintro ⟨rfl | rfl | hu, hnc⟩
            · exact Or.inl rfl
            · exact absurd hnc h2
            · exact Or.inr ⟨hu, hnc⟩
          · rintro (rfl | ⟨hu, hnc⟩)
            · exact ⟨Or.inl rfl, h1⟩
            · exact ⟨Or.inr (Or.inr hu), hnc⟩
        · constructor
          · rintro ⟨rfl | rfl | hu, hnc⟩
            · exact absurd hnc h1
            · exact Or.inl rfl
            · exact Or.inr ⟨hu, hnc⟩
          · rintro (rfl | ⟨hu, hnc⟩)
            · exact ⟨Or.inr (Or.inl rfl), h2⟩
            · exact ⟨Or.inr (Or.inr hu), hnc⟩
        · constructor
          · rintro ⟨rfl | rfl | hu, hnc⟩
            · exact absurd hnc h1
            · exact absurd hnc h2
            · exact ⟨hu, hnc⟩
          · rintro ⟨hu, hnc⟩
            exact ⟨Or.inr (Or.inr hu), hnc⟩
      rw [hf1]
      have h1_not : g.1 ∉ (Out.erase w).filter (fun u => isNC (emb ⁻¹' u)) :=
        fun h => hg1_nmem (Finset.mem_filter.mp h).1
      have h2_not : g.2.1 ∉ (Out.erase w).filter (fun u => isNC (emb ⁻¹' u)) :=
        fun h => hg2_nmem (Finset.mem_filter.mp h).1
      have h1_not2 : g.1 ∉ insert g.2.1 ((Out.erase w).filter (fun u => isNC (emb ⁻¹' u))) := by
        simp [hg1_ne_g2, h1_not]
      by_cases h1 : isNC (emb ⁻¹' g.1) <;> by_cases h2 : isNC (emb ⁻¹' g.2.1)
      · simp only [h1, h2, ite_true, Finset.card_insert_of_notMem h1_not2, Finset.card_insert_of_notMem h2_not]
      · simp only [h1, h2, ite_true, ite_false, id_eq, Finset.card_insert_of_notMem h1_not, add_zero]
      · simp only [h1, h2, ite_true, ite_false, id_eq, Finset.card_insert_of_notMem h2_not, add_zero]
      · simp only [h1, h2, ite_false, id_eq, add_zero]
    have hw_pre : emb ⁻¹' w = if g.2.2 then (emb ⁻¹' g.1) ∩ (emb ⁻¹' g.2.1) else (emb ⁻¹' g.1) ∪ (emb ⁻¹' g.2.1) := by
      dsimp [w]
      cases g.2.2 <;> simp [Set.preimage_inter, Set.preimage_union]
    by_cases hboth : isNC (emb ⁻¹' g.1) ∧ isNC (emb ⁻¹' g.2.1)
    · let gb : Set β × Set β × Bool := (emb ⁻¹' g.1, emb ⁻¹' g.2.1, g.2.2)
      refine ⟨gs_b ++ [gb], ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]
        rw [ite_eq_left hboth.1, ite_eq_left hboth.2] at hnc_Out'
        split_ifs at hnc_erase <;> omega
      · intro u hu
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases huw : u = w
        · subst huw
          exact Or.inr ⟨hgsb_comp g.1 (Finset.mem_insert_self _ _),
            hgsb_comp g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hw_pre⟩
        · exact Or.inl (hgsb_comp u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, hu⟩))))
    · refine ⟨gs_b, ?_, ?_⟩
      · have hnc_le : (Out.filter (fun u => isNC (emb ⁻¹' u))).card ≤
            (Out'.filter (fun u => isNC (emb ⁻¹' u))).card := by
          by_cases h1 : isNC (emb ⁻¹' g.1)
          · have h2 : ¬ isNC (emb ⁻¹' g.2.1) := fun h => hboth ⟨h1, h⟩
            rw [ite_eq_left h1, ite_eq_right h2] at hnc_Out'
            split_ifs at hnc_erase <;> omega
          · by_cases h2 : isNC (emb ⁻¹' g.2.1)
            · rw [ite_eq_right h1, ite_eq_left h2] at hnc_Out'
              split_ifs at hnc_erase <;> omega
            · have hw_const : ¬ isNC (emb ⁻¹' w) := by
                have h1c : emb ⁻¹' g.1 = ∅ ∨ emb ⁻¹' g.1 = Set.univ := by dsimp [isNC] at h1; tauto
                have h2c : emb ⁻¹' g.2.1 = ∅ ∨ emb ⁻¹' g.2.1 = Set.univ := by dsimp [isNC] at h2; tauto
                rw [hw_pre]; cases g.2.2 <;> rcases h1c with h1c | h1c <;> rcases h2c with h2c | h2c <;>
                  simp [h1c, h2c, isNC]
              rw [ite_eq_right h1, ite_eq_right h2] at hnc_Out'
              rw [ite_eq_right hw_const] at hnc_erase
              omega
        omega
      · intro u hu
        by_cases huw : u = w
        · subst huw
          have hg1_in := hgsb_comp g.1 (Finset.mem_insert_self _ _)
          have hg2_in := hgsb_comp g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have h0_in : (∅ : Set β) ∈ gs_b.foldl stepOp Base :=
            foldl_stepOp_sub_self gs_b Base (Or.inr (Or.inl rfl))
          have h1_in : (Set.univ : Set β) ∈ gs_b.foldl stepOp Base :=
            foldl_stepOp_sub_self gs_b Base (Or.inr (Or.inr rfl))
          have hconst : (emb ⁻¹' g.1 = ∅ ∨ emb ⁻¹' g.1 = Set.univ) ∨
              (emb ⁻¹' g.2.1 = ∅ ∨ emb ⁻¹' g.2.1 = Set.univ) := by
            dsimp [isNC] at hboth; tauto
          rw [hw_pre]
          cases g.2.2 <;> rcases hconst with (hc | hc) | (hc | hc) <;>
            simp [hc, hg1_in, hg2_in, h0_in, h1_in]
        · exact hgsb_comp u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, hu⟩)))

lemma foldl_stepOp_preimage {α β : Type} (f : α → β) (gs : List (Set β × Set β × Bool)) :
    ∀ {A : Set (Set β)} {B : Set (Set α)},
      (∀ u ∈ A, f ⁻¹' u ∈ B) →
      ∀ u ∈ gs.foldl stepOp A,
        f ⁻¹' u ∈ (gs.map (fun g => (f ⁻¹' g.1, f ⁻¹' g.2.1, g.2.2))).foldl stepOp B := by
  induction gs with
  | nil => intro A B h u hu; exact h u hu
  | cons g gs ih =>
    intro A B h u hu
    simp only [List.map_cons, List.foldl_cons] at hu ⊢
    apply ih _ u hu
    intro v hv
    rcases hv with hvA | ⟨h1, h2, rfl⟩
    · exact Or.inl (h v hvA)
    · refine Or.inr ⟨h g.1 h1, h g.2.1 h2, ?_⟩
      cases g.2.2 <;> simp [Set.preimage_inter, Set.preimage_union]

lemma inter_list_stepOp {α : Type} :
    ∀ (L : List (Set α)) (B : Set (Set α)) (hne : L ≠ []) (acc : Set α),
      acc ∈ B → (∀ u ∈ L, u ∈ B) →
      ∃ gs : List (Set α × Set α × Bool),
        gs.length ≤ L.length ∧
        (L.foldl (· ∩ ·) acc) ∈ gs.foldl stepOp B := by
  intro L
  induction L with
  | nil => intro _ hne; exact absurd rfl hne
  | cons u us ih =>
    intro B _ acc hacc hmem
    cases us with
    | nil =>
      refine ⟨[(acc, u, true)], by simp, ?_⟩
      simp only [List.foldl_cons, List.foldl_nil, stepOp]
      exact Or.inr ⟨hacc, hmem u (List.mem_cons_self), by simp⟩
    | cons v vs =>
      let g0 : Set α × Set α × Bool := (acc, u, true)
      have hacc' : acc ∩ u ∈ stepOp B g0 :=
        Or.inr ⟨hacc, hmem u List.mem_cons_self, by simp [g0]⟩
      have hmem' : ∀ w ∈ v :: vs, w ∈ stepOp B g0 :=
        fun w hw => Or.inl (hmem w (List.mem_cons_of_mem u hw))
      obtain ⟨gs, hlen, hin⟩ := ih (stepOp B g0) (List.cons_ne_nil v vs) (acc ∩ u) hacc' hmem'
      refine ⟨g0 :: gs, by simp; omega, ?_⟩
      simpa [List.foldl_cons] using hin

theorem main_proof :
    let can := fun (X Y : Type) (R : Set (X × Y)) (s : ℕ) =>
      let T := Set (X × Y)
      let free : Set T := {u | (∃ A : Set X, u = {p | p.1 ∈ A}) ∨
                                (∃ B : Set Y, u = {p | p.2 ∈ B})}
      let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
        g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
      ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ R ∈ gs.foldl step free
    ∀ t : ℕ, 0 < t → ∀ a b : Fin t → ℕ, (∀ i, 0 < a i ∧ 0 < b i) →
      let X := fun i => Fin (a i) → Bool
      let Y := fun i => Fin (b i) → Bool
      ∀ R : ∀ i, Set (X i × Y i),
        (∀ i, (∃ x : X i, ∀ y : Y i, (x,y) ∈ R i) ∧
              (∃ y : Y i, ∀ x : X i, (x,y) ∈ R i)) →
        (∀ i, ∀ j : Fin (a i), ∃ y : Y i, ∀ x : X i, (x,y) ∈ R i ↔ x j = true) →
        (∀ i, ∀ j : Fin (b i), ∃ x : X i, ∀ y : Y i, (x,y) ∈ R i ↔ y j = true) →
        let D : Set ((∀ i, X i) × (∀ i, Y i)) := {p | ∀ i, (p.1 i,p.2 i) ∈ R i}
        let m := ∑ i, (a i + b i)
        (∀ s, can (∀ i, X i) (∀ i, Y i) D s → m-1 ≤ s) ∧
        (can (∀ i, X i) (∀ i, Y i) D (m-1) ↔
          ∀ i, can (X i) (Y i) (R i) (a i+b i-1)) := by
  classical
  intro can t ht a b hab X Y R hall hXtest hYtest D m
  let XX := ∀ i, X i
  let YY := ∀ i, Y i
  let TD := Set (XX × YY)
  let freeD : Set TD := {u | (∃ A : Set XX, u = {p | p.1 ∈ A}) ∨ (∃ B : Set YY, u = {p | p.2 ∈ B})}
  let ιX := Σ i : Fin t, Fin (a i)
  let ιY := Σ i : Fin t, Fin (b i)
  let eX : XX ≃ (ιX → Bool) :=
    { toFun := fun x ⟨i, j⟩ => x i j
      invFun := fun f i j => f ⟨i, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eY : YY ≃ (ιY → Bool) :=
    { toFun := fun y ⟨i, j⟩ => y i j
      invFun := fun f i j => f ⟨i, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcardX : Fintype.card ιX = ∑ i : Fin t, a i := by
    simp [ιX, Fintype.card_sigma, Fintype.card_fin]
  have hcardY : Fintype.card ιY = ∑ i : Fin t, b i := by
    simp [ιY, Fintype.card_sigma, Fintype.card_fin]
  have hm_eq : m = Fintype.card ιX + Fintype.card ιY := by
    dsimp [m]; rw [Finset.sum_add_distrib, hcardX, hcardY]
  have hD_Xtest : ∀ idx : ιX, ∃ y : YY, ∀ x : XX, (x, y) ∈ D ↔ eX x idx = true := by
    rintro ⟨i, j⟩
    obtain ⟨yi, hyi⟩ := hXtest i j
    let y : YY := fun k => if h : k = i then h ▸ yi else (hall k).2.choose
    refine ⟨y, ?_⟩
    intro x
    simp only [D, Set.mem_ofPred_eq, eX, Equiv.coe_fn_mk]
    constructor
    · intro h
      have hi := h i
      dsimp [y] at hi
      simp only [↓reduceDIte] at hi
      exact (hyi (x i)).mp hi
    · intro h k
      dsimp [y]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceDIte]; exact (hyi (x k)).mpr h
      · simp only [hki, ↓reduceDIte]; exact (hall k).2.choose_spec (x k)
  have hD_Ytest : ∀ idx : ιY, ∃ x : XX, ∀ y : YY, (x, y) ∈ D ↔ eY y idx = true := by
    rintro ⟨i, j⟩
    obtain ⟨xi, hxi⟩ := hYtest i j
    let x : XX := fun k => if h : k = i then h ▸ xi else (hall k).1.choose
    refine ⟨x, ?_⟩
    intro y
    simp only [D, Set.mem_ofPred_eq, eY, Equiv.coe_fn_mk]
    constructor
    · intro h
      have hi := h i
      dsimp [x] at hi
      simp only [↓reduceDIte] at hi
      exact (hxi (y i)).mp hi
    · intro h k
      dsimp [x]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceDIte]; exact (hxi (y k)).mpr h
      · simp only [hki, ↓reduceDIte]; exact (hall k).1.choose_spec (y k)
  have hleaf_lb : ∀ (L : Finset TD) (gs : List (TD × TD × Bool)),
      (∀ u ∈ L, u ∈ freeD) → D ∈ gs.foldl stepOp (L : Set TD) →
      m ≤ L.card ∧
      (L.card = m →
        ∃ (LX LY : Finset TD) (piX : LX → ιX) (piY : LY → ιY),
          LX ∪ LY = L ∧ Disjoint LX LY ∧
          Function.Bijective piX ∧ Function.Bijective piY ∧
          (∀ u : LX, (u : TD) = {p | p.1 (piX u).1 (piX u).2 = true}) ∧
          (∀ u : LY, (u : TD) = {p | p.2 (piY u).1 (piY u).2 = true})) := by
    intro L gs hLfree hDR
    let LX : Finset TD := L.filter (fun u => ∃ A : Set XX, u = {p | p.1 ∈ A})
    let LY : Finset TD := L.filter (fun u => ¬∃ A : Set XX, u = {p | p.1 ∈ A})
    have hL_split : LX.card + LY.card = L.card :=
      Finset.card_filter_add_card_filter_not (s := L) (fun u => ∃ A : Set XX, u = {p | p.1 ∈ A})
    have hLX_prop : ∀ u : LX, ∃ A : Set XX, (u : TD) = {p | p.1 ∈ A} :=
      fun u => (Finset.mem_filter.mp u.2).2
    have hLY_prop : ∀ u : LY, ∃ B : Set YY, (u : TD) = {p | p.2 ∈ B} := by
      intro u
      rcases hLfree u.1 (Finset.mem_filter.mp u.2).1 with hX | hY
      · exact absurd hX (Finset.mem_filter.mp u.2).2
      · exact hY
    let y0 : YY := fun _ _ => false
    let x0 : XX := fun _ _ => false
    let sigX : (ιX → Bool) → (LX → Bool) := fun fx u => decide ((eX.symm fx, y0) ∈ (u : TD))
    let sigY : (ιY → Bool) → (LY → Bool) := fun fy u => decide ((x0, eY.symm fy) ∈ (u : TD))
    have hsigX_iff : ∀ (u : LX) (x : XX) (y : YY), (x, y) ∈ (u : TD) ↔ sigX (eX x) u = true := by
      intro u x y
      obtain ⟨A, hA⟩ := hLX_prop u
      simp only [sigX, decide_eq_true_eq, eX.symm_apply_apply, hA]; rfl
    have hsigY_iff : ∀ (u : LY) (x : XX) (y : YY), (x, y) ∈ (u : TD) ↔ sigY (eY y) u = true := by
      intro u x y
      obtain ⟨B, hB⟩ := hLY_prop u
      simp only [sigY, decide_eq_true_eq, eY.symm_apply_apply, hB]; rfl
    have hmonoX : ∀ f1 f2 : ιX → Bool,
        (∀ u : LX, sigX f1 u = true → sigX f2 u = true) →
        ∀ idx : ιX, f1 idx = true → f2 idx = true := by
      intro f1 f2 hle idx hf1
      obtain ⟨yi, hyi⟩ := hD_Xtest idx
      let x1 := eX.symm f1; let x2 := eX.symm f2
      have hx1 : eX x1 = f1 := eX.apply_symm_apply f1
      have hx2 : eX x2 = f2 := eX.apply_symm_apply f2
      have h1 : (x1, yi) ∈ D := (hyi x1).mpr (hx1.symm ▸ hf1)
      have h2 : (x2, yi) ∈ D := by
        apply foldl_stepOp_preserves_imp (x1, yi) (x2, yi) gs _ D hDR h1
        intro u huL hmem
        by_cases hX : ∃ A : Set XX, u = {p | p.1 ∈ A}
        · let u' : LX := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
          exact (hsigX_iff u' x2 yi).mpr (hx2.symm ▸ hle u' (hx1 ▸ (hsigX_iff u' x1 yi).mp hmem))
        · let u' : LY := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
          obtain ⟨B, hB⟩ := hLY_prop u'
          dsimp [u'] at hB; rw [hB] at hmem ⊢; exact hmem
      exact hx2 ▸ (hyi x2).mp h2
    have hmonoY : ∀ f1 f2 : ιY → Bool,
        (∀ u : LY, sigY f1 u = true → sigY f2 u = true) →
        ∀ idx : ιY, f1 idx = true → f2 idx = true := by
      intro f1 f2 hle idx hf1
      obtain ⟨xi, hxi⟩ := hD_Ytest idx
      let y1 := eY.symm f1; let y2 := eY.symm f2
      have hy1 : eY y1 = f1 := eY.apply_symm_apply f1
      have hy2 : eY y2 = f2 := eY.apply_symm_apply f2
      have h1 : (xi, y1) ∈ D := (hxi y1).mpr (hy1.symm ▸ hf1)
      have h2 : (xi, y2) ∈ D := by
        apply foldl_stepOp_preserves_imp (xi, y1) (xi, y2) gs _ D hDR h1
        intro u huL hmem
        by_cases hX : ∃ A : Set XX, u = {p | p.1 ∈ A}
        · obtain ⟨A, hA⟩ := hX; rw [hA] at hmem ⊢; exact hmem
        · let u' : LY := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
          exact (hsigY_iff u' xi y2).mpr (hy2.symm ▸ hle u' (hy1 ▸ (hsigY_iff u' xi y1).mp hmem))
      exact hy2 ▸ (hxi y2).mp h2
    have hresX := cube_mono_card_and_atoms sigX hmonoX
    have hresY := cube_mono_card_and_atoms sigY hmonoY
    rw [Fintype.card_coe] at hresX hresY
    refine ⟨by omega, ?_⟩
    intro hL_eq
    have hLX_eq : LX.card = Fintype.card ιX := by omega
    have hLY_eq : LY.card = Fintype.card ιY := by omega
    obtain ⟨piX, hpiX_bij, hpiX_spec⟩ := hresX.2 hLX_eq
    obtain ⟨piY, hpiY_bij, hpiY_spec⟩ := hresY.2 hLY_eq
    refine ⟨LX, LY, piX, piY, ?_, ?_, hpiX_bij, hpiY_bij, ?_, ?_⟩
    · ext u; simp [LX, LY]; tauto
    · rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    · intro u; ext ⟨x, y⟩
      exact (hsigX_iff u x y).trans (hpiX_spec u (eX x))
    · intro u; ext ⟨x, y⟩
      exact (hsigY_iff u x y).trans (hpiY_spec u (eY y))
  have hm_ge_2t : 2 * t ≤ m := by
    dsimp [m]
    have hsum : ∑ _i : Fin t, 2 ≤ ∑ i : Fin t, (a i + b i) := by
      apply Finset.sum_le_sum
      intro i _; have := hab i; omega
    have hsum' : t * 2 ≤ ∑ i : Fin t, (a i + b i) := by
      simpa [Finset.sum_const, Fintype.card_fin] using hsum
    omega
  have hlb_all : ∀ s, can XX YY D s → m - 1 ≤ s := by
    intro s ⟨gs, hlen, hD⟩
    have hD' : ∀ u ∈ ({D} : Finset TD), u ∈ gs.foldl stepOp freeD := by
      intro u hu; rw [Finset.mem_singleton.mp hu]; exact hD
    obtain ⟨L, hLfree, hLcard, hLR⟩ := exists_leaf_finset freeD gs {D} hD'
    have hLcard' : L.card ≤ gs.length + 1 := by rw [Finset.card_singleton] at hLcard; omega
    have hge := (hleaf_lb L gs hLfree (hLR D (Finset.mem_singleton_self D))).1
    omega
  refine ⟨hlb_all, ?_⟩
  constructor
  · intro ⟨gs, hlen, hD⟩ i0
    have hD' : ∀ u ∈ ({D} : Finset TD), u ∈ gs.foldl stepOp freeD := by
      intro u hu; rw [Finset.mem_singleton.mp hu]; exact hD
    obtain ⟨L, hLfree, hLcard, hLR⟩ := exists_leaf_finset freeD gs {D} hD'
    have hLcard' : L.card ≤ gs.length + 1 := by rw [Finset.card_singleton] at hLcard; omega
    have hDR : D ∈ gs.foldl stepOp (L : Set TD) := hLR D (Finset.mem_singleton_self D)
    have hinfo := hleaf_lb L gs hLfree hDR
    have hL_eq : L.card = m := by omega
    have hgs_eq : gs.length = m - 1 := by omega
    obtain ⟨LX, LY, piX, piY, hLXLY_u, hLXLY_d, hpiX_bij, hpiY_bij, hLX_eq, hLY_eq⟩ := hinfo.2 hL_eq
    let emb : X i0 × Y i0 → XX × YY := fun ⟨x, y⟩ =>
      (fun k => if h : k = i0 then h ▸ x else (hall k).1.choose,
       fun k => if h : k = i0 then h ▸ y else (hall k).2.choose)
    have hemb_D : emb ⁻¹' D = R i0 := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, D, emb]
      constructor
      · intro h
        have h0 := h i0
        simp only [↓reduceDIte] at h0
        exact h0
      · intro h k
        by_cases hk : k = i0
        · subst hk; simp only [↓reduceDIte]; exact h
        · simp only [hk, ↓reduceDIte]
          exact (hall k).1.choose_spec _
    have hRi0_nc : emb ⁻¹' D ≠ ∅ ∧ emb ⁻¹' D ≠ Set.univ := by
      rw [hemb_D]
      let j0 : Fin (a i0) := ⟨0, (hab i0).1⟩
      obtain ⟨y0, hy0⟩ := hXtest i0 j0
      constructor
      · intro h0
        have hin : (fun _ => true, y0) ∈ R i0 := (hy0 (fun _ => true)).mpr rfl
        rw [h0] at hin; exact hin
      · intro h1
        have hnot : (fun _ => false, y0) ∉ R i0 := by
          intro hin; have := (hy0 (fun _ => false)).mp hin; cases this
        apply hnot; rw [h1]; trivial
    have hMin : ∀ L' : Finset TD, L' ⊆ L →
        (∀ u ∈ ({D} : Finset TD), u ∈ gs.foldl stepOp (L' : Set TD)) → L.card ≤ L'.card := by
      intro L' hL'sub hL'comp
      have hge := (hleaf_lb L' gs (fun u hu => hLfree u (hL'sub hu)) (hL'comp D (Finset.mem_singleton_self D))).1
      omega
    have hTight : L.card = ({D} : Finset TD).card + gs.length := by
      rw [Finset.card_singleton]; omega
    obtain ⟨gs_b, hgsb_len, hgsb_comp⟩ := restrict_tight_circuit emb L gs {D} hLR hTight hMin
    let isNC : Set (X i0 × Y i0) → Prop := fun s => s ≠ ∅ ∧ s ≠ Set.univ
    let L_var : Finset TD := L.filter (fun u => isNC (emb ⁻¹' u))
    have hOut_nc : (({D} : Finset TD).filter (fun u => isNC (emb ⁻¹' u))).card = 1 := by
      have hf : ({D} : Finset TD).filter (fun u => isNC (emb ⁻¹' u)) = {D} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact hRi0_nc
      rw [hf, Finset.card_singleton]
    let free_i0 : Set (Set (X i0 × Y i0)) :=
      {u | (∃ A : Set (X i0), u = {p | p.1 ∈ A}) ∨ (∃ B : Set (Y i0), u = {p | p.2 ∈ B})}
    have hBase_sub : ({s | ∃ u ∈ L_var, s = emb ⁻¹' u} ∪ {∅, Set.univ}) ⊆ free_i0 := by
      intro s hs
      rcases hs with ⟨u, hu, rfl⟩ | (rfl | rfl)
      · have huL : u ∈ L := (Finset.mem_filter.mp hu).1
        rw [← hLXLY_u] at huL
        rcases Finset.mem_union.mp huL with huX | huY
        · let u' : LX := ⟨u, huX⟩
          have hu_eq : u = {p | p.1 (piX u').1 (piX u').2 = true} := hLX_eq u'
          left
          refine ⟨{x : X i0 | (emb (x, fun _ => false)).1 (piX u').1 (piX u').2 = true}, ?_⟩
          ext ⟨x, y⟩; rw [hu_eq]; rfl
        · let u' : LY := ⟨u, huY⟩
          have hu_eq : u = {p | p.2 (piY u').1 (piY u').2 = true} := hLY_eq u'
          right
          refine ⟨{y : Y i0 | (emb (fun _ => false, y)).2 (piY u').1 (piY u').2 = true}, ?_⟩
          ext ⟨x, y⟩; rw [hu_eq]; rfl
      · exact Or.inl ⟨∅, by ext ⟨x, y⟩; simp⟩
      · exact Or.inl ⟨Set.univ, by ext ⟨x, y⟩; simp⟩
    have hLvar_le : L_var.card ≤ a i0 + b i0 := by
      let LX_i0 : Finset TD := LX.filter (fun u => ∃ hu : u ∈ LX, (piX ⟨u, hu⟩).1 = i0)
      let LY_i0 : Finset TD := LY.filter (fun u => ∃ hu : u ∈ LY, (piY ⟨u, hu⟩).1 = i0)
      have hsub : L_var ⊆ LX_i0 ∪ LY_i0 := by
        intro u hu
        have huL : u ∈ L := (Finset.mem_filter.mp hu).1
        have hunc : isNC (emb ⁻¹' u) := (Finset.mem_filter.mp hu).2
        rw [← hLXLY_u] at huL
        rcases Finset.mem_union.mp huL with huX | huY
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨huX, huX, ?_⟩
          by_contra hne
          let u' : LX := ⟨u, huX⟩
          have hu_eq : u = {p | p.1 (piX u').1 (piX u').2 = true} := hLX_eq u'
          have hpre : emb ⁻¹' u = if (hall (piX u').1).1.choose (piX u').2 = true then Set.univ else ∅ := by
            ext ⟨x, y⟩
            rw [Set.mem_preimage, hu_eq]
            change (emb (x, y)).1 (piX u').1 (piX u').2 = true ↔ _
            dsimp [emb, u']
            rw [dif_neg hne]
            by_cases hval : (hall (piX ⟨u, huX⟩).1).1.choose (piX ⟨u, huX⟩).2 = true
            · simp [hval]
            · simp [hval]
          by_cases hval : (hall (piX u').1).1.choose (piX u').2 = true
          · rw [ite_eq_left hval] at hpre; exact hunc.2 hpre
          · rw [ite_eq_right hval] at hpre; exact hunc.1 hpre
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨huY, huY, ?_⟩
          by_contra hne
          let u' : LY := ⟨u, huY⟩
          have hu_eq : u = {p | p.2 (piY u').1 (piY u').2 = true} := hLY_eq u'
          have hpre : emb ⁻¹' u = if (hall (piY u').1).2.choose (piY u').2 = true then Set.univ else ∅ := by
            ext ⟨x, y⟩
            rw [Set.mem_preimage, hu_eq]
            change (emb (x, y)).2 (piY u').1 (piY u').2 = true ↔ _
            dsimp [emb, u']
            rw [dif_neg hne]
            by_cases hval : (hall (piY ⟨u, huY⟩).1).2.choose (piY ⟨u, huY⟩).2 = true
            · simp [hval]
            · simp [hval]
          by_cases hval : (hall (piY u').1).2.choose (piY u').2 = true
          · rw [ite_eq_left hval] at hpre; exact hunc.2 hpre
          · rw [ite_eq_right hval] at hpre; exact hunc.1 hpre
      have hcast_val : ∀ (f : Fin t → ℕ) {k1 k2 : Fin t} (h : k1 = k2) (j : Fin (f k1)),
          (h ▸ j : Fin (f k2)).val = j.val := by
        intro f k1 k2 h j; subst h; rfl
      have hLX_i0_le : LX_i0.card ≤ a i0 := by
        have hle : LX_i0.card ≤ (Finset.univ : Finset (Fin (a i0))).card := by
          apply Finset.card_le_card_of_injOn (fun u => if h : ∃ hu : u ∈ LX, (piX ⟨u, hu⟩).1 = i0 then
            h.choose_spec ▸ (piX ⟨u, h.choose⟩).2 else ⟨0, (hab i0).1⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro u1 hu1 u2 hu2 heq
            have h1 : ∃ hu : u1 ∈ LX, (piX ⟨u1, hu⟩).1 = i0 := (Finset.mem_filter.mp hu1).2
            have h2 : ∃ hu : u2 ∈ LX, (piX ⟨u2, hu⟩).1 = i0 := (Finset.mem_filter.mp hu2).2
            dsimp only at heq
            simp only [h1, h2, ↓reduceDIte] at heq
            have hjeq : (piX ⟨u1, h1.choose⟩).2.val = (piX ⟨u2, h2.choose⟩).2.val := by
              have hv := congrArg Fin.val heq
              rwa [hcast_val a h1.choose_spec, hcast_val a h2.choose_spec] at hv
            have hpi_eq : piX ⟨u1, h1.choose⟩ = piX ⟨u2, h2.choose⟩ := by
              have hk1 : (piX ⟨u1, h1.choose⟩).1 = i0 := h1.choose_spec
              have hk2 : (piX ⟨u2, h2.choose⟩).1 = i0 := h2.choose_spec
              rcases hp1 : piX ⟨u1, h1.choose⟩ with ⟨k1, j1⟩
              rcases hp2 : piX ⟨u2, h2.choose⟩ with ⟨k2, j2⟩
              rw [hp1] at hk1 hjeq; rw [hp2] at hk2 hjeq
              subst hk1; subst hk2
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq))
            exact congrArg Subtype.val (hpiX_bij.1 hpi_eq)
        simpa [Fintype.card_fin] using hle
      have hLY_i0_le : LY_i0.card ≤ b i0 := by
        have hle : LY_i0.card ≤ (Finset.univ : Finset (Fin (b i0))).card := by
          apply Finset.card_le_card_of_injOn (fun u => if h : ∃ hu : u ∈ LY, (piY ⟨u, hu⟩).1 = i0 then
            h.choose_spec ▸ (piY ⟨u, h.choose⟩).2 else ⟨0, (hab i0).2⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro u1 hu1 u2 hu2 heq
            have h1 : ∃ hu : u1 ∈ LY, (piY ⟨u1, hu⟩).1 = i0 := (Finset.mem_filter.mp hu1).2
            have h2 : ∃ hu : u2 ∈ LY, (piY ⟨u2, hu⟩).1 = i0 := (Finset.mem_filter.mp hu2).2
            dsimp only at heq
            simp only [h1, h2, ↓reduceDIte] at heq
            have hjeq : (piY ⟨u1, h1.choose⟩).2.val = (piY ⟨u2, h2.choose⟩).2.val := by
              have hv := congrArg Fin.val heq
              rwa [hcast_val b h1.choose_spec, hcast_val b h2.choose_spec] at hv
            have hpi_eq : piY ⟨u1, h1.choose⟩ = piY ⟨u2, h2.choose⟩ := by
              have hk1 : (piY ⟨u1, h1.choose⟩).1 = i0 := h1.choose_spec
              have hk2 : (piY ⟨u2, h2.choose⟩).1 = i0 := h2.choose_spec
              rcases hp1 : piY ⟨u1, h1.choose⟩ with ⟨k1, j1⟩
              rcases hp2 : piY ⟨u2, h2.choose⟩ with ⟨k2, j2⟩
              rw [hp1] at hk1 hjeq; rw [hp2] at hk2 hjeq
              subst hk1; subst hk2
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq))
            exact congrArg Subtype.val (hpiY_bij.1 hpi_eq)
        simpa [Fintype.card_fin] using hle
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le LX_i0 LY_i0
      omega
    have hgsb_len' : gs_b.length + 1 ≤ L_var.card := by
      have := hgsb_len
      change gs_b.length + (({D} : Finset TD).filter (fun u => isNC (emb ⁻¹' u))).card ≤ L_var.card at this
      omega
    refine ⟨gs_b, by omega, ?_⟩
    have hD_in := hgsb_comp D (Finset.mem_singleton_self D)
    rw [hemb_D] at hD_in
    exact foldl_stepOp_mono_init gs_b hBase_sub hD_in
  · intro hfactors
    let proj (i : Fin t) : XX × YY → X i × Y i := fun p => (p.1 i, p.2 i)
    let gsF (i : Fin t) : List (TD × TD × Bool) :=
      ((hfactors i).choose).map (fun g => (proj i ⁻¹' g.1, proj i ⁻¹' g.2.1, g.2.2))
    have hgsF_len : ∀ i : Fin t, (gsF i).length ≤ a i + b i - 1 := by
      intro i; simp [gsF]; exact (hfactors i).choose_spec.1
    have hgsF_comp : ∀ i : Fin t, proj i ⁻¹' (R i) ∈ (gsF i).foldl stepOp freeD := by
      intro i
      apply foldl_stepOp_preimage (proj i) (hfactors i).choose _ (R i) (hfactors i).choose_spec.2
      intro u hu
      rcases hu with ⟨A, rfl⟩ | ⟨B, rfl⟩
      · exact Or.inl ⟨{x : XX | x i ∈ A}, rfl⟩
      · exact Or.inr ⟨{y : YY | y i ∈ B}, rfl⟩
    let gsAll : List (TD × TD × Bool) := (List.finRange t).flatMap gsF
    have hgsAll_len : gsAll.length ≤ m - t := by
      have hlen : gsAll.length = ((List.finRange t).map (fun i => (gsF i).length)).sum := by
        simp [gsAll, List.length_flatMap]
      have hsum_le : ((List.finRange t).map (fun i => (gsF i).length)).sum ≤
          ∑ i : Fin t, (a i + b i - 1) := by
        have h1 : ∑ i : Fin t, (gsF i).length ≤ ∑ i : Fin t, (a i + b i - 1) :=
          Finset.sum_le_sum (fun i _ => hgsF_len i)
        have h2 : ((List.finRange t).map (fun i => (gsF i).length)).sum = ∑ i : Fin t, (gsF i).length := by
          have hnodup_sum : ∀ (L : List (Fin t)) (f : Fin t → ℕ), L.Nodup →
              (L.map f).sum = L.toFinset.sum f := by
            intro L f hnd
            induction L with
            | nil => simp
            | cons x xs ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
              rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
          rw [hnodup_sum (List.finRange t) _ (List.nodup_finRange t)]
          have huniv : (List.finRange t).toFinset = Finset.univ := by
            ext i; simp [List.mem_finRange]
          rw [huniv]
        omega
      have hsub_sum : ∑ i : Fin t, (a i + b i - 1) + t = m := by
        have hadd : ∑ i : Fin t, ((a i + b i - 1) + 1) = ∑ i : Fin t, (a i + b i) := by
          apply Finset.sum_congr rfl; intro i _; have := hab i; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] at hadd
        exact hadd
      omega
    have hgsAll_comp : ∀ i : Fin t, proj i ⁻¹' (R i) ∈ gsAll.foldl stepOp freeD := by
      intro i
      have hmem : i ∈ List.finRange t := List.mem_finRange i
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
      have hsplit : gsAll = (l1.flatMap gsF) ++ (gsF i) ++ (l2.flatMap gsF) := by
        dsimp [gsAll]; rw [hl]; simp [List.flatMap_append, List.append_assoc]
      rw [hsplit, List.foldl_append, List.foldl_append]
      apply foldl_stepOp_sub_self (l2.flatMap gsF)
      apply foldl_stepOp_mono_init (gsF i) (foldl_stepOp_sub_self (l1.flatMap gsF) freeD)
      exact hgsF_comp i
    let i0 : Fin t := ⟨0, ht⟩
    let restIdx : List (Fin t) := (List.finRange t).tail
    have hfin_eq : List.finRange t = i0 :: restIdx := by
      cases t with
      | zero => omega
      | succ k => simp [restIdx, i0, List.finRange_succ]
    have hrest_len : restIdx.length = t - 1 := by
      have h := congrArg List.length hfin_eq
      simp at h; omega
    let B := gsAll.foldl stepOp freeD
    by_cases hrest_nil : restIdx = []
    · have ht1 : t = 1 := by
        have := congrArg List.length hrest_nil
        rw [hrest_len, List.length_nil] at this; omega
      have hD_eq : D = proj i0 ⁻¹' (R i0) := by
        ext p
        simp only [D, Set.mem_preimage, proj]
        constructor
        · intro h; exact h i0
        · intro h i
          have : i = i0 := Fin.ext (by omega)
          rw [this]; exact h
      refine ⟨gsAll, ?_, ?_⟩
      · rw [ht1] at hgsAll_len; exact hgsAll_len
      · rw [hD_eq]; exact hgsAll_comp i0
    · let restSets : List TD := restIdx.map (fun i => proj i ⁻¹' (R i))
      have hne : restSets ≠ [] := by simp [restSets, hrest_nil]
      obtain ⟨gsInt, hgsInt_len, hgsInt_in⟩ :=
        inter_list_stepOp restSets B hne (proj i0 ⁻¹' (R i0)) (hgsAll_comp i0)
          (by intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact hgsAll_comp i)
      have hfold_eq : restSets.foldl (· ∩ ·) (proj i0 ⁻¹' (R i0)) = D := by
        have hfold_mem : ∀ (L : List (Fin t)) (acc : TD) (p : XX × YY),
            p ∈ (L.map (fun i => proj i ⁻¹' (R i))).foldl (· ∩ ·) acc ↔
            p ∈ acc ∧ ∀ i ∈ L, (p.1 i, p.2 i) ∈ R i := by
          intro L
          induction L with
          | nil => intro acc p; simp
          | cons j js ih =>
            intro acc p
            simp only [List.map_cons, List.foldl_cons, ih, proj, List.mem_cons, forall_eq_or_imp]
            rw [Set.mem_inter_iff, Set.mem_preimage]
            tauto
        ext p
        rw [hfold_mem]
        simp only [D, proj]
        constructor
        · rintro ⟨h0, hrest⟩ i
          have hmem : i ∈ i0 :: restIdx := hfin_eq ▸ List.mem_finRange i
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact h0
          · exact hrest i hr
        · intro h
          exact ⟨h i0, fun i _ => h i⟩
      refine ⟨gsAll ++ gsInt, ?_, ?_⟩
      · rw [List.length_append]
        have : restSets.length = t - 1 := by simp [restSets, hrest_len]
        omega
      · rw [List.foldl_append, ← hfold_eq]
        exact hgsInt_in

end PEqualNP.Outside.L_lib_3083

theorem PEqualNP.Outside.L_lib_3083 :
(
let can := fun (X Y : Type) (R : Set (X × Y)) (s : ℕ) =>
  let T := Set (X × Y)
  let free : Set T := {u | (∃ A : Set X, u = {p | p.1 ∈ A}) ∨
                            (∃ B : Set Y, u = {p | p.2 ∈ B})}
  let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
    g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
  ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ R ∈ gs.foldl step free
∀ t : ℕ, 0 < t → ∀ a b : Fin t → ℕ, (∀ i, 0 < a i ∧ 0 < b i) →
  let X := fun i => Fin (a i) → Bool
  let Y := fun i => Fin (b i) → Bool
  ∀ R : ∀ i, Set (X i × Y i),
    (∀ i, (∃ x : X i, ∀ y : Y i, (x,y) ∈ R i) ∧
          (∃ y : Y i, ∀ x : X i, (x,y) ∈ R i)) →
    (∀ i, ∀ j : Fin (a i), ∃ y : Y i, ∀ x : X i, (x,y) ∈ R i ↔ x j = true) →
    (∀ i, ∀ j : Fin (b i), ∃ x : X i, ∀ y : Y i, (x,y) ∈ R i ↔ y j = true) →
    let D : Set ((∀ i, X i) × (∀ i, Y i)) := {p | ∀ i, (p.1 i,p.2 i) ∈ R i}
    let m := ∑ i, (a i + b i)
    (∀ s, can (∀ i, X i) (∀ i, Y i) D s → m-1 ≤ s) ∧
    (can (∀ i, X i) (∀ i, Y i) D (m-1) ↔
      ∀ i, can (X i) (Y i) (R i) (a i+b i-1))
) :=
  PEqualNP.Outside.L_lib_3083.main_proof
