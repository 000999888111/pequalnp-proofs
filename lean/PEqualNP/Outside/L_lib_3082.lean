import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Basic

namespace PEqualNP.Outside.L_lib_3082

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

lemma bwt_le_card {α : Type} [Fintype α] (f : α → Bool) : bwt f ≤ Fintype.card α := by
  exact Finset.card_le_univ _

lemma bwt_not {α : Type} [Fintype α] (f : α → Bool) :
    bwt (fun i => !f i) + bwt f = Fintype.card α := by
  classical
  have h1 : Finset.univ.filter (fun i : α => !f i = true) =
      Finset.univ.filter (fun i : α => ¬(f i = true)) := by
    ext i; cases f i <;> simp
  simp only [bwt, h1]
  rw [add_comm]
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

lemma cube_mono_card_and_atoms {a : ℕ} {K : Type} [Fintype K]
    (sig : (Fin a → Bool) → (K → Bool))
    (hmono : ∀ x1 x2 : Fin a → Bool,
      (∀ k : K, sig x1 k = true → sig x2 k = true) →
      (∀ i : Fin a, x1 i = true → x2 i = true)) :
    a ≤ Fintype.card K ∧
    (Fintype.card K = a → ∀ k : K, ∃ i : Fin a, ∀ x : Fin a → Bool, sig x k = true ↔ x i = true) := by
  classical
  have hinj : Function.Injective sig := by
    intro x1 x2 heq
    funext i
    have h1 := hmono x1 x2 (fun k hk => heq ▸ hk) i
    have h2 := hmono x2 x1 (fun k hk => heq.symm ▸ hk) i
    cases hx1 : x1 i <;> cases hx2 : x2 i <;> simp_all
  have hcard_le : a ≤ Fintype.card K := by
    have hle := Fintype.card_le_of_injective sig hinj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
  refine ⟨hcard_le, ?_⟩
  intro hcard_eq
  have hcard_types : Fintype.card (Fin a → Bool) = Fintype.card (K → Bool) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hcard_eq]
  have hbij : Function.Bijective sig :=
    (Fintype.bijective_iff_injective_and_card sig).mpr ⟨hinj, hcard_types⟩
  let e : (Fin a → Bool) ≃ (K → Bool) := Equiv.ofBijective sig hbij
  let inv : (K → Bool) → (Fin a → Bool) := e.symm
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
  let invDual : (K → Bool) → (Fin a → Bool) := fun u i => !(inv (fun k => !(u k)) i)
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
    rw [Fintype.card_fin] at hnot_inv
    rw [hcard_eq] at hnot_u
    omega
  let ek (k : K) : K → Bool := fun k' => decide (k' = k)
  have hek_wt : ∀ k : K, bwt (ek k) = 1 := by
    intro k
    have hf : Finset.univ.filter (fun k' : K => ek k k' = true) = {k} := by
      ext k'; simp [ek]
    simp [bwt, hf]
  have hatom : ∀ k : K, ∃ i : Fin a, inv (ek k) = fun i' => decide (i' = i) := by
    intro k
    have hcard1 : (Finset.univ.filter (fun i : Fin a => inv (ek k) i = true)).card = 1 := by
      have := hwt_eq (ek k)
      rw [hek_wt k] at this
      exact this
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨i, ?_⟩
    funext i'
    have hiff : inv (ek k) i' = true ↔ i' = i := by
      have hm : i' ∈ Finset.univ.filter (fun j : Fin a => inv (ek k) j = true) ↔ i' ∈ ({i} : Finset (Fin a)) := by
        rw [hi]
      simpa using hm
    cases h : inv (ek k) i' <;> by_cases heq : i' = i <;> simp_all
  let pi : K → Fin a := fun k => (hatom k).choose
  have hpi_spec : ∀ k : K, inv (ek k) = fun i' => decide (i' = pi k) :=
    fun k => (hatom k).choose_spec
  have hpi_inj : Function.Injective pi := by
    intro k1 k2 heq
    have h1 : inv (ek k1) = inv (ek k2) := by rw [hpi_spec k1, hpi_spec k2, heq]
    have h2 := e.symm.injective h1
    have h3 := congrFun h2 k1
    simp [ek] at h3
    exact h3
  intro k
  refine ⟨pi k, ?_⟩
  intro x
  let u := sig x
  have hinvu : inv u = x := e.symm_apply_apply x
  let Su : Finset K := Finset.univ.filter (fun k' => u k' = true)
  let Sx : Finset (Fin a) := Finset.univ.filter (fun i => x i = true)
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

theorem main_proof :
    ∀ a b : ℕ, 0 < a → 0 < b →
      let X := Fin a → Bool
      let Y := Fin b → Bool
      let T := Set (X × Y)
      let free : Set T := {u | (∃ A : Set X, u = {p | p.1 ∈ A}) ∨
        (∃ B : Set Y, u = {p | p.2 ∈ B})}
      let raw : Set T := {u | (∃ i : Fin a, u = {p | p.1 i = true}) ∨
        (∃ j : Fin b, u = {p | p.2 j = true})}
      let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
        g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
      let can := fun (A : Set T) (R : T) (s : ℕ) =>
        ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ R ∈ gs.foldl step A
      ∀ R : T,
        (∀ i : Fin a, ∃ y : Y, ∀ x : X, (x,y) ∈ R ↔ x i = true) →
        (∀ j : Fin b, ∃ x : X, ∀ y : Y, (x,y) ∈ R ↔ y j = true) →
        (∀ s, can free R s → a+b-1 ≤ s) ∧
        (can free R (a+b-1) ↔ can raw R (a+b-1)) := by
  classical
  intro a b ha hb X Y T free raw step can R hXtest hYtest
  have hstep_eq : step = stepOp := rfl
  have hraw_sub : raw ⊆ free := by
    intro u hu
    rcases hu with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨{x : X | x i = true}, rfl⟩
    · exact Or.inr ⟨{y : Y | y j = true}, rfl⟩
  have hcore : ∀ s, can free R s →
      a + b - 1 ≤ s ∧ (s = a + b - 1 → can raw R (a + b - 1)) := by
    intro s ⟨gs, hgs_len, hR⟩
    rw [hstep_eq] at hR
    obtain ⟨L, hLfree, hLcard, hLR⟩ := exists_leaf_finset free gs {R} (by simpa using hR)
    have hLcard' : L.card ≤ gs.length + 1 := by rw [Finset.card_singleton] at hLcard; omega
    have hR_L : R ∈ gs.foldl stepOp (L : Set T) := hLR R (Finset.mem_singleton_self R)
    let LX : Finset T := L.filter (fun u => ∃ A : Set X, u = {p | p.1 ∈ A})
    let LY : Finset T := L.filter (fun u => ¬∃ A : Set X, u = {p | p.1 ∈ A})
    have hL_split : LX.card + LY.card = L.card :=
      Finset.card_filter_add_card_filter_not (s := L) (fun u => ∃ A : Set X, u = {p | p.1 ∈ A})
    have hLX_prop : ∀ u : LX, ∃ A : Set X, (u : T) = {p | p.1 ∈ A} :=
      fun u => (Finset.mem_filter.mp u.2).2
    have hLY_prop : ∀ u : LY, ∃ B : Set Y, (u : T) = {p | p.2 ∈ B} := by
      intro u
      have huL : (u : T) ∈ L := (Finset.mem_filter.mp u.2).1
      have hnotX : ¬∃ A : Set X, (u : T) = {p | p.1 ∈ A} := (Finset.mem_filter.mp u.2).2
      rcases hLfree u.1 huL with hX | hY
      · exact absurd hX hnotX
      · exact hY
    let y0 : Y := fun _ => false
    let x0 : X := fun _ => false
    let sigX : X → (LX → Bool) := fun x u => decide ((x, y0) ∈ (u : T))
    let sigY : Y → (LY → Bool) := fun y u => decide ((x0, y) ∈ (u : T))
    have hsigX_iff : ∀ (u : LX) (x : X) (y : Y), (x, y) ∈ (u : T) ↔ sigX x u = true := by
      intro u x y
      obtain ⟨A, hA⟩ := hLX_prop u
      simp only [sigX, decide_eq_true_eq, hA]; rfl
    have hsigY_iff : ∀ (u : LY) (x : X) (y : Y), (x, y) ∈ (u : T) ↔ sigY y u = true := by
      intro u x y
      obtain ⟨B, hB⟩ := hLY_prop u
      simp only [sigY, decide_eq_true_eq, hB]; rfl
    have hmonoX : ∀ x1 x2 : X,
        (∀ u : LX, sigX x1 u = true → sigX x2 u = true) →
        ∀ i : Fin a, x1 i = true → x2 i = true := by
      intro x1 x2 hle i hx1
      obtain ⟨yi, hyi⟩ := hXtest i
      have h1 : (x1, yi) ∈ R := (hyi x1).mpr hx1
      have h2 : (x2, yi) ∈ R := by
        apply foldl_stepOp_preserves_imp (x1, yi) (x2, yi) gs _ R hR_L h1
        intro u huL hmem
        by_cases hX : ∃ A : Set X, u = {p | p.1 ∈ A}
        · let u' : LX := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
          exact (hsigX_iff u' x2 yi).mpr (hle u' ((hsigX_iff u' x1 yi).mp hmem))
        · let u' : LY := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
          obtain ⟨B, hB⟩ := hLY_prop u'
          dsimp [u'] at hB
          rw [hB] at hmem ⊢
          exact hmem
      exact (hyi x2).mp h2
    have hmonoY : ∀ y1 y2 : Y,
        (∀ u : LY, sigY y1 u = true → sigY y2 u = true) →
        ∀ j : Fin b, y1 j = true → y2 j = true := by
      intro y1 y2 hle j hy1
      obtain ⟨xj, hxj⟩ := hYtest j
      have h1 : (xj, y1) ∈ R := (hxj y1).mpr hy1
      have h2 : (xj, y2) ∈ R := by
        apply foldl_stepOp_preserves_imp (xj, y1) (xj, y2) gs _ R hR_L h1
        intro u huL hmem
        by_cases hX : ∃ A : Set X, u = {p | p.1 ∈ A}
        · obtain ⟨A, hA⟩ := hX
          rw [hA] at hmem ⊢
          exact hmem
        · let u' : LY := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
          exact (hsigY_iff u' xj y2).mpr (hle u' ((hsigY_iff u' xj y1).mp hmem))
      exact (hxj y2).mp h2
    have hresX := cube_mono_card_and_atoms sigX hmonoX
    have hresY := cube_mono_card_and_atoms sigY hmonoY
    rw [Fintype.card_coe] at hresX hresY
    have hlb : a + b - 1 ≤ s := by omega
    refine ⟨hlb, ?_⟩
    intro hs_eq
    have hLX_eq : LX.card = a := by omega
    have hLY_eq : LY.card = b := by omega
    have hL_raw : (L : Set T) ⊆ raw := by
      intro u huL
      by_cases hX : ∃ A : Set X, u = {p | p.1 ∈ A}
      · let u' : LX := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
        obtain ⟨i, hi⟩ := hresX.2 hLX_eq u'
        left
        refine ⟨i, ?_⟩
        ext ⟨x, y⟩
        exact (hsigX_iff u' x y).trans (hi x)
      · let u' : LY := ⟨u, Finset.mem_filter.mpr ⟨huL, hX⟩⟩
        obtain ⟨j, hj⟩ := hresY.2 hLY_eq u'
        right
        refine ⟨j, ?_⟩
        ext ⟨x, y⟩
        exact (hsigY_iff u' x y).trans (hj y)
    refine ⟨gs, hs_eq ▸ hgs_len, ?_⟩
    rw [hstep_eq]
    exact foldl_stepOp_mono_init gs hL_raw hR_L
  refine ⟨fun s hs => (hcore s hs).1, ?_⟩
  constructor
  · intro h; exact (hcore (a + b - 1) h).2 rfl
  · rintro ⟨gs, hlen, hR⟩
    refine ⟨gs, hlen, ?_⟩
    rw [hstep_eq] at hR ⊢
    exact foldl_stepOp_mono_init gs hraw_sub hR

end PEqualNP.Outside.L_lib_3082

theorem PEqualNP.Outside.L_lib_3082 : (∀ a b : ℕ, 0 < a → 0 < b →
  let X := Fin a → Bool
  let Y := Fin b → Bool
  let T := Set (X × Y)
  let free : Set T := {u | (∃ A : Set X, u = {p | p.1 ∈ A}) ∨
    (∃ B : Set Y, u = {p | p.2 ∈ B})}
  let raw : Set T := {u | (∃ i : Fin a, u = {p | p.1 i = true}) ∨
    (∃ j : Fin b, u = {p | p.2 j = true})}
  let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
    g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
  let can := fun (A : Set T) (R : T) (s : ℕ) =>
    ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ R ∈ gs.foldl step A
  ∀ R : T,
    (∀ i : Fin a, ∃ y : Y, ∀ x : X, (x,y) ∈ R ↔ x i = true) →
    (∀ j : Fin b, ∃ x : X, ∀ y : Y, (x,y) ∈ R ↔ y j = true) →
    (∀ s, can free R s → a+b-1 ≤ s) ∧
    (can free R (a+b-1) ↔ can raw R (a+b-1))) :=
  PEqualNP.Outside.L_lib_3082.main_proof
