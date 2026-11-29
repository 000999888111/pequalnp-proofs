import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_pcx_504

private theorem hallBlock {n : Nat} (D : Fin n → Finset (Fin n)) :
    (¬ ∃ π : Equiv.Perm (Fin n), ∀ i, π i ∉ D i) ↔
    ∃ I J : Finset (Fin n), I.card + J.card = n+1 ∧ ∀ i ∈ I, J ⊆ D i := by
  classical
  let t (i : Fin n) := (D i)ᶜ
  have hmatch : (∃ π : Equiv.Perm (Fin n), ∀ i, π i ∉ D i) ↔
      ∀ I : Finset (Fin n), I.card ≤ (I.biUnion t).card := by
    rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
    constructor
    · rintro ⟨π, hπ⟩
      exact ⟨π, π.injective, fun i => Finset.mem_compl.mpr (hπ i)⟩
    · rintro ⟨f, hf, h⟩
      exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, fun i => Finset.mem_compl.mp (h i)⟩
  rw [hmatch]
  constructor
  · intro hn
    push_neg at hn
    obtain ⟨I, hI⟩ := hn
    have hb := Finset.card_compl (s := I.biUnion t)
    simp only [Fintype.card_fin] at hb
    have hle := Finset.card_le_univ I
    simp only [Fintype.card_fin] at hle
    obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq (show n+1-I.card ≤ (I.biUnion t)ᶜ.card by omega)
    refine ⟨I, J, by omega, ?_⟩
    intro i hi j hj
    by_contra hn
    exact Finset.mem_compl.mp (hJ hj) (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_compl.mpr hn⟩)
  · rintro ⟨I,J,hc,h⟩ hall
    have hs : I.biUnion t ⊆ Jᶜ := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_compl.mpr fun hj => Finset.mem_compl.mp hij (h i hi hj)
    have hb := Finset.card_le_card hs
    rw [Finset.card_compl, Fintype.card_fin] at hb
    have hJ := Finset.card_le_univ J
    simp only [Fintype.card_fin] at hJ
    specialize hall I
    omega

variable {n k : Nat} (home : Fin n → Fin k)

private def batch (S : Finset (Fin n)) (j : Fin k) := S.filter fun i => home i = j
private def cap (j : Fin k) := (batch home Finset.univ j).card
private def active := Finset.univ.filter fun j => 0 < cap home j
private def mixed := (Finset.univ : Finset (Finset (Fin n) × (Fin k → Fin (n+1)))).filter
  fun p => (∀ j, (p.2 j).val ≤ cap home j) ∧ p.1.card + ∑ j, (p.2 j).val = n+1 ∧
    2 ≤ (Finset.univ.filter (fun j => 0 < (p.2 j).val)).card
private abbrev Label := (active home) ⊕ (mixed home)
private abbrev View (n : Nat) := Finset (Fin n × Fin n)
private def eligible (j : Fin k) (J : Finset (Fin n)) (v : View n) :=
  (batch home Finset.univ j).filter fun i => ∀ c ∈ J, (i,c) ∈ v
private def accepts (l : Label home) (j : Fin k) (v : View n) : Prop :=
  Sum.elim (fun a : active home => j = a.val → ∃ J, n < J.card + (eligible home j J v).card)
    (fun p : mixed home => (p.val.2 j).val ≤ (eligible home j p.val.1 v).card) l
private def bad (x : Fin k → View n) := ¬ ∃ π : Equiv.Perm (Fin n), ∀ i, (i, π i) ∉ x (home i)
private theorem batch_sum (S : Finset (Fin n)) : ∑ j, (batch home S j).card = S.card := by
  simpa [batch] using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ home
private theorem elig_sum (J : Finset (Fin n)) (x : Fin k → View n) :
    ∑ j, (eligible home j J (x j)).card = (Finset.univ.filter (fun i => ∀ c ∈ J, (i,c) ∈ x (home i))).card := by
  rw [← batch_sum home]; apply Finset.sum_congr rfl; intro j _
  congr 1; ext i; simp [eligible,batch]; aesop
private theorem bad_iff (x : Fin k → View n) : bad home x ↔
    ∃ J, n < J.card + ∑ j, (eligible home j J (x j)).card := by
  classical
  let D (i : Fin n) := Finset.univ.filter (fun c => (i,c) ∈ x (home i))
  have hh : bad home x ↔ _ := (show bad home x ↔ ¬ ∃ π : Equiv.Perm (Fin n), ∀ i, π i ∉ D i by simp [bad,D]).trans (hallBlock D)
  rw [hh]; constructor
  · rintro ⟨I,J,he,h⟩; refine ⟨J, ?_⟩; rw [elig_sum]
    have hsub : I ⊆ Finset.univ.filter (fun i => ∀ c ∈ J, (i,c) ∈ x (home i)) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro c hc
      exact (Finset.mem_filter.mp (h i hi hc)).2
    have := Finset.card_le_card hsub; omega
  · rintro ⟨J,h⟩; rw [elig_sum] at h
    have hJ := Finset.card_le_univ J; simp at hJ
    obtain ⟨I,hi,hc⟩ := Finset.exists_subset_card_eq (show n+1-J.card ≤ _ by omega : n+1-J.card ≤ (Finset.univ.filter (fun i => ∀ c ∈ J, (i,c) ∈ x (home i))).card)
    exact ⟨I,J,by omega, fun i hI c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hi hI)).2 c hc⟩⟩

private theorem canonical (x : Fin k → View n) : bad home x ↔ ∃ l : Label home, ∀ j, accepts home l j (x j) := by
  classical
  constructor
  · intro hx
    let D (i : Fin n) := Finset.univ.filter (fun c => (i,c) ∈ x (home i))
    obtain ⟨I,J,hcard,hD⟩ := (hallBlock D).mp (by simpa [bad,D] using hx)
    let cnt (j : Fin k) := (batch home I j).card
    have bound (j) : cnt j ≤ cap home j := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have he (j) : cnt j ≤ (eligible home j J (x j)).card := by
      apply Finset.card_le_card; intro i hi
      obtain ⟨hI,hj⟩ := (Finset.mem_filter.mp hi : i ∈ I ∧ home i = j)
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,?_⟩
      intro c hc; subst j; exact (Finset.mem_filter.mp (hD i hI hc)).2
    have hJ := Finset.card_le_univ J; simp at hJ
    have hn : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := hn
    have ci : 0 < cnt (home i) := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    by_cases uniq : ∀ j, 0 < cnt j → j = home i
    · refine ⟨Sum.inl ⟨home i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le ci (bound _)⟩⟩, ?_⟩
      intro j hj; change j = home i at hj; subst j; refine ⟨J,?_⟩
      have eq : batch home I (home i) = I := Finset.filter_eq_self.mpr fun a ha => uniq _ (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩)
      have h := he (home i); change (batch home I _).card ≤ _ at h; rw [eq] at h; omega
    · push Not at uniq; obtain ⟨j,hj,hne⟩ := uniq
      let a (j : Fin k) : Fin (n+1) := ⟨cnt j, Nat.lt_succ_of_le (by simpa [cnt] using Finset.card_le_univ (batch home I j))⟩
      refine ⟨Sum.inr ⟨(J,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,bound,?_,?_⟩⟩,he⟩
      · change J.card + ∑ j, (batch home I j).card = _; rw [batch_sum]; omega
      · apply Finset.one_lt_card.mpr; exact ⟨j,by simpa [a] using hj, home i,by simpa [a] using ci,hne⟩
  · rintro ⟨l,h⟩; apply (bad_iff home x).mpr; cases l with
    | inl a =>
      obtain ⟨J,hJ⟩ := h a.val rfl
      exact ⟨J, lt_of_lt_of_le hJ (Nat.add_le_add_left (Finset.single_le_sum (f := fun j => (eligible home j J (x j)).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a.val)) _)⟩
    | inr p =>
      have hp := (Finset.mem_filter.mp p.property).2
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h j : (p.val.2 j).val ≤ (eligible home j p.val.1 (x j)).card))
      exact ⟨p.val.1, by have := hp.2.1; omega⟩

private def cols (l : Label home) : Finset (Fin n) := l.elim (fun _ => Finset.univ) (fun p => p.val.1)
private def qty (l : Label home) (j : Fin k) : Nat := l.elim (fun a => if j = a.val then 1 else 0) (fun p => (p.val.2 j).val)
private theorem qty_le (l : Label home) (j : Fin k) : qty home l j ≤ cap home j := by
  cases l with
  | inl a => simp only [qty,Sum.elim_inl]; split_ifs with h
             · subst j; exact (Finset.mem_filter.mp a.property).2
             · omega
  | inr p => exact (Finset.mem_filter.mp p.property).2.1 j
private theorem total (l : Label home) : (cols home l).card + ∑ j, qty home l j = n+1 := by
  cases l with
  | inl a => simp [cols,qty]
  | inr p => exact (Finset.mem_filter.mp p.property).2.2.1
private noncomputable def chosen (l : Label home) (j : Fin k) : Finset (Fin n) := Classical.choose (Finset.exists_subset_card_eq (qty_le home l j))
private theorem chosen_spec (l : Label home) (j : Fin k) : chosen home l j ⊆ batch home Finset.univ j ∧ (chosen home l j).card = qty home l j := Classical.choose_spec (Finset.exists_subset_card_eq (qty_le home l j))
private noncomputable def data (l : Label home) (j : Fin k) : View n := (chosen home l j) ×ˢ (cols home l)
private theorem count_data (l : Label home) (j : Fin k) (J : Finset (Fin n)) (hj : J.Nonempty) :
    (eligible home j J (data home l j)).card = if J ⊆ cols home l then qty home l j else 0 := by
  classical
  by_cases hs : J ⊆ cols home l
  · rw [if_pos hs, ← (chosen_spec home l j).2]; congr 1; ext i
    simp only [eligible, Finset.mem_filter, data, Finset.mem_product]
    exact ⟨fun h => (h.2 _ hj.choose_spec).1,fun h => ⟨(chosen_spec home l j).1 h,fun c hc => ⟨h,hs hc⟩⟩⟩
  · rw [if_neg hs,Finset.card_eq_zero]; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi; exact hs fun c hc => (Finset.mem_product.mp ((Finset.mem_filter.mp hi).2 c hc)).2
private theorem empty_count (x : Fin k → View n) : ∑ j, (eligible home j ∅ (x j)).card = n := by simp [elig_sum]
private theorem cols_pos (l : Label home) : (cols home l).Nonempty := by
  have t := total home l
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => qty_le home l j)
  change _ ≤ ∑ j, (batch home Finset.univ j).card at h; rw [batch_sum] at h; simp at h
  exact Finset.card_pos.mp (by omega)
private theorem bad_data (l : Label home) : bad home (data home l) := by
  apply (bad_iff home _).mpr; refine ⟨cols home l,?_⟩
  simp only [count_data home l _ _ (cols_pos home l), if_pos (Finset.Subset.rfl)]
  rw [total]; omega

private noncomputable def splice (a b : Label home) (S : Finset (Fin k)) (j : Fin k) := if j ∈ S then data home a j else data home b j
private def mass (a : Label home) (S : Finset (Fin k)) := ∑ j ∈ S, qty home a j
private theorem mass_split (a : Label home) (S : Finset (Fin k)) : (cols home a).card + mass home a S + mass home a Sᶜ = n+1 := by
  rw [Nat.add_assoc]; simpa [mass,Finset.sum_add_sum_compl] using total home a
private theorem cut (a b : Label home) (S : Finset (Fin k)) (h : bad home (splice home a b S))
    (ha : 0 < mass home a Sᶜ) (hb : 0 < mass home b S) :
    n < (cols home a ∩ cols home b).card + mass home a S + mass home b Sᶜ := by
  classical
  obtain ⟨J,hJ⟩ := (bad_iff home _).mp h
  have hne : J.Nonempty := by
    by_contra! h0; rw [h0,empty_count] at hJ; simp at hJ
  have heq : ∑ j, (eligible home j J (splice home a b S j)).card =
      (if J ⊆ cols home a then mass home a S else 0) + (if J ⊆ cols home b then mass home b Sᶜ else 0) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · calc
        _ = ∑ j ∈ S, (if J ⊆ cols home a then qty home a j else 0) := Finset.sum_congr rfl fun j hj => by rw [splice, if_pos hj, count_data home _ _ _ hne]
        _ = _ := by split_ifs with hh <;> simp [mass, hh]
    · calc
        _ = ∑ j ∈ Sᶜ, (if J ⊆ cols home b then qty home b j else 0) := Finset.sum_congr rfl fun j hj => by rw [splice, if_neg (Finset.mem_compl.mp hj), count_data home _ _ _ hne]
        _ = _ := by split_ifs with hh <;> simp [mass, hh]
  rw [heq] at hJ
  have t := mass_split home a S; have u := mass_split home b S
  split_ifs at hJ with h₁ h₂ h₂
  · have := Finset.card_le_card (Finset.subset_inter h₁ h₂); omega
  · have := Finset.card_le_card h₁; omega
  · have := Finset.card_le_card h₂; omega
  · have := Finset.card_le_univ J; simp at this; omega

private def compatible (a b : Label home) := ∀ S, bad home (splice home a b S)
private theorem flip_compat {a b : Label home} (h : compatible home a b) : compatible home b a := by
  intro S; have e : splice home b a S = splice home a b Sᶜ := by funext j; by_cases hj : j ∈ S <;> simp [splice,hj]
  rw [e]; exact h Sᶜ
private theorem mixed_out (p : mixed home) (j : Fin k) : 0 < mass home (.inr p) ({j} : Finset _)ᶜ := by
  obtain ⟨i,hi,t,ht,hne⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp p.property).2.2.2
  have hw : ∃ u, u ≠ j ∧ 0 < (p.val.2 u).val := by
    by_cases h : i = j
    · exact ⟨t, fun e => hne (h.trans e.symm), (Finset.mem_filter.mp ht).2⟩
    · exact ⟨i,h,(Finset.mem_filter.mp hi).2⟩
  obtain ⟨u,hu,hp⟩ := hw; exact lt_of_lt_of_le hp (Finset.single_le_sum (f := qty home (.inr p)) (fun _ _ => Nat.zero_le _) (show u ∈ ({j} : Finset _)ᶜ by simpa using hu))
private theorem compare_qty {a b : Label home} (h : compatible home b a) (j : Fin k)
    (hb : 0 < mass home b ({j} : Finset _)ᶜ) : qty home a j ≤ qty home b j := by
  by_contra! hn
  have ha : 0 < mass home a {j} := by simp [mass]; omega
  have q := cut home b a {j} (h _) hb ha
  have it := Finset.card_le_card (Finset.inter_subset_right (s₁ := cols home b) (s₂ := cols home a))
  have t := mass_split home a {j}; simp only [mass,Finset.sum_singleton] at q t; omega
private theorem pure_cmp (p : mixed home) (a : active home) : ¬ compatible home (.inl a) (.inr p) := by
  intro h; obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp p.property).2.2.2
  have only (u : Fin k) (hu : 0 < (p.val.2 u).val) : u = a.val := by
    by_contra hn
    have hb : 0 < mass home (.inl a) ({u} : Finset _)ᶜ := by simp [mass,qty,Ne.symm hn]
    have he := compare_qty home h u hb
    change (p.val.2 u).val ≤ (if u = a.val then 1 else 0) at he
    rw [if_neg hn] at he; omega
  exact hij ((only _ (Finset.mem_filter.mp hi).2).trans (only _ (Finset.mem_filter.mp hj).2).symm)
private theorem separate {a b : Label home} (hc : compatible home a b) : a = b := by
  classical
  cases a with
  | inl a =>
    cases b with
    | inr b => exact False.elim (pure_cmp home b a hc)
    | inl b =>
      congr 1; apply Subtype.ext; by_contra h
      have hb : 0 < mass home (.inl a) ({b.val} : Finset _)ᶜ := by simp [mass,qty,h]
      have he := compare_qty home hc b.val hb
      change (if b.val = b.val then 1 else 0) ≤ (if b.val = a.val then 1 else 0) at he
      rw [if_pos rfl,if_neg (Ne.symm h)] at he; omega
  | inr a =>
    cases b with
    | inl b => exact False.elim (pure_cmp home a b (flip_compat home hc))
    | inr b =>
      have eq (j) : qty home (.inr a) j = qty home (.inr b) j := Nat.le_antisymm (compare_qty home (flip_compat home hc) j (mixed_out home b j)) (compare_qty home hc j (mixed_out home a j))
      have ev : a.val.2 = b.val.2 := funext fun j => Fin.ext (eq j)
      have ca := (Finset.mem_filter.mp a.property).2.2.1; have cb := (Finset.mem_filter.mp b.property).2.2.1
      rw [ev] at ca
      obtain ⟨i,hi,j,_,_⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp b.property).2.2.2
      have hbi : 0 < mass home (.inr b) {i} := by simpa [mass,qty] using (Finset.mem_filter.mp hi).2
      have q := cut home (.inr a) (.inr b) {i} (hc _) (mixed_out home a i) hbi
      have t := mass_split home (.inr b) {i}; simp only [mass,Finset.sum_singleton,eq,cols,Sum.elim_inr] at q t
      have ha := Finset.inter_subset_left (s₁ := a.val.1) (s₂ := b.val.1)
      have hb := Finset.inter_subset_right (s₁ := a.val.1) (s₂ := b.val.1)
      have e₁ := Finset.eq_of_subset_of_card_le ha (by omega)
      have e₂ := Finset.eq_of_subset_of_card_le hb (by omega)
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (e₁.symm.trans e₂) ev))

private def Cover (s : Nat) := ∃ (use : Finset (Fin s)) (B : Fin s → Fin k → View n → Prop), ∀ x, bad home x ↔ ∃ h ∈ use, ∀ j, B h j (x j)
private theorem exact_cover (s : Nat) : Cover home s ↔ (active home).card + (mixed home).card ≤ s := by
  classical
  have card : Fintype.card (Label home) = (active home).card + (mixed home).card := by simp [Label]
  constructor
  · rintro ⟨use,B,h⟩
    have ex (l : Label home) := (h _).mp (bad_data home l)
    choose tag mem ok using ex
    have hinj : Function.Injective tag := by
      intro a b hab; apply separate home; intro S; apply (h _).mpr
      refine ⟨tag a,mem a,?_⟩; intro j; by_cases hj : j ∈ S
      · simpa [splice,hj] using ok a j
      · rw [hab]; simpa [splice,hj] using ok b j
    simpa [card] using Fintype.card_le_of_injective tag hinj
  · intro hn
    let f : Label home → Fin s := fun l => Fin.castLE (card.trans_le hn) (Fintype.equivFin _ l)
    have hf : Function.Injective f := fun a b h => (Fintype.equivFin _).injective (Fin.ext (congrArg (fun z : Fin s => z.val) h))
    refine ⟨Finset.univ.image f, fun t j v => ∃ l, f l = t ∧ accepts home l j v, ?_⟩
    intro x; rw [canonical]; constructor
    · rintro ⟨l,h⟩; exact ⟨f l,Finset.mem_image_of_mem _ (Finset.mem_univ _),fun j => ⟨l,rfl,h j⟩⟩
    · rintro ⟨t,ht,h⟩; obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ht; refine ⟨l,?_⟩
      intro j; obtain ⟨l',hl',hp⟩ := h j; rwa [hf hl'] at hp

private def idx {m : Nat} (J : Finset (Fin (2*m))) := min J.card (2*m-J.card)
private def entry (u v : Fin k) (p q : Nat) (i : Fin k) := if i = u then p else if i = v then q else 0
private theorem entry_sum (u v : Fin k) (h : u ≠ v) (p q : Nat) : ∑ j, entry u v p q j = p+q := by
  have he (j) : entry u v p q j = (if j = u then p else 0)+(if j = v then q else 0) := by by_cases hu : j = u <;> by_cases hv : j = v <;> simp_all [entry]
  simp [he,Finset.sum_add_distrib]
private theorem support_pair (p : Fin k → Nat) (u v : Fin k) (huv : u ≠ v)
    (hoff : ∀ j, j ≠ u → j ≠ v → p j = 0) :
    2 ≤ (Finset.univ.filter (fun j => 0 < p j)).card ↔ 0 < p u ∧ 0 < p v := by
  constructor
  · intro hn; obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hn
    have H (x) (hx : x ∈ Finset.univ.filter (fun j => 0 < p j)) : (x = u ∨ x = v) ∧ 0 < p x := by
      have hp := (Finset.mem_filter.mp hx).2; exact ⟨by by_contra! h; rw [hoff _ h.1 h.2] at hp; omega,hp⟩
    obtain ⟨hi,pi⟩ := H i hi; obtain ⟨hj,pj⟩ := H j hj; rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all
  · rintro ⟨hu,hv⟩; exact Finset.one_lt_card.mpr ⟨u,by simpa using hu,v,by simpa using hv,huv⟩
private theorem mixed_count {m : Nat} (home : Fin (2*m) → Fin k) (u v : Fin k) (huv : u ≠ v)
    (hu : cap home u = m) (hv : cap home v = m) (hoff : ∀ j, j ≠ u → j ≠ v → cap home j = 0) :
    (mixed home).card = ∑ J : Finset (Fin (2*m)), idx J := by
  classical
  let T := (J : Finset (Fin (2*m))) × Fin (idx J)
  have facts (l : mixed home) : let J := l.val.1; let p := fun j => (l.val.2 j).val
      0 < p u ∧ 0 < p v ∧ p u ≤ m ∧ p v ≤ m ∧ J.card+p u+p v = 2*m+1 ∧ ∀ j, j ≠ u → j ≠ v → p j = 0 := by
    dsimp only
    obtain ⟨hb,he,hc⟩ := (Finset.mem_filter.mp l.property).2
    have off (j) (hju : j ≠ u) (hjv : j ≠ v) : (l.val.2 j).val = 0 := Nat.le_zero.mp ((hb j).trans_eq (hoff _ hju hjv))
    obtain ⟨pu,pv⟩ := (support_pair _ _ _ huv off).mp hc
    refine ⟨pu,pv,(hb u).trans_eq hu,(hb v).trans_eq hv,?_,off⟩
    have ex (j) : (l.val.2 j).val = entry u v (l.val.2 u).val (l.val.2 v).val j := by by_cases hj : j = u <;> by_cases ht : j = v <;> simp_all [entry]
    have es := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl (fun j _ => ex j)
    rw [es,entry_sum _ _ huv] at he; omega
  let toT (l : mixed home) : T := ⟨l.val.1, ⟨(l.val.2 u).val-1-(m-l.val.1.card), by have h := facts l; dsimp only at h; unfold idx; omega⟩⟩
  have onto : Function.Surjective toT := by
    rintro ⟨J,d⟩
    let p := d.val+1+(m-J.card); let q := 2*m+1-J.card-p
    have hd := d.isLt; unfold idx at hd
    have hc := Finset.card_le_univ J; simp at hc
    have bounds : 0 < p ∧ 0 < q ∧ p ≤ m ∧ q ≤ m ∧ J.card+p+q = 2*m+1 := by dsimp [p,q]; omega
    let a (j : Fin k) : Fin (2*m+1) := ⟨entry u v p q j, by unfold entry; split_ifs <;> omega⟩
    have ea (j) : (a j).val = entry u v p q j := rfl
    have mem : (J,a) ∈ mixed home := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_,?_,?_⟩
      · intro j; rw [ea]; by_cases hj : j = u <;> by_cases ht : j = v <;> simp_all [entry]
      · simp only [ea,entry_sum _ _ huv]; omega
      · apply Finset.one_lt_card.mpr; exact ⟨u,by simpa [ea,entry] using bounds.1,v,by simpa [ea,entry,Ne.symm huv] using bounds.2.1,huv⟩
    refine ⟨⟨(J,a),mem⟩,?_⟩; apply congrArg (Sigma.mk J); apply Fin.ext
    change (a u).val-1-(m-J.card) = d.val; rw [ea]; simp [entry,p]
  have inj : Function.Injective toT := by
    intro a b h; have hJ := congrArg Sigma.fst h
    have hD := congrArg (fun x : T => x.2.val) h
    change a.val.1 = b.val.1 at hJ
    change (a.val.2 u).val-1-(m-a.val.1.card) = (b.val.2 u).val-1-(m-b.val.1.card) at hD
    have f := facts a; have g := facts b; dsimp only at f g
    rcases f with ⟨fa,fb,fc,fd,fe,ff⟩; rcases g with ⟨ga,gb,gc,gd,ge,gf⟩
    rw [hJ] at fe hD
    apply Subtype.ext; apply Prod.ext hJ; funext j; apply Fin.ext
    by_cases hj : j = u
    · subst j; omega
    by_cases ht : j = v
    · subst j; omega
    rw [ff j hj ht,gf j hj ht]
  simpa [T] using Fintype.card_congr (Equiv.ofBijective toT ⟨inj,onto⟩)

private theorem bin_numeric (m : Nat) : (∑ J : Finset (Fin (2*m)), idx J) = m*(2^(2*m)-(2*m).choose m) := by
  classical
  let w (i : Nat) := (2*m).choose i * min i (2*m-i)
  have conv : (∑ J : Finset (Fin (2*m)), idx J) = ∑ i ∈ Finset.range (2*m+1), w i := by
    simpa [idx,w] using Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin (2*m)))) (fun i => min i (2*m-i))
  rw [conv]; cases m with
  | zero => simp [w]
  | succ z =>
    let m := z+1
    change (∑ i ∈ Finset.range (2*m+1), w i) = m*(2^(2*m)-(2*m).choose m)
    let f (i : Nat) := (2*m).choose i * i
    have wl (i) (hi : i ≤ m) : w i = f i := by change _ * min i (2*m-i) = _; rw [min_eq_left (by omega)]
    have wr (i) (hi : i < m) : w (m+1+i) = f (m-1-i) := by
      have he : 2*m-(m+1+i) = m-1-i := by omega
      have hs := Nat.choose_symm (show m+1+i ≤ 2*m by omega)
      change _ * min _ _ = _; rw [min_eq_right (by omega),← hs,he]
    have sum_w : (∑ i ∈ Finset.range (2*m+1), w i) = (∑ i ∈ Finset.range (m+1), f i) + ∑ i ∈ Finset.range m, f i := by
      rw [show 2*m+1 = (m+1)+m by omega,Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => wl i (by have := Finset.mem_range.mp hi; omega)
      · rw [← Finset.sum_range_reflect f m]; exact Finset.sum_congr rfl fun i hi => wr i (Finset.mem_range.mp hi)
    have he : 2*m = (2*z+1)+1 := by dsimp [m]; omega
    have divsum : (∑ i ∈ Finset.range (m+1), f i) = (2*m)*4^z := by
      rw [Finset.sum_range_succ']; simp only [f,Nat.mul_zero,Nat.add_zero,he,← Nat.add_one_mul_choose_eq,← Finset.mul_sum]; rw [Nat.sum_range_choose_halfway]
    have pwr : 2^(2*m) = 4*4^z := by rw [he,pow_succ,pow_succ,pow_mul]; norm_num; ring
    have hc : (2*m).choose m ≤ 2^(2*m) := by rw [← Nat.sum_range_choose]; exact Finset.single_le_sum (f := (2*m).choose) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have half := divsum; rw [Finset.sum_range_succ] at half
    rw [sum_w,divsum,Nat.mul_sub,pwr]; change (∑ i ∈ Finset.range m, f i) + (2*m).choose m*m = _ at half
    have eq : m * (4*4^z) = (2*m)*4^z + (2*m)*4^z := by ring
    rw [eq,Nat.mul_comm m ((2*m).choose m)]; omega
private theorem balanced (h : (active home).card = 2 ∧ n % 2 = 0 ∧ ∀ j ∈ active home, cap home j = n/2) :
    (active home).card + (mixed home).card = 2+(n/2)*(2^n-n.choose (n/2)) := by
  classical
  obtain ⟨hn,he,hc⟩ := h
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2,by omega⟩
  obtain ⟨u,v,huv,hs⟩ := Finset.card_eq_two.mp hn
  have hu := hc u (by simp [hs]); have hv := hc v (by simp [hs]); simp at hu hv ⊢
  have off (j) (hju : j ≠ u) (hjv : j ≠ v) : cap home j = 0 := by
    by_contra! hpos
    have hj : j ∈ active home := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hpos⟩
    simp [hs,hju,hjv] at hj
  rw [hn,mixed_count home u v huv hu hv off,bin_numeric]

private noncomputable def fixedFilter {α : Type} (p : α → Prop) (s : Finset α) := @Finset.filter α p (fun a => Classical.propDecidable (p a)) s
private theorem normalizeFilter {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) : @Finset.filter α p d s = fixedFilter p s := congrArg (fun e => @Finset.filter α p e s) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_pcx_504

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_pcx_504 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat) (home : Fin n → Fin k),
  let cap := fun j : Fin k => (Finset.univ.filter (fun i => home i = j)).card
  let active := Finset.univ.filter (fun j => 0 < cap j)
  let mixed := (Finset.univ : Finset (Finset (Fin n) × (Fin k → Fin (n+1)))).filter
    (fun p => (∀ j, (p.2 j).val ≤ cap j) ∧
      p.1.card + Finset.univ.sum (fun j => (p.2 j).val) = n+1 ∧
      2 ≤ (Finset.univ.filter (fun j => 0 < (p.2 j).val)).card)
  let Q := active.card + mixed.card
  let blocked := fun x : Fin k → Finset (Fin n × Fin n) =>
    ¬ ∃ π : Equiv.Perm (Fin n), ∀ i, (i, π i) ∉ x (home i)
  let cover := fun s : Nat =>
    ∃ (use : Finset (Fin s)) (B : Fin s → Fin k → Finset (Fin n × Fin n) → Prop),
      ∀ x, blocked x ↔ ∃ h ∈ use, ∀ j, B h j (x j)
  (∀ s, cover s ↔ Q ≤ s) ∧
  ((active.card = 2 ∧ n % 2 = 0 ∧ (∀ j ∈ active, cap j = n/2)) →
    Q = 2 + (n/2) * (2^n - n.choose (n/2)))) := by
  classical
  intro n k home
  have h := And.intro (PEqualNP.Outside.L_pcx_504.exact_cover home) (PEqualNP.Outside.L_pcx_504.balanced home)
  simp only [PEqualNP.Outside.L_pcx_504.Cover, PEqualNP.Outside.L_pcx_504.bad, PEqualNP.Outside.L_pcx_504.active, PEqualNP.Outside.L_pcx_504.mixed, PEqualNP.Outside.L_pcx_504.cap, PEqualNP.Outside.L_pcx_504.batch] at h
  dsimp only
  simp only [PEqualNP.Outside.L_pcx_504.normalizeFilter] at h ⊢
  convert! h using 0 <;> congr!
