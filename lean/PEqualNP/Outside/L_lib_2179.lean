import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2179

noncomputable section

abbrev Batch (n : Nat) (X : Type) := Fin n → Option X
abbrev Transcript (k n : Nat) (X : Type) := Fin k → Batch n X
abbrev State (B : Type) := B → Nat → Nat → Prop

def count {X : Type} [Fintype X] (p : X → Prop) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter p).card

def asked {n : Nat} {Q : Type} (q : Batch n Q) : Nat :=
  count fun j => (q j).isSome

def lost {n : Nat} {Q A : Type} (q : Batch n Q) (r : Batch n A) : Nat :=
  count fun j => (q j).isSome ∧ (r j).isNone

def changed {n : Nat} {B Q A : Type} (read : B → Q → A)
    (D : B) (q : Batch n Q) (r : Batch n A) : Nat :=
  count fun j => (r j).isSome ∧ ∃ u, q j = some u ∧ r j ≠ some (read D u)

def admissible {n : Nat} {Q A : Type} (q : Batch n Q) (r : Batch n A) : Prop :=
  ∀ j, q j = none → r j = none

def update {n : Nat} {B Q A : Type} (read : B → Q → A)
    (S : State B) (q : Batch n Q) (r : Batch n A) : State B :=
  fun D p l => S D (changed read D q r + p) (lost q r + l)

def game {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat) :
    Nat → State B → Nat → Prop
  | 0, S, _ => ∃ out, ∀ D, S D 0 0 → out = D
  | k+1, S, cap =>
    ∃ q : Batch n Q, (∀ j u, q j = some u → legal u) ∧ asked q ≤ cap ∧
      ∀ r : Batch n A, admissible q r → game read legal n k (update read S q r) (cap - asked q)

def policy {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n k : Nat)
    (S : State B) (cap : Nat) : Prop :=
  ∃ (f : Fin k → Fin n → Transcript k n A → Option Q) (out : Transcript k n A → B),
    (∀ i j t u, f i j t = some u → legal u) ∧
    (∀ i j s t, (∀ h : Fin k, h < i → ∀ v, s h v = t h v) → f i j s = f i j t) ∧
    (∀ t, (Finset.univ.sum fun i => asked (fun j => f i j t)) ≤ cap) ∧
    ∀ D t, (∀ i, admissible (fun j => f i j t) (t i)) →
      S D (Finset.univ.sum fun i => changed read D (fun j => f i j t) (t i))
        (Finset.univ.sum fun i => lost (fun j => f i j t) (t i)) → out t = D

lemma count_prod {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y → Prop) :
    count p = Finset.univ.sum (fun x => count (fun y => p (x,y))) := by
  classical
  let F := Finset.univ.filter p
  have he : ∀ x : X, (F.filter (fun xy => xy.1 = x)).card =
      count (fun y => p (x,y)) := by
    intro x
    unfold count
    let emb : Y ↪ X × Y := ⟨fun y => (x,y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hset : F.filter (fun xy => xy.1 = x) =
        (Finset.univ.filter (fun y => p (x,y))).map emb := by
      ext ⟨a,b⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨b, hp, rfl⟩
      · rintro ⟨y, hp, he⟩
        change (x,y) = (a,b) at he
        cases he
        exact ⟨hp, rfl⟩
    rw [hset, Finset.card_map]
  change F.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  exact Finset.sum_congr rfl (fun x _ => he x)

lemma game_iff_policy {B Q A : Type} (read : B → Q → A) (legal : Q → Prop)
    (n k : Nat) (S : State B) (cap : Nat) :
    game read legal n k S cap ↔ policy read legal n k S cap := by
  classical
  induction k generalizing S cap with
  | zero =>
    constructor
    · rintro ⟨out, ho⟩
      exact ⟨fun i => Fin.elim0 i, fun _ => out, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp, fun D t _ h => ho D (by simpa using h)⟩
    · rintro ⟨f, out, _, _, _, hf⟩
      let t : Transcript 0 n A := fun i => Fin.elim0 i
      exact ⟨out t, fun D h => hf D t (fun i => Fin.elim0 i) (by simpa using h)⟩
  | succ k ih =>
    constructor
    · rintro ⟨q, hq, hcap, hrest⟩
      have cont (r : Batch n A) {hr : admissible q r} :=
        (ih (update read S q r) (cap - asked q)).1 (hrest r hr)
      have allCont (r : Batch n A) :
          ∃ (f : Fin k → Fin n → Transcript k n A → Option Q)
            (out : Transcript k n A → B),
            (∀ i j t u, f i j t = some u → legal u) ∧
            (∀ i j s t, (∀ h : Fin k, h < i → ∀ v, s h v = t h v) → f i j s = f i j t) ∧
            (∀ t, (Finset.univ.sum fun i => asked (fun j => f i j t)) ≤ cap - asked q) ∧
            (admissible q r → ∀ D t, (∀ i, admissible (fun j => f i j t) (t i)) →
              update read S q r D
                (Finset.univ.sum fun i => changed read D (fun j => f i j t) (t i))
                (Finset.univ.sum fun i => lost (fun j => f i j t) (t i)) → out t = D) := by
        by_cases hr : admissible q r
        · obtain ⟨f, out, hl, ht, hb, hd⟩ := cont r (hr := hr)
          exact ⟨f, out, hl, ht, hb, fun _ => hd⟩
        · have emptyAd : admissible q (fun _ => none : Batch n A) := fun _ _ => rfl
          obtain ⟨f, out, _, _, _, _⟩ := cont _ (hr := emptyAd)
          refine ⟨fun _ _ _ => none, out, by simp, by simp, ?_, fun hh => (hr hh).elim⟩
          simp [asked, count]
      choose f out hl ht hb hd using allCont
      refine ⟨fun i j t => Fin.cases (q j) (fun h => f (t 0) h j (Fin.tail t)) i,
        fun t => out (t 0) (Fin.tail t), ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun h => ?_) i
        · simpa using hq
        · intro j t u hu
          exact hl (t 0) h j (Fin.tail t) u hu
      · intro i
        refine Fin.cases ?_ (fun h => ?_) i
        · simp
        · intro j s t hst
          have hzero : s 0 = t 0 := funext (hst 0 (Fin.succ_pos h))
          simp only [Fin.cases_succ, hzero]
          apply ht
          intro x hx v
          exact hst x.succ (Fin.succ_lt_succ_iff.mpr hx) v
      · intro t
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        change asked q + (Finset.univ.sum fun i => asked (fun j => f (t 0) i j (Fin.tail t))) ≤ cap
        have hb' := hb (t 0) (Fin.tail t)
        omega
      · intro D t ha hS
        apply hd (t 0) (ha 0) D (Fin.tail t) (fun i => ha i.succ)
        simpa only [update, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.tail] using hS
    · rintro ⟨f, out, hl, ht, hb, hd⟩
      let q : Batch n Q := fun j => f 0 j (fun _ _ => none)
      have hq (t : Transcript (k+1) n A) (j : Fin n) : f 0 j t = q j :=
        ht 0 j _ _ (fun h hh => (Fin.not_lt_zero h hh).elim)
      have hcap : asked q ≤ cap := by
        have hh := hb (fun _ _ => none)
        rw [Fin.sum_univ_succ] at hh
        exact (Nat.le_add_right _ _).trans hh
      refine ⟨q, fun j u hu => hl 0 j _ u hu, hcap, ?_⟩
      intro r hr
      apply (ih _ _).2
      refine ⟨fun i j t => f i.succ j (Fin.cons r t), fun t => out (Fin.cons r t),
        fun i j t u => hl i.succ j _ u, ?_, ?_, ?_⟩
      · intro i j s t hst
        apply ht
        intro h
        refine Fin.cases ?_ (fun x => ?_) h
        · simp
        · intro hx v
          simpa only [Fin.cons_succ] using hst x (Fin.succ_lt_succ_iff.mp hx) v
      · intro t
        have h := hb (Fin.cons r t)
        rw [Fin.sum_univ_succ] at h
        simp only [hq] at h
        change asked q + (Finset.univ.sum fun i : Fin k => asked (fun j => f i.succ j (Fin.cons r t))) ≤ cap at h
        change (Finset.univ.sum fun i : Fin k => asked (fun j => f i.succ j (Fin.cons r t))) ≤ cap - asked q
        omega
      · intro D t ha hS
        apply hd D (Fin.cons r t)
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa only [hq, Fin.cons_zero] using hr
          · simpa only [Fin.cons_succ] using ha i
        · simpa only [update, Fin.sum_univ_succ, hq, Fin.cons_zero, Fin.cons_succ] using hS

def win {I : Type} [Fintype I] : Nat → (I → Nat) → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => (I → Nat) → Nat → Nat → Nat → Prop)
    (fun g E _ _ => ∀ i, E < g i)
    (fun _ prev g E Z cap => ∃ r : I → Nat, Finset.univ.sum r ≤ cap ∧
      ∀ l v : I → Nat, (∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)) →
      Finset.univ.sum l ≤ Z → Finset.univ.sum v ≤ E →
      prev (fun i => g i+(r i-l i)-2*v i) (E-Finset.univ.sum v)
        (Z-Finset.univ.sum l) (cap-Finset.univ.sum r))

lemma count_le_card {X : Type} [Fintype X] {p : X → Prop} {s : Finset X}
    (h : ∀ x, p x → x ∈ s) : count p ≤ s.card := by
  apply Finset.card_le_card
  simpa [Finset.subset_iff, count] using h

def fiber {I : Type} {n : Nat} (tag : Fin n → Option I) (i : I) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun j => tag j = some i

lemma mem_fiber {I : Type} {n : Nat} (tag : Fin n → Option I) (i : I) (j : Fin n) :
    j ∈ fiber tag i ↔ tag j = some i := by simp [fiber]

lemma sum_fiber {I X : Type} [Fintype I] {n : Nat}
    (q : Batch n X) (τ : X → Option I) :
    (Finset.univ.sum fun i => (fiber (fun j => (q j).bind τ) i).card) ≤ asked q := by
  classical
  let tag := fun j => (q j).bind τ
  rw [← Finset.card_biUnion]
  · unfold asked count
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    have he := (mem_fiber tag i j).mp hi
    have hq : (q j).isSome := by
      cases hh : q j <;> simp_all [tag]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq
  · intro i _ k _ hne
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact hne (Option.some.inj ((mem_fiber tag i j).mp hj |>.symm.trans ((mem_fiber tag k j).mp hk)))

lemma lower_batch {I B Q A : Type} [Fintype I] {n : Nat}
    (read : B → Q → A) (base : B) (single : I → B) (τ : Q → Option I)
    (stable : ∀ u i, τ u ≠ some i → read (single i) u = read base u)
    (q : Batch n Q) (l v : I → Nat)
    (hlv : ∀ i, l i ≤ (fiber (fun j => (q j).bind τ) i).card ∧
      v i ≤ (fiber (fun j => (q j).bind τ) i).card - l i) :
    ∃ ans : Batch n A, admissible q ans ∧ lost q ans ≤ Finset.univ.sum l ∧
      changed read base q ans ≤ Finset.univ.sum v ∧
      ∀ i, changed read (single i) q ans ≤ (Finset.univ.sum v - v i) +
        ((fiber (fun j => (q j).bind τ) i).card - l i - v i) := by
  classical
  let tag := fun j => (q j).bind τ
  let F := fiber tag
  have lossExists (i : I) := Finset.exists_subset_card_eq (hlv i).1
  choose L hL cardL using lossExists
  have downExists (i : I) : ∃ V ⊆ F i \ L i, V.card = v i := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (hL i), cardL i]
    exact (hlv i).2
  choose V hV cardV using downExists
  let LL := Finset.univ.biUnion L
  let VV := Finset.univ.biUnion V
  have cardLL : LL.card ≤ Finset.univ.sum l := by
    exact Finset.card_biUnion_le.trans (by simp only [cardL]; exact le_rfl)
  have cardVV : VV.card ≤ Finset.univ.sum v := by
    exact Finset.card_biUnion_le.trans (by simp only [cardV]; exact le_rfl)
  have inLL (i : I) : L i ⊆ LL := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have inVV (i : I) : V i ⊆ VV := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have tagV {i : I} {j : Fin n} (hj : j ∈ V i) : tag j = some i :=
    (mem_fiber tag i j).mp (Finset.mem_sdiff.mp (hV i hj)).1
  let ans : Batch n A := fun j => (q j).bind fun u =>
    if j ∈ LL then none else
      some (match τ u with
        | none => read base u
        | some i => if j ∈ V i then read (single i) u else read base u)
  refine ⟨ans, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [ans, hj]
  · apply Nat.le_trans _ cardLL
    apply count_le_card
    rintro j ⟨hq, hr⟩
    by_contra hj
    cases he : q j <;> simp_all [ans]
  · apply Nat.le_trans _ cardVV
    apply count_le_card
    rintro j ⟨hr, u, hq, hne⟩
    have hn : j ∉ LL := by
      intro h
      simp [ans, hq, h] at hr
    cases ht : τ u with
    | none => exact (hne (by simp [ans, hn, hq, ht])).elim
    | some k =>
      by_cases hv : j ∈ V k
      · exact inVV k hv
      · exact (hne (by simp [ans, hn, hq, ht, hv])).elim
  · intro i

    let A := (F i \ L i) \ V i
    have cardA : A.card = (F i).card - l i - v i := by
      rw [Finset.card_sdiff_of_subset (hV i), Finset.card_sdiff_of_subset (hL i), cardL, cardV]
    have hh : ((VV \ V i) ∪ A).card ≤ (Finset.univ.sum v - v i) + A.card := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_sdiff_of_subset (inVV i), cardV]
      exact Nat.add_le_add_right (Nat.sub_le_sub_right cardVV _) _
    rw [← cardA]
    apply Nat.le_trans _ hh
    apply count_le_card
    rintro j ⟨hr, u, hq, hne⟩
    have hn : j ∉ LL := by
      intro h
      simp [ans, hq, h] at hr
    cases ht : τ u with
    | none =>
      have he := stable u i (by simp [ht])
      exact (hne (by simp [ans, hn, hq, ht, he])).elim
    | some k =>
      by_cases hi : k = i
      · subst k
        have hf : j ∈ F i := (mem_fiber tag i j).mpr (by simp [tag, hq, ht])
        have hd : j ∉ V i := by
          intro hd
          exact hne (by simp [ans, hn, hq, ht, hd])
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hf, fun h => hn (inLL i h)⟩, hd⟩)
      · have he := stable u i (by simpa [ht] using hi)
        by_cases hv : j ∈ V k
        · have hd : j ∉ V i := fun h => hi (Option.some.inj ((tagV hv).symm.trans (tagV h)))
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inVV k hv, hd⟩)
        · exact (hne (by simp [ans, hn, hq, ht, hv, he])).elim

lemma game_lower {I B Q A : Type} [Fintype I]
    (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (base : B) (single : I → B) (distinct : ∀ i, base ≠ single i)
    (τ : Q → Option I) (stable : ∀ u i, τ u ≠ some i → read (single i) u = read base u) :
    ∀ k S cap g E Z target, game read legal n k S cap → cap ≤ target →
      (∀ p l, p ≤ E → l ≤ Z → S base p l) →
      (∀ i p l, p + g i ≤ E → l ≤ Z → S (single i) p l) →
      win k g E Z target := by
  classical
  intro k
  induction k with
  | zero =>
    rintro S cap g E Z target ⟨out, hout⟩ _ hb hs
    intro i
    by_contra! he
    have hb' := hout base (hb 0 0 (Nat.zero_le _) (Nat.zero_le _))
    have hs' := hout (single i) (hs i 0 0 (by simpa using he) (Nat.zero_le _))
    exact distinct i (hb'.symm.trans hs')
  | succ k ih =>
    rintro S cap g E Z target ⟨q, hq, hcap, hgame⟩ htarget hb hs
    let r := fun i => (fiber (fun j => (q j).bind τ) i).card
    have hrs : Finset.univ.sum r ≤ asked q := sum_fiber q τ
    refine ⟨r, hrs.trans (hcap.trans htarget), ?_⟩
    intro l v hlv hZ hE
    obtain ⟨ans, hadm, hl, hbase, hsingle⟩ := lower_batch read base single τ stable q l v
      (fun i => ⟨(hlv i).1, (hlv i).2.1⟩)
    apply ih _ (cap - asked q) _ _ _ _ (hgame ans hadm)
    · omega
    · intro p d hp hd
      apply hb <;> omega
    · intro i p d hp hd
      have hv : v i ≤ Finset.univ.sum v :=
        Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hi := hlv i
      have hc := hsingle i
      change l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i + (r i - l i) at hi
      change changed read (single i) q ans ≤ _ + (r i - l i - v i) at hc
      apply hs i <;> omega

def kept {A : Type} (xs : List (Option A)) : Nat := xs.countP Option.isSome

def erased {A : Type} (xs : List (Option A)) : Nat := xs.countP Option.isNone

def errors {A : Type} [DecidableEq A] (a : A) (xs : List (Option A)) : Nat :=
  xs.countP (fun x => x.isSome && decide (x ≠ some a))

def mismatch {A : Type} [DecidableEq A] (x : Option A) (g : Nat) (a : A) : Nat :=
  if x = some a then 0 else g

def cancel {A : Type} [DecidableEq A] (x : Option A) (g : Nat) :
    List (Option A) → Option A × Nat × Nat
  | [] => (x, g, 0)
  | none :: xs => cancel x g xs
  | some b :: xs =>
      if g = 0 then cancel (some b) 1 xs
      else if x = some b then cancel x (g+1) xs
      else let res := cancel x (g-1) xs
           (res.1, res.2.1, res.2.2 + 1)

lemma kept_erased {A : Type} (xs : List (Option A)) : kept xs + erased xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [kept, erased, List.countP_cons] at * <;> omega

lemma cancel_spec {A : Type} [DecidableEq A] (a : A) (x : Option A) (g : Nat)
    (xs : List (Option A)) :
    let res := cancel x g xs
    res.2.2 ≤ kept xs ∧
      res.2.1 + 2 * res.2.2 = g + kept xs ∧
      res.2.2 + mismatch res.1 res.2.1 a ≤ mismatch x g a + errors a xs := by
  dsimp only
  induction xs generalizing x g with
  | nil => simp [cancel, kept, errors]
  | cons r xs ih =>
    cases r with
    | none => simpa [cancel, kept, errors, List.countP_cons] using ih x g
    | some b =>
      have hk : kept (some b :: xs) = kept xs + 1 := by simp [kept, List.countP_cons]
      have he0 (he : b = a) : errors a (some b :: xs) = errors a xs := by
        simp [errors, List.countP_cons, he]
      have he1 (he : b ≠ a) : errors a (some b :: xs) = errors a xs + 1 := by
        simp [errors, List.countP_cons, he]
      rw [hk]
      by_cases hg : g = 0
      · subst g
        simp only [cancel, if_pos rfl, if_true]
        obtain ⟨hv, hb, hm⟩ := ih (some b) 1
        refine ⟨by omega, by omega, ?_⟩
        have hz : mismatch x 0 a = 0 := by simp [mismatch]
        rw [hz, zero_add]
        by_cases he : b = a
        · rw [he0 he]
          simpa [mismatch, he] using hm
        · rw [he1 he]
          simpa [mismatch, he, Nat.add_comm] using hm
      · by_cases hx : x = some b
        · simp only [cancel, if_neg hg, if_pos hx]
          obtain ⟨hv, hb, hm⟩ := ih x (g+1)
          refine ⟨by omega, by omega, ?_⟩
          by_cases he : b = a
          · rw [he0 he]
            simpa [mismatch, hx, he] using hm
          · rw [he1 he]
            simpa [mismatch, hx, he, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hm
        · simp only [cancel, if_neg hg, if_neg hx]
          obtain ⟨hv, hb, hm⟩ := ih x (g-1)
          refine ⟨by omega, by omega, ?_⟩
          by_cases he : b = a
          · have hxa : x ≠ some a := by simpa [he] using hx
            rw [he0 he]
            simp only [mismatch, if_neg hxa] at hm ⊢
            omega
          · rw [he1 he]
            by_cases hxa : x = some a
            · simp only [mismatch, if_pos hxa] at hm ⊢
              omega
            · simp only [mismatch, if_neg hxa] at hm ⊢
              omega

lemma count_congr {X : Type} [Fintype X] {p q : X → Prop} (h : ∀ x, p x ↔ q x) :
    count p = count q :=
  congrArg count (funext fun x => propext (h x))

lemma count_embedding {X Y : Type} [Fintype X] [Fintype Y] (f : X ↪ Y) (p : Y → Prop)
    (h : ∀ y, p y → ∃ x, f x = y) : count p = count (fun x => p (f x)) := by
  classical
  unfold count
  rw [← Finset.card_map f]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy => by obtain ⟨x, rfl⟩ := h y hy; exact ⟨x, hy, rfl⟩,
    fun ⟨x, hx, he⟩ => he ▸ hx⟩

lemma count_sigma {I : Type} [Fintype I] {r : I → Nat} (p : (Σ i, Fin (r i)) → Prop) :
    count p = Finset.univ.sum (fun i => count (fun j => p ⟨i,j⟩)) := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

lemma count_ofFn {A : Type} {n : Nat} (f : Fin n → A) (p : A → Bool) :
    (List.ofFn f).countP p = count (fun j => p (f j) = true) := by
  rw [List.countP_ofFn]
  unfold count
  congr 1
  ext j
  simp only [Finset.mem_filter]

lemma count_true {X : Type} [Fintype X] : count (fun _ : X => True) = Fintype.card X := by
  simp [count]

lemma game_constant {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (out : B) : ∀ k (S : State B) cap, (∀ D p d, S D p d → out = D) → game read legal n k S cap := by
  intro k
  induction k with
  | zero => exact fun S cap h => ⟨out, fun D => h D 0 0⟩
  | succ k ih =>
    intro S cap h
    refine ⟨fun _ => none, by simp, by simp [asked, count], ?_⟩
    exact fun r hr => ih _ _ (fun D p d hD => h D _ _ hD)

lemma game_upper {I B Q A : Type} [Fintype I] [DecidableEq A] (read : B → Q → A)
    (legal : Q → Prop) (n : Nat) (query : I → Q) (hlegal : ∀ i, legal (query i))
    (valid : B → Prop) (defaultOut : B)
    (separates : ∀ D D', valid D → valid D' →
      (∀ i, read D (query i) = read D' (query i)) → D = D') :
    ∀ k S cap (x : I → Option A) g E Z, win k g E Z cap → cap ≤ n →
      (∀ D p d, S D p d → valid D ∧ d ≤ Z ∧
        p + Finset.univ.sum (fun i => mismatch (x i) (g i) (read D (query i))) ≤ E) →
      game read legal n k S cap := by
  classical
  intro k
  induction k with
  | zero =>
    intro S cap x g E Z hwin _ hS
    have hu : ∀ D D', S D 0 0 → S D' 0 0 → D = D' := by
      intro D D' hD hD'
      obtain ⟨hv, _, hE⟩ := hS D 0 0 hD
      obtain ⟨hv', _, hE'⟩ := hS D' 0 0 hD'
      apply separates D D' hv hv'
      have agrees (T : B) (ht : 0 + Finset.univ.sum
          (fun i => mismatch (x i) (g i) (read T (query i))) ≤ E) (i : I) :
          x i = some (read T (query i)) := by
        by_contra hn
        have hs := Finset.single_le_sum
          (f := fun j => mismatch (x j) (g j) (read T (query j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hi := hwin i
        have he : mismatch (x i) (g i) (read T (query i)) = g i := if_neg hn
        rw [he] at hs
        omega
      intro i
      exact Option.some.inj ((agrees D hE i).symm.trans (agrees D' hE' i))
    by_cases hex : ∃ D, S D 0 0
    · obtain ⟨D, hD⟩ := hex
      exact ⟨D, fun D' hD' => hu D D' hD hD'⟩
    · exact ⟨defaultOut, fun D hD => (hex ⟨D, hD⟩).elim⟩
  | succ k ih =>
    rintro S cap x g E Z ⟨r, hrc, hwin⟩ hcap hS
    let P := Σ i, Fin (r i)
    have hcard : Fintype.card P = Finset.univ.sum r := by simp [P, Fintype.card_sigma]
    let em : P ↪ Fin n := (Fintype.equivFin P).toEmbedding.trans
      (Fin.castLEEmb (hcard.le.trans (hrc.trans hcap)))
    let q : Batch n Q := fun j =>
      if h : ∃ p : P, em p = j then some (query h.choose.1) else none
    have qs (p : P) : q (em p) = some (query p.1) := by
      have h : ∃ p' : P, em p' = em p := ⟨p, rfl⟩
      have he : h.choose = p := em.injective h.choose_spec
      simp [q, dif_pos h, he]
    have rangeQ (j : Fin n) (h : (q j).isSome) : ∃ p : P, em p = j := by
      by_contra hn
      simp [q, hn] at h
    have askedQ : asked q = Finset.univ.sum r := by
      unfold asked
      rw [count_embedding em _ rangeQ, ← hcard, ← count_true]
      apply count_congr
      simp [qs]
    refine ⟨q, ?_, askedQ ▸ hrc, ?_⟩
    · intro j u hu
      obtain ⟨p, rfl⟩ := rangeQ j (by simp [hu])
      rw [qs] at hu
      exact Option.some.inj hu ▸ hlegal p.1
    · intro ans hadm
      let xs (i : I) := List.ofFn fun j : Fin (r i) => ans (em ⟨i,j⟩)
      let l := fun i => erased (xs i)
      let c := fun i => cancel (x i) (g i) (xs i)
      let v := fun i => (c i).2.2
      let x' := fun i => (c i).1
      let g' := fun i => (c i).2.1
      have hlost : lost q ans = Finset.univ.sum l := by
        unfold lost
        rw [count_embedding em _ (fun j h => rangeQ j h.1), count_sigma]
        apply Finset.sum_congr rfl
        intro i _
        simp only [l, xs, erased, count_ofFn, qs, Option.isSome_some, true_and]
      have hchanged (D : B) : changed read D q ans =
          Finset.univ.sum (fun i => errors (read D (query i)) (xs i)) := by
        unfold changed
        have hrange (j : Fin n) (h : (ans j).isSome ∧
            ∃ u, q j = some u ∧ ans j ≠ some (read D u)) : ∃ p : P, em p = j := by
          obtain ⟨_, u, hu, _⟩ := h
          exact rangeQ j (by simp [hu])
        rw [count_embedding em _ hrange, count_sigma]
        apply Finset.sum_congr rfl
        intro i _
        simp only [xs, errors, count_ofFn, qs]
        apply count_congr
        intro j
        simp
      have hlen (i : I) : kept (xs i) + l i = r i := by
        simpa [l, xs] using kept_erased (xs i)
      have hspec (D : B) (i : I) :
          v i + mismatch (x' i) (g' i) (read D (query i)) ≤
            mismatch (x i) (g i) (read D (query i)) + errors (read D (query i)) (xs i) :=
        (cancel_spec (read D (query i)) (x i) (g i) (xs i)).2.2
      have hb (D : B) (i : I) : v i ≤ kept (xs i) ∧ g' i + 2 * v i = g i + kept (xs i) := by
        obtain ⟨h₁, h₂, _⟩ := cancel_spec (read D (query i)) (x i) (g i) (xs i)
        exact ⟨h₁, h₂⟩
      have hg' : g' = (fun i => g i + (r i - l i) - 2*v i) := by
        funext i
        have hh := (hb defaultOut i).2
        have hl := hlen i
        omega
      have casesFit (D : B) (p d : Nat) (h : update read S q ans D p d) :
          valid D ∧ lost q ans + d ≤ Z ∧
          (Finset.univ.sum v) + (p + Finset.univ.sum (fun i =>
            mismatch (x' i) (g' i) (read D (query i)))) ≤ E := by
        obtain ⟨hD, hd, hp⟩ := hS _ _ _ h
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I))
          (fun i _ => hspec D i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hchanged D] at hs
        change Finset.univ.sum v + (Finset.univ.sum fun i =>
          mismatch (x' i) (g' i) (read D (query i))) ≤
          (Finset.univ.sum fun i => mismatch (x i) (g i) (read D (query i))) +
            changed read D q ans at hs
        exact ⟨hD, hd, by omega⟩
      by_cases hl : Finset.univ.sum l ≤ Z
      · by_cases hv : Finset.univ.sum v ≤ E
        · have hw := hwin l v (fun i => by
            obtain ⟨h₁, h₂⟩ := hb defaultOut i
            have h₃ := hlen i
            exact ⟨by omega, by omega, by omega⟩) hl hv
          rw [← hg', ← askedQ] at hw
          apply ih _ _ x' g' _ _ hw (Nat.sub_le _ _ |>.trans hcap)
          intro D p d h
          obtain ⟨hD, hd, hp⟩ := casesFit D p d h
          rw [hlost] at hd
          exact ⟨hD, by omega, by omega⟩
        · have impossible : ∀ D p d, ¬ update read S q ans D p d := by
            intro D p d h
            have hh := (casesFit D p d h).2.2
            omega
          exact game_constant read legal n defaultOut _ _ _ (fun D p d h => (impossible D p d h).elim)
      · have impossible : ∀ D p d, ¬ update read S q ans D p d := by
          intro D p d h
          have hh := (casesFit D p d h).2.1
          rw [hlost] at hh
          omega
        exact game_constant read legal n defaultOut _ _ _ (fun D p d h => (impossible D p d h).elim)

end
end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

open scoped Classical

def toll (h p k : Nat) := k * (p / h) + (k + p % h - h)

def scalar (E : Nat) : Nat → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop)
    (fun h Z N => h * (1+E+Z) ≤ N)
    (fun _ prev h Z N => h = 0 ∨ ∃ p : Nat,
      p ≤ h*(Z+1) ∧ p ≤ N ∧ p-(p/h)+1+E+Z ≤ N ∧
      ∀ k : Nat, 2 ≤ k → k ≤ h → toll h p k ≤ Z → prev k (Z-toll h p k) (N-p))

lemma scalar_empty (E t Z N : Nat) : scalar E t 0 Z N := by
  cases t with
  | zero => change 0 * _ ≤ N; simp
  | succ t => exact Or.inl rfl

lemma scalar_floor {E t h Z N : Nat} (hh : 0 < h) (hf : scalar E t h Z N) : 1+E+Z ≤ N := by
  cases t with
  | zero => exact (by simpa using Nat.mul_le_mul_right (1+E+Z) hh : 1+E+Z ≤ h*(1+E+Z)).trans hf
  | succ t => rcases hf with he | ⟨_,_,_,hc,_⟩ <;> omega

lemma scalar_single (E t Z N : Nat) (hc : 1+E+Z ≤ N) : scalar E t 1 Z N := by
  cases t with
  | zero => simpa [scalar] using hc
  | succ t => exact Or.inr ⟨0,Nat.zero_le _,Nat.zero_le _,by simpa using hc,fun k hk hk' => by omega⟩

lemma sub_div_mono {h : Nat} (hh : 0 < h) {p q : Nat} (hp : p ≤ q) : p-p/h ≤ q-q/h := by
  induction q, hp using Nat.le_induction with
  | base => exact le_rfl
  | succ q hp ih =>
    have he := Nat.div_le_div_right (show q+1 ≤ h+q by omega) (c := h)
    rw [Nat.add_comm h q, show q+h = q+h*1 by simp, Nat.add_mul_div_left _ _ hh] at he
    omega

lemma scalar_save {E E' t h Z Z' N M : Nat} (hh : 0 < h) (he : E' ≤ E) (hz : Z' ≤ Z)
    (hf : scalar E t h Z N) (hm : N ≤ M+(Z-Z')) : scalar E' t h Z' M := by
  induction t generalizing h Z Z' N M with
  | zero =>
    change h*(1+E+Z) ≤ N at hf
    change h*(1+E'+Z') ≤ M
    have hb : 1+E'+Z'+(Z-Z') ≤ 1+E+Z := by omega
    have hs := Nat.mul_le_mul_left h hb
    rw [Nat.mul_add] at hs
    have hd : Z-Z' ≤ h*(Z-Z') := by simpa using Nat.mul_le_mul_right (Z-Z') hh
    omega
  | succ t ih =>
    rcases hf with h0 | ⟨p,hp,hpn,hc,hn⟩
    · omega
    apply Or.inr
    let q := min p (h*(Z'+1))
    have hqp : q ≤ p := min_le_left ..
    have hqb : q ≤ h*(Z'+1) := min_le_right ..
    have hqd : q/h ≤ Z'+1 := by
      simpa only [Nat.mul_div_cancel_left _ hh] using Nat.div_le_div_right hqb (c := h)
    have hmain : q-q/h+1+E'+Z' ≤ M := by have := sub_div_mono hh hqp; omega
    have hqm : q ≤ M := by omega
    refine ⟨q,hqb,hqm,hmain,?_⟩
    intro k hk kh hT
    by_cases hsmall : p ≤ h*(Z'+1)
    · have eq : q = p := min_eq_left hsmall
      rw [eq] at hT ⊢
      have hw := hn k hk kh (hT.trans hz)
      apply ih (by omega) (Nat.sub_le_sub_right hz _) hw
      omega
    · have eq : q = h*(Z'+1) := min_eq_right (by omega)
      rw [toll,eq,Nat.mul_div_cancel_left _ hh] at hT
      have hu : Z'+1 ≤ k*(Z'+1) := by simpa using Nat.mul_le_mul_right (Z'+1) (show 1 ≤ k by omega)
      omega

variable {I : Type} [Fintype I]

noncomputable def active (g : I → Nat) (E : Nat) := Finset.univ.filter fun i => g i ≤ E

def debt (g : I → Nat) (E : Nat) := ∑ i, (E-g i)

lemma mem_active {g : I → Nat} {E : Nat} {i : I} : i ∈ active g E ↔ g i ≤ E := by simp [active]

lemma debt_eq (g : I → Nat) (E : Nat) : debt g E = (active g E).sum (fun i => E-g i) := by
  classical
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have := mt mem_active.mpr hi
  omega

lemma allocate_on (S : Finset I) {p : Nat} (hn : 0 < S.card) : ∃ q : I → Nat,
    (∀ i, i ∉ S → q i = 0) ∧ (∑ i, q i) = p ∧ (∀ i ∈ S, p/S.card ≤ q i) ∧
    ∀ K ⊆ S, toll S.card p K.card ≤ K.sum q := by
  classical
  obtain ⟨B,hBS,hB⟩ := Finset.exists_subset_card_eq (s := S) (Nat.mod_lt p hn).le
  let q := fun i : I => if i ∈ S then p/S.card + (if i ∈ B then 1 else 0) else 0
  have hsum (K : Finset I) (hK : K ⊆ S) : K.sum q = K.card * (p/S.card) + (K ∩ B).card := by
    change K.sum q = _
    rw [Finset.sum_congr rfl (g := fun i => p/S.card + (if i ∈ B then 1 else 0))
      (fun i hi => if_pos (hK hi)),Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
    congr 1
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter]
  refine ⟨q,fun i hi => if_neg hi,?_,fun i hi => by simp [q,hi],?_⟩
  · have eq : (∑ i, q i) = S.sum q :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => if_neg hi)).symm
    rw [eq,hsum S (fun _ h => h),Finset.inter_eq_right.mpr hBS,hB]
    exact Nat.div_add_mod p S.card
  · intro K hK
    rw [hsum _ hK,toll]
    have h := Finset.card_union_add_card_inter K B
    have le := Finset.card_le_card (Finset.union_subset hK hBS)
    omega

lemma cheap_on (U : Finset I) {p k : Nat} (hu : 0 < U.card) (hk : k ≤ U.card)
    (x : I → Nat) (hp : U.sum x ≤ p) : ∃ S ⊆ U, S.card = k ∧ S.sum x ≤ toll U.card p k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨∅,Finset.empty_subset _,rfl,by simp [toll,(Nat.mod_lt p hu).le]⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image _ (fun S => S.sum x) (Finset.powersetCard_nonempty.mpr hk)
  obtain ⟨hSU,hs⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S x (Finset.card_pos.mp (by omega))
  have hout : ∀ b ∈ U \ S, x a ≤ x b := by
    intro b hb
    obtain ⟨hbU,hbS⟩ := Finset.mem_sdiff.mp hb
    have hd : b ∉ S.erase a := fun e => hbS (Finset.mem_of_mem_erase e)
    have hi : insert b (S.erase a) ∈ Finset.powersetCard k U := by
      apply Finset.mem_powersetCard.mpr; refine ⟨Finset.insert_subset hbU ((Finset.erase_subset _ _).trans hSU),?_⟩
      rw [Finset.card_insert_of_notMem hd,Finset.card_erase_of_mem ha]; omega
    have h1 := hmin _ hi
    change S.sum x ≤ (insert b (S.erase a)).sum x at h1
    rw [Finset.sum_insert hd] at h1
    have h2 : x a + (S.erase a).sum x = S.sum x := Finset.add_sum_erase S x ha
    exact Nat.le_of_add_le_add_right (h2.trans_le h1)
  refine ⟨S,hSU,hs,?_⟩
  by_cases ha' : x a ≤ p/U.card
  · have h1 := Finset.sum_le_card_nsmul S x (p/U.card) (fun i hi => (hmax i hi).trans ha')
    rw [smul_eq_mul,hs] at h1
    unfold toll; omega
  · have h1 := Finset.card_nsmul_le_sum (U \ S) x (p/U.card+1) (fun b hb => (show p/U.card+1 ≤ x a by omega).trans (hout b hb))
    rw [smul_eq_mul,Finset.card_sdiff_of_subset hSU,hs,Nat.mul_add,Nat.mul_one] at h1
    have h2 : (U \ S).sum x + S.sum x ≤ p := (Finset.sum_sdiff (f := x) hSU).trans_le hp
    change (U.card-k)*(p/U.card) + (U.card-k) ≤ (U \ S).sum x at h1
    have h3 := Nat.div_add_mod p U.card
    have h4 := Nat.mod_lt p hu
    have h5 : (U.card-k)*(p/U.card) + k*(p/U.card) = U.card*(p/U.card) := by rw [← Nat.add_mul,Nat.sub_add_cancel hk]
    unfold toll; omega

end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

open scoped Classical
variable {I : Type} [Fintype I]

def nextGap (g r l v : I → Nat) (i : I) := g i+(r i-l i)-2*v i

def permits (g r l v : I → Nat) := ∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)

def branch (t : Nat) (g r : I → Nat) (E Z cap : Nat) := ∀ l v : I → Nat, permits g r l v →
  (∑ i, l i) ≤ Z → (∑ i, v i) ≤ E → win t (nextGap g r l v) (E-∑ i, v i) (Z-∑ i, l i) (cap-∑ i, r i)

lemma part_le (v : I → Nat) (i : I) : v i ≤ ∑ j, v j :=
  Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

lemma still (g r : I → Nat) {i : I} (E Z : Nat) (hactive : g i ≤ E)
    (hr : r i ≤ E-g i + E+Z) : ∃ l v : I → Nat, permits g r l v ∧ (∑ j, l j) ≤ Z ∧
      (∑ j, v j) ≤ E ∧ (∑ j, l j)+(∑ j, v j) = r i-(E-g i) ∧
      nextGap g r l v i ≤ E-∑ j, v j := by
  classical
  let x := r i-(E-g i)
  let L := min Z x
  let V := x-L
  let l := fun j : I => if j = i then L else 0
  let v := fun j : I => if j = i then V else 0
  have hL : (∑ j, l j) = L := by simp [l]
  have hV : (∑ j, v j) = V := by simp [v]
  have h1 : L ≤ Z ∧ L ≤ x ∧ V ≤ E ∧ L+V=x := by dsimp [L,V,x]; omega
  refine ⟨l,v,?_,hL ▸ h1.1,hV ▸ h1.2.2.1,by rw [hL,hV]; exact h1.2.2.2,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simp only [l,v,ite_true]; dsimp [x] at h1; omega
    · simp [l,v,hj]
  · simp only [nextGap,hV,l,v,ite_true]; dsimp [x] at h1; omega

lemma last_lower {g : I → Nat} {E Z cap : Nat} (hw : win 1 g E Z cap) (S : Finset I)
    (hS : S ⊆ active g E) : debt g E + S.card*(1+E+Z) ≤ cap := by
  classical
  obtain ⟨r,hcap,hs⟩ := hw
  change branch 0 g r E Z cap at hs
  have cover (i : I) (hi : i ∈ active g E) : E-g i + (1+E+Z) ≤ r i := by
    have hg := mem_active.mp hi
    by_contra! h
    obtain ⟨l,v,hv,hl,hE,_,hc⟩ := still g r E Z hg (by omega)
    exact (Nat.not_lt_of_ge hc) (hs l v hv hl hE i)
  have use (i : I) : (E-g i) + (if i ∈ S then 1+E+Z else 0) ≤ r i := by
    split
    · exact cover i (hS (by assumption))
    · by_cases hi : i ∈ active g E
      · have := cover i hi; omega
      · have := mt mem_active.mpr hi; omega
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => use i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at hh
  simpa [debt] using hh.trans hcap

def short (g r : I → Nat) (E : Nat) (i : I) := E-g i-r i

noncomputable def extra (g r : I → Nat) (E : Nat) (S : Finset I) (i : I) := if i ∈ S then r i-(E-g i) else 0

lemma ledger (g r : I → Nat) (E : Nat) (S : Finset I) : debt g E + S.sum (extra g r E S) ≤
    (∑ i, r i) + ∑ i, short g r E i := by
  classical
  have he : S.sum (extra g r E S) = ∑ i, extra g r E S i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [extra,hi])
  unfold debt
  rw [he,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _; unfold extra short; split <;> omega

lemma erase_selected (g r : I → Nat) (E : Nat) (S K : Finset I) (hKS : K ⊆ S)
    (hS : S ⊆ active g E) :
    ∃ l v : I → Nat, permits g r l v ∧ (∑ i, l i) = K.sum (extra g r E S) ∧ (∑ i, v i) = 0 ∧
      K ⊆ active (nextGap g r l v) E ∧ (∑ i, short g r E i) ≤ debt (nextGap g r l v) E := by
  classical
  let l := fun i : I => if i ∈ K then extra g r E S i else 0
  let v := fun _ : I => 0
  have hb (i : I) : l i ≤ r i := by dsimp [l,extra]; split_ifs <;> omega
  refine ⟨l,v,fun i => ⟨hb i,by simp [v]⟩,by simp [l,← Finset.sum_filter],by simp [v],?_,?_⟩
  · intro i hi; apply mem_active.mpr
    have hs := mem_active.mp (hS (hKS hi))
    simp only [nextGap,l,ite_eq_left hi,extra,ite_eq_left (hKS hi),v,mul_zero,Nat.sub_zero]; omega
  · apply Finset.sum_le_sum; intro i _; unfold short nextGap; simp only [v,mul_zero,Nat.sub_zero]; omega

end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

open scoped Classical
variable {I : Type} [Fintype I]

def LowerCert (t : Nat) (g : I → Nat) (E Z cap : Nat) :=
  debt g E ≤ cap ∧ ∀ S ⊆ active g E, scalar E t S.card Z (cap-debt g E)

lemma cert_floor {t E Z cap : Nat} {g : I → Nat} (hc : LowerCert t g E Z cap)
    {i : I} (hi : g i ≤ E) : debt g E + (1+E+Z) ≤ cap := by
  have h := hc.2 {i} (Finset.singleton_subset_iff.mpr (mem_active.mpr hi))
  rw [Finset.card_singleton] at h
  have := scalar_floor (by omega) h
  have := hc.1
  omega

lemma lower_step (t : Nat) (g r : I → Nat) (E Z cap : Nat) (hr : (∑ i, r i) ≤ cap)
    (H : ∀ l v : I → Nat, permits g r l v → (∑ i, l i) ≤ Z → (∑ i, v i) ≤ E →
      LowerCert t (nextGap g r l v) (E-∑ i, v i) (Z-∑ i, l i) (cap-∑ i, r i)) :
    LowerCert (t+1) g E Z cap := by
  classical
  let rsum := ∑ i, r i
  let A := debt g E
  let Y := ∑ i, short g r E i
  let gg := fun i => g i+r i
  have honest : LowerCert t gg E Z (cap-rsum) := by
    have H0 := H (fun _ => 0) (fun _ => 0) (fun i => by simp) (by simp) (by simp)
    have eq : nextGap g r (fun _ => 0) (fun _ => 0) = gg := by funext i; simp [nextGap,gg]
    rw [eq] at H0
    simpa [rsum] using H0
  have hY : debt gg E = Y := by
    apply Finset.sum_congr rfl; intro i _; dsimp [gg,short]; omega
  have hy : rsum+Y ≤ cap := by have := honest.1; rw [hY] at this; dsimp [rsum] at *; omega
  have hA : A ≤ cap := by
    have hh := ledger g r E ∅; simp only [Finset.sum_empty, Nat.add_zero] at hh
    exact hh.trans hy
  refine ⟨hA,?_⟩
  intro S hS
  by_cases hn : S.card=0
  · rw [hn]; exact scalar_empty ..
  have hs : 0 < S.card := by omega
  let x := extra g r E S
  let p := S.sum x
  have hledger : A+p ≤ rsum+Y := ledger g r E S
  have hpCap : A+p ≤ cap := hledger.trans hy
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S x (Finset.card_pos.mp hs)
  have hdiv : x i ≤ p/S.card := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    have hh := Finset.card_nsmul_le_sum S x (x i) hmin
    simpa [p,smul_eq_mul,Nat.mul_comm] using hh
  have hbase := mem_active.mp (hS hi)
  have hxi : x i = r i-(E-g i) := ite_eq_left hi
  have hone : A+(p-p/S.card)+1+E+Z ≤ cap := by
    by_cases hfull : ∀ j, E-g j ≤ r j
    · have hY0 : Y=0 := Finset.sum_eq_zero (fun j _ => Nat.sub_eq_zero_of_le (hfull j))
      have hh : A+p ≤ rsum := by omega
      by_cases hlarge : E+Z < x i
      · have d := Nat.div_le_self p S.card; omega
      · obtain ⟨l,v,hv,hl,hE,hused,hlive⟩ := still g r E Z hbase (by omega)
        have hfloor := cert_floor (H l v hv hl hE) hlive
        change _ ≤ cap-rsum at hfloor
        have d := Nat.div_le_self p S.card
        omega
    · push_neg at hfull
      obtain ⟨j,hj⟩ := hfull
      have hb : gg j ≤ E := by dsimp [gg]; omega
      have h := cert_floor honest hb
      rw [hY] at h
      omega
  apply Or.inr
  let q := min p (S.card*(Z+1))
  have hqp : q ≤ p := min_le_left ..
  have hqb : q ≤ S.card*(Z+1) := min_le_right ..
  have hc : q-q/S.card+1+E+Z ≤ cap-A := by have := sub_div_mono hs hqp; omega
  refine ⟨q,hqb,by change q ≤ cap-A; omega,hc,?_⟩
  intro k hk hkS hT
  by_cases hcut : p ≤ S.card*(Z+1)
  · have eq : q = p := min_eq_left hcut
    rw [eq] at hT ⊢
    obtain ⟨K,hKS,hcard,hcheap⟩ := cheap_on S hs hkS x (p := p) le_rfl
    obtain ⟨l,v,hv,hl,hv0,hlive,hd⟩ := erase_selected g r E S K hKS hS
    change (∑ i, l i) = K.sum x at hl
    have hlZ : (∑ i, l i) ≤ Z := (hl.trans_le hcheap).trans hT
    have hh := H l v hv hlZ (by omega)
    rw [hv0,Nat.sub_zero] at hh
    have hnext := hh.2 K hlive
    rw [hcard] at hnext
    apply scalar_save (by omega) le_rfl (Nat.sub_le_sub_left (hl.trans_le hcheap) Z) hnext
    change cap-rsum-debt (nextGap g r l v) E ≤ cap-A-p+_
    change Y ≤ _ at hd
    omega
  · have eq : q = S.card*(Z+1) := min_eq_right (by omega)
    rw [toll,eq,Nat.mul_div_cancel_left _ hs] at hT
    have hu : Z+1 ≤ k*(Z+1) := by simpa using Nat.mul_le_mul_right (Z+1) (show 1 ≤ k by omega)
    omega

lemma win_lower_scalar {t E Z cap : Nat} {g : I → Nat} (hw : win (t+1) g E Z cap) : LowerCert t g E Z cap := by
  induction t generalizing g E Z cap with
  | zero =>
    have he := last_lower hw ∅ (Finset.empty_subset _)
    simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero] at he
    refine ⟨he,?_⟩
    intro S hS
    have h := last_lower hw S hS
    change S.card*(1+E+Z) ≤ cap-debt g E
    omega
  | succ t ih =>
    obtain ⟨r,hr,hnext⟩ := hw
    change branch (t+1) g r E Z cap at hnext
    exact lower_step t g r E Z cap hr (fun l v h hl he => ih (hnext l v h hl he))

end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

open scoped Classical
variable {I : Type} [Fintype I]

lemma win_settled {g : I → Nat} (E : Nat) (hg : ∀ i, E < g i) (t Z cap : Nat) : win t g E Z cap := by
  induction t generalizing Z cap with
  | zero => exact hg
  | succ t ih =>
    refine ⟨fun _ => 0,by simp,?_⟩
    intro l v h _ _
    have hl i : l i=0 := Nat.eq_zero_of_le_zero (h i).1
    have hv i : v i=0 := Nat.eq_zero_of_le_zero ((h i).2.1.trans (Nat.sub_le 0 _))
    change win t (fun i => g i+(0-l i)-2*v i) (E-∑ i, v i) (Z-∑ i, l i) (cap-∑ _ : I, 0)
    have eqL : l = fun _ => 0 := funext hl
    have eqV : v = fun _ => 0 := funext hv
    simpa [eqL,eqV] using ih Z cap

def allocation (g q : I → Nat) (E : Nat) (i : I) := (E-g i)+q i

lemma cost_alloc (g q : I → Nat) (E : Nat) : (∑ i, allocation g q E i) = debt g E + ∑ i, q i :=
  Finset.sum_add_distrib

lemma allocation_effects (g q l v : I → Nat) (E : Nat) (hq : ∀ i, i ∉ active g E → q i=0)
    (hv : permits g (allocation g q E) l v) (hV : (∑ i, v i) ≤ E) :
    let gg := nextGap g (allocation g q E) l v
    let ee := E-∑ i, v i
    let K := active gg ee
    K ⊆ active g E ∧ ∀ i ∈ K, (ee-gg i) + q i + (∑ i, v i) = l i + 2*v i := by
  classical
  dsimp only
  have sub : active (nextGap g (allocation g q E) l v) (E-∑ i, v i) ⊆ active g E := by
    intro i hi; apply mem_active.mpr
    have hi' := mem_active.mp hi
    by_contra! h
    have hz := hq i (fun hh => (Nat.not_le_of_lt h) (mem_active.mp hh))
    have hc := hv i; unfold nextGap allocation at hi'; unfold allocation at hc; omega
  refine ⟨sub,?_⟩
  intro i hi
  have h1 := mem_active.mp (sub hi)
  have h2 := mem_active.mp hi
  have h3 := hv i
  unfold nextGap allocation at h2 ⊢; unfold allocation at h3
  omega

lemma last_upper {g : I → Nat} {E Z cap : Nat}
    (hc : debt g E + (active g E).card*(1+E+Z) ≤ cap) : win 1 g E Z cap := by
  classical
  let q := fun i : I => if i ∈ active g E then 1+E+Z else 0
  let r := allocation g q E
  have hq : (∑ i, q i) = (active g E).card*(1+E+Z) := by simp [q,← Finset.sum_filter]
  refine ⟨r,by simpa only [r,cost_alloc,hq] using hc,?_⟩
  change branch 0 g r E Z cap
  intro l v hv hl hV i
  by_contra! h
  have hs := allocation_effects g q l v E (fun j hj => ite_eq_right hj) hv hV
  have hi := mem_active.mpr h
  have hj := hs.1 hi
  have he := hs.2 i hi
  have hq' : q i = 1+E+Z := ite_eq_left hj
  have hli := part_le l i; have hvi := part_le v i
  omega

lemma paid_continuation {g q l v : I → Nat} {E : Nat} (hq : ∀ i, i ∉ active g E → q i=0)
    (hv : permits g (allocation g q E) l v) (hV : (∑ i, v i) ≤ E) :
    let gg := nextGap g (allocation g q E) l v
    let ee := E-∑ i, v i
    let K := active gg ee
    2 ≤ K.card → debt gg ee + K.sum q ≤ ∑ i, l i := by
  classical
  dsimp only
  let gg := nextGap g (allocation g q E) l v
  let ee := E-∑ i, v i
  let K := active gg ee
  change 2 ≤ K.card → debt gg ee + K.sum q ≤ ∑ i, l i
  intro hcard
  have eff := allocation_effects g q l v E hq hv hV
  have hs : K.sum (fun i => (ee-gg i)+q i+(∑ j, v j)) = K.sum (fun i => l i+2*v i) :=
    Finset.sum_congr rfl eff.2
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at hs
  have h1 : K.sum l ≤ ∑ i, l i := Finset.sum_le_sum_of_subset (Finset.subset_univ K)
  have h2 : K.sum v ≤ ∑ i, v i := Finset.sum_le_sum_of_subset (Finset.subset_univ K)
  have h3 := Nat.mul_le_mul_right (∑ i, v i) hcard
  change K.sum (fun i => ee-gg i) + K.sum q + K.card*(∑ i, v i) = K.sum l + 2*K.sum v at hs
  rw [debt_eq]; change K.sum (fun i => ee-gg i) + K.sum q ≤ _
  omega

lemma win_upper_scalar {t E Z cap : Nat} {g : I → Nat} (hd : debt g E ≤ cap)
    (hf : scalar E t (active g E).card Z (cap-debt g E)) : win (t+1) g E Z cap := by
  classical
  induction t generalizing g E Z cap with
  | zero =>
    apply last_upper
    change (active g E).card*(1+E+Z) ≤ _ at hf; omega
  | succ t ih =>
    let U := active g E
    let A := debt g E
    by_cases h0 : U.card=0
    · apply win_settled
      intro i; by_contra! hi
      have hh := Finset.card_pos.mpr (show U.Nonempty from ⟨i,mem_active.mpr hi⟩); omega
    have hu : 0 < U.card := by omega
    rcases hf with he | ⟨p,hpb,hpc,hfloor,H⟩
    · exact (h0 he).elim
    obtain ⟨q,hq,htot,hmin,hspread⟩ := allocate_on U (p := p) hu
    let r := allocation g q E
    have hsum : (∑ i, r i) = A+p := (cost_alloc g q E).trans (congrArg (A+·) htot)
    change p ≤ cap-A at hpc
    change p-p/U.card+1+E+Z ≤ cap-A at hfloor
    refine ⟨r,by rw [hsum]; omega,?_⟩
    change branch (t+1) g r E Z cap
    intro l v hv hL hV
    let gg := nextGap g r l v
    let ee := E-∑ i, v i
    let zz := Z-∑ i, l i
    let cc := cap-∑ i, r i
    let K := active gg ee
    let D := debt gg ee
    change win (t+1) gg ee zz cc
    have eff := allocation_effects g q l v E hq hv hV
    have hKU : K ⊆ U := eff.1
    have hcc : cc = cap-A-p := by dsimp [cc]; rw [hsum]; omega
    rcases Nat.eq_zero_or_pos K.card with hzero | hk
    · apply win_settled
      intro i; by_contra! hi
      have hh := Finset.card_pos.mpr (show K.Nonempty from ⟨i,mem_active.mpr hi⟩); omega
    by_cases hsingle : K.card = 1
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hsingle
      have him : i ∈ K := hi ▸ Finset.mem_singleton_self _
      have HD : D = ee-gg i := by change debt gg ee = _; rw [debt_eq]; change K.sum _ = _; rw [hi,Finset.sum_singleton]
      have hbal := hmin i (hKU him)
      have he := eff.2 i him
      change (ee-gg i)+q i+(∑ j, v j) = l i+2*v i at he
      have hl := part_le l i; have hvi := part_le v i; have hdiv := Nat.div_le_self p U.card
      have hb : D+1+ee+zz ≤ cc := by dsimp [ee,zz] at *; omega
      apply ih (show D ≤ cc by omega)
      change scalar ee t K.card zz (cc-D); rw [hsingle]; apply scalar_single; omega
    · have hmany : 2 ≤ K.card := by omega
      have hpay : D + K.sum q ≤ ∑ i, l i := paid_continuation hq hv hV hmany
      have hcharge := hspread K hKU
      have hT : toll U.card p K.card ≤ ∑ i, l i := by omega
      have hh := H K.card hmany (Finset.card_le_card hKU) (hT.trans hL)
      change scalar E t K.card (Z-toll U.card p K.card) (cap-A-p) at hh
      have hfloor' := scalar_floor hk hh
      have hcost : D ≤ cc := by omega
      apply ih hcost
      apply scalar_save hk (show ee ≤ E from Nat.sub_le ..) (show zz ≤ Z-toll U.card p K.card from Nat.sub_le_sub_left hT Z) hh
      change cap-A-p ≤ cc-D+(Z-toll U.card p K.card-zz)
      dsimp [zz]; omega

end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

def past (c : I → V → Nat) (x : I → V) := ∑ i, ((∑ v, c i v)-c i (x i))

def gap (c : I → V → Nat) (top runner : I → V) (i : I) := c i (top i)-c i (runner i)

def ranked (c : I → V → Nat) (top runner : I → V) := ∀ i, top i ≠ runner i ∧
  (∀ v, c i v ≤ c i (top i)) ∧ ∀ v, v ≠ top i → c i v ≤ c i (runner i)

def initial (pastCost : (I → V) → Nat) (e z : Nat) : State (I → V) :=
  fun x p l => pastCost x + p ≤ e ∧ l ≤ z

lemma past_split {c : I → V → Nat} {top runner : I → V} (h : ranked c top runner) (x : I → V) :
    past c x = past c top + ∑ i, (c i (top i)-c i (x i)) := by
  unfold past; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
  intro i _; have ht := (h i).2.1 (x i)
  have hs : c i (top i) ≤ ∑ v, c i v := Finset.single_le_sum (f := c i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

lemma hist_game {c : I → V → Nat} {top runner : I → V} (h : ranked c top runner) {e : Nat}
    (he : past c top ≤ e) (z rounds n : Nat) :
    game (fun (x : I → V) i => x i) (fun _ => True) n rounds (initial (past c) e z) n ↔
    win rounds (gap c top runner) (e-past c top) z n := by
  classical
  let alt := fun (i : I) (j : I) => if j=i then runner i else top j
  have ha (i : I) : past c (alt i) = past c top + gap c top runner i := by
    rw [past_split h]; congr 1
    rw [Finset.sum_eq_single i]
    · simp [alt,gap]
    · intro j _ hj; simp [alt,hj]
    · simp
  constructor
  · intro hg
    apply game_lower (fun (x : I → V) i => x i) (fun _ => True) n top alt
      (fun i eq => (h i).1 (by simpa [alt] using congrFun eq i)) (fun i => some i)
      (fun u i hn => ite_eq_right (fun heq => hn (congrArg some heq)))
      rounds _ n _ _ _ n hg le_rfl
    · intro p l hp hl; exact ⟨by omega,hl⟩
    · intro i p l hp hl; refine ⟨?_,hl⟩; rw [ha]; omega
  · intro hw
    apply game_upper (fun (x : I → V) i => x i) (fun _ => True) n id (fun _ => True.intro)
      (fun _ => True) top (fun _ _ _ _ h => funext h)
      rounds _ n (fun i => some (top i)) _ _ _ hw le_rfl
    intro D p l hS
    obtain ⟨hD,hl⟩ := hS
    refine ⟨True.intro,hl,?_⟩
    rw [past_split h] at hD
    have hb : (∑ i, mismatch (some (top i)) (gap c top runner i) (D i)) ≤ ∑ i, (c i (top i)-c i (D i)) := by
      apply Finset.sum_le_sum; intro i _
      by_cases hh : D i = top i
      · simp [hh,mismatch]
      · have hv := (h i).2.2 _ hh; simp only [mismatch,gap,ite_eq_right (fun eq => hh (Option.some.inj eq).symm)]; omega
    change p + (∑ i, mismatch (some (top i)) (gap c top runner i) (D i)) ≤ _
    omega

def solve (pastCost : (I → V) → Nat) (e z rounds n : Nat) : Prop :=
  let J := Fin rounds × Fin n
  let T := J → Option V
  ∃ (f : J → T → Option I) (decode : T → I → V),
    (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
    (∀ t : T, count (fun j => (f j t).isSome) ≤ n) ∧
    ∀ x : I → V, ∀ t : T, (∀ j, f j t = none → t j = none) →
      count (fun j => (f j t).isSome ∧ (t j).isNone) ≤ z →
      pastCost x + count (fun j => (t j).isSome ∧ ∃ i, f j t = some i ∧ t j ≠ some (x i)) ≤ e →
      decode t = x

lemma solve_policy (pastCost : (I → V) → Nat) (e z k n : Nat) : solve pastCost e z k n ↔
    policy (fun (x : I → V) i => x i) (fun _ => True) n k (initial pastCost e z) n := by
  classical
  constructor
  · rintro ⟨f,out,ht,hb,hc⟩
    let flat (t : Transcript k n V) := fun j : Fin k × Fin n => t j.1 j.2
    refine ⟨fun i j t => f (i,j) (flat t),fun t => out (flat t),fun _ _ _ _ _ => True.intro,?_,?_,?_⟩
    · intro i j s t hh; exact ht _ _ _ (fun h he => hh _ he _)
    · intro t; simpa only [count_prod,asked] using hb (flat t)
    · rintro D t ha ⟨he,hz⟩; apply hc D (flat t) (fun j => ha j.1 j.2)
      · simpa only [count_prod,lost,flat] using hz
      · simpa only [count_prod,changed,flat] using he
  · rintro ⟨f,out,_,ht,hb,hc⟩
    let rows (t : (Fin k × Fin n) → Option V) := fun i j => t (i,j)
    refine ⟨fun j t => f j.1 j.2 (rows t),fun t => out (rows t),?_,?_,?_⟩
    · intro j s t hh; exact ht _ _ _ _ (fun h he v => hh (h,v) he)
    · intro t; simpa only [count_prod,asked] using hb (rows t)
    · intro D t ha hz he; apply hc D (rows t) (fun i j => ha (i,j))
      refine ⟨?_,?_⟩
      · simpa only [count_prod,changed,rows] using he
      · simpa only [count_prod,lost,rows] using hz

end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

open scoped Classical

lemma answer {m a : Nat} (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a) (e z : Nat)
    (hr : ranked c top runner) (he : past c top ≤ e) (t n : Nat) :
    let g := gap c top runner
    let E := e-past c top
    let U := active g E
    let A := U.sum (fun i => E-g i)
    solve (past c) e z (t+1) n ↔ A ≤ n ∧ scalar E t U.card z (n-A) := by
  dsimp only
  rw [solve_policy,← game_iff_policy,hist_game hr he,← debt_eq]
  constructor
  · intro h
    have H := win_lower_scalar h
    exact ⟨H.1,H.2 _ (fun _ hi => hi)⟩
  · rintro ⟨hd,hf⟩; exact win_upper_scalar hd hf

end PEqualNP.Outside.L_lib_2179

namespace PEqualNP.Outside.L_lib_2179

private def batch (h p k : Nat) : Nat :=
  k * (p / h) + (k + p % h - h)

private noncomputable def threshold (E : Nat) : Nat → Nat → Nat → Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun h u => u/(h-1)+1-E)
    (fun _ prev h u =>
      ((Finset.range (h+2*u+1)).filter (fun p => p-p/h+1 ≤ h+u)).sup (fun p =>
        (List.range h).foldl (fun best k =>
          if 2 ≤ k ∧ h-p ≤ k then
            let T := batch h p k
            min best (T + prev k (h+u+T-(k+p)))
          else best) (p+prev h u)))

private def normalized (E : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, h, z, b => h * (1 + E + z) ≤ b + E + z
  | t + 1, h, z, b =>
    ∃ p, p ≤ h * (z + 1) ∧ p - p / h + 1 ≤ b ∧
      ∀ k, 2 ≤ k → k ≤ h → batch h p k ≤ z →
        normalized E t k (z - batch h p k) (b + batch h p k - p)

private theorem batch_full {h p : Nat} : batch h p h = p := by
  unfold batch
  simpa using Nat.div_add_mod p h

private theorem scalar_budget {E t h z b b' : Nat} (hle : b ≤ b') :
    normalized E t h z b → normalized E t h z b' := by
  induction t generalizing h z b b' with
  | zero =>
    simp only [normalized]
    omega
  | succ t ih =>
    rintro ⟨p, hp, hb, hk⟩
    exact ⟨p, hp, hb.trans hle, fun k h₂ hh hz =>
      ih (Nat.sub_le_sub_right (Nat.add_le_add_right hle _) _) (hk k h₂ hh hz)⟩

private theorem division_form {p h q r : Nat} (hh : 0 < h) (hr : r < h)
    (hp : p = h * q + r) : p / h = q ∧ p % h = r := by
  subst p
  rw [Nat.mul_comm, Nat.add_comm]
  simp [Nat.add_mul_div_right, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, hh]

private theorem drop_largest {h p z : Nat} (hh : 0 < h)
    (hp : p ≤ (h + 1) * (z + 1)) :
    ∃ p' ≤ p, p' ≤ h * (z + 1) ∧ p' / h = p / (h + 1) ∧
      ∀ k ≤ h, batch h p' k = batch (h + 1) p k := by
  let q := p / (h + 1)
  let r := p % (h + 1)
  have hd : p = (h + 1) * q + r := (Nat.div_add_mod p (h + 1)).symm
  have hr : r ≤ h := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hq : q ≤ z + 1 := (Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos h)).2
    (hp.trans (Nat.le_add_right _ _))
  have hdiff : r ≠ 0 → q < z + 1 := by
    intro hne
    by_contra hn
    have hqeq : q = z + 1 := by omega
    rw [hqeq] at hd
    omega
  let p' := h * q + (r - 1)
  have hform := division_form hh (r := r - 1) (q := q) (p := p') (by omega) rfl
  have hd' : p = h * q + q + r := by
    simpa only [Nat.succ_mul] using hd
  have hcap : p' ≤ h * (z + 1) := by
    dsimp [p']
    by_cases hr0 : r = 0
    · simpa [hr0] using Nat.mul_le_mul_left h hq
    · have hm := Nat.mul_le_mul_left h (hdiff hr0)
      rw [Nat.mul_succ] at hm
      omega
  have hpp : p' ≤ p := by
    have hrem : r - 1 ≤ q + r := (Nat.sub_le r 1).trans (Nat.le_add_left r q)
    calc
      p' ≤ h * q + (q + r) := Nat.add_le_add_left hrem _
      _ = p := by rw [← Nat.add_assoc, ← hd']
  refine ⟨p', hpp, hcap, hform.1, ?_⟩
  intro k hk
  change k * (p' / h) + (k + p' % h - h) = k * q + (k + r - (h + 1))
  rw [hform.1, hform.2]
  omega

private theorem scalar_width {E t h z b : Nat} (hh : 0 < h) :
    normalized E t (h + 1) z b → normalized E t h z b := by
  cases t with
  | zero =>
    simp only [normalized, Nat.succ_mul]
    omega
  | succ t =>
    rintro ⟨p, hp, hb, hk⟩
    obtain ⟨p', hpp, hcap, hq, hbatch⟩ := drop_largest hh hp
    refine ⟨p', hcap, ?_, ?_⟩
    · rw [hq]
      omega
    · intro k h₂ hkh hz
      rw [hbatch k hkh] at hz ⊢
      exact scalar_budget (Nat.sub_le_sub_left hpp _) (hk k h₂ (by omega) hz)

private theorem scalar_width_mono {E t h k z b : Nat} (hk : 0 < k) (hkh : k ≤ h) :
    normalized E t h z b → normalized E t k z b := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases heq : k = h + 1
    · subst k
      exact id
    · intro hs
      exact ih (by omega) (scalar_width (by omega) hs)

private theorem branch_budget {h k p b : Nat} (hh : 0 < h) (hk : 0 < k)
    (hkh : k ≤ h) (hhb : h ≤ b) (hb : p - p / h + 1 ≤ b) :
    k + p ≤ b + batch h p k := by
  generalize hq : p / h = q at hb
  have hqle : q ≤ p := hq ▸ Nat.div_le_self p h
  unfold batch
  rw [hq]
  by_cases hzero : q = 0
  · simp only [hzero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at hb ⊢
    have hd := Nat.div_add_mod p h
    rw [hq, hzero, Nat.mul_zero, Nat.zero_add] at hd
    omega
  · have hmul := Nat.mul_le_mul_left (k - 1) (show 1 ≤ q by omega)
    have hkq : k * q = (k - 1) * q + q := by
      calc
        k * q = (k - 1 + 1) * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    simp only [Nat.mul_one] at hmul
    omega

private theorem batch_size_bound {h p u : Nat} (hh : 2 ≤ h)
    (hb : p - p / h + 1 ≤ h + u) : p ≤ h + 2 * u := by
  let q := p / h
  have hqle : q ≤ p := Nat.div_le_self _ _
  have hdiv : h * q + p % h = p := Nat.div_add_mod p h
  change p - q + 1 ≤ h + u at hb
  by_cases hq : q = 0
  · omega
  · have hm := Nat.mul_le_mul_right (q - 1) hh
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have heq : h * q = h * (q - 1) + h := by
      calc
        h * q = h * (q - 1 + 1) := by rw [Nat.sub_add_cancel hqpos]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.two_mul] at hm
    omega

private theorem fold_threshold (L : List Nat) (allow : Nat → Prop)
    [DecidablePred allow] (score : Nat → Nat) (best z : Nat) :
    z < L.foldl (fun b k => if allow k then min b (score k) else b) best ↔
      z < best ∧ ∀ k ∈ L, allow k → z < score k := by
  induction L generalizing best with
  | nil => simp
  | cons k L ih =>
    rw [List.foldl_cons, ih]
    by_cases h : allow k
    · simp only [if_pos h, lt_min_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨hb, hs⟩, hL⟩
        exact ⟨hb, fun i hi ha => hi.elim (fun he => he ▸ hs) (fun hi => hL i hi ha)⟩
      · rintro ⟨hb, hL⟩
        exact ⟨⟨hb, hL k (Or.inl rfl) h⟩, fun i hi => hL i (Or.inr hi)⟩
    · simp only [if_neg h, List.mem_cons]
      constructor
      · rintro ⟨hb, hL⟩
        refine ⟨hb, ?_⟩
        rintro i (rfl | hi) ha
        · exact (h ha).elim
        · exact hL i hi ha
      · exact fun ⟨hb, hL⟩ => ⟨hb, fun i hi => hL i (Or.inr hi)⟩

private theorem scalar_base {E h z u : Nat} (hh : 2 ≤ h) :
    normalized E 0 h z (h + u) ↔ z < threshold E 0 h u := by
  simp only [normalized, threshold, Nat.rec_zero, Nat.mul_add, Nat.mul_one]
  have hp : 0 < h - 1 := by omega
  have hm : h * E = (h - 1) * E + E := by
    calc
      _ = (h - 1 + 1) * E := by congr 1 <;> omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hn : h * z = (h - 1) * z + z := by
    calc
      _ = (h - 1 + 1) * z := by congr 1 <;> omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  rw [hm, hn]
  have hs := Nat.mul_add (h - 1) E z
  have hd : (h - 1) * (E + z) ≤ u ↔ E + z ≤ u / (h - 1) := by
    rw [Nat.mul_comm, Nat.le_div_iff_mul_le hp]
  omega

private theorem threshold_step {E t h z u : Nat} :
    z < threshold E (t + 1) h u ↔
      ∃ p ≤ h + 2 * u, p - p / h + 1 ≤ h + u ∧
        z < p + threshold E t h u ∧
        ∀ k, k < h → 2 ≤ k → h - p ≤ k →
          z < batch h p k + threshold E t k (h + u + batch h p k - (k + p)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [threshold, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_range, fold_threshold,
    List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨p, ⟨hp, hb⟩, hfull, hrest⟩
    exact ⟨p, hp, hb, hfull, fun k hk h₂ hz => hrest k hk ⟨h₂, hz⟩⟩
  · rintro ⟨p, hp, hb, hfull, hrest⟩
    exact ⟨p, ⟨hp, hb⟩, hfull, fun k hk hs => hrest k hk hs.1 hs.2⟩

private theorem excess_batch {E t h p z b : Nat} (hh : 0 < h)
    (hp : h * (z + 1) < p) (hb : p - p / h + 1 ≤ b) :
    normalized E (t + 1) h z b := by
  let q := p / h
  have hq : z + 1 ≤ q :=
    (Nat.le_div_iff_mul_le hh).2 (by simpa only [Nat.mul_comm] using hp.le)
  have hdiv : h * q + p % h = p := Nat.div_add_mod p h
  have hqle : q ≤ p := Nat.div_le_self _ _
  have hs : h * q = (h - 1) * q + q := by
    calc
      h * q = (h - 1 + 1) * q := by rw [Nat.sub_add_cancel hh]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hs' : h * (z + 1) = (h - 1) * (z + 1) + (z + 1) := by
    calc
      h * (z + 1) = (h - 1 + 1) * (z + 1) := by rw [Nat.sub_add_cancel hh]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hm := Nat.mul_le_mul_left (h - 1) hq
  obtain ⟨hq', _⟩ := division_form (p := h * (z + 1)) hh (q := z + 1) (r := 0) hh (by simp)
  refine ⟨h * (z + 1), le_rfl, ?_, ?_⟩
  · rw [hq']
    change p - q + 1 ≤ b at hb
    omega
  · intro k hk _ ht
    unfold batch at ht
    rw [hq'] at ht
    have hmul := Nat.mul_le_mul_right (z + 1) hk
    rw [Nat.two_mul] at hmul
    omega

private theorem scalar_threshold (E t h z u : Nat) (hh : 2 ≤ h) :
    normalized E t h z (h + u) ↔ z < threshold E t h u := by
  induction t generalizing h z u with
  | zero => exact scalar_base hh
  | succ t ih =>
    rw [threshold_step]
    have hhpos : 0 < h := by omega
    have hbranch (p k : Nat) (hb : p - p / h + 1 ≤ h + u) (h₂ : 2 ≤ k) (hkh : k ≤ h)
        (ht : batch h p k ≤ z) :
        normalized E t k (z - batch h p k) (h + u + batch h p k - p) ↔
          z < batch h p k + threshold E t k (h + u + batch h p k - (k + p)) := by
      have hbudget := branch_budget hhpos (by omega : 0 < k) hkh (Nat.le_add_right _ _) hb
      have heq : h + u + batch h p k - p = k + (h + u + batch h p k - (k + p)) := by
        omega
      rw [heq, ih _ _ _ h₂]
      omega
    constructor
    · rintro ⟨p, hp, hb, hrest⟩
      have htest (k : Nat) (h₂ : 2 ≤ k) (hkh : k ≤ h) :
          z < batch h p k + threshold E t k (h + u + batch h p k - (k + p)) := by
        by_cases ht : batch h p k ≤ z
        · exact (hbranch p k hb h₂ hkh ht).1 (hrest k h₂ hkh ht)
        · omega
      refine ⟨p, batch_size_bound hh hb, hb, ?_, fun k hk h₂ _ => htest k h₂ (by omega)⟩
      have heq : h + u + p - (h + p) = u := by omega
      simpa only [batch_full, heq] using htest h hh le_rfl
    · rintro ⟨p, _, hb, hfull, hrest⟩
      by_cases hp : p ≤ h * (z + 1)
      swap
      · exact excess_batch hhpos (by omega) hb
      refine ⟨p, hp, hb, ?_⟩
      intro k h₂ hkh ht
      have hfull' : z < batch h p h + threshold E t h (h + u + batch h p h - (h + p)) := by
        have heq : h + u + p - (h + p) = u := by omega
        simpa only [batch_full, heq] using hfull
      by_cases heq : k = h
      · subst k
        exact (hbranch p h hb hh le_rfl ht).2 hfull'
      · by_cases hnonzero : h - p ≤ k
        · exact (hbranch p k hb h₂ hkh ht).2 (hrest k (by omega) h₂ hnonzero)
        · have hph : p < h := by omega
          have hzero (j : Nat) (hj : j ≤ h - p) : batch h p j = 0 := by
            unfold batch
            rw [Nat.div_eq_of_lt hph, Nat.mod_eq_of_lt hph, Nat.mul_zero, Nat.zero_add]
            omega
          have hw₂ : 2 ≤ h - p := by omega
          have hwh : h - p ≤ h := Nat.sub_le _ _
          have hwz : batch h p (h - p) ≤ z := by rw [hzero _ le_rfl]; omega
          have hwtest := (hbranch p (h - p) hb hw₂ hwh hwz).2 (by
            by_cases hweq : h - p = h
            · simpa only [hweq] using hfull'
            · exact hrest (h - p) (by omega) hw₂ le_rfl)
          rw [hzero _ le_rfl, Nat.sub_zero, Nat.add_zero] at hwtest
          rw [hzero k (by omega), Nat.sub_zero, Nat.add_zero]
          exact scalar_width_mono (by omega) (by omega) hwtest


private theorem normalize (E t h z b : Nat) (hh : 2 ≤ h) (hb : h ≤ b) :
    scalar E t h z (b+E+z) ↔ normalized E t h z b := by
  induction t generalizing h z b with
  | zero => rfl
  | succ t ih =>
    change (h = 0 ∨ ∃ p, p ≤ h*(z+1) ∧ p ≤ b+E+z ∧ p-p/h+1+E+z ≤ b+E+z ∧ _) ↔ _
    have ht (p k : Nat) (hp : p-p/h+1 ≤ b) (hk : 2 ≤ k) (hle : k ≤ h) (hz : batch h p k ≤ z) :
        scalar E t k (z-toll h p k) (b+E+z-p) ↔ normalized E t k (z-batch h p k) (b+batch h p k-p) := by
      have H := branch_budget (by omega : 0 < h) (by omega : 0 < k) hle hb hp
      change scalar E t k (z-batch h p k) _ ↔ _
      rw [show b+E+z-p = (b+batch h p k-p)+E+(z-batch h p k) by omega]
      apply ih <;> omega
    constructor
    · rintro (he | ⟨p,hp,_,hc,hk⟩)
      · omega
      · exact ⟨p,hp,by omega,fun k h2 hle hz => (ht p k (by omega) h2 hle hz).1 (hk k h2 hle hz)⟩
    · rintro ⟨p,hp,hc,hk⟩
      have hq : p/h ≤ z+1 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < h)).2 (hp.trans (Nat.le_add_right _ _))
      exact Or.inr ⟨p,hp,by omega,by omega,fun k h2 hle hz => (ht p k hc h2 hle hz).2 (hk k h2 hle hz)⟩

end PEqualNP.Outside.L_lib_2179

open PEqualNP.Outside.L_lib_2179 in
theorem PEqualNP.Outside.L_lib_2179 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m a e z : Nat, 0 < m → 2 ≤ a →
let I := Fin m
let V := Fin a
let Word := I → V
∀ (c : I → V → Nat) (top runner : Word),
(∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
  ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
past top ≤ e →
let E := e-past top
let gap := fun i => c i (top i)-c i (runner i)
let solve := fun (rounds cap : Nat) =>
  let J := Fin rounds × Fin cap
  let T := J → Option V
  ∃ (f : J → T → Option I) (decode : T → Word),
    (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
    (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
    ∀ x : Word, ∀ t : T, (∀ j, f j t = none → t j = none) →
      ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
      past x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
        ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
      decode t = x
let U := (Finset.univ : Finset I).filter (fun i => gap i ≤ E)
let H := U.card
2 ≤ H →
let K : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun h u => u/(h-1)+1-E)
    (fun _ prev h u =>
      ((Finset.range (h+2*u+1)).filter (fun p => p-p/h+1 ≤ h+u)).sup (fun p =>
        (List.range h).foldl (fun best k =>
          if 2 ≤ k ∧ h-p ≤ k then
            let T := k*(p/h)+(k+p % h-h)
            min best (T + prev k (h+u+T-(k+p)))
          else best) (p+prev h u)))
∀ t s : Nat, solve (t+1) (U.sum (fun i => E+1-gap i) + E+z+s) ↔ z < K t H s) := by
  intro m a e z hm ha I V Word c top runner hr pastC he E g sol U H hh K t s
  let A := U.sum (fun i => E-g i)
  have sumEq : U.sum (fun i => E+1-g i) = A+H := by
    change _ = U.sum (fun i => E-g i) + U.card
    rw [← Finset.sum_const_nat (m := 1) (s := U) (f := fun _ => 1) (by simp) |>.trans (Nat.mul_one _)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : g i ≤ E := by simpa only [U, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    omega
  rw [sumEq]
  let n := A+H+E+z+s
  have ha' := answer c top runner e z hr he t n
  have hsol : sol (t+1) n ↔ A ≤ n ∧ scalar E t H z (n-A) := by
    convert! ha' using 0 <;> congr!
    all_goals ext i; simp only [U, active, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  change sol (t+1) n ↔ z < threshold E t H s
  rw [hsol, and_iff_right (show A ≤ n by dsimp [n]; omega), show n-A = (H+s)+E+z by dsimp [n]; omega,
    normalize E t H z (H+s) hh (by omega), scalar_threshold E t H z s hh]
