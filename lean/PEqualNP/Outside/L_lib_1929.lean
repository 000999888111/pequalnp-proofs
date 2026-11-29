import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1929_aux

open Classical

def IsPath {V : Type*} (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ IsPath R (b :: rest)

lemma take_until_nodup {V : Type*} [DecidableEq V] (R : V → V → Prop) :
    ∀ (L : List V) (t : V), L.Nodup → IsPath R L → t ∈ L →
      ∃ L' : List V, L' ≠ [] ∧ L'.Nodup ∧ IsPath R L' ∧
        (∀ x ∈ L', x ∈ L) ∧
        (∀ (hL : L ≠ []) (hL' : L' ≠ []), L'.head hL' = L.head hL) ∧
        (∀ hL' : L' ≠ [], L'.getLast hL' = t) := by
  intro L
  induction L with
  | nil => intro t _ _ ht; simp at ht
  | cons a rest ih =>
    intro t hnd hpath ht
    by_cases hat : a = t
    · subst hat
      exact ⟨[a], by simp, List.nodup_singleton a, trivial,
        fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self ..,
        fun _ _ => rfl, fun _ => rfl⟩
    · have ht_rest : t ∈ rest := by
        simp only [List.mem_cons] at ht
        exact ht.resolve_left (Ne.symm hat)
      have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      cases rest with
      | nil => simp at ht_rest
      | cons b tl =>
        have hRab : R a b := hpath.1
        have hpath_rest : IsPath R (b :: tl) := hpath.2
        obtain ⟨L', hne', hnd', hpath', hsub', hhd', hlast'⟩ := ih t hnd_rest hpath_rest ht_rest
        have ha_not' : a ∉ L' := fun h => ha_not (hsub' a h)
        refine ⟨a :: L', by simp, List.nodup_cons.mpr ⟨ha_not', hnd'⟩, ?_, ?_, fun _ _ => rfl, ?_⟩
        · cases L' with
          | nil => exact False.elim (hne' rfl)
          | cons c cs =>
            have hcb : c = b := hhd' (by simp) (by simp)
            subst hcb
            exact ⟨hRab, hpath'⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hsub' x hx')
        · intro _
          rw [List.getLast_cons hne']
          exact hlast' hne'

lemma isPath_append_singleton {V : Type*} (R : V → V → Prop) :
    ∀ (L : List V) (hL : L ≠ []) (t : V), IsPath R L → R (L.getLast hL) t →
      IsPath R (L ++ [t]) := by
  intro L
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | cons a rest ih =>
    intro _ t hpath hR
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hR
      exact ⟨hR, trivial⟩
    | cons b tl =>
      simp only [List.cons_append]
      have hne : b :: tl ≠ [] := by simp
      rw [List.getLast_cons hne] at hR
      exact ⟨hpath.1, ih hne t hpath.2 hR⟩

noncomputable def reachIter {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (R0 : Finset V) : Nat → Finset V
  | 0 => R0
  | n + 1 => reachIter R R0 n ∪ Finset.univ.filter (fun v => ∃ u ∈ reachIter R R0 n, R u v)

lemma reachIter_mono {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (R0 : Finset V) (n : Nat) :
    reachIter R R0 n ⊆ reachIter R R0 (n + 1) :=
  Finset.subset_union_left

lemma reachIter_closed_at_card {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (R0 : Finset V) :
    ∀ u ∈ reachIter R R0 (Fintype.card V), ∀ v, R u v → v ∈ reachIter R R0 (Fintype.card V) := by
  have hstab : ∀ k, reachIter R R0 (k + 1) = reachIter R R0 k →
      ∀ m, reachIter R R0 (k + m) = reachIter R R0 k := by
    intro k hk m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 from rfl]
      simp only [reachIter, ih]
      exact hk
  have hex : ∃ k ≤ Fintype.card V, reachIter R R0 (k + 1) = reachIter R R0 k := by
    by_contra hall
    push Not at hall
    have hlt : ∀ n ≤ Fintype.card V + 1, n ≤ (reachIter R R0 n).card := by
      intro n
      induction n with
      | zero => intro _; omega
      | succ n ih =>
        intro hn
        have hsub := reachIter_mono R R0 n
        have hne : reachIter R R0 n ≠ reachIter R R0 (n + 1) := Ne.symm (hall n (by omega))
        have hss : reachIter R R0 n ⊂ reachIter R R0 (n + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hcard := Finset.card_lt_card hss
        have := ih (by omega)
        omega
    have hbig := hlt (Fintype.card V + 1) (le_refl _)
    have hle : (reachIter R R0 (Fintype.card V + 1)).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hex
  have hcard_eq : reachIter R R0 (Fintype.card V + 1) = reachIter R R0 (Fintype.card V) := by
    have h1 := hstab k hk_eq (Fintype.card V - k)
    have h2 := hstab k hk_eq (Fintype.card V + 1 - k)
    rw [show k + (Fintype.card V - k) = Fintype.card V by omega] at h1
    rw [show k + (Fintype.card V + 1 - k) = Fintype.card V + 1 by omega] at h2
    rw [h1, h2]
  intro u hu v huv
  rw [← hcard_eq]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, hu, huv⟩)

lemma reachIter_exists_path {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (R0 : Finset V) :
    ∀ (n : Nat) (t : V), t ∈ reachIter R R0 n →
      ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ IsPath R L ∧
        (∀ hL : L ≠ [], L.head hL ∈ R0) ∧
        (∀ hL : L ≠ [], L.getLast hL = t) ∧
        (∀ x ∈ L, x ∈ reachIter R R0 n) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    refine ⟨[t], by simp, List.nodup_singleton t, trivial, fun _ => ht, fun _ => rfl, ?_⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ht
  | succ n ih =>
    intro t ht
    simp only [reachIter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ht_old | ⟨u, hu, hut⟩
    · obtain ⟨L, hne, hnd, hpath, hhd, hlast, hsub⟩ := ih t ht_old
      exact ⟨L, hne, hnd, hpath, hhd, hlast, fun x hx => reachIter_mono R R0 n (hsub x hx)⟩
    · obtain ⟨L, hne, hnd, hpath, hhd, hlast, hsub⟩ := ih u hu
      by_cases htL : t ∈ L
      · obtain ⟨L', hne', hnd', hpath', hsub', hhd', hlast'⟩ := take_until_nodup R L t hnd hpath htL
        refine ⟨L', hne', hnd', hpath', fun h => by rw [hhd' hne h]; exact hhd hne, hlast', ?_⟩
        intro x hx
        exact reachIter_mono R R0 n (hsub x (hsub' x hx))
      · refine ⟨L ++ [t], by simp, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton t, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy; exact htL hx
        · exact isPath_append_singleton R L hne t hpath (by rw [hlast hne]; exact hut)
        · intro h
          rw [List.head_append_of_ne_nil hne]
          exact hhd hne
        · intro _
          exact List.getLast_append_singleton L
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxL | hxt
          · exact reachIter_mono R R0 n (hsub x hxL)
          · rw [hxt]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, u, hu, hut⟩)

def netOut {V : Type*} [Fintype V] (f : V → V → Nat) (u : V) : Int :=
  ∑ v : V, ((f u v : Int) - (f v u : Int))

def augEdge {V : Type*} [DecidableEq V] (cap f : V → V → Nat) (a b : V) : V → V → Nat :=
  if f a b < cap a b then
    fun x y => if x = a ∧ y = b then f a b + 1 else f x y
  else
    fun x y => if x = b ∧ y = a then f b a - 1 else f x y

lemma augEdge_spec {V : Type*} [Fintype V] [DecidableEq V]
    (cap f : V → V → Nat) (hf : ∀ x y, f x y ≤ cap x y)
    (a b : V) (hab : a ≠ b) (hres : f a b < cap a b ∨ 0 < f b a) :
    (∀ x y, augEdge cap f a b x y ≤ cap x y) ∧
    (∀ x y, x ≠ a → y ≠ a → augEdge cap f a b x y = f x y) ∧
    (∀ u : V, netOut (augEdge cap f a b) u =
      netOut f u + (if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
  by_cases hlt : f a b < cap a b
  · refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [augEdge, if_pos hlt]
      split_ifs with hxy
      · rcases hxy with ⟨rfl, rfl⟩; omega
      · exact hf x y
    · intro x y hxa _
      simp only [augEdge, if_pos hlt]
      rw [if_neg (fun h => hxa h.1)]
    · intro u
      simp only [netOut, augEdge, if_pos hlt]
      have hterm : ∀ v : V,
          (((if u = a ∧ v = b then f a b + 1 else f u v : Nat) : Int) -
           ((if v = a ∧ u = b then f a b + 1 else f v u : Nat) : Int)) =
          ((f u v : Int) - (f v u : Int)) +
            (if u = a ∧ v = b then (1 : Int) else 0) -
            (if v = a ∧ u = b then (1 : Int) else 0) := by
        intro v
        by_cases h1 : u = a ∧ v = b <;> by_cases h2 : v = a ∧ u = b
        · exact False.elim (hab (h1.1.symm.trans h2.2))
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, h1.1, h1.2]; push_cast; ring
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, h2.1, h2.2]; push_cast; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ v : V, (if u = a ∧ v = b then (1 : Int) else 0) = if u = a then 1 else 0 := by
        by_cases hua : u = a
        · subst hua; simp
        · simp [hua]
      have hs2 : ∑ v : V, (if v = a ∧ u = b then (1 : Int) else 0) = if u = b then 1 else 0 := by
        by_cases hub : u = b
        · subst hub; simp
        · simp [hub]
      rw [hs1, hs2]
  · have hpos : 0 < f b a := hres.resolve_left hlt
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [augEdge, if_neg hlt]
      split_ifs with hxy
      · rcases hxy with ⟨hx, hy⟩; rw [hx, hy]; have := hf b a; omega
      · exact hf x y
    · intro x y _ hya
      simp only [augEdge, if_neg hlt]
      rw [if_neg (fun h => hya h.2)]
    · intro u
      simp only [netOut, augEdge, if_neg hlt]
      have hterm : ∀ v : V,
          (((if u = b ∧ v = a then f b a - 1 else f u v : Nat) : Int) -
           ((if v = b ∧ u = a then f b a - 1 else f v u : Nat) : Int)) =
          ((f u v : Int) - (f v u : Int)) +
            (if v = b ∧ u = a then (1 : Int) else 0) -
            (if u = b ∧ v = a then (1 : Int) else 0) := by
        intro v
        by_cases h1 : u = b ∧ v = a <;> by_cases h2 : v = b ∧ u = a
        · exact False.elim (hab (h1.2.symm.trans h2.1))
        · rw [if_pos h1, if_neg h2, if_neg h2, if_pos h1, h1.1, h1.2, Nat.cast_sub (by omega : 1 ≤ f b a), Nat.cast_one]; ring
        · rw [if_neg h1, if_pos h2, if_pos h2, if_neg h1, h2.1, h2.2, Nat.cast_sub (by omega : 1 ≤ f b a), Nat.cast_one]; ring
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ v : V, (if v = b ∧ u = a then (1 : Int) else 0) = if u = a then 1 else 0 := by
        by_cases hua : u = a
        · subst hua; simp
        · simp [hua]
      have hs2 : ∑ v : V, (if u = b ∧ v = a then (1 : Int) else 0) = if u = b then 1 else 0 := by
        by_cases hub : u = b
        · subst hub; simp
        · simp [hub]
      rw [hs1, hs2]

lemma augPath_exists {V : Type*} [Fintype V] [DecidableEq V] (cap : V → V → Nat) :
    ∀ (L : List V) (hL : L ≠ []) (f : V → V → Nat),
      (∀ x y, f x y ≤ cap x y) → L.Nodup →
      IsPath (fun u v => f u v < cap u v ∨ 0 < f v u) L →
      ∃ f' : V → V → Nat,
        (∀ x y, f' x y ≤ cap x y) ∧
        ∀ u : V, netOut f' u = netOut f u +
          (if u = L.head hL then 1 else 0) - (if u = L.getLast hL then 1 else 0) := by
  intro L
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | cons a rest ih =>
    intro _ f hf hnd hpath
    cases rest with
    | nil =>
      refine ⟨f, hf, ?_⟩
      intro u
      simp only [List.head_cons, List.getLast_singleton]
      by_cases hu : u = a <;> simp only [hu, ↓reduceIte] <;> ring
    | cons b tl =>
      have ha_not : a ∉ b :: tl := (List.nodup_cons.mp hnd).1
      have hnd_rest : (b :: tl).Nodup := (List.nodup_cons.mp hnd).2
      have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self ..)
      have hres_ab : f a b < cap a b ∨ 0 < f b a := hpath.1
      let f1 := augEdge cap f a b
      obtain ⟨hf1, hagree1, hnet1⟩ := augEdge_spec cap f hf a b hab hres_ab
      have hpath1 : IsPath (fun u v => f1 u v < cap u v ∨ 0 < f1 v u) (b :: tl) := by
        have haux : ∀ (xs : List V), (∀ x ∈ xs, x ≠ a) →
            IsPath (fun u v => f u v < cap u v ∨ 0 < f v u) xs →
            IsPath (fun u v => f1 u v < cap u v ∨ 0 < f1 v u) xs := by
          intro xs
          induction xs with
          | nil => intro _ _; trivial
          | cons c cs ihc =>
            intro hno hp
            cases cs with
            | nil => trivial
            | cons d ds =>
              have hc : c ≠ a := hno c (List.mem_cons_self ..)
              have hd : d ≠ a := hno d (List.mem_cons_of_mem c (List.mem_cons_self ..))
              refine ⟨?_, ihc (fun x hx => hno x (List.mem_cons_of_mem c hx)) hp.2⟩
              dsimp only [f1]
              rw [hagree1 c d hc hd, hagree1 d c hd hc]
              exact hp.1
        exact haux (b :: tl) (fun x hx hxa => ha_not (hxa ▸ hx)) hpath.2
      have hne_btl : b :: tl ≠ [] := by simp
      obtain ⟨f', hf', hnet'⟩ := ih hne_btl f1 hf1 hnd_rest hpath1
      refine ⟨f', hf', ?_⟩
      intro u
      have hlast_eq : (a :: b :: tl).getLast (by simp) = (b :: tl).getLast hne_btl :=
        List.getLast_cons hne_btl
      rw [hnet' u, hnet1 u, hlast_eq]
      simp only [List.head_cons]
      by_cases h1 : u = a <;> by_cases h2 : u = b <;> by_cases h3 : u = (b :: tl).getLast hne_btl <;>
        simp only [h1, h2, h3, ↓reduceIte] <;> ring

lemma exists_int_flow_of_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → Nat) (dem : V → Int)
    (hsum0 : ∑ v : V, dem v = 0)
    (hcut : ∀ S : Finset V,
      ∑ v ∈ S, dem v ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (cap u v : Int)) :
    ∃ f : V → V → Nat,
      (∀ u v, f u v ≤ cap u v) ∧
      ∀ u : V, netOut f u = dem u := by
  let sCap : V → Nat := fun v => (dem v).toNat
  let tCap : V → Nat := fun v => (-dem v).toNat
  have hst_diff : ∀ v : V, (sCap v : Int) - (tCap v : Int) = dem v := by
    intro v
    dsimp only [sCap, tCap]
    omega
  have hsum_st : ∑ v : V, sCap v = ∑ v : V, tCap v := by
    have h1 : (∑ v : V, (sCap v : Int)) - (∑ v : V, (tCap v : Int)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hst_diff]
      exact hsum0
    have h2 : ((∑ v : V, sCap v : Nat) : Int) = ((∑ v : V, tCap v : Nat) : Int) := by
      simp only [Nat.cast_sum]
      linarith
    exact_mod_cast h2
  let Tot := ∑ v : V, sCap v
  let Valid := fun (fs ft : V → Nat) (f : V → V → Nat) =>
    (∀ v, fs v ≤ sCap v) ∧ (∀ v, ft v ≤ tCap v) ∧ (∀ u v, f u v ≤ cap u v) ∧
    (∀ u, netOut f u = (fs u : Int) - (ft u : Int))
  have hstep : ∀ (fs ft : V → Nat) (f : V → V → Nat), Valid fs ft f →
      ∑ v : V, fs v < Tot →
      ∃ fs' ft' f', Valid fs' ft' f' ∧ ∑ v : V, fs' v = ∑ v : V, fs v + 1 := by
    intro fs ft f ⟨hfs, hft, hf, hcons⟩ hlt_tot
    let R0 : Finset V := Finset.univ.filter (fun v => fs v < sCap v)
    let resRel : V → V → Prop := fun u v => f u v < cap u v ∨ 0 < f v u
    let R : Finset V := reachIter resRel R0 (Fintype.card V)
    by_cases hex_t : ∃ t0 ∈ R, ft t0 < tCap t0
    · obtain ⟨t0, ht0R, ht0_lt⟩ := hex_t
      obtain ⟨L, hne, hnd, hpath, hhd, hlast, _⟩ := reachIter_exists_path resRel R0 (Fintype.card V) t0 ht0R
      obtain ⟨f', hf', hnet'⟩ := augPath_exists cap L hne f hf hnd hpath
      let s0 := L.head hne
      have hs0_lt : fs s0 < sCap s0 := (Finset.mem_filter.mp (hhd hne)).2
      have ht0_eq : L.getLast hne = t0 := hlast hne
      let fs' : V → Nat := fun v => if v = s0 then fs s0 + 1 else fs v
      let ft' : V → Nat := fun v => if v = t0 then ft t0 + 1 else ft v
      refine ⟨fs', ft', f', ⟨?_, ?_, hf', ?_⟩, ?_⟩
      · intro v; dsimp only [fs']; split_ifs with hv
        · subst hv; omega
        · exact hfs v
      · intro v; dsimp only [ft']; split_ifs with hv
        · subst hv; omega
        · exact hft v
      · intro u
        rw [hnet' u, hcons u, ht0_eq]
        have hfs' : (fs' u : Int) = (fs u : Int) + if u = L.head hne then 1 else 0 := by
          dsimp only [fs', s0]; split_ifs with h
          · subst h; push_cast; ring
          · ring
        have hft' : (ft' u : Int) = (ft u : Int) + if u = t0 then 1 else 0 := by
          dsimp only [ft']; split_ifs with h
          · subst h; push_cast; ring
          · ring
        rw [hfs', hft']; ring
      · have hsum_eq : ∑ v : V, fs' v = ∑ v : V, (fs v + if v = s0 then 1 else 0) := by
          apply Finset.sum_congr rfl; intro v _
          dsimp only [fs']; split_ifs with hv
          · subst hv; rfl
          · omega
        rw [hsum_eq, Finset.sum_add_distrib]
        simp
    · push Not at hex_t
      have hft_R : ∀ u ∈ R, ft u = tCap u := fun u hu => le_antisymm (hft u) (hex_t u hu)
      have hfs_Rc : ∀ u ∈ Rᶜ, fs u = sCap u := by
        intro u hu
        have hu_notR : u ∉ R := Finset.mem_compl.mp hu
        have hu_notR0 : u ∉ R0 := by
          intro h0
          have hsub : ∀ n, R0 ⊆ reachIter resRel R0 n := by
            intro n; induction n with
            | zero => exact Finset.Subset.refl _
            | succ n ih => exact Finset.Subset.trans ih (reachIter_mono resRel R0 n)
          exact hu_notR (hsub (Fintype.card V) h0)
        have hge : sCap u ≤ fs u := by
          simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu_notR0
          exact hu_notR0
        exact le_antisymm (hfs u) hge
      have hedge_R : ∀ u ∈ R, ∀ v ∈ Rᶜ, f u v = cap u v ∧ f v u = 0 := by
        intro u hu v hv
        have hv_notR : v ∉ R := Finset.mem_compl.mp hv
        have hnot_res : ¬ resRel u v := fun h => hv_notR (reachIter_closed_at_card resRel R0 u hu v h)
        simp only [resRel, not_or, not_lt] at hnot_res
        exact ⟨le_antisymm (hf u v) hnot_res.1, Nat.eq_zero_of_le_zero hnot_res.2⟩
      have hsum_R_lt : ∑ u ∈ R, fs u < ∑ u ∈ R, sCap u := by
        have h1 : ∑ u ∈ R, fs u + ∑ u ∈ Rᶜ, fs u = ∑ u : V, fs u := Finset.sum_add_sum_compl R fs
        have h2 : ∑ u ∈ R, sCap u + ∑ u ∈ Rᶜ, sCap u = ∑ u : V, sCap u := Finset.sum_add_sum_compl R sCap
        have h3 : ∑ u ∈ Rᶜ, fs u = ∑ u ∈ Rᶜ, sCap u := Finset.sum_congr rfl hfs_Rc
        dsimp only [Tot] at hlt_tot
        omega
      have hnet_R : ∑ u ∈ R, netOut f u = ∑ u ∈ R, ∑ v ∈ Rᶜ, (cap u v : Int) := by
        have hsplit : ∀ u ∈ R, netOut f u =
            (∑ v ∈ R, ((f u v : Int) - (f v u : Int))) +
            (∑ v ∈ Rᶜ, ((f u v : Int) - (f v u : Int))) := fun u _ =>
          (Finset.sum_add_sum_compl R (fun v => (f u v : Int) - (f v u : Int))).symm
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        have hcancel : ∑ u ∈ R, ∑ v ∈ R, ((f u v : Int) - (f v u : Int)) = 0 := by
          simp_rw [Finset.sum_sub_distrib]
          have hswap : ∑ u ∈ R, ∑ v ∈ R, (f v u : Int) = ∑ u ∈ R, ∑ v ∈ R, (f u v : Int) := Finset.sum_comm
          rw [hswap, sub_self]
        rw [hcancel, zero_add]
        apply Finset.sum_congr rfl; intro u hu
        apply Finset.sum_congr rfl; intro v hv
        obtain ⟨h1, h2⟩ := hedge_R u hu v hv
        rw [h1, h2]; simp
      have hdem_R : ∑ u ∈ R, dem u > ∑ u ∈ R, ∑ v ∈ Rᶜ, (cap u v : Int) := by
        have h1 : ∑ u ∈ R, netOut f u = (∑ u ∈ R, (fs u : Int)) - (∑ u ∈ R, (ft u : Int)) := by
          simp_rw [hcons, Finset.sum_sub_distrib]
        have h2 : ∑ u ∈ R, dem u = (∑ u ∈ R, (sCap u : Int)) - (∑ u ∈ R, (tCap u : Int)) := by
          simp_rw [← hst_diff, Finset.sum_sub_distrib]
        have h3 : ∑ u ∈ R, (ft u : Int) = ∑ u ∈ R, (tCap u : Int) := by
          apply Finset.sum_congr rfl; intro u hu; rw [hft_R u hu]
        have h4 : (∑ u ∈ R, (fs u : Int)) < (∑ u ∈ R, (sCap u : Int)) := by
          have : ((∑ u ∈ R, fs u : Nat) : Int) < ((∑ u ∈ R, sCap u : Nat) : Int) := by exact_mod_cast hsum_R_lt
          simpa only [Nat.cast_sum] using this
        linarith
      have hbd := hcut R
      linarith
  have hreach_val : ∀ k ≤ Tot, ∃ fs ft f, Valid fs ft f ∧ ∑ v : V, fs v = k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · intro _; exact Nat.zero_le _
      · intro _; exact Nat.zero_le _
      · intro _ _; exact Nat.zero_le _
      · intro _; simp [netOut]
    | succ k ih =>
      intro hk
      obtain ⟨fs, ft, f, hv, hval⟩ := ih (by omega)
      obtain ⟨fs', ft', f', hv', hval'⟩ := hstep fs ft f hv (by omega)
      exact ⟨fs', ft', f', hv', by omega⟩
  obtain ⟨fs, ft, f, ⟨hfs, hft, hf, hcons⟩, hval⟩ := hreach_val Tot (le_refl Tot)
  have hfs_eq : ∀ v : V, fs v = sCap v := by
    intro v
    by_contra hne
    have hlt : fs v < sCap v := lt_of_le_of_ne (hfs v) hne
    have hsum_lt : ∑ u : V, fs u < ∑ u : V, sCap u :=
      Finset.sum_lt_sum (fun u _ => hfs u) ⟨v, Finset.mem_univ v, hlt⟩
    dsimp only [Tot] at hval
    omega
  have hnet_zero : ∑ u : V, netOut f u = 0 := by
    simp only [netOut, Finset.sum_sub_distrib]
    have hswap : ∑ u : V, ∑ v : V, (f v u : Int) = ∑ u : V, ∑ v : V, (f u v : Int) := Finset.sum_comm
    rw [hswap, sub_self]
  have hft_sum : ∑ v : V, ft v = ∑ v : V, tCap v := by
    have h1 : (∑ v : V, (fs v : Int)) - (∑ v : V, (ft v : Int)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← hcons]
      exact hnet_zero
    have h2 : ((∑ v : V, fs v : Nat) : Int) = ((∑ v : V, ft v : Nat) : Int) := by
      simp only [Nat.cast_sum]; linarith
    have h3 : ∑ v : V, fs v = ∑ v : V, ft v := by exact_mod_cast h2
    rw [← hsum_st, ← h3]; exact hval
  have hft_eq : ∀ v : V, ft v = tCap v := by
    intro v
    by_contra hne
    have hlt : ft v < tCap v := lt_of_le_of_ne (hft v) hne
    have hsum_lt : ∑ u : V, ft u < ∑ u : V, tCap u :=
      Finset.sum_lt_sum (fun u _ => hft u) ⟨v, Finset.mem_univ v, hlt⟩
    omega
  refine ⟨f, hf, ?_⟩
  intro u
  rw [hcons u, hfs_eq u, hft_eq u, hst_diff u]

def step3 (a c : Fin 3) : Int :=
  if (a.val + 1) % 3 = c.val then 1 else -1

lemma step3_bounds (a c : Fin 3) : -1 ≤ step3 a c ∧ step3 a c ≤ 1 := by
  simp only [step3]; split_ifs <;> omega

lemma aroundSq_legal_zero (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hdc : d ≠ c) (had : a ≠ d) :
    step3 a b + step3 b c - step3 d c - step3 a d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [step3]

lemma mod3_step3 (x y d : Int) (hd : d = 1 ∨ d = -1) (hmod : (y - x - d) % 3 = 0) :
    let a : Fin 3 := ⟨(x % 3).toNat, by have := Int.emod_nonneg x (by omega : (3 : Int) ≠ 0); have := Int.emod_lt_of_pos x (by omega : (0 : Int) < 3); omega⟩
    let c : Fin 3 := ⟨(y % 3).toNat, by have := Int.emod_nonneg y (by omega : (3 : Int) ≠ 0); have := Int.emod_lt_of_pos y (by omega : (0 : Int) < 3); omega⟩
    a ≠ c ∧ step3 a c = d := by
  intro a c
  have hx0 := Int.emod_nonneg x (by omega : (3 : Int) ≠ 0)
  have hx3 := Int.emod_lt_of_pos x (by omega : (0 : Int) < 3)
  have hy0 := Int.emod_nonneg y (by omega : (3 : Int) ≠ 0)
  have hy3 := Int.emod_lt_of_pos y (by omega : (0 : Int) < 3)
  have h1 : (y % 3 - x % 3 - d) % 3 = 0 := by omega
  have ha_val : (a.val : Int) = x % 3 := by dsimp only [a]; omega
  have hc_val : (c.val : Int) = y % 3 := by dsimp only [c]; omega
  have hne : a ≠ c := by
    intro heq
    have hv : a.val = c.val := congrArg Fin.val heq
    omega
  refine ⟨hne, ?_⟩
  simp only [step3]
  rcases hd with rfl | rfl
  · have hstep : (a.val + 1) % 3 = c.val := by omega
    rw [if_pos hstep]
  · have hstep : (a.val + 1) % 3 ≠ c.val := by omega
    rw [if_neg hstep]

def curlSq (u v : Nat → Nat → Int) (x y : Nat) : Int :=
  u x y + v (x + 1) y - u x (y + 1) - v x y

lemma stokes_rect (u v : Nat → Nat → Int) (x y W H : Nat) :
    (∑ i ∈ Finset.range W, u (x + i) y) + (∑ j ∈ Finset.range H, v (x + W) (y + j)) -
    (∑ i ∈ Finset.range W, u (x + i) (y + H)) - (∑ j ∈ Finset.range H, v x (y + j)) =
    ∑ dx ∈ Finset.range W, ∑ dy ∈ Finset.range H, curlSq u v (x + dx) (y + dy) := by
  have htele_y : ∀ (g : Nat → Int) (n : Nat),
      ∑ k ∈ Finset.range n, (g k - g (k + 1)) = g 0 - g n := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have htele_x : ∀ (g : Nat → Int) (n : Nat),
      ∑ k ∈ Finset.range n, (g (k + 1) - g k) = g n - g 0 := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsplit : ∀ dx dy : Nat,
      curlSq u v (x + dx) (y + dy) =
        (u (x + dx) (y + dy) - u (x + dx) (y + (dy + 1))) +
        (v (x + (dx + 1)) (y + dy) - v (x + dx) (y + dy)) := by
    intro dx dy; simp only [curlSq, Nat.add_assoc]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hU : ∑ dx ∈ Finset.range W, ∑ dy ∈ Finset.range H,
      (u (x + dx) (y + dy) - u (x + dx) (y + (dy + 1))) =
      (∑ i ∈ Finset.range W, u (x + i) y) - (∑ i ∈ Finset.range W, u (x + i) (y + H)) := by
    have hinner : ∀ dx : Nat,
        ∑ dy ∈ Finset.range H, (u (x + dx) (y + dy) - u (x + dx) (y + (dy + 1))) =
          u (x + dx) y - u (x + dx) (y + H) := fun dx => by
      simpa using htele_y (fun k => u (x + dx) (y + k)) H
    simp_rw [hinner, Finset.sum_sub_distrib]
  have hV : ∑ dx ∈ Finset.range W, ∑ dy ∈ Finset.range H,
      (v (x + (dx + 1)) (y + dy) - v (x + dx) (y + dy)) =
      (∑ j ∈ Finset.range H, v (x + W) (y + j)) - (∑ j ∈ Finset.range H, v x (y + j)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ dy : Nat,
        ∑ dx ∈ Finset.range W, (v (x + (dx + 1)) (y + dy) - v (x + dx) (y + dy)) =
          v (x + W) (y + dy) - v x (y + dy) := fun dy => by
      simpa using htele_x (fun k => v (x + k) (y + dy)) W
    simp_rw [hinner, Finset.sum_sub_distrib]
  rw [hU, hV]; ring

lemma mod_succ_le_of_lt {x p b : Nat} (hb : b < p) (hx : x % p < b) :
    (x + 1) % p ≤ b := by
  have h1 : (x + 1) % p = (x % p + 1) % p := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

lemma nonHoleSq_corners_mesh {b l X Y : Nat} (hb : 0 < b) (hl : 2 ≤ l)
    (hnot : ¬ (b ≤ X % (b + l) ∧ b ≤ Y % (b + l))) :
    let p := b + l
    let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
    mesh X Y ∧ mesh (X + 1) Y ∧ mesh X (Y + 1) ∧ mesh (X + 1) (Y + 1) := by
  intro p mesh
  have hbp : b < p := by dsimp only [p]; omega
  by_cases hx : X % p < b
  · have hx1 : (X + 1) % p ≤ b := mod_succ_le_of_lt hbp hx
    exact ⟨Or.inl (le_of_lt hx), Or.inl hx1, Or.inl (le_of_lt hx), Or.inl hx1⟩
  · have hy : Y % p < b := by dsimp only [p] at hx ⊢; omega
    have hy1 : (Y + 1) % p ≤ b := mod_succ_le_of_lt hbp hy
    exact ⟨Or.inr (le_of_lt hy), Or.inr (le_of_lt hy), Or.inr hy1, Or.inr hy1⟩

lemma realize_imp_fits {s b l : Nat} (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (q : Fin s × Fin s → Nat)
    (f : Nat → Nat → Fin 3)
    (hleg : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
      (x < s * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
      (y < s * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1)))
    (haround : ∀ a : Fin s × Fin s,
      (∑ i ∈ Finset.range l, step3 (f (a.1.val * (b + l) + b + i) (a.2.val * (b + l) + b))
        (f (a.1.val * (b + l) + b + i + 1) (a.2.val * (b + l) + b))) +
      (∑ j ∈ Finset.range l, step3 (f (a.1.val * (b + l) + b + l) (a.2.val * (b + l) + b + j))
        (f (a.1.val * (b + l) + b + l) (a.2.val * (b + l) + b + j + 1))) -
      (∑ i ∈ Finset.range l, step3 (f (a.1.val * (b + l) + b + i) (a.2.val * (b + l) + b + l))
        (f (a.1.val * (b + l) + b + i + 1) (a.2.val * (b + l) + b + l))) -
      (∑ j ∈ Finset.range l, step3 (f (a.1.val * (b + l) + b) (a.2.val * (b + l) + b + j))
        (f (a.1.val * (b + l) + b) (a.2.val * (b + l) + b + j + 1))) = 6 * (q a : Int)) :
    ∀ x y i j : Nat, 0 < i → 0 < j → x + i ≤ s → y + j ≤ s →
      6 * (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then q a else 0)
        ≤ 2 * ((i - 1) * (b + l) + l + (j - 1) * (b + l) + l) := by
  intro x y i j hi hj hxi hyj
  let p := b + l
  let D := s * p + b
  let W := (i - 1) * p + l
  let H := (j - 1) * p + l
  let u : Nat → Nat → Int := fun X Y => step3 (f X Y) (f (X + 1) Y)
  let v : Nat → Nat → Int := fun X Y => step3 (f X Y) (f X (Y + 1))
  have hst := stokes_rect u v (x * p + b) (y * p + b) W H
  have hW_eq : x * p + b + W = (x + i) * p := by
    have : (i - 1) * p + p = i * p := by
      have hi1 : i = (i - 1) + 1 := by omega
      conv_rhs => rw [hi1]
      ring
    dsimp only [W, p] at this ⊢; linarith
  have hH_eq : y * p + b + H = (y + j) * p := by
    have : (j - 1) * p + p = j * p := by
      have hj1 : j = (j - 1) + 1 := by omega
      conv_rhs => rw [hj1]
      ring
    dsimp only [H, p] at this ⊢; linarith
  have hWD : x * p + b + W ≤ D := by
    rw [hW_eq]
    have : (x + i) * p ≤ s * p := Nat.mul_le_mul_right p hxi
    dsimp only [D]; omega
  have hHD : y * p + b + H ≤ D := by
    rw [hH_eq]
    have : (y + j) * p ≤ s * p := Nat.mul_le_mul_right p hyj
    dsimp only [D]; omega
  have hbound_lhs :
      (∑ dx ∈ Finset.range W, u (x * p + b + dx) (y * p + b)) +
      (∑ dy ∈ Finset.range H, v (x * p + b + W) (y * p + b + dy)) -
      (∑ dx ∈ Finset.range W, u (x * p + b + dx) (y * p + b + H)) -
      (∑ dy ∈ Finset.range H, v (x * p + b) (y * p + b + dy)) ≤ 2 * ((W : Int) + (H : Int)) := by
    have h1 : ∑ dx ∈ Finset.range W, u (x * p + b + dx) (y * p + b) ≤ (W : Int) := by
      calc ∑ dx ∈ Finset.range W, u (x * p + b + dx) (y * p + b)
          ≤ ∑ _ ∈ Finset.range W, (1 : Int) := Finset.sum_le_sum (fun _ _ => (step3_bounds _ _).2)
        _ = (W : Int) := by simp
    have h2 : ∑ dy ∈ Finset.range H, v (x * p + b + W) (y * p + b + dy) ≤ (H : Int) := by
      calc ∑ dy ∈ Finset.range H, v (x * p + b + W) (y * p + b + dy)
          ≤ ∑ _ ∈ Finset.range H, (1 : Int) := Finset.sum_le_sum (fun _ _ => (step3_bounds _ _).2)
        _ = (H : Int) := by simp
    have h3 : -(W : Int) ≤ ∑ dx ∈ Finset.range W, u (x * p + b + dx) (y * p + b + H) := by
      calc -(W : Int) = ∑ _ ∈ Finset.range W, (-1 : Int) := by simp
        _ ≤ ∑ dx ∈ Finset.range W, u (x * p + b + dx) (y * p + b + H) :=
          Finset.sum_le_sum (fun _ _ => (step3_bounds _ _).1)
    have h4 : -(H : Int) ≤ ∑ dy ∈ Finset.range H, v (x * p + b) (y * p + b + dy) := by
      calc -(H : Int) = ∑ _ ∈ Finset.range H, (-1 : Int) := by simp
        _ ≤ ∑ dy ∈ Finset.range H, v (x * p + b) (y * p + b + dy) :=
          Finset.sum_le_sum (fun _ _ => (step3_bounds _ _).1)
    linarith
  let Rect := (Finset.range W) ×ˢ (Finset.range H)
  let Rholes : Finset (Fin s × Fin s) :=
    Finset.univ.filter (fun a => x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j)
  let holeBox : Fin s × Fin s → Finset (Nat × Nat) := fun a =>
    ((Finset.range l).image (fun r => (a.1.val - x) * p + r)) ×ˢ
    ((Finset.range l).image (fun r => (a.2.val - y) * p + r))
  have hsum_hole : ∀ a ∈ Rholes,
      ∑ d ∈ holeBox a, curlSq u v (x * p + b + d.1) (y * p + b + d.2) = 6 * (q a : Int) := by
    intro a ha
    simp only [Rholes, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    dsimp only [holeBox]
    rw [Finset.sum_product]
    rw [Finset.sum_image (fun r1 _ r2 _ heq => by omega)]
    have hinner : ∀ rx ∈ Finset.range l,
        ∑ dy ∈ (Finset.range l).image (fun r => (a.2.val - y) * p + r),
          curlSq u v (x * p + b + ((a.1.val - x) * p + rx)) (y * p + b + dy) =
        ∑ ry ∈ Finset.range l,
          curlSq u v (a.1.val * p + b + rx) (a.2.val * p + b + ry) := by
      intro rx _
      rw [Finset.sum_image (fun r1 _ r2 _ heq => by omega)]
      apply Finset.sum_congr rfl; intro ry _
      have hx_eq : x * p + b + ((a.1.val - x) * p + rx) = a.1.val * p + b + rx := by
        have : x * p + (a.1.val - x) * p = a.1.val * p := by
          rw [← Nat.add_mul, Nat.add_sub_of_le ha.1]
        omega
      have hy_eq : y * p + b + ((a.2.val - y) * p + ry) = a.2.val * p + b + ry := by
        have : y * p + (a.2.val - y) * p = a.2.val * p := by
          rw [← Nat.add_mul, Nat.add_sub_of_le ha.2.2.1]
        omega
      rw [hx_eq, hy_eq]
    rw [Finset.sum_congr rfl hinner, ← stokes_rect u v (a.1.val * p + b) (a.2.val * p + b) l l]
    exact haround a
  have hsub_box : Rholes.biUnion holeBox ⊆ Rect := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨a, ha, hda⟩
    simp only [Rholes, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [holeBox, Finset.mem_product, Finset.mem_image, Finset.mem_range] at hda
    rcases hda with ⟨⟨rx, hrx, hd1⟩, ⟨ry, hry, hd2⟩⟩
    simp only [Rect, Finset.mem_product, Finset.mem_range]
    have h1 : a.1.val - x ≤ i - 1 := by omega
    have h2 : a.2.val - y ≤ j - 1 := by omega
    have hm1 : (a.1.val - x) * p ≤ (i - 1) * p := Nat.mul_le_mul_right p h1
    have hm2 : (a.2.val - y) * p ≤ (j - 1) * p := Nat.mul_le_mul_right p h2
    dsimp only [W, H]; omega
  have hdisj_box : Set.PairwiseDisjoint (Rholes : Set (Fin s × Fin s)) holeBox := by
    intro a1 ha1 a2 ha2 hne
    simp only [Finset.mem_coe, Rholes, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    change Disjoint (holeBox a1) (holeBox a2)
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [holeBox, Finset.mem_product, Finset.mem_image, Finset.mem_range] at hd1 hd2
    rcases hd1 with ⟨⟨rx1, hrx1, heq1x⟩, ⟨ry1, hry1, heq1y⟩⟩
    rcases hd2 with ⟨⟨rx2, hrx2, heq2x⟩, ⟨ry2, hry2, heq2y⟩⟩
    have hp_pos : 0 < p := by dsimp only [p]; omega
    have hx_eq : (a1.1.val - x) * p + rx1 = (a2.1.val - x) * p + rx2 := heq1x.trans heq2x.symm
    have hy_eq : (a1.2.val - y) * p + ry1 = (a2.2.val - y) * p + ry2 := heq1y.trans heq2y.symm
    have hq1 : a1.1.val - x = a2.1.val - x := by
      have d1 : ((a1.1.val - x) * p + rx1) / p = a1.1.val - x := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by dsimp only [p]; omega), add_zero]
      have d2 : ((a2.1.val - x) * p + rx2) / p = a2.1.val - x := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by dsimp only [p]; omega), add_zero]
      rw [hx_eq] at d1; omega
    have hq2 : a1.2.val - y = a2.2.val - y := by
      have d1 : ((a1.2.val - y) * p + ry1) / p = a1.2.val - y := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by dsimp only [p]; omega), add_zero]
      have d2 : ((a2.2.val - y) * p + ry2) / p = a2.2.val - y := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by dsimp only [p]; omega), add_zero]
      rw [hy_eq] at d1; omega
    apply hne
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hzero_out : ∀ d ∈ Rect, d ∉ Rholes.biUnion holeBox →
      curlSq u v (x * p + b + d.1) (y * p + b + d.2) = 0 := by
    intro d hd hnot
    simp only [Rect, Finset.mem_product, Finset.mem_range] at hd
    set X := x * p + b + d.1
    set Y := y * p + b + d.2
    have hX_lt : X < D := by omega
    have hY_lt : Y < D := by omega
    have hnot_hole : ¬ (b ≤ X % p ∧ b ≤ Y % p) := by
      rintro ⟨hXb, hYb⟩
      have hp_pos : 0 < p := by dsimp only [p]; omega
      have hX_div_ge : x ≤ X / p := by
        rw [Nat.le_div_iff_mul_le hp_pos]; dsimp only [X]; omega
      have hX_div_lt : X / p < x + i := by
        rw [Nat.div_lt_iff_lt_mul hp_pos]; omega
      have hY_div_ge : y ≤ Y / p := by
        rw [Nat.le_div_iff_mul_le hp_pos]; dsimp only [Y]; omega
      have hY_div_lt : Y / p < y + j := by
        rw [Nat.div_lt_iff_lt_mul hp_pos]; omega
      let a : Fin s × Fin s := (⟨X / p, by omega⟩, ⟨Y / p, by omega⟩)
      have ha_in : a ∈ Rholes := by
        simp only [Rholes, Finset.mem_filter, Finset.mem_univ, true_and, a]
        exact ⟨hX_div_ge, hX_div_lt, hY_div_ge, hY_div_lt⟩
      have hrx_lt : X % p - b < l := by have := Nat.mod_lt X hp_pos; dsimp only [p] at *; omega
      have hry_lt : Y % p - b < l := by have := Nat.mod_lt Y hp_pos; dsimp only [p] at *; omega
      have hd1_eq : (a.1.val - x) * p + (X % p - b) = d.1 := by
        have hdm : X / p * p + X % p = X := by rw [Nat.mul_comm]; exact Nat.div_add_mod X p
        have hmul : (X / p - x) * p + x * p = X / p * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hX_div_ge]
        have hXdef : X = x * p + b + d.1 := rfl
        dsimp only [a]
        omega
      have hd2_eq : (a.2.val - y) * p + (Y % p - b) = d.2 := by
        have hdm : Y / p * p + Y % p = Y := by rw [Nat.mul_comm]; exact Nat.div_add_mod Y p
        have hmul : (Y / p - y) * p + y * p = Y / p * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hY_div_ge]
        have hYdef : Y = y * p + b + d.2 := rfl
        dsimp only [a]
        omega
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨a, ha_in, Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨X % p - b, Finset.mem_range.mpr hrx_lt, hd1_eq⟩,
         Finset.mem_image.mpr ⟨Y % p - b, Finset.mem_range.mpr hry_lt, hd2_eq⟩⟩⟩
    obtain ⟨hm00, hm10, hm01, hm11⟩ := nonHoleSq_corners_mesh hb hl hnot_hole
    have hX_lt' : X < s * (b + l) + b := hX_lt
    have hY_lt' : Y < s * (b + l) + b := hY_lt
    have hab := (hleg X (by omega) Y (by omega) hm00).1 hX_lt' hm10
    have hbc := (hleg (X + 1) (by omega) Y (by omega) hm10).2 hY_lt' hm11
    have hdc := (hleg X (by omega) (Y + 1) (by omega) hm01).1 hX_lt' hm11
    have had := (hleg X (by omega) Y (by omega) hm00).2 hY_lt' hm01
    exact aroundSq_legal_zero (f X Y) (f (X + 1) Y) (f (X + 1) (Y + 1)) (f X (Y + 1)) hab hbc hdc had
  have hsum_eq : ∑ d ∈ Rect, curlSq u v (x * p + b + d.1) (y * p + b + d.2) =
      ∑ a ∈ Rholes, 6 * (q a : Int) := by
    rw [← Finset.sum_subset hsub_box hzero_out, Finset.sum_biUnion hdisj_box]
    exact Finset.sum_congr rfl hsum_hole
  have hst_prod : ∑ dx ∈ Finset.range W, ∑ dy ∈ Finset.range H, curlSq u v (x * p + b + dx) (y * p + b + dy) =
      ∑ d ∈ Rect, curlSq u v (x * p + b + d.1) (y * p + b + d.2) := by
    dsimp only [Rect]
    rw [Finset.sum_product]
  have hfinal_int : 6 * (∑ a ∈ Rholes, (q a : Int)) ≤ 2 * ((W : Int) + (H : Int)) := by
    rw [Finset.mul_sum, ← hsum_eq, ← hst_prod, ← hst]
    exact hbound_lhs
  have hsum_filt : (∑ a : Fin s × Fin s,
      if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then q a else 0) =
      ∑ a ∈ Rholes, q a := by
    rw [Finset.sum_filter]
  rw [hsum_filt]
  have hcast : ((6 * ∑ a ∈ Rholes, q a : Nat) : Int) ≤ ((2 * (W + H) : Nat) : Int) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_ofNat] using hfinal_int
  have hnat : 6 * ∑ a ∈ Rholes, q a ≤ 2 * (W + H) := by exact_mod_cast hcast
  dsimp only [W, H, p] at hnat ⊢
  omega

def adj4 {D : Nat} (q1 q2 : Fin D × Fin D) : Prop :=
  (q1.1.val = q2.1.val ∧ (q1.2.val + 1 = q2.2.val ∨ q2.2.val + 1 = q1.2.val)) ∨
  (q1.2.val = q2.2.val ∧ (q1.1.val + 1 = q2.1.val ∨ q2.1.val + 1 = q1.1.val))

lemma adj4_symm {D : Nat} {q1 q2 : Fin D × Fin D} (h : adj4 q1 q2) : adj4 q2 q1 := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

def exitBot {D : Nat} (S : Finset (Fin D × Fin D)) (q : Fin D × Fin D) : Prop :=
  ∀ h : 0 < q.2.val, (q.1, ⟨q.2.val - 1, by omega⟩) ∉ S

def exitTop {D : Nat} (S : Finset (Fin D × Fin D)) (q : Fin D × Fin D) : Prop :=
  ∀ h : q.2.val + 1 < D, (q.1, ⟨q.2.val + 1, h⟩) ∉ S

def exitLeft {D : Nat} (S : Finset (Fin D × Fin D)) (q : Fin D × Fin D) : Prop :=
  ∀ h : 0 < q.1.val, (⟨q.1.val - 1, by omega⟩, q.2) ∉ S

def exitRight {D : Nat} (S : Finset (Fin D × Fin D)) (q : Fin D × Fin D) : Prop :=
  ∀ h : q.1.val + 1 < D, (⟨q.1.val + 1, h⟩, q.2) ∉ S

noncomputable def perim {D : Nat} (S : Finset (Fin D × Fin D)) : Nat :=
  (S.filter (exitBot S)).card + (S.filter (exitTop S)).card +
  (S.filter (exitLeft S)).card + (S.filter (exitRight S)).card

lemma perim_union_no_adj {D : Nat} (C T : Finset (Fin D × Fin D))
    (hdisj : Disjoint C T) (hnoadj : ∀ c ∈ C, ∀ t ∈ T, ¬ adj4 c t) :
    perim (C ∪ T) = perim C + perim T := by
  have hsplit : ∀ (P1 P2 P12 : Fin D × Fin D → Prop),
      (∀ c ∈ C, P12 c ↔ P1 c) → (∀ t ∈ T, P12 t ↔ P2 t) →
      ((C ∪ T).filter P12).card = (C.filter P1).card + (T.filter P2).card := by
    intro P1 P2 P12 hC hT
    have heq : (C ∪ T).filter P12 = (C.filter P1) ∪ (T.filter P2) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hqC | hqT, hp⟩
        · exact Or.inl ⟨hqC, (hC q hqC).mp hp⟩
        · exact Or.inr ⟨hqT, (hT q hqT).mp hp⟩
      · rintro (⟨hqC, hp⟩ | ⟨hqT, hp⟩)
        · exact ⟨Or.inl hqC, (hC q hqC).mpr hp⟩
        · exact ⟨Or.inr hqT, (hT q hqT).mpr hp⟩
    rw [heq, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset P1 C) (Finset.filter_subset P2 T)
  have hB : ((C ∪ T).filter (exitBot (C ∪ T))).card = (C.filter (exitBot C)).card + (T.filter (exitBot T)).card := by
    apply hsplit
    · intro c hc
      constructor
      · intro h hy hmem; exact h hy (Finset.mem_union_left T hmem)
      · intro h hy hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact h hy hC
        · exact hnoadj c hc _ hT (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩)
    · intro t ht
      constructor
      · intro h hy hmem; exact h hy (Finset.mem_union_right C hmem)
      · intro h hy hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact hnoadj _ hC t ht (adj4_symm (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩))
        · exact h hy hT
  have hT_eq : ((C ∪ T).filter (exitTop (C ∪ T))).card = (C.filter (exitTop C)).card + (T.filter (exitTop T)).card := by
    apply hsplit
    · intro c hc
      constructor
      · intro h hy hmem; exact h hy (Finset.mem_union_left T hmem)
      · intro h hy hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact h hy hC
        · exact hnoadj c hc _ hT (Or.inl ⟨rfl, Or.inl rfl⟩)
    · intro t ht
      constructor
      · intro h hy hmem; exact h hy (Finset.mem_union_right C hmem)
      · intro h hy hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact hnoadj _ hC t ht (adj4_symm (Or.inl ⟨rfl, Or.inl rfl⟩))
        · exact h hy hT
  have hL : ((C ∪ T).filter (exitLeft (C ∪ T))).card = (C.filter (exitLeft C)).card + (T.filter (exitLeft T)).card := by
    apply hsplit
    · intro c hc
      constructor
      · intro h hx hmem; exact h hx (Finset.mem_union_left T hmem)
      · intro h hx hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact h hx hC
        · exact hnoadj c hc _ hT (Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩)
    · intro t ht
      constructor
      · intro h hx hmem; exact h hx (Finset.mem_union_right C hmem)
      · intro h hx hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact hnoadj _ hC t ht (adj4_symm (Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩))
        · exact h hx hT
  have hR : ((C ∪ T).filter (exitRight (C ∪ T))).card = (C.filter (exitRight C)).card + (T.filter (exitRight T)).card := by
    apply hsplit
    · intro c hc
      constructor
      · intro h hx hmem; exact h hx (Finset.mem_union_left T hmem)
      · intro h hx hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact h hx hC
        · exact hnoadj c hc _ hT (Or.inr ⟨rfl, Or.inl rfl⟩)
    · intro t ht
      constructor
      · intro h hx hmem; exact h hx (Finset.mem_union_right C hmem)
      · intro h hx hmem
        rcases Finset.mem_union.mp hmem with hC | hT
        · exact hnoadj _ hC t ht (adj4_symm (Or.inr ⟨rfl, Or.inl rfl⟩))
        · exact h hx hT
  dsimp only [perim]; omega

lemma perim_ge_two_proj {D : Nat} (C : Finset (Fin D × Fin D)) :
    2 * (C.image Prod.fst).card + 2 * (C.image Prod.snd).card ≤ perim C := by
  have hBot : (C.image Prod.fst).card ≤ (C.filter (exitBot C)).card := by
    have hsub : C.image Prod.fst ⊆ (C.filter (exitBot C)).image Prod.fst := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      let ys := (C.filter (fun p => p.1 = q.1)).image Prod.snd
      have hne : ys.Nonempty := ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩⟩
      let y0 := ys.min' hne
      have hy0_mem : y0 ∈ ys := Finset.min'_mem ys hne
      rcases Finset.mem_image.mp hy0_mem with ⟨p, hp, hpy⟩
      have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
      have hp1 : p.1 = q.1 := (Finset.mem_filter.mp hp).2
      have hbot : exitBot C p := by
        intro hpos hmem
        have hlt_in : (⟨p.2.val - 1, by omega⟩ : Fin D) ∈ ys :=
          Finset.mem_image.mpr ⟨(p.1, ⟨p.2.val - 1, by omega⟩), Finset.mem_filter.mpr ⟨hmem, hp1⟩, rfl⟩
        have hle := Finset.min'_le ys _ hlt_in
        have : y0.val ≤ p.2.val - 1 := hle
        rw [← hpy] at this; omega
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpC, hbot⟩, hp1⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hTop : (C.image Prod.fst).card ≤ (C.filter (exitTop C)).card := by
    have hsub : C.image Prod.fst ⊆ (C.filter (exitTop C)).image Prod.fst := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      let ys := (C.filter (fun p => p.1 = q.1)).image Prod.snd
      have hne : ys.Nonempty := ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩⟩
      let y1 := ys.max' hne
      have hy1_mem : y1 ∈ ys := Finset.max'_mem ys hne
      rcases Finset.mem_image.mp hy1_mem with ⟨p, hp, hpy⟩
      have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
      have hp1 : p.1 = q.1 := (Finset.mem_filter.mp hp).2
      have htop : exitTop C p := by
        intro hlt hmem
        have hgt_in : (⟨p.2.val + 1, hlt⟩ : Fin D) ∈ ys :=
          Finset.mem_image.mpr ⟨(p.1, ⟨p.2.val + 1, hlt⟩), Finset.mem_filter.mpr ⟨hmem, hp1⟩, rfl⟩
        have hle := Finset.le_max' ys _ hgt_in
        have : p.2.val + 1 ≤ y1.val := hle
        rw [← hpy] at this; omega
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpC, htop⟩, hp1⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hLeft : (C.image Prod.snd).card ≤ (C.filter (exitLeft C)).card := by
    have hsub : C.image Prod.snd ⊆ (C.filter (exitLeft C)).image Prod.snd := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      let xs := (C.filter (fun p => p.2 = q.2)).image Prod.fst
      have hne : xs.Nonempty := ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩⟩
      let x0 := xs.min' hne
      have hx0_mem : x0 ∈ xs := Finset.min'_mem xs hne
      rcases Finset.mem_image.mp hx0_mem with ⟨p, hp, hpx⟩
      have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
      have hp2 : p.2 = q.2 := (Finset.mem_filter.mp hp).2
      have hleft : exitLeft C p := by
        intro hpos hmem
        have hlt_in : (⟨p.1.val - 1, by omega⟩ : Fin D) ∈ xs :=
          Finset.mem_image.mpr ⟨(⟨p.1.val - 1, by omega⟩, p.2), Finset.mem_filter.mpr ⟨hmem, hp2⟩, rfl⟩
        have hle := Finset.min'_le xs _ hlt_in
        have : x0.val ≤ p.1.val - 1 := hle
        rw [← hpx] at this; omega
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpC, hleft⟩, hp2⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hRight : (C.image Prod.snd).card ≤ (C.filter (exitRight C)).card := by
    have hsub : C.image Prod.snd ⊆ (C.filter (exitRight C)).image Prod.snd := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      let xs := (C.filter (fun p => p.2 = q.2)).image Prod.fst
      have hne : xs.Nonempty := ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩⟩
      let x1 := xs.max' hne
      have hx1_mem : x1 ∈ xs := Finset.max'_mem xs hne
      rcases Finset.mem_image.mp hx1_mem with ⟨p, hp, hpx⟩
      have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
      have hp2 : p.2 = q.2 := (Finset.mem_filter.mp hp).2
      have hright : exitRight C p := by
        intro hlt hmem
        have hgt_in : (⟨p.1.val + 1, hlt⟩ : Fin D) ∈ xs :=
          Finset.mem_image.mpr ⟨(⟨p.1.val + 1, hlt⟩, p.2), Finset.mem_filter.mpr ⟨hmem, hp2⟩, rfl⟩
        have hle := Finset.le_max' xs _ hgt_in
        have : p.1.val + 1 ≤ x1.val := hle
        rw [← hpx] at this; omega
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpC, hright⟩, hp2⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  dsimp only [perim]; omega

lemma isPath_adj4_iv {D : Nat} (g : Fin D × Fin D → Nat)
    (hstep : ∀ p q, adj4 p q → g p ≤ g q + 1 ∧ g q ≤ g p + 1) :
    ∀ (L : List (Fin D × Fin D)) (hL : L ≠ []), IsPath adj4 L →
      ∀ m : Nat, (g (L.head hL) ≤ m ∧ m ≤ g (L.getLast hL)) ∨ (g (L.getLast hL) ≤ m ∧ m ≤ g (L.head hL)) →
      ∃ q ∈ L, g q = m := by
  intro L
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | cons a rest ih =>
    intro _ hpath m hm
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hm
      exact ⟨a, List.mem_cons_self .., by omega⟩
    | cons b tl =>
      have hne : b :: tl ≠ [] := by simp
      simp only [List.head_cons, List.getLast_cons hne] at hm
      by_cases ham : g a = m
      · exact ⟨a, List.mem_cons_self .., ham⟩
      · have hs := hstep a b hpath.1
        have hm' : (g ((b :: tl).head hne) ≤ m ∧ m ≤ g ((b :: tl).getLast hne)) ∨
            (g ((b :: tl).getLast hne) ≤ m ∧ m ≤ g ((b :: tl).head hne)) := by
          simp only [List.head_cons]
          omega
        obtain ⟨q, hq, hgm⟩ := ih hne hpath.2 m hm'
        exact ⟨q, List.mem_cons_of_mem a hq, hgm⟩

lemma perim_ge_hole_bound {s b l : Nat} (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (q : Fin s × Fin s → Nat)
    (hfits : ∀ x y i j : Nat, 0 < i → 0 < j → x + i ≤ s → y + j ≤ s →
      6 * (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then q a else 0)
        ≤ 2 * ((i - 1) * (b + l) + l + (j - 1) * (b + l) + l)) :
    let p := b + l
    let D := s * p + b
    let rep : Fin s × Fin s → Fin D × Fin D := fun a =>
      (⟨a.1.val * p + b, by
        have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (a.1.val + 1) * p = a.1.val * p + p := by ring
        dsimp only [D, p] at h1 h2 ⊢; omega⟩,
       ⟨a.2.val * p + b, by
        have h1 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (a.2.val + 1) * p = a.2.val * p + p := by ring
        dsimp only [D, p] at h1 h2 ⊢; omega⟩)
    let inHole : Fin s × Fin s → Fin D × Fin D → Prop := fun a u =>
      a.1.val * p + b ≤ u.1.val ∧ u.1.val < (a.1.val + 1) * p ∧
      a.2.val * p + b ≤ u.2.val ∧ u.2.val < (a.2.val + 1) * p
    ∀ S : Finset (Fin D × Fin D),
      (∀ a : Fin s × Fin s, (∀ u, inHole a u → u ∈ S) ∨ (∀ u, inHole a u → u ∉ S)) →
      6 * (∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0) ≤ perim S := by
  intro p D rep inHole
  have hrep_in : ∀ a : Fin s × Fin s, inHole a (rep a) := by
    intro a
    dsimp only [inHole, rep, p]
    have : (a.1.val + 1) * (b + l) = a.1.val * (b + l) + b + l := by ring
    have : (a.2.val + 1) * (b + l) = a.2.val * (b + l) + b + l := by ring
    omega
  have hstrong : ∀ n : Nat, ∀ S : Finset (Fin D × Fin D), S.card ≤ n →
      (∀ a : Fin s × Fin s, (∀ u, inHole a u → u ∈ S) ∨ (∀ u, inHole a u → u ∉ S)) →
      6 * (∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0) ≤ perim S := by
    intro n
    induction n with
    | zero =>
      intro S hcard _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS0; simp [perim]
    | succ n ih =>
      intro S hcard hintact
      by_cases hex : ∃ a0 : Fin s × Fin s, rep a0 ∈ S
      · obtain ⟨a0, ha0S⟩ := hex
        let adjS : (Fin D × Fin D) → (Fin D × Fin D) → Prop := fun u v => adj4 u v ∧ v ∈ S
        let C : Finset (Fin D × Fin D) := reachIter adjS {rep a0} (Fintype.card (Fin D × Fin D))
        have hC_sub_S : C ⊆ S := by
          have haux : ∀ m, reachIter adjS {rep a0} m ⊆ S := by
            intro m; induction m with
            | zero => intro u hu; simp only [reachIter, Finset.mem_singleton] at hu; subst hu; exact ha0S
            | succ m ihm =>
              intro u hu
              simp only [reachIter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rcases hu with h1 | ⟨_, _, _, huS⟩
              · exact ihm h1
              · exact huS
          exact haux _
        have ha0C : rep a0 ∈ C := by
          have haux : ∀ m, rep a0 ∈ reachIter adjS {rep a0} m := by
            intro m; induction m with
            | zero => simp [reachIter]
            | succ m ihm => exact reachIter_mono adjS {rep a0} m ihm
          exact haux _
        have hC_closed : ∀ c ∈ C, ∀ u ∈ S, adj4 c u → u ∈ C := fun c hc u hu hadj =>
          reachIter_closed_at_card adjS {rep a0} c hc u ⟨hadj, hu⟩
        let T := S \ C
        have hdisj : Disjoint C T := Finset.disjoint_sdiff
        have hunion : C ∪ T = S := Finset.union_sdiff_of_subset hC_sub_S
        have hnoadj : ∀ c ∈ C, ∀ t ∈ T, ¬ adj4 c t := fun c hc t ht hadj =>
          (Finset.mem_sdiff.mp ht).2 (hC_closed c hc t (Finset.mem_sdiff.mp ht).1 hadj)
        have hT_card : T.card ≤ n := by
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion] at hsum
          have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨rep a0, ha0C⟩
          omega
        have hhole_conn : ∀ a : Fin s × Fin s, (∀ u, inHole a u → u ∈ S) →
            (∀ u, inHole a u → u ∈ C) ∨ (∀ u, inHole a u → u ∈ T) := by
          intro a hallS
          have ha1_le : (a.1.val + 1) * p ≤ D := by
            have := Nat.mul_le_mul_right p (show a.1.val + 1 ≤ s by omega)
            dsimp only [D]; omega
          have ha2_le : (a.2.val + 1) * p ≤ D := by
            have := Nat.mul_le_mul_right p (show a.2.val + 1 ≤ s by omega)
            dsimp only [D]; omega
          have hstep_in : ∀ u v : Fin D × Fin D, inHole a u → inHole a v → u ∈ C → v ∈ C := by
            intro u v hu hv huC
            have hwalk_x : ∀ dx, u.1.val ≤ u.1.val + dx → (hlt : u.1.val + dx < (a.1.val + 1) * p) →
                (⟨u.1.val + dx, by omega⟩, u.2) ∈ C := by
              intro dx
              induction dx with
              | zero => intro _ _; simpa using huC
              | succ dx ihx =>
                intro _ hlt
                have hprev := ihx (by omega) (by omega)
                have hcur_in : inHole a (⟨u.1.val + (dx + 1), by omega⟩, u.2) := by
                  dsimp only [inHole]; exact ⟨by omega, hlt, hu.2.2.1, hu.2.2.2⟩
                exact hC_closed _ hprev _ (hallS _ hcur_in) (Or.inr ⟨rfl, Or.inl (by dsimp only; omega)⟩)
            have hwalk_x_dec : ∀ dx, a.1.val * p + b ≤ u.1.val - dx →
                (⟨u.1.val - dx, by omega⟩, u.2) ∈ C := by
              intro dx
              induction dx with
              | zero => intro _; simpa using huC
              | succ dx ihx =>
                intro hge
                have hprev := ihx (by omega)
                have hcur_in : inHole a (⟨u.1.val - (dx + 1), by omega⟩, u.2) := by
                  dsimp only [inHole]; exact ⟨hge, by omega, hu.2.2.1, hu.2.2.2⟩
                exact hC_closed _ hprev _ (hallS _ hcur_in) (Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩)
            have hmid : (v.1, u.2) ∈ C := by
              by_cases hle : u.1.val ≤ v.1.val
              · have := hwalk_x (v.1.val - u.1.val) (by omega) (by omega)
                have heq : (⟨u.1.val + (v.1.val - u.1.val), by have := hv.2.1; have := v.1.isLt; omega⟩ : Fin D) = v.1 :=
                  Fin.ext (by dsimp only; omega)
                rw [heq] at this; exact this
              · have := hwalk_x_dec (u.1.val - v.1.val) (by omega)
                have heq : (⟨u.1.val - (u.1.val - v.1.val), by omega⟩ : Fin D) = v.1 :=
                  Fin.ext (by dsimp only; omega)
                rw [heq] at this; exact this
            have hwalk_y : ∀ dy, (hlt : u.2.val + dy < (a.2.val + 1) * p) →
                (v.1, ⟨u.2.val + dy, by omega⟩) ∈ C := by
              intro dy
              induction dy with
              | zero => intro _; simpa using hmid
              | succ dy ihy =>
                intro hlt
                have hprev := ihy (by omega)
                have hcur_in : inHole a (v.1, ⟨u.2.val + (dy + 1), by omega⟩) := by
                  dsimp only [inHole]; exact ⟨hv.1, hv.2.1, by omega, hlt⟩
                exact hC_closed _ hprev _ (hallS _ hcur_in) (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩)
            have hwalk_y_dec : ∀ dy, a.2.val * p + b ≤ u.2.val - dy →
                (v.1, ⟨u.2.val - dy, by omega⟩) ∈ C := by
              intro dy
              induction dy with
              | zero => intro _; simpa using hmid
              | succ dy ihy =>
                intro hge
                have hprev := ihy (by omega)
                have hcur_in : inHole a (v.1, ⟨u.2.val - (dy + 1), by omega⟩) := by
                  dsimp only [inHole]; exact ⟨hv.1, hv.2.1, hge, by omega⟩
                exact hC_closed _ hprev _ (hallS _ hcur_in) (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩)
            by_cases hle : u.2.val ≤ v.2.val
            · have := hwalk_y (v.2.val - u.2.val) (by omega)
              have heq : (⟨u.2.val + (v.2.val - u.2.val), by have := hv.2.2.2; have := v.2.isLt; omega⟩ : Fin D) = v.2 :=
                Fin.ext (by dsimp only; omega)
              rw [heq] at this; exact this
            · have := hwalk_y_dec (u.2.val - v.2.val) (by omega)
              have heq : (⟨u.2.val - (u.2.val - v.2.val), by omega⟩ : Fin D) = v.2 :=
                Fin.ext (by dsimp only; omega)
              rw [heq] at this; exact this
          by_cases hrepC : rep a ∈ C
          · exact Or.inl (fun u hu => hstep_in (rep a) u (hrep_in a) hu hrepC)
          · right
            intro u hu
            refine Finset.mem_sdiff.mpr ⟨hallS u hu, fun huC => hrepC (hstep_in u (rep a) hu (hrep_in a) huC)⟩
        have hT_intact : ∀ a : Fin s × Fin s, (∀ u, inHole a u → u ∈ T) ∨ (∀ u, inHole a u → u ∉ T) := by
          intro a
          rcases hintact a with hallS | hnoS
          · rcases hhole_conn a hallS with hallC | hallT
            · exact Or.inr (fun u hu huT => (Finset.mem_sdiff.mp huT).2 (hallC u hu))
            · exact Or.inl hallT
          · exact Or.inr (fun u hu huT => hnoS u hu (Finset.mem_sdiff.mp huT).1)
        have hC_intact : ∀ a : Fin s × Fin s, rep a ∈ C → ∀ u, inHole a u → u ∈ C := by
          intro a haC
          rcases hintact a with hallS | hnoS
          · rcases hhole_conn a hallS with hallC | hallT
            · exact hallC
            · exact False.elim ((Finset.mem_sdiff.mp (hallT (rep a) (hrep_in a))).2 haC)
          · exact False.elim (hnoS (rep a) (hrep_in a) (hC_sub_S haC))
        have hih := ih T hT_card hT_intact
        have hperim_eq : perim S = perim C + perim T := by
          rw [← hunion]; exact perim_union_no_adj C T hdisj hnoadj
        have hsum_split : (∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0) =
            (∑ a : Fin s × Fin s, if rep a ∈ C then q a else 0) +
            (∑ a : Fin s × Fin s, if rep a ∈ T then q a else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _
          by_cases h1 : rep a ∈ C
          · have h2 : rep a ∉ T := fun h => (Finset.mem_sdiff.mp h).2 h1
            have h3 : rep a ∈ S := hC_sub_S h1
            simp [h1, h2, h3]
          · by_cases h2 : rep a ∈ T
            · have h3 : rep a ∈ S := (Finset.mem_sdiff.mp h2).1
              simp [h1, h2, h3]
            · have h3 : rep a ∉ S := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, h1⟩)
              simp [h1, h2, h3]
        have hC_bound : 6 * (∑ a : Fin s × Fin s, if rep a ∈ C then q a else 0) ≤ perim C := by
          let AC : Finset (Fin s × Fin s) := Finset.univ.filter (fun a => rep a ∈ C)
          have hAC_ne : AC.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0C⟩⟩
          let xs := AC.image (fun a => a.1.val)
          let ys := AC.image (fun a => a.2.val)
          have hxs_ne : xs.Nonempty := hAC_ne.image _
          have hys_ne : ys.Nonempty := hAC_ne.image _
          let x0 := xs.min' hxs_ne
          let x1 := xs.max' hxs_ne
          let y0 := ys.min' hys_ne
          let y1 := ys.max' hys_ne
          rcases Finset.mem_image.mp (Finset.min'_mem xs hxs_ne) with ⟨ax0, hax0_AC, hax0_eq⟩
          rcases Finset.mem_image.mp (Finset.max'_mem xs hxs_ne) with ⟨ax1, hax1_AC, hax1_eq⟩
          rcases Finset.mem_image.mp (Finset.min'_mem ys hys_ne) with ⟨ay0, hay0_AC, hay0_eq⟩
          rcases Finset.mem_image.mp (Finset.max'_mem ys hys_ne) with ⟨ay1, hay1_AC, hay1_eq⟩
          have hx0_le : x0 ≤ x1 := Finset.min'_le xs x1 (Finset.max'_mem xs hxs_ne)
          have hy0_le : y0 ≤ y1 := Finset.min'_le ys y1 (Finset.max'_mem ys hys_ne)
          have hx1_lt : x1 < s := by dsimp only [x1]; rw [← hax1_eq]; exact ax1.1.isLt
          have hy1_lt : y1 < s := by dsimp only [y1]; rw [← hay1_eq]; exact ay1.2.isLt
          have hfits_box := hfits x0 y0 (x1 - x0 + 1) (y1 - y0 + 1) (by omega) (by omega) (by omega) (by omega)
          have hsum_le_box : (∑ a : Fin s × Fin s, if rep a ∈ C then q a else 0) ≤
              ∑ a : Fin s × Fin s, if x0 ≤ a.1.val ∧ a.1.val < x0 + (x1 - x0 + 1) ∧
                y0 ≤ a.2.val ∧ a.2.val < y0 + (y1 - y0 + 1) then q a else 0 := by
            apply Finset.sum_le_sum; intro a _
            by_cases haC : rep a ∈ C
            · have haAC : a ∈ AC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩
              have hx_lo : x0 ≤ a.1.val := Finset.min'_le xs _ (Finset.mem_image.mpr ⟨a, haAC, rfl⟩)
              have hx_hi : a.1.val ≤ x1 := Finset.le_max' xs _ (Finset.mem_image.mpr ⟨a, haAC, rfl⟩)
              have hy_lo : y0 ≤ a.2.val := Finset.min'_le ys _ (Finset.mem_image.mpr ⟨a, haAC, rfl⟩)
              have hy_hi : a.2.val ≤ y1 := Finset.le_max' ys _ (Finset.mem_image.mpr ⟨a, haAC, rfl⟩)
              have hcond : x0 ≤ a.1.val ∧ a.1.val < x0 + (x1 - x0 + 1) ∧
                  y0 ≤ a.2.val ∧ a.2.val < y0 + (y1 - y0 + 1) := by omega
              simp [haC, hcond]
            · simp [haC]
          have hpath_C : ∀ u ∈ C, ∀ v ∈ C, ∃ L : List (Fin D × Fin D), L ≠ [] ∧ IsPath adj4 L ∧
              (∀ w ∈ L, w ∈ C) ∧ (∀ hL : L ≠ [], L.head hL = u) ∧ (∀ hL : L ≠ [], L.getLast hL = v) := by
            intro u hu v hv
            obtain ⟨L1, hne1, _, hp1, hhd1, hlast1, hsub1⟩ :=
              reachIter_exists_path adjS {rep a0} (Fintype.card (Fin D × Fin D)) u hu
            obtain ⟨L2, hne2, _, hp2, hhd2, hlast2, hsub2⟩ :=
              reachIter_exists_path adjS {rep a0} (Fintype.card (Fin D × Fin D)) v hv
            have hp_weaken : ∀ xs, IsPath adjS xs → IsPath adj4 xs := by
              intro xs; induction xs with
              | nil => intro _; trivial
              | cons c cs ihc =>
                intro hp; cases cs with
                | nil => trivial
                | cons d ds => exact ⟨hp.1.1, ihc hp.2⟩
            have hp_rev : ∀ xs : List (Fin D × Fin D), IsPath adj4 xs → IsPath adj4 xs.reverse := by
              intro xs; induction xs with
              | nil => intro _; trivial
              | cons c cs ihc =>
                intro hp; cases cs with
                | nil => simp [IsPath]
                | cons d ds =>
                  rw [List.reverse_cons]
                  have hne_r : (d :: ds).reverse ≠ [] := by simp
                  have hlast_r : (d :: ds).reverse.getLast hne_r = d := by
                    rw [List.getLast_reverse]; rfl
                  exact isPath_append_singleton adj4 _ hne_r c (ihc hp.2) (by rw [hlast_r]; exact adj4_symm hp.1)
            have hL1_rev_ne : L1.reverse ≠ [] := by simp [hne1]
            have hhd_eq : L1.head hne1 = L2.head hne2 := by
              have h1 := hhd1 hne1; have h2 := hhd2 hne2
              simp only [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
            cases L2 with
            | nil => exact False.elim (hne2 rfl)
            | cons r0 tail2 =>
              have hr0_eq : L1.reverse.getLast hL1_rev_ne = r0 := by
                rw [List.getLast_reverse]; exact hhd_eq
              have hjoin : ∀ (A B : List (Fin D × Fin D)) (hA : A ≠ []),
                  IsPath adj4 A → IsPath adj4 (A.getLast hA :: B) → IsPath adj4 (A ++ B) := by
                intro A
                induction A with
                | nil => intro _ hA; exact False.elim (hA rfl)
                | cons c cs ihA =>
                  intro B _ hA hB
                  cases cs with
                  | nil => simpa using hB
                  | cons d ds =>
                    simp only [List.cons_append]
                    have hne_cs : d :: ds ≠ [] := by simp
                    rw [List.getLast_cons hne_cs] at hB
                    exact ⟨hA.1, ihA B hne_cs hA.2 hB⟩
              refine ⟨L1.reverse ++ tail2, by simp [hL1_rev_ne], ?_, ?_, ?_, ?_⟩
              · apply hjoin L1.reverse tail2 hL1_rev_ne (hp_rev L1 (hp_weaken L1 hp1))
                rw [hr0_eq]; exact hp_weaken (r0 :: tail2) hp2
              · intro w hw
                rcases List.mem_append.mp hw with hw1 | hw2
                · exact hsub1 w (List.mem_reverse.mp hw1)
                · exact hsub2 w (List.mem_cons_of_mem r0 hw2)
              · intro _
                rw [List.head_append_of_ne_nil hL1_rev_ne, List.head_reverse]
                exact hlast1 hne1
              · intro _
                cases tail2 with
                | nil =>
                  simp only [List.append_nil]
                  rw [List.getLast_reverse, hhd_eq]
                  exact hlast2 hne2
                | cons b bs =>
                  rw [List.getLast_append_of_ne_nil _ (by simp)]
                  have := hlast2 hne2
                  rw [List.getLast_cons (by simp)] at this
                  exact this
          have hfst_ge : (x1 - x0) * p + l ≤ (C.image Prod.fst).card := by
            let u0 := rep ax0
            let u1 : Fin D × Fin D := (⟨(ax1.1.val + 1) * p - 1, by
              have h1 : (ax1.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
              dsimp only [D]; omega⟩, (rep ax1).2)
            have hu0C : u0 ∈ C := (Finset.mem_filter.mp hax0_AC).2
            have hu1C : u1 ∈ C := by
              apply hC_intact ax1 (Finset.mem_filter.mp hax1_AC).2
              dsimp only [inHole, u1, rep, p]
              have h1 : (ax1.1.val + 1) * (b + l) = ax1.1.val * (b + l) + b + l := by ring
              have h2 : (ax1.2.val + 1) * (b + l) = ax1.2.val * (b + l) + b + l := by ring
              omega
            obtain ⟨L, hneL, hpL, hsubL, hhdL, hlastL⟩ := hpath_C u0 hu0C u1 hu1C
            let I : Finset (Fin D) := (Finset.range ((x1 - x0) * p + l)).attach.image (fun r =>
              ⟨x0 * p + b + r.1, by
                have hr := Finset.mem_range.mp r.2
                have h1 : x0 * p + (x1 - x0) * p = x1 * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hx0_le]
                have h2 : (x1 + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
                have h3 : (x1 + 1) * p = x1 * p + b + l := by dsimp only [p]; ring
                dsimp only [D]; omega⟩)
            have hI_card : I.card = (x1 - x0) * p + l := by
              dsimp only [I]
              rw [Finset.card_image_of_injective]
              · simp
              · intro r1 r2 heq; apply Subtype.ext; have := congrArg Fin.val heq; dsimp only at this; omega
            have hI_sub : I ⊆ C.image Prod.fst := by
              intro xv hxv
              rcases Finset.mem_image.mp hxv with ⟨⟨r, hr⟩, _, rfl⟩
              have hr_lt := Finset.mem_range.mp hr
              have hlo : (L.head hneL).1.val ≤ x0 * p + b + r := by
                rw [hhdL hneL]; dsimp only [u0, rep]; rw [hax0_eq]; dsimp only [x0]; omega
              have hhi : x0 * p + b + r ≤ (L.getLast hneL).1.val := by
                rw [hlastL hneL]; dsimp only [u1]; rw [hax1_eq]
                have h1 : x0 * p + (x1 - x0) * p = x1 * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hx0_le]
                have h2 : (x1 + 1) * p = x1 * p + b + l := by dsimp only [p]; ring
                dsimp only [x1] at hr_lt h1 h2 ⊢
                omega
              have hstep1 : ∀ a1 a2 : Fin D × Fin D, adj4 a1 a2 → a1.1.val ≤ a2.1.val + 1 ∧ a2.1.val ≤ a1.1.val + 1 := by
                intro a1 a2 h; rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega
              obtain ⟨w, hwL, hw_eq⟩ := isPath_adj4_iv (fun a => a.1.val) hstep1 L hneL hpL (x0 * p + b + r) (Or.inl ⟨hlo, hhi⟩)
              exact Finset.mem_image.mpr ⟨w, hsubL w hwL, Fin.ext hw_eq⟩
            rw [← hI_card]; exact Finset.card_le_card hI_sub
          have hsnd_ge : (y1 - y0) * p + l ≤ (C.image Prod.snd).card := by
            let v0 := rep ay0
            let v1 : Fin D × Fin D := ((rep ay1).1, ⟨(ay1.2.val + 1) * p - 1, by
              have h1 : (ay1.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
              dsimp only [D]; omega⟩)
            have hv0C : v0 ∈ C := (Finset.mem_filter.mp hay0_AC).2
            have hv1C : v1 ∈ C := by
              apply hC_intact ay1 (Finset.mem_filter.mp hay1_AC).2
              dsimp only [inHole, v1, rep, p]
              have h1 : (ay1.1.val + 1) * (b + l) = ay1.1.val * (b + l) + b + l := by ring
              have h2 : (ay1.2.val + 1) * (b + l) = ay1.2.val * (b + l) + b + l := by ring
              omega
            obtain ⟨L, hneL, hpL, hsubL, hhdL, hlastL⟩ := hpath_C v0 hv0C v1 hv1C
            let J : Finset (Fin D) := (Finset.range ((y1 - y0) * p + l)).attach.image (fun r =>
              ⟨y0 * p + b + r.1, by
                have hr := Finset.mem_range.mp r.2
                have h1 : y0 * p + (y1 - y0) * p = y1 * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hy0_le]
                have h2 : (y1 + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
                have h3 : (y1 + 1) * p = y1 * p + b + l := by dsimp only [p]; ring
                dsimp only [D]; omega⟩)
            have hJ_card : J.card = (y1 - y0) * p + l := by
              dsimp only [J]
              rw [Finset.card_image_of_injective]
              · simp
              · intro r1 r2 heq; apply Subtype.ext; have := congrArg Fin.val heq; dsimp only at this; omega
            have hJ_sub : J ⊆ C.image Prod.snd := by
              intro yv hyv
              rcases Finset.mem_image.mp hyv with ⟨⟨r, hr⟩, _, rfl⟩
              have hr_lt := Finset.mem_range.mp hr
              have hlo : (L.head hneL).2.val ≤ y0 * p + b + r := by
                rw [hhdL hneL]; dsimp only [v0, rep]; rw [hay0_eq]; dsimp only [y0]; omega
              have hhi : y0 * p + b + r ≤ (L.getLast hneL).2.val := by
                rw [hlastL hneL]; dsimp only [v1]; rw [hay1_eq]
                have h1 : y0 * p + (y1 - y0) * p = y1 * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hy0_le]
                have h2 : (y1 + 1) * p = y1 * p + b + l := by dsimp only [p]; ring
                dsimp only [y1] at hr_lt h1 h2 ⊢
                omega
              have hstep2 : ∀ a1 a2 : Fin D × Fin D, adj4 a1 a2 → a1.2.val ≤ a2.2.val + 1 ∧ a2.2.val ≤ a1.2.val + 1 := by
                intro a1 a2 h; rcases h with ⟨_, h2 | h2⟩ | ⟨h1, _⟩ <;> omega
              obtain ⟨w, hwL, hw_eq⟩ := isPath_adj4_iv (fun a => a.2.val) hstep2 L hneL hpL (y0 * p + b + r) (Or.inl ⟨hlo, hhi⟩)
              exact Finset.mem_image.mpr ⟨w, hsubL w hwL, Fin.ext hw_eq⟩
            rw [← hJ_card]; exact Finset.card_le_card hJ_sub
          have hproj := perim_ge_two_proj C
          have hmul6 := Nat.mul_le_mul_left 6 hsum_le_box
          have heqx : x1 - x0 + 1 - 1 = x1 - x0 := by omega
          have heqy : y1 - y0 + 1 - 1 = y1 - y0 := by omega
          rw [heqx, heqy] at hfits_box
          dsimp only [p] at hfst_ge hsnd_ge
          omega
        omega
      · push Not at hex
        have hzero : ∑ a : Fin s × Fin s, (if rep a ∈ S then q a else 0) = 0 := by
          apply Finset.sum_eq_zero; intro a _; simp [hex a]
        rw [hzero]; simp
  exact fun S hS => hstrong (Fintype.card (Fin D × Fin D)) S (Finset.card_le_univ S) hS

abbrev GridNode (D : Nat) := Option (Fin D × Fin D)

def nbrBot {D : Nat} (q : Fin D × Fin D) : GridNode D :=
  if h : 0 < q.2.val then some (q.1, ⟨q.2.val - 1, by omega⟩) else none

def nbrTop {D : Nat} (q : Fin D × Fin D) : GridNode D :=
  if h : q.2.val + 1 < D then some (q.1, ⟨q.2.val + 1, h⟩) else none

def nbrLeft {D : Nat} (q : Fin D × Fin D) : GridNode D :=
  if h : 0 < q.1.val then some (⟨q.1.val - 1, by omega⟩, q.2) else none

def nbrRight {D : Nat} (q : Fin D × Fin D) : GridNode D :=
  if h : q.1.val + 1 < D then some (⟨q.1.val + 1, h⟩, q.2) else none

def cap0 {D : Nat} : GridNode D → GridNode D → Nat
  | some q, v =>
    if (q.1.val + q.2.val) % 2 = 0 then
      if v = nbrLeft q ∨ v = nbrRight q then 1 else 0
    else
      if v = nbrBot q ∨ v = nbrTop q then 1 else 0
  | none, some q =>
    if ((q.1.val + q.2.val) % 2 = 0 ∧ (nbrBot q = none ∨ nbrTop q = none)) ∨
       ((q.1.val + q.2.val) % 2 = 1 ∧ (nbrLeft q = none ∨ nbrRight q = none)) then 1 else 0
  | none, none => 0

lemma cap0_some_iff {D : Nat} (hD : 2 ≤ D) (q : Fin D × Fin D) (u : GridNode D) :
    cap0 u (some q) =
      if (q.1.val + q.2.val) % 2 = 0 then
        if u = nbrBot q ∨ u = nbrTop q then 1 else 0
      else
        if u = nbrLeft q ∨ u = nbrRight q then 1 else 0 := by
  cases u with
  | none =>
    simp only [cap0]
    by_cases hp : (q.1.val + q.2.val) % 2 = 0
    · simp [hp, eq_comm (a := none)]
    · have hp1 : (q.1.val + q.2.val) % 2 = 1 := by omega
      simp [hp, hp1, eq_comm (a := none)]
  | some r =>
    simp only [cap0]
    have hL : some q = nbrLeft r ↔ some r = nbrRight q := by
      dsimp only [nbrLeft, nbrRight]
      split_ifs with h1 h2
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq, iff_false]; omega
      · simp only [reduceCtorEq, Option.some.injEq, Prod.ext_iff, Fin.ext_iff, false_iff]; omega
      · simp
    have hR : some q = nbrRight r ↔ some r = nbrLeft q := by
      dsimp only [nbrLeft, nbrRight]
      split_ifs with h1 h2
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq, iff_false]; omega
      · simp only [reduceCtorEq, Option.some.injEq, Prod.ext_iff, Fin.ext_iff, false_iff]; omega
      · simp
    have hB : some q = nbrBot r ↔ some r = nbrTop q := by
      dsimp only [nbrBot, nbrTop]
      split_ifs with h1 h2
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq, iff_false]; omega
      · simp only [reduceCtorEq, Option.some.injEq, Prod.ext_iff, Fin.ext_iff, false_iff]; omega
      · simp
    have hT : some q = nbrTop r ↔ some r = nbrBot q := by
      dsimp only [nbrBot, nbrTop]
      split_ifs with h1 h2
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
      · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq, iff_false]; omega
      · simp only [reduceCtorEq, Option.some.injEq, Prod.ext_iff, Fin.ext_iff, false_iff]; omega
      · simp
    by_cases hpr : (r.1.val + r.2.val) % 2 = 0 <;> by_cases hpq : (q.1.val + q.2.val) % 2 = 0
    · simp only [hpr, hpq, ↓reduceIte]
      have h1 : ¬ (some q = nbrLeft r ∨ some q = nbrRight r) := by
        rintro (h | h)
        · dsimp only [nbrLeft] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
        · dsimp only [nbrRight] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
      have h2 : ¬ (some r = nbrBot q ∨ some r = nbrTop q) := by
        rintro (h | h)
        · dsimp only [nbrBot] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
        · dsimp only [nbrTop] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
      simp [h1, h2]
    · simp only [hpr, hpq, ↓reduceIte, hL, hR, or_comm]
    · simp only [hpr, hpq, ↓reduceIte, hB, hT, or_comm]
    · simp only [hpr, hpq, ↓reduceIte]
      have h1 : ¬ (some q = nbrBot r ∨ some q = nbrTop r) := by
        rintro (h | h)
        · dsimp only [nbrBot] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
        · dsimp only [nbrTop] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
      have h2 : ¬ (some r = nbrLeft q ∨ some r = nbrRight q) := by
        rintro (h | h)
        · dsimp only [nbrLeft] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
        · dsimp only [nbrRight] at h; split_ifs at h <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h; omega)
      simp [h1, h2]

lemma nbr_ne_pairs {D : Nat} (hD : 2 ≤ D) (q : Fin D × Fin D) :
    nbrLeft q ≠ nbrRight q ∧ nbrBot q ≠ nbrTop q := by
  constructor
  · dsimp only [nbrLeft, nbrRight]
    split_ifs with h1 h2
    · intro h; simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega
    · simp
    · simp
    · omega
  · dsimp only [nbrBot, nbrTop]
    split_ifs with h1 h2
    · intro h; simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega
    · simp
    · simp
    · omega

lemma cap0_sum_deg {D : Nat} (hD : 2 ≤ D) (q : Fin D × Fin D) :
    (∑ v : GridNode D, cap0 (some q) v) = 2 ∧ (∑ u : GridNode D, cap0 u (some q)) = 2 := by
  obtain ⟨hLR, hBT⟩ := nbr_ne_pairs hD q
  have hsum2 : ∀ a b : GridNode D, a ≠ b →
      ∑ v : GridNode D, (if v = a ∨ v = b then (1 : Nat) else 0) = 2 := by
    intro a b hab
    have heq : ∀ v : GridNode D, (if v = a ∨ v = b then (1 : Nat) else 0) =
        (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro v
      by_cases h1 : v = a <;> by_cases h2 : v = b
      · exact False.elim (hab (h1.symm.trans h2))
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]
    simp_rw [heq, Finset.sum_add_distrib]
    simp
  constructor
  · simp only [cap0]
    split_ifs
    · exact hsum2 _ _ hLR
    · exact hsum2 _ _ hBT
  · simp_rw [cap0_some_iff hD q]
    split_ifs
    · exact hsum2 _ _ hBT
    · exact hsum2 _ _ hLR

lemma cap0_cut_sum_perim {D : Nat} (hD : 2 ≤ D) (S : Finset (Fin D × Fin D)) :
    let Sn : Finset (GridNode D) := S.image some
    2 * (∑ u ∈ Sn, ∑ v ∈ Snᶜ, cap0 u v) = perim S := by
  intro Sn
  have hbal : ∑ u ∈ Sn, ∑ v ∈ Snᶜ, (cap0 u v : Int) = ∑ u ∈ Sn, ∑ v ∈ Snᶜ, (cap0 v u : Int) := by
    have hdiff : ∀ u ∈ Sn, ∑ v : GridNode D, ((cap0 u v : Int) - (cap0 v u : Int)) = 0 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩
      rw [Finset.sum_sub_distrib]
      obtain ⟨h1, h2⟩ := cap0_sum_deg hD q
      have h1' : ∑ v : GridNode D, (cap0 (some q) v : Int) = 2 := by exact_mod_cast h1
      have h2' : ∑ v : GridNode D, (cap0 v (some q) : Int) = 2 := by exact_mod_cast h2
      omega
    have htot : ∑ u ∈ Sn, ∑ v : GridNode D, ((cap0 u v : Int) - (cap0 v u : Int)) = 0 :=
      Finset.sum_eq_zero hdiff
    have hsp : ∀ u ∈ Sn, ∑ v : GridNode D, ((cap0 u v : Int) - (cap0 v u : Int)) =
        (∑ v ∈ Sn, ((cap0 u v : Int) - (cap0 v u : Int))) +
        (∑ v ∈ Snᶜ, ((cap0 u v : Int) - (cap0 v u : Int))) := fun u _ =>
      (Finset.sum_add_sum_compl Sn _).symm
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib] at htot
    have hcan : ∑ u ∈ Sn, ∑ v ∈ Sn, ((cap0 u v : Int) - (cap0 v u : Int)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have : ∑ u ∈ Sn, ∑ v ∈ Sn, (cap0 v u : Int) = ∑ u ∈ Sn, ∑ v ∈ Sn, (cap0 u v : Int) := Finset.sum_comm
      rw [this, sub_self]
    rw [hcan, zero_add] at htot
    simp_rw [Finset.sum_sub_distrib] at htot
    linarith
  have hbal_nat : ∑ u ∈ Sn, ∑ v ∈ Snᶜ, cap0 u v = ∑ u ∈ Sn, ∑ v ∈ Snᶜ, cap0 v u := by
    have h1 : ((∑ u ∈ Sn, ∑ v ∈ Snᶜ, cap0 u v : Nat) : Int) =
        ((∑ u ∈ Sn, ∑ v ∈ Snᶜ, cap0 v u : Nat) : Int) := by
      simpa only [Nat.cast_sum] using hbal
    exact_mod_cast h1
  have h2eq : 2 * ∑ u ∈ Sn, ∑ v ∈ Snᶜ, cap0 u v = ∑ u ∈ Sn, ∑ v ∈ Snᶜ, (cap0 u v + cap0 v u) := by
    simp_rw [Finset.sum_add_distrib]
    omega
  rw [h2eq]
  dsimp only [Sn]
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hper_q : ∀ q : Fin D × Fin D,
      ∑ v ∈ Snᶜ, (cap0 (some q) v + cap0 v (some q)) =
        (if exitBot S q then 1 else 0) + (if exitTop S q then 1 else 0) +
        (if exitLeft S q then 1 else 0) + (if exitRight S q then 1 else 0) := by
    intro q
    obtain ⟨hLR, hBT⟩ := nbr_ne_pairs hD q
    have hsum_compl : ∀ a b : GridNode D, a ≠ b →
        ∑ v ∈ Snᶜ, (if v = a ∨ v = b then (1 : Nat) else 0) =
          (if a ∉ Sn then 1 else 0) + (if b ∉ Sn then 1 else 0) := by
      intro a b hab
      have heq : ∀ v : GridNode D, (if v = a ∨ v = b then (1 : Nat) else 0) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        intro v
        by_cases h1 : v = a <;> by_cases h2 : v = b
        · exact False.elim (hab (h1.symm.trans h2))
        · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
        · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]
      simp_rw [heq, Finset.sum_add_distrib]
      have h1 : ∑ v ∈ Snᶜ, (if v = a then (1 : Nat) else 0) = if a ∉ Sn then 1 else 0 := by
        by_cases ha : a ∈ Sn
        · simp [ha]
        · have : a ∈ Snᶜ := Finset.mem_compl.mpr ha
          simp [ha, this]
      have h2 : ∑ v ∈ Snᶜ, (if v = b then (1 : Nat) else 0) = if b ∉ Sn then 1 else 0 := by
        by_cases hb : b ∈ Sn
        · simp [hb]
        · have : b ∈ Snᶜ := Finset.mem_compl.mpr hb
          simp [hb, this]
      rw [h1, h2]
    have hBot_iff : nbrBot q ∉ Sn ↔ exitBot S q := by
      dsimp only [nbrBot, exitBot, Sn]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hTop_iff : nbrTop q ∉ Sn ↔ exitTop S q := by
      dsimp only [nbrTop, exitTop, Sn]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hLeft_iff : nbrLeft q ∉ Sn ↔ exitLeft S q := by
      dsimp only [nbrLeft, exitLeft, Sn]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hRight_iff : nbrRight q ∉ Sn ↔ exitRight S q := by
      dsimp only [nbrRight, exitRight, Sn]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [Finset.sum_add_distrib]
    simp_rw [cap0_some_iff hD q]
    simp only [cap0]
    by_cases hp : (q.1.val + q.2.val) % 2 = 0
    · simp only [hp, ↓reduceIte]
      rw [hsum_compl _ _ hLR, hsum_compl _ _ hBT]
      simp only [hBot_iff, hTop_iff, hLeft_iff, hRight_iff]
      omega
    · simp only [hp, ↓reduceIte]
      rw [hsum_compl _ _ hBT, hsum_compl _ _ hLR]
      simp only [hBot_iff, hTop_iff, hLeft_iff, hRight_iff]
      omega
  rw [Finset.sum_congr rfl (fun q _ => hper_q q)]
  simp only [Finset.sum_add_distrib, perim, Finset.sum_boole, Nat.cast_id]

def sameHoleAdj {s b l : Nat} (u v : GridNode (s * (b + l) + b)) : Prop :=
  match u, v with
  | some q1, some q2 =>
    adj4 q1 q2 ∧
    ∃ a : Fin s × Fin s,
      (a.1.val * (b + l) + b ≤ q1.1.val ∧ q1.1.val < (a.1.val + 1) * (b + l) ∧
       a.2.val * (b + l) + b ≤ q1.2.val ∧ q1.2.val < (a.2.val + 1) * (b + l)) ∧
      (a.1.val * (b + l) + b ≤ q2.1.val ∧ q2.1.val < (a.1.val + 1) * (b + l) ∧
       a.2.val * (b + l) + b ≤ q2.2.val ∧ q2.2.val < (a.2.val + 1) * (b + l))
  | _, _ => False

lemma sameHoleAdj_symm {s b l : Nat} {u v : GridNode (s * (b + l) + b)}
    (h : sameHoleAdj (s := s) (b := b) (l := l) u v) :
    sameHoleAdj (s := s) (b := b) (l := l) v u := by
  cases u with
  | none => exact False.elim h
  | some q1 =>
    cases v with
    | none => exact False.elim h
    | some q2 =>
      rcases h with ⟨hadj, a, h1, h2⟩
      exact ⟨adj4_symm hadj, a, h2, h1⟩

lemma dual_cut_bound {s b l : Nat} (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (q : Fin s × Fin s → Nat) (z : Fin s × Fin s → Int)
    (hz : ∀ a, |z a| ≤ (q a : Int))
    (hfits : ∀ x y i j : Nat, 0 < i → 0 < j → x + i ≤ s → y + j ≤ s →
      6 * (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then q a else 0)
        ≤ 2 * ((i - 1) * (b + l) + l + (j - 1) * (b + l) + l)) :
    let p := b + l
    let D := s * p + b
    let M := 4 * D + 1
    let cap : GridNode D → GridNode D → Nat := fun u v =>
      cap0 u v + if sameHoleAdj (s := s) (b := b) (l := l) u v then M else 0
    let rep : Fin s × Fin s → Fin D × Fin D := fun a =>
      (⟨a.1.val * p + b, by
        have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (a.1.val + 1) * p = a.1.val * p + p := by ring
        dsimp only [D, p] at h1 h2 ⊢; omega⟩,
       ⟨a.2.val * p + b, by
        have h1 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (a.2.val + 1) * p = a.2.val * p + p := by ring
        dsimp only [D, p] at h1 h2 ⊢; omega⟩)
    let dem : GridNode D → Int := fun u =>
      match u with
      | none => -(∑ a : Fin s × Fin s, 3 * z a)
      | some w => ∑ a : Fin s × Fin s, if rep a = w then 3 * z a else 0
    (∑ u : GridNode D, dem u = 0) ∧
    (∀ U : Finset (GridNode D), ∑ u ∈ U, dem u ≤ ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int)) := by
  intro p D M cap rep dem
  have hD2 : 2 ≤ D := by
    have : 2 * 3 ≤ s * p := Nat.mul_le_mul hs (by dsimp only [p]; omega)
    dsimp only [D]; omega
  have hsum_dem : ∑ u : GridNode D, dem u = 0 := by
    rw [Fintype.sum_option]
    dsimp only [dem]
    have h2 : ∑ w : Fin D × Fin D, ∑ a : Fin s × Fin s, (if rep a = w then 3 * z a else 0) =
        ∑ a : Fin s × Fin s, 3 * z a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      simp
    rw [h2]; ring
  refine ⟨hsum_dem, ?_⟩
  have hbal_node : ∀ u : GridNode D, ∑ v : GridNode D, ((cap u v : Int) - (cap v u : Int)) = 0 := by
    have hbal_some : ∀ w : Fin D × Fin D, ∑ v : GridNode D, ((cap (some w) v : Int) - (cap v (some w) : Int)) = 0 := by
      intro w
      have hterm : ∀ v : GridNode D, ((cap (some w) v : Int) - (cap v (some w) : Int)) =
          ((cap0 (some w) v : Int) - (cap0 v (some w) : Int)) := by
        intro v
        dsimp only [cap]
        by_cases hsh : sameHoleAdj (s := s) (b := b) (l := l) (some w) v
        · have hsh' := sameHoleAdj_symm hsh
          simp [hsh, hsh']
        · have hsh' : ¬ sameHoleAdj (s := s) (b := b) (l := l) v (some w) := fun h => hsh (sameHoleAdj_symm h)
          simp [hsh, hsh']
      simp_rw [hterm, Finset.sum_sub_distrib]
      obtain ⟨h1, h2⟩ := cap0_sum_deg hD2 w
      have h1' : ∑ v : GridNode D, (cap0 (some w) v : Int) = 2 := by exact_mod_cast h1
      have h2' : ∑ v : GridNode D, (cap0 v (some w) : Int) = 2 := by exact_mod_cast h2
      omega
    intro u
    cases u with
    | some w => exact hbal_some w
    | none =>
      have htot : ∑ x : GridNode D, ∑ v : GridNode D, ((cap x v : Int) - (cap v x : Int)) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        have : ∑ x : GridNode D, ∑ v : GridNode D, (cap v x : Int) =
            ∑ x : GridNode D, ∑ v : GridNode D, (cap x v : Int) := Finset.sum_comm
        rw [this, sub_self]
      rw [Fintype.sum_option] at htot
      have h0 : ∑ w : Fin D × Fin D, ∑ v : GridNode D, ((cap (some w) v : Int) - (cap v (some w) : Int)) = 0 :=
        Finset.sum_eq_zero (fun w _ => hbal_some w)
      linarith
  have hcut_symm : ∀ U : Finset (GridNode D),
      ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int) = ∑ u ∈ Uᶜ, ∑ v ∈ U, (cap u v : Int) := by
    intro U
    have htot : ∑ u ∈ U, ∑ v : GridNode D, ((cap u v : Int) - (cap v u : Int)) = 0 :=
      Finset.sum_eq_zero (fun u _ => hbal_node u)
    have hsp : ∀ u ∈ U, ∑ v : GridNode D, ((cap u v : Int) - (cap v u : Int)) =
        (∑ v ∈ U, ((cap u v : Int) - (cap v u : Int))) +
        (∑ v ∈ Uᶜ, ((cap u v : Int) - (cap v u : Int))) := fun u _ =>
      (Finset.sum_add_sum_compl U _).symm
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib] at htot
    have hcan : ∑ u ∈ U, ∑ v ∈ U, ((cap u v : Int) - (cap v u : Int)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have : ∑ u ∈ U, ∑ v ∈ U, (cap v u : Int) = ∑ u ∈ U, ∑ v ∈ U, (cap u v : Int) := Finset.sum_comm
      rw [this, sub_self]
    rw [hcan, zero_add] at htot
    simp_rw [Finset.sum_sub_distrib] at htot
    have hsw : ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap v u : Int) = ∑ u ∈ Uᶜ, ∑ v ∈ U, (cap u v : Int) := Finset.sum_comm
    linarith
  have htot_q : 6 * (∑ a : Fin s × Fin s, q a) ≤ 4 * D := by
    have hf_all := hfits 0 0 s s (by omega) (by omega) (by omega) (by omega)
    have hsum_all : (∑ a : Fin s × Fin s,
        if 0 ≤ a.1.val ∧ a.1.val < 0 + s ∧ 0 ≤ a.2.val ∧ a.2.val < 0 + s then q a else 0) =
        ∑ a : Fin s × Fin s, q a := by
      apply Finset.sum_congr rfl; intro a _
      have h1 := a.1.isLt; have h2 := a.2.isLt
      simp [h1, h2]
    rw [hsum_all] at hf_all
    have hmul : (s - 1) * p + p = s * p := by
      have hs1 : s = (s - 1) + 1 := by omega
      conv_rhs => rw [hs1]
      ring
    dsimp only [D, p] at hmul ⊢
    omega
  have hno_none : ∀ U : Finset (GridNode D), none ∉ U →
      |∑ u ∈ U, dem u| ≤ ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int) := by
    intro U hnone
    let S : Finset (Fin D × Fin D) := Finset.univ.filter (fun w => some w ∈ U)
    have hU_eq : U = S.image some := by
      ext u; cases u with
      | none => simp [hnone]
      | some w => simp [S]
    have hdem_abs : |∑ u ∈ U, dem u| ≤ 3 * ((∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0 : Nat) : Int) := by
      rw [hU_eq, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      dsimp only [dem]
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin s × Fin s,
          ∑ w ∈ S, (if rep a = w then 3 * z a else 0) = if rep a ∈ S then 3 * z a else 0 := by
        intro a; by_cases h : rep a ∈ S <;> simp [h]
      simp_rw [hinner]
      have hle_sum : |∑ a : Fin s × Fin s, (if rep a ∈ S then 3 * z a else 0)| ≤
          ∑ a : Fin s × Fin s, |if rep a ∈ S then 3 * z a else 0| := Finset.abs_sum_le_sum_abs _ _
      refine le_trans hle_sum ?_
      simp only [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      by_cases h : rep a ∈ S
      · simp only [h, ↓reduceIte]
        have hza := hz a
        rw [abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ 3)]
        linarith
      · simp [h]
    by_cases hcutM : ∃ u ∈ U, ∃ v ∈ Uᶜ, sameHoleAdj (s := s) (b := b) (l := l) u v
    · obtain ⟨u0, hu0, v0, hv0, hsh⟩ := hcutM
      have hM_le : (M : Int) ≤ ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int) := by
        have h1 : (cap u0 v0 : Int) ≤ ∑ v ∈ Uᶜ, (cap u0 v : Int) :=
          Finset.single_le_sum (fun v _ => Nat.cast_nonneg _) hv0
        have h2 : ∑ v ∈ Uᶜ, (cap u0 v : Int) ≤ ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int) :=
          Finset.single_le_sum (fun u _ => Finset.sum_nonneg (fun v _ => Nat.cast_nonneg _)) hu0
        have h3 : (M : Int) ≤ (cap u0 v0 : Int) := by
          dsimp only [cap]; simp only [hsh, ↓reduceIte, Nat.cast_add]; linarith [Nat.cast_nonneg (α := Int) (cap0 u0 v0)]
        linarith
      have hq_le_tot : (∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0) ≤ ∑ a : Fin s × Fin s, q a := by
        apply Finset.sum_le_sum; intro a _; split_ifs <;> omega
      have h3q : 3 * ((∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0 : Nat) : Int) ≤ (M : Int) := by
        dsimp only [M]
        have : 6 * (∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0) ≤ 4 * D := by omega
        omega
      linarith
    · push Not at hcutM
      let inHole : Fin s × Fin s → Fin D × Fin D → Prop := fun a u =>
        a.1.val * p + b ≤ u.1.val ∧ u.1.val < (a.1.val + 1) * p ∧
        a.2.val * p + b ≤ u.2.val ∧ u.2.val < (a.2.val + 1) * p
      have hS_intact : ∀ a : Fin s × Fin s, (∀ u, inHole a u → u ∈ S) ∨ (∀ u, inHole a u → u ∉ S) := by
        intro a
        have hstep_same : ∀ u v : Fin D × Fin D, inHole a u → inHole a v → adj4 u v → (u ∈ S ↔ v ∈ S) := by
          intro u v hu hv hadj
          have hsh : sameHoleAdj (s := s) (b := b) (l := l) (some u) (some v) := ⟨hadj, a, hu, hv⟩
          constructor
          · intro huS
            by_contra hvS
            have huU : some u ∈ U := by rw [hU_eq]; exact Finset.mem_image.mpr ⟨u, huS, rfl⟩
            have hvUc : some v ∈ Uᶜ := Finset.mem_compl.mpr (by rw [hU_eq]; simp [hvS])
            exact hcutM (some u) huU (some v) hvUc hsh
          · intro hvS
            by_contra huS
            have hvU : some v ∈ U := by rw [hU_eq]; exact Finset.mem_image.mpr ⟨v, hvS, rfl⟩
            have huUc : some u ∈ Uᶜ := Finset.mem_compl.mpr (by rw [hU_eq]; simp [huS])
            exact hcutM (some v) hvU (some u) huUc (sameHoleAdj_symm hsh)
        have ha1_le : (a.1.val + 1) * p ≤ D := by
          have := Nat.mul_le_mul_right p (show a.1.val + 1 ≤ s by omega)
          dsimp only [D]; omega
        have ha2_le : (a.2.val + 1) * p ≤ D := by
          have := Nat.mul_le_mul_right p (show a.2.val + 1 ≤ s by omega)
          dsimp only [D]; omega
        have hall_eq : ∀ u v : Fin D × Fin D, inHole a u → inHole a v → (u ∈ S ↔ v ∈ S) := by
          intro u v hu hv
          have hx_walk : ∀ dx, (hlt : u.1.val + dx < (a.1.val + 1) * p) →
              (u ∈ S ↔ (⟨u.1.val + dx, by omega⟩, u.2) ∈ S) := by
            intro dx; induction dx with
            | zero => intro _; simp
            | succ dx ihx =>
              intro hlt
              have hp1 := ihx (by omega)
              have hcur : inHole a (⟨u.1.val + (dx + 1), by omega⟩, u.2) := by
                dsimp only [inHole]; exact ⟨by omega, hlt, hu.2.2.1, hu.2.2.2⟩
              have hpr : inHole a (⟨u.1.val + dx, by omega⟩, u.2) := by
                dsimp only [inHole]; exact ⟨by omega, by omega, hu.2.2.1, hu.2.2.2⟩
              exact hp1.trans (hstep_same _ _ hpr hcur (Or.inr ⟨rfl, Or.inl (by dsimp only; omega)⟩))
          have hx_dec : ∀ dx, a.1.val * p + b ≤ u.1.val - dx →
              (u ∈ S ↔ (⟨u.1.val - dx, by omega⟩, u.2) ∈ S) := by
            intro dx; induction dx with
            | zero => intro _; simp
            | succ dx ihx =>
              intro hge
              have hp1 := ihx (by omega)
              have hcur : inHole a (⟨u.1.val - (dx + 1), by omega⟩, u.2) := by
                dsimp only [inHole]; exact ⟨hge, by omega, hu.2.2.1, hu.2.2.2⟩
              have hpr : inHole a (⟨u.1.val - dx, by omega⟩, u.2) := by
                dsimp only [inHole]; exact ⟨by omega, by omega, hu.2.2.1, hu.2.2.2⟩
              exact hp1.trans (hstep_same _ _ hpr hcur (Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩))
          have hmid : u ∈ S ↔ (v.1, u.2) ∈ S := by
            by_cases hle : u.1.val ≤ v.1.val
            · have := hx_walk (v.1.val - u.1.val) (by omega)
              have heq : (⟨u.1.val + (v.1.val - u.1.val), by omega⟩ : Fin D) = v.1 :=
                Fin.ext (by dsimp only; omega)
              rw [heq] at this; exact this
            · have := hx_dec (u.1.val - v.1.val) (by omega)
              have heq : (⟨u.1.val - (u.1.val - v.1.val), by omega⟩ : Fin D) = v.1 :=
                Fin.ext (by dsimp only; omega)
              rw [heq] at this; exact this
          have hy_walk : ∀ dy, (hlt : u.2.val + dy < (a.2.val + 1) * p) →
              ((v.1, u.2) ∈ S ↔ (v.1, ⟨u.2.val + dy, by omega⟩) ∈ S) := by
            intro dy; induction dy with
            | zero => intro _; simp
            | succ dy ihy =>
              intro hlt
              have hp1 := ihy (by omega)
              have hcur : inHole a (v.1, ⟨u.2.val + (dy + 1), by omega⟩) := by
                dsimp only [inHole]; exact ⟨hv.1, hv.2.1, by omega, hlt⟩
              have hpr : inHole a (v.1, ⟨u.2.val + dy, by omega⟩) := by
                dsimp only [inHole]; exact ⟨hv.1, hv.2.1, by omega, by omega⟩
              exact hp1.trans (hstep_same _ _ hpr hcur (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩))
          have hy_dec : ∀ dy, a.2.val * p + b ≤ u.2.val - dy →
              ((v.1, u.2) ∈ S ↔ (v.1, ⟨u.2.val - dy, by omega⟩) ∈ S) := by
            intro dy; induction dy with
            | zero => intro _; simp
            | succ dy ihy =>
              intro hge
              have hp1 := ihy (by omega)
              have hcur : inHole a (v.1, ⟨u.2.val - (dy + 1), by omega⟩) := by
                dsimp only [inHole]; exact ⟨hv.1, hv.2.1, hge, by omega⟩
              have hpr : inHole a (v.1, ⟨u.2.val - dy, by omega⟩) := by
                dsimp only [inHole]; exact ⟨hv.1, hv.2.1, by omega, by omega⟩
              exact hp1.trans (hstep_same _ _ hpr hcur (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩))
          by_cases hle : u.2.val ≤ v.2.val
          · have := hy_walk (v.2.val - u.2.val) (by omega)
            have heq : (⟨u.2.val + (v.2.val - u.2.val), by omega⟩ : Fin D) = v.2 :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at this; exact hmid.trans this
          · have := hy_dec (u.2.val - v.2.val) (by omega)
            have heq : (⟨u.2.val - (u.2.val - v.2.val), by omega⟩ : Fin D) = v.2 :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at this; exact hmid.trans this
        have hrep_in : inHole a (rep a) := by
          dsimp only [inHole, rep, p]
          have : (a.1.val + 1) * (b + l) = a.1.val * (b + l) + b + l := by ring
          have : (a.2.val + 1) * (b + l) = a.2.val * (b + l) + b + l := by ring
          omega
        by_cases hrepS : rep a ∈ S
        · exact Or.inl (fun u hu => (hall_eq (rep a) u hrep_in hu).mp hrepS)
        · exact Or.inr (fun u hu huS => hrepS ((hall_eq (rep a) u hrep_in hu).mpr huS))
      have hper_bd := perim_ge_hole_bound hs hb hl q hfits S hS_intact
      have hcap0_le : ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap0 u v : Int) ≤ ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        dsimp only [cap]; omega
      have h2per := cap0_cut_sum_perim hD2 S
      rw [← hU_eq] at h2per
      have h2per_int : 2 * ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap0 u v : Int) = (perim S : Int) := by
        have : ((2 * ∑ u ∈ U, ∑ v ∈ Uᶜ, cap0 u v : Nat) : Int) = (perim S : Int) := by exact_mod_cast h2per
        simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using this
      have hper_int : 6 * ((∑ a : Fin s × Fin s, if rep a ∈ S then q a else 0 : Nat) : Int) ≤ (perim S : Int) := by
        exact_mod_cast hper_bd
      linarith
  intro U
  by_cases hnone : none ∈ U
  · have hnone_c : none ∉ Uᶜ := by simp [hnone]
    have hbd_c := hno_none Uᶜ hnone_c
    have hdem_neg : ∑ u ∈ U, dem u = -(∑ u ∈ Uᶜ, dem u) := by
      have htot := Finset.sum_add_sum_compl U dem
      rw [hsum_dem] at htot; linarith
    have hcut_eq : ∑ u ∈ U, ∑ v ∈ Uᶜ, (cap u v : Int) = ∑ u ∈ Uᶜ, ∑ v ∈ Uᶜᶜ, (cap u v : Int) := by
      rw [compl_compl]; exact hcut_symm U
    rw [hdem_neg, hcut_eq]
    exact le_trans (neg_le_abs _) hbd_c
  · exact le_trans (le_abs_self _) (hno_none U hnone)

lemma mesh_edge_not_sameHole {s b l : Nat} (hb : 0 < b) (hl : 2 ≤ l) :
    let p := b + l
    let D := s * p + b
    let sqNode : Nat → Nat → GridNode D := fun X Y =>
      if h : X < D ∧ Y < D then some (⟨X, h.1⟩, ⟨Y, h.2⟩) else none
    (∀ X < D, ∀ Y ≤ D, (X % p ≤ b ∨ Y % p ≤ b) → ((X + 1) % p ≤ b ∨ Y % p ≤ b) →
      ¬ sameHoleAdj (s := s) (b := b) (l := l) (sqNode X Y) (if Y = 0 then none else sqNode X (Y - 1))) ∧
    (∀ X ≤ D, ∀ Y < D, (X % p ≤ b ∨ Y % p ≤ b) → (X % p ≤ b ∨ (Y + 1) % p ≤ b) →
      ¬ sameHoleAdj (s := s) (b := b) (l := l) (if X = 0 then none else sqNode (X - 1) Y) (sqNode X Y)) := by
  intro p D sqNode
  have hp_pos : 0 < p := by dsimp only [p]; omega
  constructor
  · intro X hX Y hY hm1 hm2 hsh
    by_cases hY0 : Y = 0
    · simp [hY0, sameHoleAdj] at hsh
    · by_cases hYD : Y < D
      · simp only [hY0, ↓reduceIte, sqNode, hX, hYD, and_self, dite_true,
          show Y - 1 < D by omega] at hsh
        rcases hsh with ⟨_, a, h1, h2⟩
        dsimp only at h1 h2
        change a.1.val * p + b ≤ X ∧ X < (a.1.val + 1) * p ∧
          a.2.val * p + b ≤ Y ∧ Y < (a.2.val + 1) * p at h1
        change a.1.val * p + b ≤ X ∧ X < (a.1.val + 1) * p ∧
          a.2.val * p + b ≤ Y - 1 ∧ Y - 1 < (a.2.val + 1) * p at h2
        have hY_lo : a.2.val * p + b < Y := by omega
        have hY_hi : Y < (a.2.val + 1) * p := h1.2.2.2
        have hY_mod : b < Y % p := by
          have hYeq : Y = (Y - a.2.val * p) + a.2.val * p := by omega
          have hrem : Y - a.2.val * p < p := by
            have : (a.2.val + 1) * p = a.2.val * p + p := by ring
            omega
          have hmod : Y % p = Y - a.2.val * p := by
            conv_lhs => rw [hYeq]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          omega
        have hX_mod : b ≤ X % p := by
          have hXeq : X = (X - a.1.val * p) + a.1.val * p := by omega
          have hrem : X - a.1.val * p < p := by
            have : (a.1.val + 1) * p = a.1.val * p + p := by ring
            omega
          have hmod : X % p = X - a.1.val * p := by
            conv_lhs => rw [hXeq]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          omega
        have hX_le : X % p ≤ b := hm1.resolve_right (by omega)
        have hX1_le : (X + 1) % p ≤ b := hm2.resolve_right (by omega)
        have hX_eq : X % p = b := by omega
        have hX1_eq : (X + 1) % p = b + 1 := by
          have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by dsimp only [p]; omega)
          rw [Nat.add_mod, hX_eq, h1m, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
        omega
      · simp [sqNode, hYD, sameHoleAdj] at hsh
  · intro X hX Y hY hm1 hm2 hsh
    by_cases hX0 : X = 0
    · simp [hX0, sameHoleAdj] at hsh
    · by_cases hXD : X < D
      · simp only [hX0, ↓reduceIte, sqNode, hXD, hY, and_self, dite_true,
          show X - 1 < D by omega] at hsh
        rcases hsh with ⟨_, a, h1, h2⟩
        dsimp only at h1 h2
        change a.1.val * p + b ≤ X - 1 ∧ X - 1 < (a.1.val + 1) * p ∧
          a.2.val * p + b ≤ Y ∧ Y < (a.2.val + 1) * p at h1
        change a.1.val * p + b ≤ X ∧ X < (a.1.val + 1) * p ∧
          a.2.val * p + b ≤ Y ∧ Y < (a.2.val + 1) * p at h2
        have hX_lo : a.1.val * p + b < X := by omega
        have hX_hi : X < (a.1.val + 1) * p := h2.2.1
        have hX_mod : b < X % p := by
          have hXeq : X = (X - a.1.val * p) + a.1.val * p := by omega
          have hrem : X - a.1.val * p < p := by
            have : (a.1.val + 1) * p = a.1.val * p + p := by ring
            omega
          have hmod : X % p = X - a.1.val * p := by
            conv_lhs => rw [hXeq]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          omega
        have hY_mod : b ≤ Y % p := by
          have hYeq : Y = (Y - a.2.val * p) + a.2.val * p := by omega
          have hrem : Y - a.2.val * p < p := by
            have : (a.2.val + 1) * p = a.2.val * p + p := by ring
            omega
          have hmod : Y % p = Y - a.2.val * p := by
            conv_lhs => rw [hYeq]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          omega
        have hY_le : Y % p ≤ b := hm1.resolve_left (by omega)
        have hY1_le : (Y + 1) % p ≤ b := hm2.resolve_left (by omega)
        have hY_eq : Y % p = b := by omega
        have hY1_eq : (Y + 1) % p = b + 1 := by
          have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by dsimp only [p]; omega)
          rw [Nat.add_mod, hY_eq, h1m, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
        omega
      · simp [sqNode, hXD, sameHoleAdj] at hsh

lemma flow_to_curl_and_unit {s b l : Nat} (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (flow : GridNode (s * (b + l) + b) → GridNode (s * (b + l) + b) → Nat)
    (hflow_le : ∀ u v, flow u v ≤
      cap0 u v + if sameHoleAdj (s := s) (b := b) (l := l) u v then 4 * (s * (b + l) + b) + 1 else 0) :
    let p := b + l
    let D := s * p + b
    let sqNode : Nat → Nat → GridNode D := fun X Y =>
      if h : X < D ∧ Y < D then some (⟨X, h.1⟩, ⟨Y, h.2⟩) else none
    let u0 : Nat → Nat → Int := fun X Y => if (X + Y) % 2 = 0 then 1 else -1
    let u : Nat → Nat → Int := fun X Y =>
      let up := sqNode X Y
      let dn := if Y = 0 then none else sqNode X (Y - 1)
      if sameHoleAdj (s := s) (b := b) (l := l) up dn then
        u0 X Y + 2 * ((flow up dn : Int) - (flow dn up : Int))
      else if (X + Y) % 2 = 0 then 1 - 2 * (flow dn up : Int) else -1 + 2 * (flow up dn : Int)
    let v : Nat → Nat → Int := fun X Y =>
      let lf := if X = 0 then none else sqNode (X - 1) Y
      let rt := sqNode X Y
      if sameHoleAdj (s := s) (b := b) (l := l) lf rt then
        u0 X Y + 2 * ((flow lf rt : Int) - (flow rt lf : Int))
      else if (X + Y) % 2 = 0 then 1 - 2 * (flow rt lf : Int) else -1 + 2 * (flow lf rt : Int)
    (∀ X < D, ∀ Y ≤ D, ¬ sameHoleAdj (s := s) (b := b) (l := l) (sqNode X Y) (if Y = 0 then none else sqNode X (Y - 1)) →
      u X Y = 1 ∨ u X Y = -1) ∧
    (∀ X ≤ D, ∀ Y < D, ¬ sameHoleAdj (s := s) (b := b) (l := l) (if X = 0 then none else sqNode (X - 1) Y) (sqNode X Y) →
      v X Y = 1 ∨ v X Y = -1) ∧
    (∀ q : Fin D × Fin D, curlSq u v q.1.val q.2.val = 2 * netOut flow (some q)) := by
  intro p D sqNode u0 u v
  have hD2 : 2 ≤ D := by
    have : 2 * 3 ≤ s * p := Nat.mul_le_mul hs (by dsimp only [p]; omega)
    dsimp only [D]; omega
  have hsq_nbr : ∀ q : Fin D × Fin D,
      sqNode q.1.val q.2.val = some q ∧
      (if q.2.val = 0 then none else sqNode q.1.val (q.2.val - 1)) = nbrBot q ∧
      sqNode q.1.val (q.2.val + 1) = nbrTop q ∧
      (if q.1.val = 0 then none else sqNode (q.1.val - 1) q.2.val) = nbrLeft q ∧
      sqNode (q.1.val + 1) q.2.val = nbrRight q := by
    intro q
    refine ⟨by simp [sqNode, q.1.isLt, q.2.isLt], ?_, ?_, ?_, ?_⟩
    · dsimp only [nbrBot, sqNode]
      by_cases h : q.2.val = 0
      · simp [h]
      · have hpos : 0 < q.2.val := by omega
        simp [h, hpos, q.1.isLt, show q.2.val - 1 < D by omega]
    · dsimp only [nbrTop, sqNode]
      by_cases h : q.2.val + 1 < D
      · simp [h, q.1.isLt]
      · simp [h]
    · dsimp only [nbrLeft, sqNode]
      by_cases h : q.1.val = 0
      · simp [h]
      · have hpos : 0 < q.1.val := by omega
        simp [h, hpos, q.2.isLt, show q.1.val - 1 < D by omega]
    · dsimp only [nbrRight, sqNode]
      by_cases h : q.1.val + 1 < D
      · simp [h, q.2.isLt]
      · simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro X hX Y hY hnot
    dsimp only [u]
    rw [if_neg hnot]
    have hnot' : ¬ sameHoleAdj (s := s) (b := b) (l := l) (if Y = 0 then none else sqNode X (Y - 1)) (sqNode X Y) :=
      fun h => hnot (sameHoleAdj_symm h)
    have hcap0_le1 : ∀ a b : GridNode D, cap0 a b ≤ 1 := by
      intro a b; cases a <;> cases b <;> simp only [cap0] <;> (try split_ifs) <;> omega
    by_cases hp : (X + Y) % 2 = 0
    · rw [if_pos hp]
      have hle := hflow_le (if Y = 0 then none else sqNode X (Y - 1)) (sqNode X Y)
      rw [if_neg hnot', add_zero] at hle
      have h1 := hcap0_le1 (if Y = 0 then none else sqNode X (Y - 1)) (sqNode X Y)
      have h01 : flow (if Y = 0 then none else sqNode X (Y - 1)) (sqNode X Y) = 0 ∨
          flow (if Y = 0 then none else sqNode X (Y - 1)) (sqNode X Y) = 1 := by omega
      rcases h01 with h0 | h0 <;> simp [h0]
    · rw [if_neg hp]
      have hle := hflow_le (sqNode X Y) (if Y = 0 then none else sqNode X (Y - 1))
      rw [if_neg hnot, add_zero] at hle
      have h1 := hcap0_le1 (sqNode X Y) (if Y = 0 then none else sqNode X (Y - 1))
      have h01 : flow (sqNode X Y) (if Y = 0 then none else sqNode X (Y - 1)) = 0 ∨
          flow (sqNode X Y) (if Y = 0 then none else sqNode X (Y - 1)) = 1 := by omega
      rcases h01 with h0 | h0 <;> simp [h0]
  · intro X hX Y hY hnot
    dsimp only [v]
    rw [if_neg hnot]
    have hnot' : ¬ sameHoleAdj (s := s) (b := b) (l := l) (sqNode X Y) (if X = 0 then none else sqNode (X - 1) Y) :=
      fun h => hnot (sameHoleAdj_symm h)
    have hcap0_le1 : ∀ a b : GridNode D, cap0 a b ≤ 1 := by
      intro a b; cases a <;> cases b <;> simp only [cap0] <;> (try split_ifs) <;> omega
    by_cases hp : (X + Y) % 2 = 0
    · rw [if_pos hp]
      have hle := hflow_le (sqNode X Y) (if X = 0 then none else sqNode (X - 1) Y)
      rw [if_neg hnot', add_zero] at hle
      have h1 := hcap0_le1 (sqNode X Y) (if X = 0 then none else sqNode (X - 1) Y)
      have h01 : flow (sqNode X Y) (if X = 0 then none else sqNode (X - 1) Y) = 0 ∨
          flow (sqNode X Y) (if X = 0 then none else sqNode (X - 1) Y) = 1 := by omega
      rcases h01 with h0 | h0 <;> simp [h0]
    · rw [if_neg hp]
      have hle := hflow_le (if X = 0 then none else sqNode (X - 1) Y) (sqNode X Y)
      rw [if_neg hnot, add_zero] at hle
      have h1 := hcap0_le1 (if X = 0 then none else sqNode (X - 1) Y) (sqNode X Y)
      have h01 : flow (if X = 0 then none else sqNode (X - 1) Y) (sqNode X Y) = 0 ∨
          flow (if X = 0 then none else sqNode (X - 1) Y) (sqNode X Y) = 1 := by omega
      rcases h01 with h0 | h0 <;> simp [h0]
  · intro q
    obtain ⟨h0, hB, hT, hL, hR⟩ := hsq_nbr q
    have hT_dn : (if q.2.val + 1 = 0 then none else sqNode q.1.val (q.2.val + 1 - 1)) = some q := by
      simp [h0]
    have hR_lf : (if q.1.val + 1 = 0 then none else sqNode (q.1.val + 1 - 1) q.2.val) = some q := by
      simp [h0]
    obtain ⟨hLR, hBT⟩ := nbr_ne_pairs hD2 q
    have hsh_no_none : ∀ w : GridNode D, sameHoleAdj (s := s) (b := b) (l := l) (some q) w → w ≠ none := by
      intro w hw; cases w with
      | none => exact False.elim hw
      | some _ => simp
    have hfour_disj : ∀ w : GridNode D, sameHoleAdj (s := s) (b := b) (l := l) (some q) w →
        (w = nbrLeft q → w ≠ nbrBot q ∧ w ≠ nbrTop q ∧ w ≠ nbrRight q) ∧
        (w = nbrRight q → w ≠ nbrBot q ∧ w ≠ nbrTop q ∧ w ≠ nbrLeft q) ∧
        (w = nbrBot q → w ≠ nbrLeft q ∧ w ≠ nbrRight q ∧ w ≠ nbrTop q) ∧
        (w = nbrTop q → w ≠ nbrLeft q ∧ w ≠ nbrRight q ∧ w ≠ nbrBot q) := by
      intro w hw
      cases w with
      | none => exact False.elim hw
      | some r =>
        have hLB : nbrLeft q = some r → nbrBot q ≠ some r := by
          intro h1 h2; dsimp only [nbrLeft, nbrBot] at h1 h2
          split_ifs at h1 h2 <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h1 h2; omega)
        have hLT : nbrLeft q = some r → nbrTop q ≠ some r := by
          intro h1 h2; dsimp only [nbrLeft, nbrTop] at h1 h2
          split_ifs at h1 h2 <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h1 h2; omega)
        have hRB : nbrRight q = some r → nbrBot q ≠ some r := by
          intro h1 h2; dsimp only [nbrRight, nbrBot] at h1 h2
          split_ifs at h1 h2 <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h1 h2; omega)
        have hRT : nbrRight q = some r → nbrTop q ≠ some r := by
          intro h1 h2; dsimp only [nbrRight, nbrTop] at h1 h2
          split_ifs at h1 h2 <;> (simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, reduceCtorEq] at h1 h2; omega)
        refine ⟨fun h => ⟨(hLB h.symm).symm, (hLT h.symm).symm, h.symm ▸ hLR⟩,
          fun h => ⟨(hRB h.symm).symm, (hRT h.symm).symm, h.symm ▸ hLR.symm⟩,
          fun h => ⟨fun h2 => hLB h2.symm h.symm, fun h2 => hRB h2.symm h.symm, h.symm ▸ hBT⟩,
          fun h => ⟨fun h2 => hLT h2.symm h.symm, fun h2 => hRT h2.symm h.symm, h.symm ▸ hBT.symm⟩⟩
    have hsh_nbr : ∀ w : GridNode D, sameHoleAdj (s := s) (b := b) (l := l) (some q) w →
        w = nbrBot q ∨ w = nbrTop q ∨ w = nbrLeft q ∨ w = nbrRight q := by
      intro w hw
      cases w with
      | none => exact False.elim hw
      | some r =>
        have := r.1.isLt; have := r.2.isLt; have := q.1.isLt; have := q.2.isLt
        rcases hw.1 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · right; left; dsimp only [nbrTop]; rw [dif_pos (by omega)]
          exact congrArg some (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        · left; dsimp only [nbrBot]; rw [dif_pos (by omega)]
          exact congrArg some (Prod.ext (Fin.ext h1.symm) (Fin.ext (by dsimp only; omega)))
        · right; right; right; dsimp only [nbrRight]; rw [dif_pos (by omega)]
          exact congrArg some (Prod.ext (Fin.ext h2.symm) (Fin.ext h1.symm))
        · right; right; left; dsimp only [nbrLeft]; rw [dif_pos (by omega)]
          exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext h1.symm))
    have hsum_out : ∀ (A B C1 C2 : GridNode D) (P1 P2 : Prop),
        A ≠ B →
        (P1 → C1 ≠ A ∧ C1 ≠ B ∧ C1 ≠ C2) →
        (P2 → C2 ≠ A ∧ C2 ≠ B ∧ C2 ≠ C1) →
        (∀ w : GridNode D, flow (some q) w ≠ 0 → w = A ∨ w = B ∨ (P1 ∧ w = C1) ∨ (P2 ∧ w = C2)) →
        ∑ w : GridNode D, (flow (some q) w : Int) =
          (flow (some q) A : Int) + (flow (some q) B : Int) +
          (if P1 then (flow (some q) C1 : Int) else 0) +
          (if P2 then (flow (some q) C2 : Int) else 0) := by
      intro A B C1 C2 P1 P2 hAB hP1 hP2 hsupp
      have hterm : ∀ w : GridNode D, (flow (some q) w : Int) =
          (if w = A then (flow (some q) A : Int) else 0) +
          (if w = B then (flow (some q) B : Int) else 0) +
          (if P1 ∧ w = C1 then (flow (some q) C1 : Int) else 0) +
          (if P2 ∧ w = C2 then (flow (some q) C2 : Int) else 0) := by
        intro w
        by_cases h1 : w = A
        · have hb : w ≠ B := h1.symm ▸ hAB
          have hc1 : ¬ (P1 ∧ w = C1) := fun ⟨hp, he⟩ => (hP1 hp).1 (he.symm.trans h1)
          have hc2 : ¬ (P2 ∧ w = C2) := fun ⟨hp, he⟩ => (hP2 hp).1 (he.symm.trans h1)
          rw [if_pos h1, if_neg hb, if_neg hc1, if_neg hc2, h1]; ring
        · by_cases h2 : w = B
          · have hc1 : ¬ (P1 ∧ w = C1) := fun ⟨hp, he⟩ => (hP1 hp).2.1 (he.symm.trans h2)
            have hc2 : ¬ (P2 ∧ w = C2) := fun ⟨hp, he⟩ => (hP2 hp).2.1 (he.symm.trans h2)
            rw [if_neg h1, if_pos h2, if_neg hc1, if_neg hc2, h2]; ring
          · by_cases h3 : P1 ∧ w = C1
            · have hc2 : ¬ (P2 ∧ w = C2) := fun ⟨hp2, he2⟩ => (hP1 h3.1).2.2 (h3.2.symm.trans he2)
              rw [if_neg h1, if_neg h2, if_pos h3, if_neg hc2, h3.2]; ring
            · by_cases h4 : P2 ∧ w = C2
              · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, h4.2]; ring
              · have hz : flow (some q) w = 0 := by
                  by_contra hnz
                  rcases hsupp w hnz with rfl | rfl | hp1 | hp2
                  · exact h1 rfl
                  · exact h2 rfl
                  · exact h3 hp1
                  · exact h4 hp2
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hz]; norm_num
      rw [Finset.sum_congr rfl (fun w _ => hterm w)]
      simp only [Finset.sum_add_distrib]
      have sA : ∑ w : GridNode D, (if w = A then (flow (some q) A : Int) else 0) = (flow (some q) A : Int) := by simp
      have sB : ∑ w : GridNode D, (if w = B then (flow (some q) B : Int) else 0) = (flow (some q) B : Int) := by simp
      have s1 : ∑ w : GridNode D, (if P1 ∧ w = C1 then (flow (some q) C1 : Int) else 0) =
          if P1 then (flow (some q) C1 : Int) else 0 := by
        by_cases hp : P1 <;> simp [hp]
      have s2 : ∑ w : GridNode D, (if P2 ∧ w = C2 then (flow (some q) C2 : Int) else 0) =
          if P2 then (flow (some q) C2 : Int) else 0 := by
        by_cases hp : P2 <;> simp [hp]
      rw [sA, sB, s1, s2]
    have hsum_in : ∀ (A B C1 C2 : GridNode D) (P1 P2 : Prop),
        A ≠ B →
        (P1 → C1 ≠ A ∧ C1 ≠ B ∧ C1 ≠ C2) →
        (P2 → C2 ≠ A ∧ C2 ≠ B ∧ C2 ≠ C1) →
        (∀ w : GridNode D, flow w (some q) ≠ 0 → w = A ∨ w = B ∨ (P1 ∧ w = C1) ∨ (P2 ∧ w = C2)) →
        ∑ w : GridNode D, (flow w (some q) : Int) =
          (flow A (some q) : Int) + (flow B (some q) : Int) +
          (if P1 then (flow C1 (some q) : Int) else 0) +
          (if P2 then (flow C2 (some q) : Int) else 0) := by
      intro A B C1 C2 P1 P2 hAB hP1 hP2 hsupp
      have hterm : ∀ w : GridNode D, (flow w (some q) : Int) =
          (if w = A then (flow A (some q) : Int) else 0) +
          (if w = B then (flow B (some q) : Int) else 0) +
          (if P1 ∧ w = C1 then (flow C1 (some q) : Int) else 0) +
          (if P2 ∧ w = C2 then (flow C2 (some q) : Int) else 0) := by
        intro w
        by_cases h1 : w = A
        · have hb : w ≠ B := h1.symm ▸ hAB
          have hc1 : ¬ (P1 ∧ w = C1) := fun ⟨hp, he⟩ => (hP1 hp).1 (he.symm.trans h1)
          have hc2 : ¬ (P2 ∧ w = C2) := fun ⟨hp, he⟩ => (hP2 hp).1 (he.symm.trans h1)
          rw [if_pos h1, if_neg hb, if_neg hc1, if_neg hc2, h1]; ring
        · by_cases h2 : w = B
          · have hc1 : ¬ (P1 ∧ w = C1) := fun ⟨hp, he⟩ => (hP1 hp).2.1 (he.symm.trans h2)
            have hc2 : ¬ (P2 ∧ w = C2) := fun ⟨hp, he⟩ => (hP2 hp).2.1 (he.symm.trans h2)
            rw [if_neg h1, if_pos h2, if_neg hc1, if_neg hc2, h2]; ring
          · by_cases h3 : P1 ∧ w = C1
            · have hc2 : ¬ (P2 ∧ w = C2) := fun ⟨hp2, he2⟩ => (hP1 h3.1).2.2 (h3.2.symm.trans he2)
              rw [if_neg h1, if_neg h2, if_pos h3, if_neg hc2, h3.2]; ring
            · by_cases h4 : P2 ∧ w = C2
              · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, h4.2]; ring
              · have hz : flow w (some q) = 0 := by
                  by_contra hnz
                  rcases hsupp w hnz with rfl | rfl | hp1 | hp2
                  · exact h1 rfl
                  · exact h2 rfl
                  · exact h3 hp1
                  · exact h4 hp2
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hz]; norm_num
      rw [Finset.sum_congr rfl (fun w _ => hterm w)]
      simp only [Finset.sum_add_distrib]
      have sA : ∑ w : GridNode D, (if w = A then (flow A (some q) : Int) else 0) = (flow A (some q) : Int) := by simp
      have sB : ∑ w : GridNode D, (if w = B then (flow B (some q) : Int) else 0) = (flow B (some q) : Int) := by simp
      have s1 : ∑ w : GridNode D, (if P1 ∧ w = C1 then (flow C1 (some q) : Int) else 0) =
          if P1 then (flow C1 (some q) : Int) else 0 := by
        by_cases hp : P1 <;> simp [hp]
      have s2 : ∑ w : GridNode D, (if P2 ∧ w = C2 then (flow C2 (some q) : Int) else 0) =
          if P2 then (flow C2 (some q) : Int) else 0 := by
        by_cases hp : P2 <;> simp [hp]
      rw [sA, sB, s1, s2]
    have hnet_split : netOut flow (some q) =
        (∑ w : GridNode D, (flow (some q) w : Int)) - (∑ w : GridNode D, (flow w (some q) : Int)) := by
      dsimp only [netOut]
      rw [Finset.sum_sub_distrib]
    rw [hnet_split]
    simp only [curlSq, u, v, u0, h0, hB, hT, hL, hR, hT_dn, hR_lf]
    have hsh_sym_T : sameHoleAdj (s := s) (b := b) (l := l) (nbrTop q) (some q) ↔
        sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrTop q) :=
      ⟨sameHoleAdj_symm, sameHoleAdj_symm⟩
    have hsh_sym_L : sameHoleAdj (s := s) (b := b) (l := l) (nbrLeft q) (some q) ↔
        sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrLeft q) :=
      ⟨sameHoleAdj_symm, sameHoleAdj_symm⟩
    simp only [hsh_sym_T, hsh_sym_L]
    by_cases hp : (q.1.val + q.2.val) % 2 = 0
    · have hp1 : (q.1.val + 1 + q.2.val) % 2 ≠ 0 := by omega
      have hp2 : (q.1.val + (q.2.val + 1)) % 2 ≠ 0 := by omega
      simp only [hp, hp1, hp2, ↓reduceIte]
      have hout := hsum_out (nbrLeft q) (nbrRight q) (nbrBot q) (nbrTop q)
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrBot q))
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrTop q)) hLR
        (fun h => (hfour_disj _ h).2.2.1 rfl)
        (fun h => (hfour_disj _ h).2.2.2 rfl)
        (fun w hnz => by
          have hle := hflow_le (some q) w
          by_cases h1 : w = nbrLeft q ∨ w = nbrRight q
          · rcases h1 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hc0 : cap0 (some q) w = 0 := by simp [cap0, hp, h1]
            rw [hc0, zero_add] at hle
            have hsh : sameHoleAdj (s := s) (b := b) (l := l) (some q) w := by
              by_contra hns; rw [if_neg hns] at hle; omega
            rcases hsh_nbr w hsh with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨hsh, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hsh, rfl⟩))
            · exact False.elim (h1 (Or.inl rfl))
            · exact False.elim (h1 (Or.inr rfl)))
      have hin := hsum_in (nbrBot q) (nbrTop q) (nbrLeft q) (nbrRight q)
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrLeft q))
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrRight q)) hBT
        (fun h => (hfour_disj _ h).1 rfl)
        (fun h => (hfour_disj _ h).2.1 rfl)
        (fun w hnz => by
          have hle := hflow_le w (some q)
          by_cases h1 : w = nbrBot q ∨ w = nbrTop q
          · rcases h1 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hc0 : cap0 w (some q) = 0 := by rw [cap0_some_iff hD2 q]; simp [hp, h1]
            rw [hc0, zero_add] at hle
            have hsh' : sameHoleAdj (s := s) (b := b) (l := l) w (some q) := by
              by_contra hns; rw [if_neg hns] at hle; omega
            have hsh := sameHoleAdj_symm hsh'
            rcases hsh_nbr w hsh with rfl | rfl | rfl | rfl
            · exact False.elim (h1 (Or.inl rfl))
            · exact False.elim (h1 (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl ⟨hsh, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hsh, rfl⟩)))
      rw [hout, hin]
      split_ifs <;> ring
    · have hp1 : (q.1.val + 1 + q.2.val) % 2 = 0 := by omega
      have hp2 : (q.1.val + (q.2.val + 1)) % 2 = 0 := by omega
      simp only [hp, hp1, hp2, ↓reduceIte]
      have hout := hsum_out (nbrBot q) (nbrTop q) (nbrLeft q) (nbrRight q)
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrLeft q))
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrRight q)) hBT
        (fun h => (hfour_disj _ h).1 rfl)
        (fun h => (hfour_disj _ h).2.1 rfl)
        (fun w hnz => by
          have hle := hflow_le (some q) w
          by_cases h1 : w = nbrBot q ∨ w = nbrTop q
          · rcases h1 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hc0 : cap0 (some q) w = 0 := by simp [cap0, hp, h1]
            rw [hc0, zero_add] at hle
            have hsh : sameHoleAdj (s := s) (b := b) (l := l) (some q) w := by
              by_contra hns; rw [if_neg hns] at hle; omega
            rcases hsh_nbr w hsh with rfl | rfl | rfl | rfl
            · exact False.elim (h1 (Or.inl rfl))
            · exact False.elim (h1 (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl ⟨hsh, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hsh, rfl⟩)))
      have hin := hsum_in (nbrLeft q) (nbrRight q) (nbrBot q) (nbrTop q)
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrBot q))
        (sameHoleAdj (s := s) (b := b) (l := l) (some q) (nbrTop q)) hLR
        (fun h => (hfour_disj _ h).2.2.1 rfl)
        (fun h => (hfour_disj _ h).2.2.2 rfl)
        (fun w hnz => by
          have hle := hflow_le w (some q)
          by_cases h1 : w = nbrLeft q ∨ w = nbrRight q
          · rcases h1 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hc0 : cap0 w (some q) = 0 := by rw [cap0_some_iff hD2 q]; simp [hp, h1]
            rw [hc0, zero_add] at hle
            have hsh' : sameHoleAdj (s := s) (b := b) (l := l) w (some q) := by
              by_contra hns; rw [if_neg hns] at hle; omega
            have hsh := sameHoleAdj_symm hsh'
            rcases hsh_nbr w hsh with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨hsh, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hsh, rfl⟩))
            · exact False.elim (h1 (Or.inl rfl))
            · exact False.elim (h1 (Or.inr rfl)))
      rw [hout, hin]
      split_ifs <;> ring

lemma fits_imp_realize {s b l : Nat} (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (q : Fin s × Fin s → Nat) (z : Fin s × Fin s → Int)
    (hz : ∀ a, |z a| ≤ (q a : Int))
    (hfits : ∀ x y i j : Nat, 0 < i → 0 < j → x + i ≤ s → y + j ≤ s →
      6 * (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then q a else 0)
        ≤ 2 * ((i - 1) * (b + l) + l + (j - 1) * (b + l) + l)) :
    let p := b + l
    let D := s * p + b
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ D, ∀ y ≤ D, (x % p ≤ b ∨ y % p ≤ b) →
        (x < D → ((x + 1) % p ≤ b ∨ y % p ≤ b) → f x y ≠ f (x + 1) y) ∧
        (y < D → (x % p ≤ b ∨ (y + 1) % p ≤ b) → f x y ≠ f x (y + 1))) ∧
      ∀ a : Fin s × Fin s,
        (∑ i ∈ Finset.range l, step3 (f (a.1.val * p + b + i) (a.2.val * p + b))
          (f (a.1.val * p + b + i + 1) (a.2.val * p + b))) +
        (∑ j ∈ Finset.range l, step3 (f (a.1.val * p + b + l) (a.2.val * p + b + j))
          (f (a.1.val * p + b + l) (a.2.val * p + b + j + 1))) -
        (∑ i ∈ Finset.range l, step3 (f (a.1.val * p + b + i) (a.2.val * p + b + l))
          (f (a.1.val * p + b + i + 1) (a.2.val * p + b + l))) -
        (∑ j ∈ Finset.range l, step3 (f (a.1.val * p + b) (a.2.val * p + b + j))
          (f (a.1.val * p + b) (a.2.val * p + b + j + 1))) = 6 * z a := by
  intro p D
  obtain ⟨hsum0, hcut⟩ := dual_cut_bound hs hb hl q z hz hfits
  obtain ⟨flow, hflow_le, hflow_net⟩ := exists_int_flow_of_cut_bound _ _ hsum0 hcut
  let sqNode : Nat → Nat → GridNode D := fun X Y =>
    if h : X < D ∧ Y < D then some (⟨X, h.1⟩, ⟨Y, h.2⟩) else none
  let u0 : Nat → Nat → Int := fun X Y => if (X + Y) % 2 = 0 then 1 else -1
  let u : Nat → Nat → Int := fun X Y =>
    let up := sqNode X Y
    let dn := if Y = 0 then none else sqNode X (Y - 1)
    if sameHoleAdj (s := s) (b := b) (l := l) up dn then
      u0 X Y + 2 * ((flow up dn : Int) - (flow dn up : Int))
    else if (X + Y) % 2 = 0 then 1 - 2 * (flow dn up : Int) else -1 + 2 * (flow up dn : Int)
  let v : Nat → Nat → Int := fun X Y =>
    let lf := if X = 0 then none else sqNode (X - 1) Y
    let rt := sqNode X Y
    if sameHoleAdj (s := s) (b := b) (l := l) lf rt then
      u0 X Y + 2 * ((flow lf rt : Int) - (flow rt lf : Int))
    else if (X + Y) % 2 = 0 then 1 - 2 * (flow rt lf : Int) else -1 + 2 * (flow lf rt : Int)
  obtain ⟨hu_pm, hv_pm, hcurl⟩ := flow_to_curl_and_unit hs hb hl flow hflow_le
  obtain ⟨hmesh_u, hmesh_v⟩ := mesh_edge_not_sameHole (s := s) hb hl
  let rep : Fin s × Fin s → Fin D × Fin D := fun a =>
    (⟨a.1.val * p + b, by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (a.1.val + 1) * p = a.1.val * p + p := by ring
      dsimp only [D, p] at h1 h2 ⊢; omega⟩,
     ⟨a.2.val * p + b, by
      have h1 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (a.2.val + 1) * p = a.2.val * p + p := by ring
      dsimp only [D, p] at h1 h2 ⊢; omega⟩)
  have hcurl_val : ∀ w : Fin D × Fin D,
      curlSq u v w.1.val w.2.val = ∑ a : Fin s × Fin s, if rep a = w then 6 * z a else 0 := by
    intro w
    rw [hcurl w, hflow_net (some w)]
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    split_ifs <;> ring
  have hcurl_mod3 : ∀ X < D, ∀ Y < D, curlSq u v X Y % 3 = 0 := by
    intro X hX Y hY
    have h1 := hcurl_val (⟨X, hX⟩, ⟨Y, hY⟩)
    dsimp only at h1
    rw [h1]
    have hdvd : (3 : Int) ∣ ∑ a : Fin s × Fin s, (if rep a = (⟨X, hX⟩, ⟨Y, hY⟩) then 6 * z a else 0) := by
      apply Finset.dvd_sum; intro a _
      split_ifs
      · exact ⟨2 * z a, by ring⟩
      · exact dvd_zero 3
    exact Int.emod_eq_zero_of_dvd hdvd
  let Hint : Nat → Nat → Int := fun x y =>
    (∑ i ∈ Finset.range x, u i 0) + (∑ j ∈ Finset.range y, v x j)
  let f : Nat → Nat → Fin 3 := fun x y =>
    ⟨(Hint x y % 3).toNat, by
      have := Int.emod_nonneg (Hint x y) (by omega : (3 : Int) ≠ 0)
      have := Int.emod_lt_of_pos (Hint x y) (by omega : (0 : Int) < 3)
      omega⟩
  have hstep_h : ∀ X < D, ∀ Y ≤ D, (X % p ≤ b ∨ Y % p ≤ b) → ((X + 1) % p ≤ b ∨ Y % p ≤ b) →
      f X Y ≠ f (X + 1) Y ∧ step3 (f X Y) (f (X + 1) Y) = u X Y := by
    intro X hX Y hY hm1 hm2
    have hpm := hu_pm X hX Y hY (hmesh_u X hX Y hY hm1 hm2)
    have hdiff : Hint (X + 1) Y - Hint X Y - u X Y = ∑ dy ∈ Finset.range Y, curlSq u v X dy := by
      have hst := stokes_rect u v X 0 1 Y
      simp only [Finset.sum_range_one, add_zero, zero_add] at hst
      dsimp only [Hint]
      rw [Finset.sum_range_succ]
      linarith
    have hmod : (Hint (X + 1) Y - Hint X Y - u X Y) % 3 = 0 := by
      rw [hdiff]
      have hdvd : (3 : Int) ∣ ∑ dy ∈ Finset.range Y, curlSq u v X dy := by
        apply Finset.dvd_sum; intro dy hdy
        exact Int.dvd_of_emod_eq_zero (hcurl_mod3 X hX dy (by have := Finset.mem_range.mp hdy; omega))
      exact Int.emod_eq_zero_of_dvd hdvd
    exact mod3_step3 (Hint X Y) (Hint (X + 1) Y) (u X Y) hpm hmod
  have hstep_v : ∀ X ≤ D, ∀ Y < D, (X % p ≤ b ∨ Y % p ≤ b) → (X % p ≤ b ∨ (Y + 1) % p ≤ b) →
      f X Y ≠ f X (Y + 1) ∧ step3 (f X Y) (f X (Y + 1)) = v X Y := by
    intro X hX Y hY hm1 hm2
    have hpm := hv_pm X hX Y hY (hmesh_v X hX Y hY hm1 hm2)
    have hdiff : Hint X (Y + 1) - Hint X Y - v X Y = 0 := by
      dsimp only [Hint]; rw [Finset.sum_range_succ]; ring
    have hmod : (Hint X (Y + 1) - Hint X Y - v X Y) % 3 = 0 := by rw [hdiff]; rfl
    exact mod3_step3 (Hint X Y) (Hint X (Y + 1)) (v X Y) hpm hmod
  refine ⟨f, ?_, ?_⟩
  · intro X hX Y hY hm
    exact ⟨fun hXlt hm2 => (hstep_h X hXlt Y hY hm hm2).1,
           fun hYlt hm2 => (hstep_v X hX Y hYlt hm hm2).1⟩
  · intro a
    have ha1 : a.1.val * p + b + l = (a.1.val + 1) * p := by dsimp only [p]; ring
    have ha2 : a.2.val * p + b + l = (a.2.val + 1) * p := by dsimp only [p]; ring
    have ha1D : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
    have ha2D : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
    have hmod_b : ∀ k : Nat, (k * p + b) % p ≤ b := fun k => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
    have hmod_0 : ∀ k : Nat, (k * p) % p ≤ b := fun k => by
      rw [Nat.mul_mod_left]; omega
    have hbot : ∑ i ∈ Finset.range l, step3 (f (a.1.val * p + b + i) (a.2.val * p + b))
        (f (a.1.val * p + b + i + 1) (a.2.val * p + b)) =
        ∑ i ∈ Finset.range l, u (a.1.val * p + b + i) (a.2.val * p + b) := by
      apply Finset.sum_congr rfl; intro i hi
      have hil := Finset.mem_range.mp hi
      exact (hstep_h (a.1.val * p + b + i) (by dsimp only [D]; omega) (a.2.val * p + b) (by dsimp only [D]; omega)
        (Or.inr (hmod_b a.2.val)) (Or.inr (hmod_b a.2.val))).2
    have htop : ∑ i ∈ Finset.range l, step3 (f (a.1.val * p + b + i) (a.2.val * p + b + l))
        (f (a.1.val * p + b + i + 1) (a.2.val * p + b + l)) =
        ∑ i ∈ Finset.range l, u (a.1.val * p + b + i) (a.2.val * p + b + l) := by
      apply Finset.sum_congr rfl; intro i hi
      have hil := Finset.mem_range.mp hi
      exact (hstep_h (a.1.val * p + b + i) (by dsimp only [D]; omega) (a.2.val * p + b + l) (by dsimp only [D]; omega)
        (Or.inr (by rw [ha2]; exact hmod_0 (a.2.val + 1)))
        (Or.inr (by rw [ha2]; exact hmod_0 (a.2.val + 1)))).2
    have hleft : ∑ j ∈ Finset.range l, step3 (f (a.1.val * p + b) (a.2.val * p + b + j))
        (f (a.1.val * p + b) (a.2.val * p + b + j + 1)) =
        ∑ j ∈ Finset.range l, v (a.1.val * p + b) (a.2.val * p + b + j) := by
      apply Finset.sum_congr rfl; intro j hj
      have hjl := Finset.mem_range.mp hj
      exact (hstep_v (a.1.val * p + b) (by dsimp only [D]; omega) (a.2.val * p + b + j) (by dsimp only [D]; omega)
        (Or.inl (hmod_b a.1.val)) (Or.inl (hmod_b a.1.val))).2
    have hright : ∑ j ∈ Finset.range l, step3 (f (a.1.val * p + b + l) (a.2.val * p + b + j))
        (f (a.1.val * p + b + l) (a.2.val * p + b + j + 1)) =
        ∑ j ∈ Finset.range l, v (a.1.val * p + b + l) (a.2.val * p + b + j) := by
      apply Finset.sum_congr rfl; intro j hj
      have hjl := Finset.mem_range.mp hj
      exact (hstep_v (a.1.val * p + b + l) (by dsimp only [D]; omega) (a.2.val * p + b + j) (by dsimp only [D]; omega)
        (Or.inl (by rw [ha1]; exact hmod_0 (a.1.val + 1)))
        (Or.inl (by rw [ha1]; exact hmod_0 (a.1.val + 1)))).2
    rw [hbot, htop, hleft, hright, stokes_rect u v (a.1.val * p + b) (a.2.val * p + b) l l]
    have hterm : ∀ dx ∈ Finset.range l, ∀ dy ∈ Finset.range l,
        curlSq u v (a.1.val * p + b + dx) (a.2.val * p + b + dy) =
          if dx = 0 ∧ dy = 0 then 6 * z a else 0 := by
      intro dx hdx dy hdy
      have hdx_l := Finset.mem_range.mp hdx
      have hdy_l := Finset.mem_range.mp hdy
      have h1 := hcurl_val (⟨a.1.val * p + b + dx, by dsimp only [D]; omega⟩,
        ⟨a.2.val * p + b + dy, by dsimp only [D]; omega⟩)
      dsimp only at h1
      rw [h1]
      have hp_pos : 0 < p := by dsimp only [p]; omega
      by_cases h00 : dx = 0 ∧ dy = 0
      · rcases h00 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · have hrep_eq : rep a = (⟨a.1.val * p + b + 0, by dsimp only [D]; omega⟩,
              ⟨a.2.val * p + b + 0, by dsimp only [D]; omega⟩) :=
            Prod.ext (Fin.ext (by dsimp only [rep]; omega)) (Fin.ext (by dsimp only [rep]; omega))
          rw [if_pos hrep_eq]
        · intro a' _ hne
          have hrep_ne : rep a' ≠ (⟨a.1.val * p + b + 0, by dsimp only [D]; omega⟩,
              ⟨a.2.val * p + b + 0, by dsimp only [D]; omega⟩) := by
            intro heq
            have h1 := congrArg (fun x => x.1.val) heq
            have h2 := congrArg (fun x => x.2.val) heq
            dsimp only [rep] at h1 h2
            have ha1_eq : a'.1.val = a.1.val := by
              have : a'.1.val * p = a.1.val * p := by omega
              exact Nat.eq_of_mul_eq_mul_right hp_pos this
            have ha2_eq : a'.2.val = a.2.val := by
              have : a'.2.val * p = a.2.val * p := by omega
              exact Nat.eq_of_mul_eq_mul_right hp_pos this
            exact hne (Prod.ext (Fin.ext ha1_eq) (Fin.ext ha2_eq))
          rw [if_neg hrep_ne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [h00, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a' _
        have hrep_ne : rep a' ≠ (⟨a.1.val * p + b + dx, by dsimp only [D]; omega⟩,
            ⟨a.2.val * p + b + dy, by dsimp only [D]; omega⟩) := by
          intro heq
          have h1 := congrArg (fun x => x.1.val) heq
          have h2 := congrArg (fun x => x.2.val) heq
          dsimp only [rep] at h1 h2
          have hdx0 : dx = 0 := by
            have hm1 : (a'.1.val * p + b) % p = b := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
            have hm2 : (a.1.val * p + b + dx) % p = b + dx := by
              rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
            have hmeq : (a'.1.val * p + b) % p = (a.1.val * p + b + dx) % p := congrArg (· % p) h1
            omega
          have hdy0 : dy = 0 := by
            have hm1 : (a'.2.val * p + b) % p = b := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
            have hm2 : (a.2.val * p + b + dy) % p = b + dy := by
              rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
            have hmeq : (a'.2.val * p + b) % p = (a.2.val * p + b + dy) % p := congrArg (· % p) h2
            omega
          exact h00 ⟨hdx0, hdy0⟩
        simp [hrep_ne]
    calc ∑ dx ∈ Finset.range l, ∑ dy ∈ Finset.range l, curlSq u v (a.1.val * p + b + dx) (a.2.val * p + b + dy)
        = ∑ dx ∈ Finset.range l, ∑ dy ∈ Finset.range l, (if dx = 0 ∧ dy = 0 then 6 * z a else 0) := by
            apply Finset.sum_congr rfl; intro dx hdx
            apply Finset.sum_congr rfl; intro dy hdy
            exact hterm dx hdx dy hdy
      _ = 6 * z a := by
            have h0 : 0 ∈ Finset.range l := Finset.mem_range.mpr (by omega)
            rw [Finset.sum_eq_single 0]
            · simp [h0]
            · intro dx _ hdx0; simp [hdx0]
            · intro h; exact False.elim (h h0)

lemma fits_const_iff {s b l : Nat} (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) (k : Nat) :
    let p := b + l
    let h := s * p - b
    (∀ x y i j : Nat, 0 < i → 0 < j → x + i ≤ s → y + j ≤ s →
      6 * (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then k else 0)
        ≤ 2 * ((i - 1) * p + l + (j - 1) * p + l)) ↔
    (6 * k ≤ 4 * l ∧ 6 * k * s * s ≤ 4 * h) := by
  intro p h
  have hsum_ij : ∀ x y i j : Nat, x + i ≤ s → y + j ≤ s →
      (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then k else 0) =
      i * j * k := by
    intro x y i j hxi hyj
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    let Ix : Finset (Fin s) := (Finset.range i).attach.image (fun r => ⟨x + r.1, by have := Finset.mem_range.mp r.2; omega⟩)
    let Iy : Finset (Fin s) := (Finset.range j).attach.image (fun r => ⟨y + r.1, by have := Finset.mem_range.mp r.2; omega⟩)
    have hfilt : Finset.univ.filter (fun a : Fin s × Fin s => x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j) =
        Ix ×ˢ Iy := by
      ext ⟨a1, a2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Ix, Iy,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨a1.val - x, by omega, Fin.ext (by dsimp only; omega)⟩,
               ⟨a2.val - y, by omega, Fin.ext (by dsimp only; omega)⟩⟩
      · rintro ⟨⟨r1, hr1, heq1⟩, ⟨r2, hr2, heq2⟩⟩
        have e1 := congrArg Fin.val heq1; have e2 := congrArg Fin.val heq2
        dsimp only at e1 e2; omega
    rw [hfilt, Finset.card_product]
    have hIx : Ix.card = i := by
      dsimp only [Ix]
      rw [Finset.card_image_of_injective]
      · simp
      · intro r1 r2 heq; apply Subtype.ext; have := congrArg Fin.val heq; dsimp only at this; omega
    have hIy : Iy.card = j := by
      dsimp only [Iy]
      rw [Finset.card_image_of_injective]
      · simp
      · intro r1 r2 heq; apply Subtype.ext; have := congrArg Fin.val heq; dsimp only at this; omega
    rw [hIx, hIy]
  have hh_eq : (s - 1) * p + l = h := by
    have h1 : (s - 1) * p + p = s * p := by
      have hs1 : s = (s - 1) + 1 := by omega
      conv_rhs => rw [hs1]
      ring
    dsimp only [h, p] at h1 ⊢
    omega
  constructor
  · intro hfits
    have h11 := hfits 0 0 1 1 (by omega) (by omega) (by omega) (by omega)
    rw [hsum_ij 0 0 1 1 (by omega) (by omega)] at h11
    simp only [Nat.sub_self, zero_mul, zero_add, one_mul] at h11
    have hss := hfits 0 0 s s (by omega) (by omega) (by omega) (by omega)
    rw [hsum_ij 0 0 s s (by omega) (by omega)] at hss
    refine ⟨by omega, ?_⟩
    have h1 : 6 * (s * s * k) = 6 * k * s * s := by ring
    have h2 : 2 * ((s - 1) * p + l + (s - 1) * p + l) = 4 * h := by omega
    omega
  · rintro ⟨hk1, hks⟩ x y i j hi hj hxi hyj
    rw [hsum_ij x y i j hxi hyj]
    have h1s : 6 * k * s ≤ 2 * (l + h) := by
      have h2s : 2 * s ≤ 1 + s * s := by nlinarith only [hs]
      have hm := Nat.mul_le_mul_left (6 * k) h2s
      have hstep1 : 6 * k * (2 * s) = 2 * (6 * k * s) := by ring
      have hstep2 : 6 * k * (1 + s * s) = 6 * k + 6 * k * s * s := by ring
      omega
    have hI : (1 : Int) ≤ (i : Int) ∧ (i : Int) ≤ (s : Int) := ⟨by exact_mod_cast hi, by exact_mod_cast (by omega : i ≤ s)⟩
    have hJ : (1 : Int) ≤ (j : Int) ∧ (j : Int) ≤ (s : Int) := ⟨by exact_mod_cast hj, by exact_mod_cast (by omega : j ≤ s)⟩
    have hp_int : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by rw [Nat.cast_sub hi]; simp
    have hq_int : ((j - 1 : Nat) : Int) = (j : Int) - 1 := by rw [Nat.cast_sub hj]; simp
    have hsm1_int : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
    have hh_int : ((s : Int) - 1) * (p : Int) + (l : Int) = (h : Int) := by
      have h0 : (((s - 1) * p + l : Nat) : Int) = (h : Int) := by exact_mod_cast hh_eq
      simp only [Nat.cast_add, Nat.cast_mul, hsm1_int] at h0
      exact h0
    let f11 : Int := 4 * (l : Int) - 6 * (k : Int)
    let f1s : Int := 2 * ((l : Int) + (h : Int)) - 6 * (k : Int) * (s : Int)
    let fss : Int := 4 * (h : Int) - 6 * (k : Int) * (s : Int) * (s : Int)
    have hf11 : 0 ≤ f11 := by
      have h0 : ((6 * k : Nat) : Int) ≤ ((4 * l : Nat) : Int) := by exact_mod_cast hk1
      dsimp only [f11]; push_cast at h0; linarith
    have hf1s : 0 ≤ f1s := by
      have h0 : ((6 * k * s : Nat) : Int) ≤ ((2 * (l + h) : Nat) : Int) := by exact_mod_cast h1s
      dsimp only [f1s]; push_cast at h0; linarith
    have hfss : 0 ≤ fss := by
      have h0 : ((6 * k * s * s : Nat) : Int) ≤ ((4 * h : Nat) : Int) := by exact_mod_cast hks
      dsimp only [fss]; push_cast at h0; linarith
    have hcomb : ((s : Int) - 1) ^ 2 * (2 * (((i : Int) - 1) * (p : Int) + (l : Int) + ((j : Int) - 1) * (p : Int) + (l : Int)) -
        6 * (i : Int) * (j : Int) * (k : Int)) =
        ((s : Int) - (i : Int)) * ((s : Int) - (j : Int)) * f11 +
        ((s : Int) - (i : Int)) * ((j : Int) - 1) * f1s +
        ((i : Int) - 1) * ((s : Int) - (j : Int)) * f1s +
        ((i : Int) - 1) * ((j : Int) - 1) * fss := by
      dsimp only [f11, f1s, fss]
      rw [← hh_int]; ring
    have hrhs_nn : 0 ≤ ((s : Int) - (i : Int)) * ((s : Int) - (j : Int)) * f11 +
        ((s : Int) - (i : Int)) * ((j : Int) - 1) * f1s +
        ((i : Int) - 1) * ((s : Int) - (j : Int)) * f1s +
        ((i : Int) - 1) * ((j : Int) - 1) * fss := by
      have t1 : 0 ≤ ((s : Int) - (i : Int)) * ((s : Int) - (j : Int)) * f11 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hf11
      have t2 : 0 ≤ ((s : Int) - (i : Int)) * ((j : Int) - 1) * f1s :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hf1s
      have t3 : 0 ≤ ((i : Int) - 1) * ((s : Int) - (j : Int)) * f1s :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hf1s
      have t4 : 0 ≤ ((i : Int) - 1) * ((j : Int) - 1) * fss :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hfss
      linarith
    have hs1_pos : (0 : Int) < ((s : Int) - 1) ^ 2 := by
      have : (1 : Int) ≤ (s : Int) - 1 := by omega
      nlinarith
    have hdiff_nn : 0 ≤ 2 * (((i : Int) - 1) * (p : Int) + (l : Int) + ((j : Int) - 1) * (p : Int) + (l : Int)) -
        6 * (i : Int) * (j : Int) * (k : Int) := by
      nlinarith
    have hnat_int : ((6 * (i * j * k) : Nat) : Int) ≤ ((2 * ((i - 1) * p + l + (j - 1) * p + l) : Nat) : Int) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hp_int, hq_int]
      linarith
    exact_mod_cast hnat_int

end PEqualNP.Outside.L_lib_1929_aux

theorem PEqualNP.Outside.L_lib_1929 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let h := s*p-b
  let C := Nat → Nat → Fin 3
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let step := fun (a c : Fin 3) => if (a.val+1)%3 = c.val then (1 : Int) else -1
  let hx := fun (f : C) (x y n : Nat) => ∑ i ∈ Finset.range n, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y n : Nat) => ∑ i ∈ Finset.range n, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y n : Nat) =>
    hx f x y n + vy f (x+n) y n - hx f x (y+n) n - vy f x y n
  let F := Fin s × Fin s
  let realize := fun (z : F → Int) => ∃ f : C, legal mesh f ∧
    ∀ a : F, around f (a.1.val*p+b) (a.2.val*p+b) l = 6*z a
  let full := fun (q : F → Nat) => ∀ z : F → Int, (∀ a, |z a| ≤ (q a : Int)) → realize z
  let fits := fun (q : F → Nat) => ∀ x y i j : Nat, 0 < i → 0 < j → x+i ≤ s → y+j ≤ s →
    6 * (∑ a : F, if x ≤ a.1.val ∧ a.1.val < x+i ∧ y ≤ a.2.val ∧ a.2.val < y+j then q a else 0)
      ≤ 2*((i-1)*p+l+(j-1)*p+l)
  (∀ q : F → Nat, (realize (fun a => (q a : Int)) ↔ fits q) ∧ (full q ↔ fits q)) ∧
    (∀ k : Nat, full (fun _ => k) ↔ 6*k ≤ 4*l ∧ 6*k*s*s ≤ 4*h) := by
  intro s b l hs hb hl p D h C mesh legal step hx vy around F realize full fits
  have hstep_eq : ∀ a c : Fin 3, step a c = PEqualNP.Outside.L_lib_1929_aux.step3 a c := by
    intro a c
    dsimp only [step, PEqualNP.Outside.L_lib_1929_aux.step3]
    by_cases h1 : (a.val + 1) % 3 = c.val
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
  have hmain : ∀ q : F → Nat, (realize (fun a => (q a : Int)) ↔ fits q) ∧ (full q ↔ fits q) := by
    intro q
    have hrf : realize (fun a => (q a : Int)) → fits q := by
      rintro ⟨f, hleg, har⟩ x y i j hi hj hxi hyj
      have har' : ∀ a : Fin s × Fin s,
          (∑ ii ∈ Finset.range l, PEqualNP.Outside.L_lib_1929_aux.step3
            (f (a.1.val * (b + l) + b + ii) (a.2.val * (b + l) + b))
            (f (a.1.val * (b + l) + b + ii + 1) (a.2.val * (b + l) + b))) +
          (∑ jj ∈ Finset.range l, PEqualNP.Outside.L_lib_1929_aux.step3
            (f (a.1.val * (b + l) + b + l) (a.2.val * (b + l) + b + jj))
            (f (a.1.val * (b + l) + b + l) (a.2.val * (b + l) + b + jj + 1))) -
          (∑ ii ∈ Finset.range l, PEqualNP.Outside.L_lib_1929_aux.step3
            (f (a.1.val * (b + l) + b + ii) (a.2.val * (b + l) + b + l))
            (f (a.1.val * (b + l) + b + ii + 1) (a.2.val * (b + l) + b + l))) -
          (∑ jj ∈ Finset.range l, PEqualNP.Outside.L_lib_1929_aux.step3
            (f (a.1.val * (b + l) + b) (a.2.val * (b + l) + b + jj))
            (f (a.1.val * (b + l) + b) (a.2.val * (b + l) + b + jj + 1))) = 6 * (q a : Int) := by
        intro a
        have ha := har a
        dsimp only [around, hx, vy, p] at ha
        simpa only [hstep_eq] using ha
      have hres := PEqualNP.Outside.L_lib_1929_aux.realize_imp_fits hs hb hl q f hleg har' x y i j hi hj hxi hyj
      convert hres using 2
      apply Finset.sum_congr rfl; intro a _
      by_cases hc : x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    have hff : fits q → full q := by
      intro hfq z hz
      have hfq' : ∀ x y i j : Nat, 0 < i → 0 < j → x + i ≤ s → y + j ≤ s →
          6 * (∑ a : Fin s × Fin s, if x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j then q a else 0)
            ≤ 2 * ((i - 1) * (b + l) + l + (j - 1) * (b + l) + l) := by
        intro x y i j hi hj hxi hyj
        convert hfq x y i j hi hj hxi hyj using 2
        apply Finset.sum_congr rfl; intro a _
        by_cases hc : x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
      obtain ⟨f, hleg, har⟩ := PEqualNP.Outside.L_lib_1929_aux.fits_imp_realize hs hb hl q z hz hfq'
      refine ⟨f, hleg, ?_⟩
      intro a
      dsimp only [around, hx, vy, p]
      simpa only [hstep_eq] using har a
    have hfr : full q → realize (fun a => (q a : Int)) := by
      intro hfq
      exact hfq (fun a => (q a : Int)) (fun a => by rw [abs_of_nonneg (Nat.cast_nonneg _)])
    exact ⟨⟨hrf, fun hfq => hfr (hff hfq)⟩, ⟨fun hfq => hrf (hfr hfq), hff⟩⟩
  refine ⟨hmain, ?_⟩
  intro k
  rw [(hmain (fun _ => k)).2]
  have hfc := PEqualNP.Outside.L_lib_1929_aux.fits_const_iff hs hb hl k
  constructor
  · intro hfk
    apply hfc.mp
    intro x y i j hi hj hxi hyj
    convert hfk x y i j hi hj hxi hyj using 2
    apply Finset.sum_congr rfl; intro a _
    by_cases hc : x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  · intro hcond x y i j hi hj hxi hyj
    convert hfc.mpr hcond x y i j hi hj hxi hyj using 2
    apply Finset.sum_congr rfl; intro a _
    by_cases hc : x ≤ a.1.val ∧ a.1.val < x + i ∧ y ≤ a.2.val ∧ a.2.val < y + j
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
