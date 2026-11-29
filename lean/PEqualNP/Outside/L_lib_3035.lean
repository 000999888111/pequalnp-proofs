import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_3035

open Classical in
noncomputable def lastIdx {n : Nat} (E : Finset (Fin n × Fin n)) (u : Fin n) : Nat :=
  (insert u.val (((Finset.univ : Finset (Fin n)).filter (fun v => (u, v) ∈ E)).image Fin.val)).max'
    (Finset.insert_nonempty _ _)

lemma le_lastIdx {n : Nat} (E : Finset (Fin n × Fin n)) (u : Fin n) :
    u.val ≤ lastIdx E u := by
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma lastIdx_lt {n : Nat} (E : Finset (Fin n × Fin n)) (u : Fin n) :
    lastIdx E u < n := by
  have hmem := Finset.max'_mem _ (Finset.insert_nonempty u.val
    (((Finset.univ : Finset (Fin n)).filter (fun v => (u, v) ∈ E)).image Fin.val))
  change lastIdx E u ∈ _ at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · rw [h]; exact u.isLt
  · rcases Finset.mem_image.mp h with ⟨v, _, hv⟩
    rw [← hv]; exact v.isLt

lemma edge_le_lastIdx {n : Nat} (E : Finset (Fin n × Fin n)) {u v : Fin n} (h : (u, v) ∈ E) :
    v.val ≤ lastIdx E u := by
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

lemma lastIdx_witness {n : Nat} (E : Finset (Fin n × Fin n)) (u : Fin n) :
    lastIdx E u = u.val ∨ ∃ v : Fin n, (u, v) ∈ E ∧ v.val = lastIdx E u := by
  have hmem := Finset.max'_mem _ (Finset.insert_nonempty u.val
    (((Finset.univ : Finset (Fin n)).filter (fun v => (u, v) ∈ E)).image Fin.val))
  change lastIdx E u ∈ _ at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · exact Or.inl h
  · rcases Finset.mem_image.mp h with ⟨v, hv, hveq⟩
    exact Or.inr ⟨v, (Finset.mem_filter.mp hv).2, hveq⟩

def roundEvents (n : Nat) (last : Fin n → Nat) (m : Fin n) : List (Bool × Fin n) :=
  (true, m) :: ((List.finRange n).filter (fun u => decide (last u = m.val))).map (fun u => (false, u))

def allEvents (n : Nat) (last : Fin n → Nat) : List (Bool × Fin n) :=
  (List.finRange n).flatMap (roundEvents n last)

lemma mem_roundEvents {n : Nat} (last : Fin n → Nat) (m : Fin n) (x : Bool × Fin n) :
    x ∈ roundEvents n last m ↔ x = (true, m) ∨ (x.1 = false ∧ last x.2 = m.val) := by
  unfold roundEvents
  simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hu⟩
  · rintro (rfl | ⟨hx1, hx2⟩)
    · exact Or.inl rfl
    · right
      refine ⟨x.2, hx2, ?_⟩
      cases x; simp_all

lemma mem_allEvents {n : Nat} (last : Fin n → Nat) (hlast : ∀ u, last u < n) (x : Bool × Fin n) :
    x ∈ allEvents n last := by
  unfold allEvents
  rw [List.mem_flatMap]
  rcases x with ⟨b, u⟩
  cases b
  · refine ⟨⟨last u, hlast u⟩, List.mem_finRange _, ?_⟩
    rw [mem_roundEvents]
    exact Or.inr ⟨rfl, rfl⟩
  · refine ⟨u, List.mem_finRange _, ?_⟩
    rw [mem_roundEvents]
    exact Or.inl rfl

lemma roundEvents_nodup {n : Nat} (last : Fin n → Nat) (m : Fin n) :
    (roundEvents n last m).Nodup := by
  unfold roundEvents
  rw [List.nodup_cons]
  constructor
  · simp
  · apply List.Nodup.map
    · intro a b h; injection h
    · exact (List.nodup_finRange n).filter _

lemma allEvents_nodup {n : Nat} (last : Fin n → Nat) : (allEvents n last).Nodup := by
  unfold allEvents
  rw [List.nodup_flatMap]
  refine ⟨fun m _ => roundEvents_nodup last m, ?_⟩
  have hpw : (List.finRange n).Pairwise (· ≠ ·) := List.nodup_finRange n
  refine hpw.imp_of_mem ?_
  intro m1 _ m2 _ hne x hx1 hx2
  rw [mem_roundEvents] at hx1 hx2
  rcases hx1 with rfl | ⟨hx1, hl1⟩ <;> rcases hx2 with h | ⟨hx2, hl2⟩
  · injection h with _ hm; exact hne hm
  · simp at hx2
  · rw [h] at hx1; simp at hx1
  · exact hne (Fin.ext (hl1.symm.trans hl2))

lemma allEvents_length {n : Nat} (last : Fin n → Nat) (hlast : ∀ u, last u < n) :
    (allEvents n last).length = 2 * n := by
  have hnd := allEvents_nodup last
  have hcard : (allEvents n last).toFinset.card = (allEvents n last).length :=
    List.toFinset_card_of_nodup hnd
  have huniv : (allEvents n last).toFinset = Finset.univ := by
    ext x
    simp [mem_allEvents last hlast x]
  rw [← hcard, huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

def eventRound {n : Nat} (last : Fin n → Nat) : Bool × Fin n → Nat
  | (true, u) => u.val
  | (false, u) => last u

lemma idxOf_lt_of_round_lt {n : Nat} (last : Fin n → Nat) (hlast : ∀ u, last u < n)
    (x y : Bool × Fin n)
    (hord : eventRound last x < eventRound last y ∨
      (eventRound last x = eventRound last y ∧ x.1 = true ∧ y.1 = false)) :
    ∀ t : Nat, y ∈ (allEvents n last).take t → x ∈ (allEvents n last).take t := by
  have hmem_prefix : ∀ (L : List (Fin n)) (a b : Fin n),
      L.Pairwise (fun i j => i.val < j.val) → a ∈ L → b ∈ L → a.val < b.val →
      ∀ (fx : Bool × Fin n) (fy : Bool × Fin n),
      fx ∈ roundEvents n last a → fy ∈ roundEvents n last b →
      ∀ t : Nat, fy ∈ (L.flatMap (roundEvents n last)).take t →
        fx ∈ (L.flatMap (roundEvents n last)).take t := by
    intro L
    induction L with
    | nil => intro _ _ _ ha; simp at ha
    | cons m rest ih =>
      intro a b hpw ha hb hab fx fy hfx hfy t hyt
      rw [List.pairwise_cons] at hpw
      rw [List.flatMap_cons, List.take_append] at hyt ⊢
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · have hnot : fy ∉ roundEvents n last a := by
            intro hmem
            rw [mem_roundEvents] at hfy hmem
            rcases hfy with rfl | ⟨hfy1, hl⟩ <;> rcases hmem with h | ⟨h', hl'⟩
            · injection h with _ heq; subst heq; omega
            · simp at h'
            · rw [h] at hfy1; simp at hfy1
            · omega
          rcases List.mem_append.mp hyt with h1 | h2
          · exact absurd (List.mem_of_mem_take h1) hnot
          · have hge : (roundEvents n last a).length ≤ t := by
              by_contra hlt
              have h0 : t - (roundEvents n last a).length = 0 := by omega
              rw [h0, List.take_zero] at h2
              simp at h2
            apply List.mem_append_left
            rw [List.take_of_length_le hge]
            exact hfx
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have hma := hpw.1 a ha'
          omega
        · have hnot : fy ∉ roundEvents n last m := by
            intro hmem
            have hmb := hpw.1 b hb'
            rw [mem_roundEvents] at hfy hmem
            rcases hfy with rfl | ⟨hfy1, hl⟩ <;> rcases hmem with h | ⟨h', hl'⟩
            · injection h with _ heq; subst heq; omega
            · simp at h'
            · rw [h] at hfy1; simp at hfy1
            · omega
          rcases List.mem_append.mp hyt with h1 | h2
          · exact absurd (List.mem_of_mem_take h1) hnot
          · apply List.mem_append_right
            exact ih a b hpw.2 ha' hb' hab fx fy hfx hfy (t - (roundEvents n last m).length) h2
  have hmem_same : ∀ (L : List (Fin n)) (m : Fin n),
      L.Nodup → m ∈ L →
      ∀ (fx fy : Bool × Fin n),
      fx = (true, m) → fy ∈ roundEvents n last m →
      ∀ t : Nat, fy ∈ (L.flatMap (roundEvents n last)).take t →
        fx ∈ (L.flatMap (roundEvents n last)).take t := by
    intro L
    induction L with
    | nil => intro _ _ hm; simp at hm
    | cons a rest ih =>
      intro m hnd hm fx fy hfx hfy t hyt
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.take_append] at hyt ⊢
      rcases List.mem_cons.mp hm with rfl | hm'
      · apply List.mem_append_left
        have hpos : 0 < t := by
          cases t with
          | zero => simp at hyt
          | succ k => omega
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
        unfold roundEvents
        simp [hfx]
      · have hne : a ≠ m := fun h => hnd.1 (h ▸ hm')
        have hnot : fy ∉ roundEvents n last a := by
          intro hmem
          rw [mem_roundEvents] at hfy hmem
          rcases hfy with rfl | ⟨hfy1, hl⟩ <;> rcases hmem with h | ⟨h', hl'⟩
          · injection h with _ heq; exact hne heq.symm
          · simp at h'
          · rw [h] at hfy1; simp at hfy1
          · exact hne (Fin.ext (hl'.symm.trans hl))
        rcases List.mem_append.mp hyt with h1 | h2
        · exact absurd (List.mem_of_mem_take h1) hnot
        · apply List.mem_append_right
          exact ih m hnd.2 hm' fx fy hfx hfy (t - (roundEvents n last a).length) h2
  have hpw_fr : (List.finRange n).Pairwise (fun i j : Fin n => i.val < j.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  intro t hyt
  have hrx : eventRound last x < n := by
    rcases x with ⟨b, u⟩; cases b
    · exact hlast u
    · exact u.isLt
  have hry : eventRound last y < n := by
    rcases y with ⟨b, u⟩; cases b
    · exact hlast u
    · exact u.isLt
  let ax : Fin n := ⟨eventRound last x, hrx⟩
  let ay : Fin n := ⟨eventRound last y, hry⟩
  have hfx : x ∈ roundEvents n last ax := by
    rcases x with ⟨b, u⟩; cases b
    · rw [mem_roundEvents]; exact Or.inr ⟨rfl, rfl⟩
    · rw [mem_roundEvents]; exact Or.inl (by simp [ax, eventRound])
  have hfy : y ∈ roundEvents n last ay := by
    rcases y with ⟨b, u⟩; cases b
    · rw [mem_roundEvents]; exact Or.inr ⟨rfl, rfl⟩
    · rw [mem_roundEvents]; exact Or.inl (by simp [ay, eventRound])
  rcases hord with hlt | ⟨heq, hx1, hy1⟩
  · exact hmem_prefix (List.finRange n) ax ay hpw_fr (List.mem_finRange ax) (List.mem_finRange ay) hlt x y hfx hfy t hyt
  · have haxay : ax = ay := Fin.ext heq
    rw [← haxay] at hfy
    have hxeq : x = (true, ax) := by
      rcases x with ⟨b, u⟩; dsimp at hx1; subst hx1
      simp [ax, eventRound]
    exact hmem_same (List.finRange n) ax (List.nodup_finRange n) (List.mem_finRange ax) x y hxeq hfy t hyt

lemma discrete_ivt (N : Nat) (f : Nat → Int)
    (hstep : ∀ t < N, f (t + 1) = f t + 1 ∨ f (t + 1) = f t - 1)
    (hend : f N = -f 0) : ∃ t ≤ N, f t = 0 := by
  have hgen : ∀ (k : Nat), k ≤ N →
      (f 0 ≤ 0 ∧ 0 ≤ f k → ∃ t ≤ k, f t = 0) ∧
      (0 ≤ f 0 ∧ f k ≤ 0 → ∃ t ≤ k, f t = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      constructor <;> (intro ⟨h1, h2⟩; exact ⟨0, le_refl 0, by omega⟩)
    | succ k ih =>
      intro hk
      have ⟨ih1, ih2⟩ := ih (by omega)
      have hs := hstep k (by omega)
      constructor
      · intro ⟨h0, hsucc⟩
        by_cases hfk : 0 ≤ f k
        · obtain ⟨t, ht, hft⟩ := ih1 ⟨h0, hfk⟩
          exact ⟨t, by omega, hft⟩
        · exact ⟨k + 1, le_refl _, by omega⟩
      · intro ⟨h0, hsucc⟩
        by_cases hfk : f k ≤ 0
        · obtain ⟨t, ht, hft⟩ := ih2 ⟨h0, hfk⟩
          exact ⟨t, by omega, hft⟩
        · exact ⟨k + 1, le_refl _, by omega⟩
  have ⟨h1, h2⟩ := hgen N (le_refl N)
  by_cases h0 : f 0 ≤ 0
  · exact h1 ⟨h0, by omega⟩
  · exact h2 ⟨by omega, by omega⟩

theorem main_proof (n w : Nat) (E : Finset (Fin n × Fin n)) (L : Finset (Fin n)) :
    let V := Fin n
    let U := (Finset.univ : Finset V)
    let cover := fun (C : Finset V) => ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C
    let front := fun (m : Nat) =>
      @Finset.filter V (fun u => u.val < m ∧ ∃ v : V, (u,v) ∈ E ∧ m ≤ v.val)
        (fun _ => Classical.propDecidable _) U
    let dist := fun (S T : Finset V) => (S \ T).card + (T \ S).card
    (∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) →
    (∀ m : Nat, m ≤ n → (front m).card ≤ w) →
    ∃ P : Nat → Finset V × Finset V,
      P 0 = (L, U \ L) ∧ P (2*n) = (U \ L, L) ∧
      (∀ t : Nat, t ≤ 2*n → cover (P t).1 ∧ cover (P t).2 ∧
        (P t).1 ∪ (P t).2 = U ∧ ((P t).1 ∩ (P t).2).card ≤ w+1) ∧
      (∀ t : Nat, t < 2*n →
        dist (P t).1 (P (t+1)).1 + dist (P t).2 (P (t+1)).2 = 1) ∧
      ∃ t : Nat, t ≤ 2*n ∧ (P t).1.card = (P t).2.card ∧
        (P t).1.card ≤ (n+w+1)/2 := by
  classical
  intro V U cover front dist hE hfront
  let last : V → Nat := PEqualNP.Outside.L_lib_3035.lastIdx E
  have hle_last : ∀ u : V, u.val ≤ last u := PEqualNP.Outside.L_lib_3035.le_lastIdx E
  have hlast_lt : ∀ u : V, last u < n := PEqualNP.Outside.L_lib_3035.lastIdx_lt E
  let ev : List (Bool × V) := PEqualNP.Outside.L_lib_3035.allEvents n last
  have hev_nd : ev.Nodup := PEqualNP.Outside.L_lib_3035.allEvents_nodup last
  have hev_len : ev.length = 2 * n := PEqualNP.Outside.L_lib_3035.allEvents_length last hlast_lt
  have hev_mem : ∀ x : Bool × V, x ∈ ev := PEqualNP.Outside.L_lib_3035.mem_allEvents last hlast_lt
  let added : Nat → V → Prop := fun t u => (true, u) ∈ ev.take t
  let rel : Nat → V → Prop := fun t u => (false, u) ∈ ev.take t
  have hrel_add : ∀ t u, rel t u → added t u := by
    intro t u hru
    apply PEqualNP.Outside.L_lib_3035.idxOf_lt_of_round_lt last hlast_lt (true, u) (false, u) _ t hru
    dsimp [PEqualNP.Outside.L_lib_3035.eventRound]
    have hle := hle_last u
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, rfl, rfl⟩
  have hadd_mono : ∀ t u v, u.val < v.val → added t v → added t u := by
    intro t u v huv htv
    exact PEqualNP.Outside.L_lib_3035.idxOf_lt_of_round_lt last hlast_lt (true, u) (true, v) (Or.inl huv) t htv
  have hrel_edge_add : ∀ t u v, (u, v) ∈ E → rel t u → added t v := by
    intro t u v huv hru
    apply PEqualNP.Outside.L_lib_3035.idxOf_lt_of_round_lt last hlast_lt (true, v) (false, u) _ t hru
    dsimp [PEqualNP.Outside.L_lib_3035.eventRound]
    have hle := PEqualNP.Outside.L_lib_3035.edge_le_lastIdx E huv
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, rfl, rfl⟩
  have hrel_of_lt_add : ∀ t u v, last u < v.val → added t v → rel t u := by
    intro t u v hlt htv
    exact PEqualNP.Outside.L_lib_3035.idxOf_lt_of_round_lt last hlast_lt (false, u) (true, v) (Or.inl hlt) t htv
  let A : Nat → Finset V := fun t => U.filter (fun u => (u ∈ L ∧ ¬ rel t u) ∨ (u ∉ L ∧ added t u))
  let B : Nat → Finset V := fun t => U.filter (fun u => (u ∉ L ∧ ¬ rel t u) ∨ (u ∈ L ∧ added t u))
  let P : Nat → Finset V × Finset V := fun t => (A t, B t)
  have hP0 : P 0 = (L, U \ L) := by
    apply Prod.ext
    · ext u; simp [P, A, U, added, rel]
    · ext u; simp [P, B, U, added, rel]
  have hP2n : P (2 * n) = (U \ L, L) := by
    have htake : ev.take (2 * n) = ev := by rw [← hev_len, List.take_length]
    apply Prod.ext
    · ext u; simp [P, A, U, added, rel, htake, hev_mem]
    · ext u; simp [P, B, U, added, rel, htake, hev_mem]
  have hinv : ∀ t : Nat, t ≤ 2 * n → cover (P t).1 ∧ cover (P t).2 ∧
      (P t).1 ∪ (P t).2 = U ∧ ((P t).1 ∩ (P t).2).card ≤ w + 1 := by
    intro t ht
    have hcovA : cover (A t) := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hlt, hbip⟩ := hE (u, v) huv
      dsimp at hlt hbip ⊢
      by_cases hru : rel t u
      · have hau : added t u := hrel_add t u hru
        have hav : added t v := hrel_edge_add t u v huv hru
        by_cases huL : u ∈ L
        · right
          have hvL : v ∉ L := hbip.mp huL
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvL, hav⟩⟩
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨huL, hau⟩⟩
      · by_cases huL : u ∈ L
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huL, hru⟩⟩
        · have hvL : v ∈ L := by by_contra h; exact huL (hbip.mpr h)
          by_cases hrv : rel t v
          · left
            have hau : added t u := hadd_mono t u v hlt (hrel_add t v hrv)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨huL, hau⟩⟩
          · right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hvL, hrv⟩⟩
    have hcovB : cover (B t) := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hlt, hbip⟩ := hE (u, v) huv
      dsimp at hlt hbip ⊢
      by_cases hru : rel t u
      · have hau : added t u := hrel_add t u hru
        have hav : added t v := hrel_edge_add t u v huv hru
        by_cases huL : u ∈ L
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨huL, hau⟩⟩
        · right
          have hvL : v ∈ L := by by_contra h; exact huL (hbip.mpr h)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvL, hav⟩⟩
      · by_cases huL : u ∈ L
        · have hvL : v ∉ L := hbip.mp huL
          by_cases hrv : rel t v
          · left
            have hau : added t u := hadd_mono t u v hlt (hrel_add t v hrv)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨huL, hau⟩⟩
          · right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hvL, hrv⟩⟩
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huL, hru⟩⟩
    have hunion : A t ∪ B t = U := by
      ext u
      simp only [A, B, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases huL : u ∈ L <;> by_cases hru : rel t u
      · right; right; exact ⟨huL, hrel_add t u hru⟩
      · left; left; exact ⟨huL, hru⟩
      · left; right; exact ⟨huL, hrel_add t u hru⟩
      · right; left; exact ⟨huL, hru⟩
    have hinter_eq : A t ∩ B t = U.filter (fun u => added t u ∧ ¬ rel t u) := by
      ext u
      simp only [A, B, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huL : u ∈ L <;> simp [huL, and_comm]
    have hinter_card : (A t ∩ B t).card ≤ w + 1 := by
      rw [hinter_eq]
      let S_add := U.filter (fun u => added t u)
      by_cases hne : S_add.Nonempty
      · let umax := S_add.max' hne
        have humax_mem : umax ∈ S_add := Finset.max'_mem S_add hne
        have humax_add : added t umax := (Finset.mem_filter.mp humax_mem).2
        have hsub : U.filter (fun u => added t u ∧ ¬ rel t u) ⊆ insert umax (front umax.val) := by
          intro u hu
          have ⟨hau, hnru⟩ := (Finset.mem_filter.mp hu).2
          have hle : u ≤ umax := Finset.le_max' S_add u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩)
          rcases lt_or_eq_of_le hle with hlt | rfl
          · apply Finset.mem_insert_of_mem
            refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, hlt, ?_⟩
            have hge : umax.val ≤ last u := by
              by_contra hlt'
              exact hnru (hrel_of_lt_add t u umax (by omega) humax_add)
            rcases PEqualNP.Outside.L_lib_3035.lastIdx_witness E u with heq | ⟨v, huv, hveq⟩
            · have : u.val < umax.val := hlt
              change last u = u.val at heq
              omega
            · exact ⟨v, huv, by change v.val = last u at hveq; omega⟩
          · exact Finset.mem_insert_self _ _
        have hle1 := Finset.card_le_card hsub
        have hle2 := Finset.card_insert_le umax (front umax.val)
        have hle3 := hfront umax.val (le_of_lt umax.isLt)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hemp : U.filter (fun u => added t u ∧ ¬ rel t u) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hau : added t u := (Finset.mem_filter.mp hu).2.1
          have : u ∈ S_add := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩
          rw [hne] at this
          exact Finset.notMem_empty _ this
        rw [hemp]; simp
    exact ⟨hcovA, hcovB, hunion, hinter_card⟩
  have hstep : ∀ t : Nat, t < 2 * n →
      dist (P t).1 (P (t + 1)).1 + dist (P t).2 (P (t + 1)).2 = 1 := by
    intro t ht
    have htlen : t < ev.length := by omega
    have htake_succ : ev.take (t + 1) = ev.take t ++ [ev[t]'htlen] := List.take_succ_eq_append_getElem htlen
    have hnot_in : ev[t]'htlen ∉ ev.take t := by
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hlen_take : (ev.take t).length = t := List.length_take_of_le (le_of_lt htlen)
      have hjlt : j < t := by omega
      have hev_eq : ev[j]'(by omega) = ev[t]'htlen := by
        simpa [List.getElem_take] using hjeq
      have hidx := (List.nodup_iff_injective_getElem.mp hev_nd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, htlen⟩) hev_eq
      simp at hidx
      omega
    rcases hevt : ev[t]'htlen with ⟨b0, u0⟩
    rw [hevt] at htake_succ hnot_in
    have hmem_succ : ∀ x, x ∈ ev.take (t + 1) ↔ x ∈ ev.take t ∨ x = (b0, u0) := by
      intro x; rw [htake_succ]; simp
    cases b0
    · have hadd_eq : ∀ x, added (t + 1) x ↔ added t x := by
        intro x; simp [added, hmem_succ]
      have hrel_eq : ∀ x, rel (t + 1) x ↔ rel t x ∨ x = u0 := by
        intro x; simp [rel, hmem_succ]
      have hnr : ¬ rel t u0 := hnot_in
      have ha0 : added t u0 := by
        have hr1 : rel (t + 1) u0 := (hrel_eq u0).mpr (Or.inr rfl)
        exact (hadd_eq u0).mp (hrel_add (t + 1) u0 hr1)
      by_cases huL : u0 ∈ L
      · have hA_eq : A (t + 1) = (A t).erase u0 := by
          ext x
          simp only [A, U, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have hB_eq : B (t + 1) = B t := by
          ext x
          simp only [B, U, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have huA : u0 ∈ A t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huL, hnr⟩⟩
        change dist (A t) (A (t + 1)) + dist (B t) (B (t + 1)) = 1
        rw [hA_eq, hB_eq]
        have hd1 : dist (A t) ((A t).erase u0) = 1 := by
          unfold dist
          have hs1 : (A t) \ ((A t).erase u0) = {u0} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases h : x = u0 <;> simp [h, huA]
          have hs2 : ((A t).erase u0) \ (A t) = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]; exact Finset.erase_subset _ _
          rw [hs1, hs2]; simp
        have hd2 : dist (B t) (B t) = 0 := by simp [dist]
        omega
      · have hA_eq : A (t + 1) = A t := by
          ext x
          simp only [A, U, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have hB_eq : B (t + 1) = (B t).erase u0 := by
          ext x
          simp only [B, U, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have huB : u0 ∈ B t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huL, hnr⟩⟩
        change dist (A t) (A (t + 1)) + dist (B t) (B (t + 1)) = 1
        rw [hA_eq, hB_eq]
        have hd1 : dist (A t) (A t) = 0 := by simp [dist]
        have hd2 : dist (B t) ((B t).erase u0) = 1 := by
          unfold dist
          have hs1 : (B t) \ ((B t).erase u0) = {u0} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases h : x = u0 <;> simp [h, huB]
          have hs2 : ((B t).erase u0) \ (B t) = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]; exact Finset.erase_subset _ _
          rw [hs1, hs2]; simp
        omega
    · have hadd_eq : ∀ x, added (t + 1) x ↔ added t x ∨ x = u0 := by
        intro x; simp [added, hmem_succ]
      have hrel_eq : ∀ x, rel (t + 1) x ↔ rel t x := by
        intro x; simp [rel, hmem_succ]
      have hna : ¬ added t u0 := hnot_in
      by_cases huL : u0 ∈ L
      · have hA_eq : A (t + 1) = A t := by
          ext x
          simp only [A, U, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have hB_eq : B (t + 1) = insert u0 (B t) := by
          ext x
          simp only [B, U, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have huB : u0 ∉ B t := by
          simp [B, U, huL, hna]
        change dist (A t) (A (t + 1)) + dist (B t) (B (t + 1)) = 1
        rw [hA_eq, hB_eq]
        have hd1 : dist (A t) (A t) = 0 := by simp [dist]
        have hd2 : dist (B t) (insert u0 (B t)) = 1 := by
          unfold dist
          have hs1 : (B t) \ insert u0 (B t) = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_insert _ _
          have hs2 : insert u0 (B t) \ (B t) = {u0} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            by_cases h : x = u0 <;> simp [h, huB]
          rw [hs1, hs2]; simp
        omega
      · have hA_eq : A (t + 1) = insert u0 (A t) := by
          ext x
          simp only [A, U, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have hB_eq : B (t + 1) = B t := by
          ext x
          simp only [B, U, Finset.mem_filter, Finset.mem_univ, true_and, hadd_eq, hrel_eq]
          by_cases hxu : x = u0
          · subst hxu; simp [huL]
          · simp [hxu]
        have huA : u0 ∉ A t := by
          simp [A, U, huL, hna]
        change dist (A t) (A (t + 1)) + dist (B t) (B (t + 1)) = 1
        rw [hA_eq, hB_eq]
        have hd1 : dist (A t) (insert u0 (A t)) = 1 := by
          unfold dist
          have hs1 : (A t) \ insert u0 (A t) = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_insert _ _
          have hs2 : insert u0 (A t) \ (A t) = {u0} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            by_cases h : x = u0 <;> simp [h, huA]
          rw [hs1, hs2]; simp
        have hd2 : dist (B t) (B t) = 0 := by simp [dist]
        omega
  refine ⟨P, hP0, hP2n, hinv, hstep, ?_⟩
  let f : Nat → Int := fun t => ((P t).1.card : Int) - ((P t).2.card : Int)
  have hf_end : f (2 * n) = -f 0 := by
    simp only [f, hP0, hP2n]
    omega
  have hf_step : ∀ t < 2 * n, f (t + 1) = f t + 1 ∨ f (t + 1) = f t - 1 := by
    intro t ht
    have h1 := hstep t ht
    have hcard_diff : ∀ S T : Finset V,
        (T.card : Int) - (S.card : Int) = ((T \ S).card : Int) - ((S \ T).card : Int) := by
      intro S T
      have hS := Finset.card_sdiff_add_card_inter S T
      have hT := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at hT
      omega
    have hdA := hcard_diff (P t).1 (P (t + 1)).1
    have hdB := hcard_diff (P t).2 (P (t + 1)).2
    dsimp [dist] at h1
    dsimp [f]
    omega
  obtain ⟨t0, ht0, hft0⟩ := PEqualNP.Outside.L_lib_3035.discrete_ivt (2 * n) f hf_step hf_end
  have heq_card : (P t0).1.card = (P t0).2.card := by
    dsimp [f] at hft0; omega
  obtain ⟨_, _, hun, hin⟩ := hinv t0 ht0
  have hsum_card : (P t0).1.card + (P t0).2.card = ((P t0).1 ∪ (P t0).2).card + ((P t0).1 ∩ (P t0).2).card :=
    (Finset.card_union_add_card_inter (P t0).1 (P t0).2).symm
  rw [hun] at hsum_card
  have hUcard : U.card = n := by simp [U, V]
  rw [hUcard] at hsum_card
  refine ⟨t0, ht0, heq_card, by omega⟩

end PEqualNP.Outside.L_lib_3035

theorem PEqualNP.Outside.L_lib_3035 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n w : Nat,
  let V := Fin n
  let U := (Finset.univ : Finset V)
  ∀ (E : Finset (V × V)) (L : Finset V),
    let cover := fun (C : Finset V) => ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C
    let front := fun (m : Nat) =>
      U.filter (fun u => u.val < m ∧ ∃ v : V, (u,v) ∈ E ∧ m ≤ v.val)
    let dist := fun (S T : Finset V) => (S \ T).card + (T \ S).card
    (∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) →
    (∀ m : Nat, m ≤ n → (front m).card ≤ w) →
    ∃ P : Nat → Finset V × Finset V,
      P 0 = (L, U \ L) ∧ P (2*n) = (U \ L, L) ∧
      (∀ t : Nat, t ≤ 2*n → cover (P t).1 ∧ cover (P t).2 ∧
        (P t).1 ∪ (P t).2 = U ∧ ((P t).1 ∩ (P t).2).card ≤ w+1) ∧
      (∀ t : Nat, t < 2*n →
        dist (P t).1 (P (t+1)).1 + dist (P t).2 (P (t+1)).2 = 1) ∧
      ∃ t : Nat, t ≤ 2*n ∧ (P t).1.card = (P t).2.card ∧
        (P t).1.card ≤ (n+w+1)/2) := by
  intro n w V U E L cover front dist hE hfront
  obtain ⟨P, hP0, hP2n, hinv, hstep, hbal⟩ :=
    PEqualNP.Outside.L_lib_3035.main_proof n w E L hE hfront
  refine ⟨P, ?_, ?_, ?_, ?_, hbal⟩
  · convert hP0
  · convert hP2n
  · intro t ht
    obtain ⟨c1, c2, hun, hin⟩ := hinv t ht
    exact ⟨c1, c2, by convert hun, by convert hin⟩
  · intro t ht
    dsimp [dist]
    convert hstep t ht using 2
    · congr 1 <;> (congr 1; ext x; simp)
    · congr 1 <;> (congr 1; ext x; simp)
