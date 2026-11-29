import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat

namespace PEqualNP.Outside.L_lib_2141_aux

open Classical

section ListWalks

variable {α : Type*}

private def walkWeight (w : α → α → ℕ) : List α → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + walkWeight w (v :: rest)

private lemma walkWeight_append (w : α → α → ℕ) (p q : List α) (u : α)
    (hp : p.getLast? = some u) (hq : q.head? = some u) :
    walkWeight w (p ++ q.tail) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp at hp
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp
      cases q with
      | nil => simp at hq
      | cons b qt =>
        simp only [List.head?_cons, Option.some.injEq] at hq
        subst hq
        simp [walkWeight]
    | cons b tl2 =>
      simp only [List.getLast?_cons_cons] at hp
      have ih' := ih hp
      simp only [List.cons_append, walkWeight] at ih' ⊢
      omega

private lemma walkWeight_reverse (w : α → α → ℕ) (hsym : ∀ x y, w x y = w y x)
    (p : List α) : walkWeight w p.reverse = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => simp [walkWeight]
    | cons b tl2 =>
      have hlast : (b :: tl2).reverse.getLast? = some b := by simp
      have happ := walkWeight_append w (b :: tl2).reverse [b, a] b hlast rfl
      simp only [List.tail_cons, walkWeight, Nat.add_zero] at happ
      rw [List.reverse_cons, happ, ih, hsym b a]
      simp only [walkWeight]
      omega

private lemma isChain_reverse {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    {p : List α} (hc : p.IsChain R) : p.reverse.IsChain R := by
  rw [List.isChain_reverse]
  exact hc.imp hsym

private lemma isChain_append_tail {R : α → α → Prop} {p q : List α} {u : α}
    (hp : p.IsChain R) (hq : q.IsChain R)
    (hpl : p.getLast? = some u) (hqh : q.head? = some u) :
    (p ++ q.tail).IsChain R := by
  cases q with
  | nil => simp at hqh
  | cons b qt =>
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst hqh
    simp only [List.tail_cons]
    induction p with
    | nil => simp at hpl
    | cons a tl ih =>
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hpl
        subst hpl
        simpa using hq
      | cons c tl2 =>
        simp only [List.getLast?_cons_cons] at hpl
        simp only [List.isChain_cons_cons] at hp
        simp only [List.cons_append, List.isChain_cons_cons]
        exact ⟨hp.1, ih hp.2 hpl⟩

private lemma split_walk {R : α → α → Prop} (w : α → α → ℕ)
    {p : List α} {u v x : α}
    (hp : p.IsChain R) (hh : p.head? = some u) (hl : p.getLast? = some v) (hx : x ∈ p) :
    ∃ p₁ p₂ : List α,
      p₁.IsChain R ∧ p₁.head? = some u ∧ p₁.getLast? = some x ∧
      p₂.IsChain R ∧ p₂.head? = some x ∧ p₂.getLast? = some v ∧
      walkWeight w p₁ + walkWeight w p₂ = walkWeight w p ∧
      p₁.length ≤ p.length ∧ p₂.length ≤ p.length ∧
      (∀ z ∈ p₁, z ∈ p) ∧ (∀ z ∈ p₂, z ∈ p) := by
  induction p generalizing u with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ⟨[x], x :: tl, List.isChain_singleton x, rfl, rfl, hp, rfl, hl,
        by simp [walkWeight], by simp, le_refl _,
        fun z hz => by simp at hz; subst hz; simp, fun z hz => hz⟩
    · cases tl with
      | nil => simp at hxtl
      | cons b tl2 =>
        simp only [List.isChain_cons_cons] at hp
        simp only [List.getLast?_cons_cons] at hl
        obtain ⟨p₁, p₂, hc1, hh1, hl1, hc2, hh2, hl2, hw, hlen1, hlen2, hsub1, hsub2⟩ :=
          ih hp.2 rfl hl hxtl
        cases p₁ with
        | nil => simp at hh1
        | cons c t1 =>
          simp only [List.head?_cons, Option.some.injEq] at hh1
          subst hh1
          refine ⟨a :: c :: t1, p₂, List.isChain_cons_cons.mpr ⟨hp.1, hc1⟩, rfl, ?_,
            hc2, hh2, hl2, ?_, ?_, ?_, ?_, ?_⟩
          · simpa using hl1
          · simp only [walkWeight, List.getElem_cons_succ] at hw ⊢; omega
          · simp at hlen1 ⊢; omega
          · simp at hlen2 ⊢; omega
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · simp
            · exact List.mem_cons_of_mem _ (hsub1 z hz)
          · intro z hz; exact List.mem_cons_of_mem _ (hsub2 z hz)

private lemma split_edge {R : α → α → Prop} (w : α → α → ℕ)
    {p : List α} {u v : α}
    (hp : p.IsChain R) (hh : p.head? = some u) (hl : p.getLast? = some v) :
    ∀ i (hi : i + 1 < p.length),
      ∃ p₁ p₂ : List α,
        p₁.IsChain R ∧ p₁.head? = some u ∧ p₁.getLast? = some p[i] ∧
        p₂.IsChain R ∧ p₂.head? = some p[i + 1] ∧ p₂.getLast? = some v ∧
        walkWeight w p₁ + w p[i] p[i + 1] + walkWeight w p₂ = walkWeight w p := by
  induction p generalizing u with
  | nil => intro i hi; simp at hi
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    intro i hi
    cases tl with
    | nil => simp at hi
    | cons b tl2 =>
      simp only [List.isChain_cons_cons] at hp
      simp only [List.getLast?_cons_cons] at hl
      cases i with
      | zero =>
        refine ⟨[a], b :: tl2, List.isChain_singleton a, rfl, rfl, hp.2, rfl, hl, ?_⟩
        simp [walkWeight]
      | succ i' =>
        have hi' : i' + 1 < (b :: tl2).length := by simp at hi ⊢; omega
        obtain ⟨p₁, p₂, hc1, hh1, hl1, hc2, hh2, hl2, hw⟩ := ih hp.2 rfl hl i' hi'
        cases p₁ with
        | nil => simp at hh1
        | cons c t1 =>
          simp only [List.head?_cons, Option.some.injEq] at hh1
          subst hh1
          refine ⟨a :: c :: t1, p₂, List.isChain_cons_cons.mpr ⟨hp.1, hc1⟩, rfl, ?_,
            hc2, hh2, hl2, ?_⟩
          · simpa using hl1
          · simp only [walkWeight, List.getElem_cons_succ] at hw ⊢; omega

private lemma shortcut_nodup {R : α → α → Prop} (w : α → α → ℕ) :
    ∀ (m : ℕ) (p : List α), p.length ≤ m →
      ∀ {u v : α}, p.IsChain R → p.head? = some u → p.getLast? = some v →
        ∃ q : List α, q.Nodup ∧ q.IsChain R ∧ q.head? = some u ∧ q.getLast? = some v ∧
          walkWeight w q ≤ walkWeight w p ∧ ∀ z ∈ q, z ∈ p := by
  intro m
  induction m with
  | zero =>
    intro p hm u v _ hh _
    cases p with
    | nil => simp at hh
    | cons => simp at hm
  | succ m ih =>
    intro p hm u v hc hh hl
    cases p with
    | nil => simp at hh
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases tl with
      | nil =>
        exact ⟨[a], List.nodup_singleton a, List.isChain_singleton a, rfl, hl, le_refl _, fun _ h => h⟩
      | cons b tl2 =>
        simp only [List.isChain_cons_cons] at hc
        simp only [List.getLast?_cons_cons] at hl
        by_cases ha : a ∈ b :: tl2
        · obtain ⟨_, p₂, _, _, _, hc2, hh2, hl2, hw, _, hlen2, _, hsub2⟩ :=
            split_walk w hc.2 rfl hl ha
          have hm2 : p₂.length ≤ m := by
            simp only [List.length_cons] at hm hlen2
            omega
          obtain ⟨q, hnd, hcq, hhq, hlq, hwq, hsubq⟩ := ih p₂ hm2 hc2 hh2 hl2
          refine ⟨q, hnd, hcq, hhq, hlq, ?_, fun z hz => List.mem_cons_of_mem _ (hsub2 z (hsubq z hz))⟩
          simp only [walkWeight]
          omega
        · have hm2 : (b :: tl2).length ≤ m := by
            simp only [List.length_cons] at hm
            simp only [List.length_cons]
            omega
          obtain ⟨q, hnd, hcq, hhq, hlq, hwq, hsubq⟩ := ih (b :: tl2) hm2 hc.2 rfl hl
          cases q with
          | nil => simp at hhq
          | cons c qt =>
            simp only [List.head?_cons, Option.some.injEq] at hhq
            subst hhq
            refine ⟨a :: c :: qt, ?_, List.isChain_cons_cons.mpr ⟨hc.1, hcq⟩, rfl, ?_, ?_, ?_⟩
            · exact List.nodup_cons.mpr ⟨fun hmem => ha (hsubq a hmem), hnd⟩
            · simpa using hlq
            · simp only [walkWeight]; omega
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · simp
              · exact List.mem_cons_of_mem _ (hsubq z hz)

private lemma walkWeight_scale (w : α → α → ℕ) (M : ℕ) (p : List α) (hp : p ≠ []) :
    walkWeight (fun u v => M * w u v + 1) p = M * walkWeight w p + (p.length - 1) := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => simp [walkWeight]
    | cons b tl2 =>
      have ih' := ih (by simp)
      simp only [walkWeight, List.length_cons] at ih' ⊢
      have : M * (w a b + walkWeight w (b :: tl2)) = M * w a b + M * walkWeight w (b :: tl2) :=
        Nat.mul_add _ _ _
      omega

private lemma walkWeight_pos_of_ne (w : α → α → ℕ) (hw : ∀ u v, 1 ≤ w u v)
    {p : List α} {u v : α} (hh : p.head? = some u) (hl : p.getLast? = some v) (hne : u ≠ v) :
    1 ≤ walkWeight w p := by
  cases p with
  | nil => simp at hh
  | cons a tl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact (hne hl).elim
    | cons b tl2 =>
      simp only [walkWeight]
      have := hw a b
      omega

private def dedupAdj [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupAdj (y :: rest) else x :: dedupAdj (y :: rest)

private lemma dedupAdj_head [DecidableEq α] : ∀ (l : List α), (dedupAdj l).head? = l.head?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [dedupAdj]
    split_ifs with h
    · subst h; exact dedupAdj_head (x :: rest)
    · rfl

private lemma dedupAdj_getLast [DecidableEq α] : ∀ (l : List α), (dedupAdj l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [dedupAdj]
    split_ifs with h
    · rw [dedupAdj_getLast (y :: rest)]; simp
    · have hne : dedupAdj (y :: rest) ≠ [] := by
        intro he
        have := dedupAdj_head (y :: rest)
        rw [he] at this
        simp at this
      rw [List.getLast?_cons_of_ne_nil hne, dedupAdj_getLast (y :: rest)]
      simp

private lemma dedupAdj_mem [DecidableEq α] : ∀ (l : List α) (z : α), z ∈ dedupAdj l → z ∈ l
  | [], _, h => h
  | [_], _, h => h
  | x :: y :: rest, z, h => by
    simp only [dedupAdj] at h
    split_ifs at h with hxy
    · exact List.mem_cons_of_mem _ (dedupAdj_mem (y :: rest) z h)
    · rcases List.mem_cons.mp h with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (dedupAdj_mem (y :: rest) z hz)

private lemma dedupAdj_isChain [DecidableEq α] {R : α → α → Prop} :
    ∀ (l : List α), l.IsChain (fun x y => x = y ∨ R x y) → (dedupAdj l).IsChain R
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x :: y :: rest, hc => by
    simp only [List.isChain_cons_cons] at hc
    simp only [dedupAdj]
    split_ifs with hxy
    · exact dedupAdj_isChain (y :: rest) hc.2
    · have hR : R x y := hc.1.resolve_left hxy
      have ih := dedupAdj_isChain (y :: rest) hc.2
      have hhd := dedupAdj_head (y :: rest)
      cases hq : dedupAdj (y :: rest) with
      | nil => rw [hq] at hhd; simp at hhd
      | cons z zs =>
        rw [hq] at hhd ih
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact List.isChain_cons_cons.mpr ⟨hR, ih⟩

end ListWalks

section GraphDist

variable {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℕ)

private lemma list_of_walk {u v : Fin n} (W : G.Walk u v) :
    ∃ p : List (Fin n), p.IsChain G.Adj ∧ p.head? = some u ∧ p.getLast? = some v := by
  induction W with
  | nil => exact ⟨[_], List.isChain_singleton _, rfl, rfl⟩
  | @cons a b c hab W' ih =>
    obtain ⟨p, hcp, hhp, hlp⟩ := ih
    cases p with
    | nil => simp at hhp
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhp
      subst hhp
      exact ⟨a :: x :: xs, List.isChain_cons_cons.mpr ⟨hab, hcp⟩, rfl, by simpa using hlp⟩

private noncomputable def wDist (u v : Fin n) : ℕ :=
  sInf { c : ℕ | ∃ p : List (Fin n), p.IsChain G.Adj ∧ p.head? = some u ∧
    p.getLast? = some v ∧ walkWeight w p = c }

private lemma wDist_le_of_walk {u v : Fin n} {p : List (Fin n)}
    (hc : p.IsChain G.Adj) (hh : p.head? = some u) (hl : p.getLast? = some v) :
    wDist G w u v ≤ walkWeight w p :=
  Nat.sInf_le ⟨p, hc, hh, hl, rfl⟩

private lemma exists_shortest (hconn : G.Connected) (u v : Fin n) :
    ∃ p : List (Fin n), p.Nodup ∧ p.IsChain G.Adj ∧ p.head? = some u ∧ p.getLast? = some v ∧
      walkWeight w p = wDist G w u v := by
  obtain ⟨W⟩ := hconn u v
  obtain ⟨p0, hc0, hh0, hl0⟩ := list_of_walk G W
  have hne : { c : ℕ | ∃ p : List (Fin n), p.IsChain G.Adj ∧ p.head? = some u ∧
      p.getLast? = some v ∧ walkWeight w p = c }.Nonempty :=
    ⟨walkWeight w p0, p0, hc0, hh0, hl0, rfl⟩
  obtain ⟨p, hc, hh, hl, hw⟩ := Nat.sInf_mem hne
  change walkWeight w p = wDist G w u v at hw
  obtain ⟨q, hnd, hcq, hhq, hlq, hwq, _⟩ := shortcut_nodup w p.length p le_rfl hc hh hl
  have hle : wDist G w u v ≤ walkWeight w q := wDist_le_of_walk G w hcq hhq hlq
  exact ⟨q, hnd, hcq, hhq, hlq, by omega⟩

private lemma wDist_self (u : Fin n) : wDist G w u u = 0 := by
  have hle : wDist G w u u ≤ walkWeight w [u] :=
    wDist_le_of_walk G w (List.isChain_singleton u) rfl rfl
  simp [walkWeight] at hle
  omega

private lemma wDist_edge {u v : Fin n} (h : G.Adj u v) : wDist G w u v ≤ w u v := by
  have hle := wDist_le_of_walk G w (List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton v⟩) rfl rfl
  simpa [walkWeight] using hle

private lemma wDist_symm (hconn : G.Connected) (hsym : ∀ x y, w x y = w y x) (u v : Fin n) :
    wDist G w u v = wDist G w v u := by
  apply le_antisymm
  · obtain ⟨p, _, hc, hh, hl, hw⟩ := exists_shortest G w hconn v u
    have hrev := wDist_le_of_walk G w (isChain_reverse (fun _ _ h => h.symm) hc)
      (by simpa [List.head?_reverse] using hl) (by simpa [List.getLast?_reverse] using hh)
    rw [walkWeight_reverse w hsym] at hrev
    omega
  · obtain ⟨p, _, hc, hh, hl, hw⟩ := exists_shortest G w hconn u v
    have hrev := wDist_le_of_walk G w (isChain_reverse (fun _ _ h => h.symm) hc)
      (by simpa [List.head?_reverse] using hl) (by simpa [List.getLast?_reverse] using hh)
    rw [walkWeight_reverse w hsym] at hrev
    omega

private lemma wDist_triangle (hconn : G.Connected) (u x v : Fin n) :
    wDist G w u v ≤ wDist G w u x + wDist G w x v := by
  obtain ⟨p, _, hcp, hhp, hlp, hwp⟩ := exists_shortest G w hconn u x
  obtain ⟨q, _, hcq, hhq, hlq, hwq⟩ := exists_shortest G w hconn x v
  have hc := isChain_append_tail hcp hcq hlp hhq
  have hh : (p ++ q.tail).head? = some u := by
    cases p with
    | nil => simp at hhp
    | cons a tl => simpa using hhp
  have hl : (p ++ q.tail).getLast? = some v := by
    cases q with
    | nil => simp at hhq
    | cons b qt =>
      cases qt with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhq
        simp only [List.getLast?_singleton, Option.some.injEq] at hlq
        subst hhq; subst hlq
        simpa using hlp
      | cons c qt2 =>
        simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        simpa using hlq
  have hle := wDist_le_of_walk G w hc hh hl
  rw [walkWeight_append w p q x hlp hhq, hwp, hwq] at hle
  exact hle

private lemma nodup_length_le (p : List (Fin n)) (hnd : p.Nodup) : p.length ≤ n := by
  have h1 : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnd
  have h2 : p.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

end GraphDist

section OkDist

variable {k n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
  (b : Fin n × Fin n → ℕ) (q : ℕ)

private def edgeW (u v : Fin n) : ℕ := b (min u v, max u v)

private lemma edgeW_symm (u v : Fin n) : edgeW b u v = edgeW b v u := by
  simp only [edgeW, min_comm, max_comm]

private def okPred (pin : Fin k → ℕ) (x : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u ∧
    x u v + x v u ≤ q + edgeW b u v) ∧
  (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
  ∀ i j, G.Adj (a i) j → x (a i) j = pin i

private def lastBack (x : Fin n → Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | [_] => 0
  | [u, v] => x v u
  | _ :: v :: w :: rest => lastBack x (v :: w :: rest)

private lemma lastBack_of_last {x : Fin n → Fin n → ℕ} {t : Fin n} {pin_t : ℕ}
    (ht : ∀ u, G.Adj t u → x t u = pin_t) :
    ∀ (p : List (Fin n)) (u v : Fin n),
      (u :: v :: p).IsChain G.Adj → (u :: v :: p).getLast? = some t →
      lastBack x (u :: v :: p) = pin_t := by
  intro p
  induction p with
  | nil =>
    intro u v hc hl
    simp only [List.isChain_cons_cons] at hc
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ht u hc.1.symm
  | cons w rest ih =>
    intro u v hc hl
    simp only [List.isChain_cons_cons] at hc
    simp only [List.getLast?_cons_cons] at hl
    exact ih v w (List.isChain_cons_cons.mpr hc.2) hl

private lemma telescope_ok {x : Fin n → Fin n → ℕ} {pin : Fin k → ℕ}
    (hx : okPred G a b q pin x) :
    ∀ (p : List (Fin n)) (u v : Fin n),
      (u :: v :: p).Nodup → (u :: v :: p).IsChain G.Adj →
      x u v + lastBack x (u :: v :: p) ≤ q + walkWeight (edgeW b) (u :: v :: p) := by
  intro p
  induction p with
  | nil =>
    intro u v _ hc
    simp only [List.isChain_cons_cons] at hc
    have h1 := (hx.1 u v hc.1).2.2
    simp only [lastBack, walkWeight, Nat.add_zero]
    exact h1
  | cons w rest ih =>
    intro u v hnd hc
    simp only [List.isChain_cons_cons] at hc
    have hnd' : (v :: w :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hne : u ≠ w := by
      intro e
      subst e
      exact (List.nodup_cons.mp hnd).1 (by simp)
    have h1 := (hx.1 u v hc.1).2.2
    have h2 := hx.2.1 v u w hc.1.symm hc.2.1 hne
    have h3 := ih v w hnd' (List.isChain_cons_cons.mpr hc.2)
    simp only [lastBack, walkWeight] at h3 ⊢
    omega

private lemma dist_ge_of_ok_pair (hconn : G.Connected) (hinj : Function.Injective a)
    {i j : Fin k} (hij : i ≠ j) {x : Fin n → Fin n → ℕ}
    (hx : okPred G a b q (fun r => if r ∈ ({i, j} : Finset (Fin k)) then q else 0) x) :
    q ≤ wDist G (edgeW b) (a i) (a j) := by
  obtain ⟨p, hnd, hc, hh, hl, hw⟩ := exists_shortest G (edgeW b) hconn (a i) (a j)
  rw [← hw]
  cases p with
  | nil => simp at hh
  | cons u tl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact (hij (hinj hl)).elim
    | cons v rest =>
      have htel := telescope_ok G a b q hx rest (a i) v hnd hc
      have hstart : x (a i) v = q := by
        have h := hx.2.2 i v (List.isChain_cons_cons.mp hc).1
        simpa using h
      have hend : lastBack x (a i :: v :: rest) = q :=
        lastBack_of_last G (t := a j) (pin_t := q)
          (fun z hz => by simpa using hx.2.2 j z hz) rest (a i) v hc hl
      omega

private abbrev DNode (n : ℕ) := Fin n × Fin n × Bool

private def flipNode (A : DNode n) : DNode n := (A.1, A.2.1, !A.2.2)

private inductive DStep : DNode n → DNode n → ℕ → Prop
  | edge0 {u v : Fin n} : G.Adj u v → DStep (u, v, true) (v, u, false) 0
  | edgeW {u v : Fin n} : G.Adj u v → DStep (v, u, false) (u, v, true) (edgeW b u v)
  | star {u v z : Fin n} : G.Adj u v → G.Adj u z → v ≠ z → DStep (u, v, true) (u, z, false) 0

private inductive DPath : DNode n → DNode n → ℕ → Prop
  | refl (A : DNode n) : DPath A A 0
  | cons {A B C : DNode n} {c₁ c₂ : ℕ} : DStep G b A B c₁ → DPath B C c₂ → DPath A C (c₁ + c₂)

private lemma dstep_flip {A B : DNode n} {c : ℕ} (h : DStep G b A B c) :
    DStep G b (flipNode B) (flipNode A) c := by
  cases h with
  | edge0 huv => exact DStep.edge0 huv.symm
  | edgeW huv =>
    rw [edgeW_symm b]
    exact DStep.edgeW huv.symm
  | star huv huz hne => exact DStep.star huz huv hne.symm

private lemma dpath_trans {A B C : DNode n} {c₁ c₂ : ℕ}
    (h1 : DPath G b A B c₁) (h2 : DPath G b B C c₂) : DPath G b A C (c₁ + c₂) := by
  induction h1 with
  | refl _ => simpa using h2
  | cons hs _ ih =>
    rw [Nat.add_assoc]
    exact DPath.cons hs (ih h2)

private lemma dpath_reverse {A B : DNode n} {c : ℕ} (h : DPath G b A B c) :
    DPath G b (flipNode B) (flipNode A) c := by
  induction h with
  | refl A => exact DPath.refl (flipNode A)
  | @cons A B C c₁ c₂ hs _ ih =>
    rw [Nat.add_comm]
    exact dpath_trans G b ih (DPath.cons (dstep_flip G b hs) (DPath.refl _))

private def dVal (x : Fin n → Fin n → ℕ) (A : DNode n) : ℕ :=
  if A.2.2 then x A.1 A.2.1 else q - x A.1 A.2.1

private lemma dstep_val_le {x : Fin n → Fin n → ℕ} {pin : Fin k → ℕ}
    (hx : okPred G a b q pin x) {A B : DNode n} {c : ℕ} (h : DStep G b A B c) :
    dVal q x B ≤ dVal q x A + c := by
  cases h with
  | @edge0 u v huv =>
    have h1 := hx.1 u v huv
    have h2 := hx.1 v u huv.symm
    simp only [dVal, Bool.false_eq_true, ite_true, ite_false]
    omega
  | @edgeW u v huv =>
    have h1 := hx.1 u v huv
    have h2 := hx.1 v u huv.symm
    simp only [dVal, Bool.false_eq_true, ite_true, ite_false]
    omega
  | @star u v z huv huz hne =>
    have h1 := hx.1 u v huv
    have h2 := hx.1 u z huz
    have h3 := hx.2.1 u v z huv huz hne
    simp only [dVal, Bool.false_eq_true, ite_true, ite_false]
    omega

private lemma dpath_val_le {x : Fin n → Fin n → ℕ} {pin : Fin k → ℕ}
    (hx : okPred G a b q pin x) {A B : DNode n} {c : ℕ} (h : DPath G b A B c) :
    dVal q x B ≤ dVal q x A + c := by
  induction h with
  | refl _ => simp
  | cons hs _ ih =>
    have h1 := dstep_val_le G a b q hx hs
    omega

private lemma dpath_bdist_bound (hconn : G.Connected) (s : Fin n) {A B : DNode n} {c : ℕ}
    (h : DPath G b A B c) :
    (if A.2.2 then wDist G (edgeW b) s A.1 ≤ 0 else wDist G (edgeW b) s A.2.1 ≤ edgeW b A.1 A.2.1) →
    (if B.2.2 then wDist G (edgeW b) s B.1 ≤ c else wDist G (edgeW b) s B.2.1 ≤ c + edgeW b B.1 B.2.1) := by
  have hgen : ∀ (d : ℕ),
      (if A.2.2 then wDist G (edgeW b) s A.1 ≤ d else wDist G (edgeW b) s A.2.1 ≤ d + edgeW b A.1 A.2.1) →
      (if B.2.2 then wDist G (edgeW b) s B.1 ≤ d + c else wDist G (edgeW b) s B.2.1 ≤ d + c + edgeW b B.1 B.2.1) := by
    induction h with
    | refl _ => intro d hd; simpa using hd
    | @cons A B C c₁ c₂ hs _ ih =>
      intro d hd
      have hB : if B.2.2 then wDist G (edgeW b) s B.1 ≤ d + c₁
          else wDist G (edgeW b) s B.2.1 ≤ d + c₁ + edgeW b B.1 B.2.1 := by
        cases hs with
        | @edge0 u v huv =>
          simp only [Bool.false_eq_true, ite_true, ite_false] at hd ⊢
          omega
        | @edgeW u v huv =>
          simp only [Bool.false_eq_true, ite_true, ite_false] at hd ⊢
          rw [edgeW_symm b v u] at hd
          omega
        | @star u v z huv huz _ =>
          simp only [Bool.false_eq_true, ite_true, ite_false] at hd ⊢
          have htr := wDist_triangle G (edgeW b) hconn s u z
          have hed := wDist_edge G (edgeW b) huz
          omega
      have hC := ih (d + c₁) hB
      rw [Nat.add_assoc] at hC
      exact hC
  intro h0
  simpa using hgen 0 (by simpa using h0)

private lemma dpath_to_bdist (hconn : G.Connected) {u v u' v' : Fin n} {c : ℕ}
    (huv : G.Adj u v) (h : DPath G b (u, v, false) (u', v', true) c) :
    wDist G (edgeW b) u u' ≤ c := by
  have h0 : wDist G (edgeW b) u v ≤ edgeW b u v := wDist_edge G (edgeW b) huv
  simpa using dpath_bdist_bound G b hconn u h (by simpa using h0)

private def isSrc (i j : Fin k) (A : DNode n) : Prop :=
  (A.2.2 = false ∧ (A.1 = a i ∨ A.1 = a j) ∧ G.Adj A.1 A.2.1) ∨
  (A.2.2 = true ∧ ∃ r : Fin k, r ≠ i ∧ r ≠ j ∧ A.1 = a r ∧ G.Adj A.1 A.2.1)

private noncomputable def pot (i j : Fin k) (A : DNode n) : ℕ :=
  sInf { c : ℕ | c = q ∨ ∃ S : DNode n, isSrc G a i j S ∧ DPath G b S A c }

private lemma pot_le_q (i j : Fin k) (A : DNode n) : pot G a b q i j A ≤ q :=
  Nat.sInf_le (Or.inl rfl)

private lemma pot_src (i j : Fin k) {S : DNode n} (hS : isSrc G a i j S) :
    pot G a b q i j S = 0 := by
  have hle : pot G a b q i j S ≤ 0 := Nat.sInf_le (Or.inr ⟨S, hS, DPath.refl S⟩)
  omega

private lemma pot_step (i j : Fin k) {A B : DNode n} {c : ℕ} (hs : DStep G b A B c) :
    pot G a b q i j B ≤ pot G a b q i j A + c := by
  have hne : { d : ℕ | d = q ∨ ∃ S, isSrc G a i j S ∧ DPath G b S A d }.Nonempty := ⟨q, Or.inl rfl⟩
  rcases Nat.sInf_mem hne with hq | ⟨S, hS, hp⟩
  · have := pot_le_q G a b q i j B
    change pot G a b q i j A = q at hq
    omega
  · have hle : pot G a b q i j B ≤ pot G a b q i j A + c :=
      Nat.sInf_le (Or.inr ⟨S, hS, dpath_trans G b hp (DPath.cons hs (DPath.refl B))⟩)
    exact hle

private lemma ok_pair_of_dist_ge (hconn : G.Connected) {i j : Fin k}
    {x₀ xᵢ xⱼ : Fin n → Fin n → ℕ}
    (hx₀ : okPred G a b q (fun _ => 0) x₀)
    (hxᵢ : okPred G a b q (fun r => if r = i then q else 0) xᵢ)
    (hxⱼ : okPred G a b q (fun r => if r = j then q else 0) xⱼ)
    (hdist : q ≤ wDist G (edgeW b) (a i) (a j)) :
    ∃ x, okPred G a b q (fun r => if r ∈ ({i, j} : Finset (Fin k)) then q else 0) x := by
  have hsum_ge : ∀ u v, G.Adj u v →
      q ≤ pot G a b q i j (u, v, true) + pot G a b q i j (u, v, false) := by
    intro u v _
    have hne1 : { c : ℕ | c = q ∨ ∃ S, isSrc G a i j S ∧ DPath G b S (u, v, true) c }.Nonempty :=
      ⟨q, Or.inl rfl⟩
    have hne2 : { c : ℕ | c = q ∨ ∃ S, isSrc G a i j S ∧ DPath G b S (u, v, false) c }.Nonempty :=
      ⟨q, Or.inl rfl⟩
    rcases Nat.sInf_mem hne1 with h1 | ⟨S₁, hS₁, hp₁⟩
    · change pot G a b q i j (u, v, true) = q at h1; omega
    rcases Nat.sInf_mem hne2 with h2 | ⟨S₂, hS₂, hp₂⟩
    · change pot G a b q i j (u, v, false) = q at h2; omega
    have hcomb : DPath G b S₁ (flipNode S₂)
        (pot G a b q i j (u, v, true) + pot G a b q i j (u, v, false)) :=
      dpath_trans G b hp₁ (dpath_reverse G b hp₂)
    rcases hS₁ with ⟨ht1, (he1 | he1), hadj1⟩ | ⟨ht1, r₁, hr1i, hr1j, he1, hadj1⟩ <;>
    rcases hS₂ with ⟨ht2, (he2 | he2), hadj2⟩ | ⟨ht2, r₂, hr2i, hr2j, he2, hadj2⟩
    ·
      have hval := dpath_val_le G a b q hxᵢ hcomb
      have hv1 : dVal q xᵢ S₁ = 0 := by
        simp only [dVal, ht1, ite_false]; rw [he1, hxᵢ.2.2 i _ (he1 ▸ hadj1)]; simp
      have hv2 : dVal q xᵢ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_false, ite_true]
        rw [he2, hxᵢ.2.2 i _ (he2 ▸ hadj2)]; simp
      omega
    ·
      have hS1eq : S₁ = (a i, S₁.2.1, false) := Prod.ext he1 (Prod.ext rfl ht1)
      have hS2eq : flipNode S₂ = (a j, S₂.2.1, true) := by
        simp [flipNode, he2, ht2]
      rw [hS1eq, hS2eq] at hcomb
      have hbd := dpath_to_bdist G b hconn (he1 ▸ hadj1) hcomb
      omega
    ·
      have hval := dpath_val_le G a b q hxᵢ hcomb
      have hv1 : dVal q xᵢ S₁ = 0 := by
        simp only [dVal, ht1, ite_false]; rw [he1, hxᵢ.2.2 i _ (he1 ▸ hadj1)]; simp
      have hv2 : dVal q xᵢ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_true, ite_false]
        rw [he2, hxᵢ.2.2 r₂ _ (he2 ▸ hadj2)]; simp [hr2i]
      omega
    ·
      have hS1eq : S₁ = (a j, S₁.2.1, false) := Prod.ext he1 (Prod.ext rfl ht1)
      have hS2eq : flipNode S₂ = (a i, S₂.2.1, true) := by
        simp [flipNode, he2, ht2]
      rw [hS1eq, hS2eq] at hcomb
      have hbd := dpath_to_bdist G b hconn (he1 ▸ hadj1) hcomb
      rw [wDist_symm G (edgeW b) hconn (edgeW_symm b)] at hbd
      omega
    ·
      have hval := dpath_val_le G a b q hxⱼ hcomb
      have hv1 : dVal q xⱼ S₁ = 0 := by
        simp only [dVal, ht1, ite_false]; rw [he1, hxⱼ.2.2 j _ (he1 ▸ hadj1)]; simp
      have hv2 : dVal q xⱼ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_false, ite_true]
        rw [he2, hxⱼ.2.2 j _ (he2 ▸ hadj2)]; simp
      omega
    ·
      have hval := dpath_val_le G a b q hxⱼ hcomb
      have hv1 : dVal q xⱼ S₁ = 0 := by
        simp only [dVal, ht1, ite_false]; rw [he1, hxⱼ.2.2 j _ (he1 ▸ hadj1)]; simp
      have hv2 : dVal q xⱼ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_true, ite_false]
        rw [he2, hxⱼ.2.2 r₂ _ (he2 ▸ hadj2)]; simp [hr2j]
      omega
    ·
      have hval := dpath_val_le G a b q hxᵢ hcomb
      have hv1 : dVal q xᵢ S₁ = 0 := by
        simp only [dVal, ht1, ite_true]; rw [he1, hxᵢ.2.2 r₁ _ (he1 ▸ hadj1)]; simp [hr1i]
      have hv2 : dVal q xᵢ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_false, ite_true]
        rw [he2, hxᵢ.2.2 i _ (he2 ▸ hadj2)]; simp
      omega
    ·
      have hval := dpath_val_le G a b q hxⱼ hcomb
      have hv1 : dVal q xⱼ S₁ = 0 := by
        simp only [dVal, ht1, ite_true]; rw [he1, hxⱼ.2.2 r₁ _ (he1 ▸ hadj1)]; simp [hr1j]
      have hv2 : dVal q xⱼ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_false, ite_true]
        rw [he2, hxⱼ.2.2 j _ (he2 ▸ hadj2)]; simp
      omega
    ·
      have hval := dpath_val_le G a b q hx₀ hcomb
      have hv1 : dVal q x₀ S₁ = 0 := by
        simp only [dVal, ht1, ite_true]; rw [he1, hx₀.2.2 r₁ _ (he1 ▸ hadj1)]
      have hv2 : dVal q x₀ (flipNode S₂) = q := by
        simp only [dVal, flipNode, ht2, Bool.not_true, ite_false]
        rw [he2, hx₀.2.2 r₂ _ (he2 ▸ hadj2)]; simp
      omega
  let U := fun u v => pot G a b q i j (u, v, true)
  let L := fun u v => q - pot G a b q i j (u, v, false)
  let x := fun u v => max (L u v) (min (x₀ u v) (U u v))
  refine ⟨x, ?_, ?_, ?_⟩
  · intro u v huv
    have hUq : U u v ≤ q := pot_le_q G a b q i j (u, v, true)
    have hLU : L u v ≤ U u v := by
      have := hsum_ge u v huv
      change q ≤ U u v + pot G a b q i j (u, v, false) at this
      dsimp only [L]; omega
    have hLU' : L v u ≤ U v u := by
      have := hsum_ge v u huv.symm
      change q ≤ U v u + pot G a b q i j (v, u, false) at this
      dsimp only [L]; omega
    have hstep1 : pot G a b q i j (v, u, false) ≤ U u v := by
      simpa [U] using pot_step G a b q i j (DStep.edge0 huv)
    have hstep1' : pot G a b q i j (u, v, false) ≤ U v u := by
      simpa [U] using pot_step G a b q i j (DStep.edge0 huv.symm)
    have hstep2 : U u v ≤ pot G a b q i j (v, u, false) + edgeW b u v :=
      pot_step G a b q i j (DStep.edgeW huv)
    have hstep2' : U v u ≤ pot G a b q i j (u, v, false) + edgeW b u v := by
      rw [edgeW_symm b u v]
      exact pot_step G a b q i j (DStep.edgeW huv.symm)
    have h0 := hx₀.1 u v huv
    have hpf1 : pot G a b q i j (v, u, false) ≤ q := pot_le_q G a b q i j _
    have hpf2 : pot G a b q i j (u, v, false) ≤ q := pot_le_q G a b q i j _
    dsimp only [x, L] at *
    omega
  · intro u v z huv huz hne
    have hst1 : pot G a b q i j (u, z, false) ≤ U u v := by
      simpa [U] using pot_step G a b q i j (DStep.star huv huz hne)
    have hst2 : pot G a b q i j (u, v, false) ≤ U u z := by
      simpa [U] using pot_step G a b q i j (DStep.star huz huv hne.symm)
    have h0 := hx₀.2.1 u v z huv huz hne
    have hpf1 : pot G a b q i j (u, z, false) ≤ q := pot_le_q G a b q i j _
    have hpf2 : pot G a b q i j (u, v, false) ≤ q := pot_le_q G a b q i j _
    dsimp only [x, L] at *
    omega
  · intro r v hrv
    by_cases hri : r = i
    · subst hri
      have hsrc : isSrc G a r j (a r, v, false) := Or.inl ⟨rfl, Or.inl rfl, hrv⟩
      have hpf := pot_src G a b q r j hsrc
      have hUq : U (a r) v ≤ q := pot_le_q G a b q r j _
      simp only [x, L, hpf, Nat.sub_zero, Finset.mem_insert, Finset.mem_singleton, true_or, ite_true]
      omega
    · by_cases hrj : r = j
      · subst hrj
        have hsrc : isSrc G a i r (a r, v, false) := Or.inl ⟨rfl, Or.inr rfl, hrv⟩
        have hpf := pot_src G a b q i r hsrc
        have hUq : U (a r) v ≤ q := pot_le_q G a b q i r _
        simp only [x, L, hpf, Nat.sub_zero, Finset.mem_insert, Finset.mem_singleton, or_true, ite_true]
        omega
      · have hsrc : isSrc G a i j (a r, v, true) := Or.inr ⟨rfl, r, hri, hrj, rfl, hrv⟩
        have hpU : U (a r) v = 0 := pot_src G a b q i j hsrc
        have hLU : L (a r) v ≤ U (a r) v := by
          have := hsum_ge (a r) v hrv
          change q ≤ U (a r) v + pot G a b q i j (a r, v, false) at this
          dsimp only [L]; omega
        simp only [x, hpU, Finset.mem_insert, Finset.mem_singleton, hri, hrj, or_self, ite_false]
        omega

end OkDist

private lemma main_proof (k : ℕ) (H : SimpleGraph (Fin k)) (q n : ℕ)
    (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) (b : Fin n × Fin n → ℕ)
    (hq : 0 < q) (hconn : G.Connected) (hinj : Function.Injective a)
    (hacc : ∀ S : Finset (Fin k), S.card ≤ 2 →
      ((∃ x, okPred G a b q (fun i => if i ∈ S then q else 0) x) ↔
       ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j)) :
    ∃ (J : SimpleGraph (Fin k)) (B : Fin k → Finset (Fin n)),
      (∀ i, a i ∈ B i) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i u, u ∈ B i → ∃ p : List (Fin n), p.head? = some (a i) ∧ p.getLast? = some u ∧
        p.IsChain G.Adj ∧ ∀ v ∈ p, v ∈ B i) ∧
      (∀ i j, J.Adj i j → H.Adj i j ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) ∧
      ∀ i j, H.Adj i j → ∃ p : List (Fin k), p.Nodup ∧ p.head? = some i ∧
        p.getLast? = some j ∧ p.IsChain J.Adj ∧
        ∀ v ∈ p, (v = i ∨ H.Adj i v) ∧ (v = j ∨ H.Adj j v) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨⊥, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩

  let w : Fin n → Fin n → ℕ := fun u v => (n + 1) * edgeW b u v + 1
  let Q : ℕ := (n + 1) * q
  have hw_symm : ∀ u v, w u v = w v u := fun u v => by simp [w, edgeW_symm]
  have hw_pos : ∀ u v, 1 ≤ w u v := fun u v => by simp [w]

  have hw_iff_b : ∀ u v : Fin n, wDist G w u v < Q ↔ wDist G (edgeW b) u v < q := by
    intro u v
    constructor
    · intro hlt
      obtain ⟨p, hnd, hc, hh, hl, hwp⟩ := exists_shortest G w hconn u v
      have hpne : p ≠ [] := by intro e; rw [e] at hh; simp at hh
      have hsc : walkWeight w p = (n + 1) * walkWeight (edgeW b) p + (p.length - 1) :=
        walkWeight_scale (edgeW b) (n + 1) p hpne
      have hbd := wDist_le_of_walk G (edgeW b) hc hh hl
      have hmul : (n + 1) * wDist G (edgeW b) u v ≤ (n + 1) * walkWeight (edgeW b) p :=
        Nat.mul_le_mul_left _ hbd
      have : (n + 1) * wDist G (edgeW b) u v < (n + 1) * q := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    · intro hlt
      obtain ⟨p, hnd, hc, hh, hl, hbp⟩ := exists_shortest G (edgeW b) hconn u v
      have hpne : p ≠ [] := by intro e; rw [e] at hh; simp at hh
      have hlen : p.length ≤ n := nodup_length_le p hnd
      have hsc : walkWeight w p = (n + 1) * walkWeight (edgeW b) p + (p.length - 1) :=
        walkWeight_scale (edgeW b) (n + 1) p hpne
      have hle : wDist G w u v ≤ walkWeight w p := wDist_le_of_walk G w hc hh hl
      have hbp' : walkWeight (edgeW b) p + 1 ≤ q := by omega
      have hmul : (n + 1) * (walkWeight (edgeW b) p + 1) ≤ (n + 1) * q :=
        Nat.mul_le_mul_left _ hbp'
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

  have hx₀_ex : ∃ x, okPred G a b q (fun _ => 0) x := by
    have h := (hacc ∅ (by simp)).mpr (by intro i hi; simp at hi)
    simpa using h
  have hx_sing : ∀ i : Fin k, ∃ x, okPred G a b q (fun r => if r = i then q else 0) x := by
    intro i
    have h := (hacc {i} (by simp)).mpr (by
      intro r hr s hs
      simp only [Finset.mem_singleton] at hr hs
      subst hr; subst hs; exact H.loopless.irrefl _)
    simpa [Finset.mem_singleton] using h
  obtain ⟨x₀, hx₀⟩ := hx₀_ex

  have hAdj_iff : ∀ i j : Fin k, i ≠ j → (H.Adj i j ↔ wDist G w (a i) (a j) < Q) := by
    intro i j hij
    rw [hw_iff_b]
    have hcard : ({i, j} : Finset (Fin k)).card ≤ 2 := by
      have := Finset.card_insert_le i {j}
      simpa using this
    have hind : (∀ r ∈ ({i, j} : Finset (Fin k)), ∀ s ∈ ({i, j} : Finset (Fin k)), ¬ H.Adj r s) ↔
        ¬ H.Adj i j := by
      constructor
      · intro h; exact h i (by simp) j (by simp)
      · intro h r hr s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
        rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
        · exact H.loopless.irrefl _
        · exact h
        · exact fun hji => h hji.symm
        · exact H.loopless.irrefl _
    have heq := (hacc {i, j} hcard).trans hind
    constructor
    · intro hadj
      by_contra hge
      have hge' : q ≤ wDist G (edgeW b) (a i) (a j) := Nat.le_of_not_lt hge
      obtain ⟨xᵢ, hxᵢ⟩ := hx_sing i
      obtain ⟨xⱼ, hxⱼ⟩ := hx_sing j
      have hok := ok_pair_of_dist_ge G a b q hconn hx₀ hxᵢ hxⱼ hge'
      exact (heq.mp hok) hadj
    · intro hlt
      by_contra hnadj
      obtain ⟨x, hx⟩ := heq.mpr hnadj
      have hge := dist_ge_of_ok_pair G a b q hconn hinj hij hx
      omega

  let key : Fin n → Fin k → ℕ := fun u i => k * wDist G w (a i) u + i.val
  have howner_ex : ∀ u : Fin n, ∃ i : Fin k, ∀ j : Fin k, key u i ≤ key u j := by
    intro u
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) (key u) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  let owner : Fin n → Fin k := fun u => Classical.choose (howner_ex u)
  have howner_min : ∀ u j, key u (owner u) ≤ key u j := fun u => Classical.choose_spec (howner_ex u)
  have howner_dist_le : ∀ u j, wDist G w (a (owner u)) u ≤ wDist G w (a j) u := by
    intro u j
    have h := howner_min u j
    dsimp only [key] at h
    have hi := (owner u).isLt
    have hj := j.isLt
    by_contra hgt
    have hgt' : wDist G w (a j) u < wDist G w (a (owner u)) u := Nat.lt_of_not_le hgt
    have : k * (wDist G w (a j) u + 1) ≤ k * wDist G w (a (owner u)) u :=
      Nat.mul_le_mul_left k hgt'
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have howner_eq_of_min : ∀ u i, (∀ j, key u i ≤ key u j) → owner u = i := by
    intro u i hi
    have h1 := howner_min u i
    have h2 := hi (owner u)
    have heq : key u (owner u) = key u i := le_antisymm h1 h2
    dsimp only [key] at heq
    have hlt1 := (owner u).isLt
    have hlt2 := i.isLt
    have hmod := congrArg (· % k) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext hmod
  let B : Fin k → Finset (Fin n) := fun i => Finset.univ.filter (fun u => owner u = i)
  have hmemB : ∀ i u, u ∈ B i ↔ owner u = i := by
    intro i u; simp [B]

  have h1 : ∀ i, a i ∈ B i := by
    intro i
    rw [hmemB]
    apply howner_eq_of_min
    intro j
    by_cases hij : i = j
    · subst hij; exact le_refl _
    · have h0 : wDist G w (a i) (a i) = 0 := wDist_self G w (a i)
      obtain ⟨p, _, _, hh, hl, hw⟩ := exists_shortest G w hconn (a j) (a i)
      have hpos : 1 ≤ wDist G w (a j) (a i) := by
        rw [← hw]
        exact walkWeight_pos_of_ne w hw_pos hh hl (fun e => hij (hinj e).symm)
      dsimp only [key]
      rw [h0, Nat.mul_zero, Nat.zero_add]
      have hmul : k * 1 ≤ k * wDist G w (a j) (a i) := Nat.mul_le_mul_left k hpos
      have hi := i.isLt
      omega

  have h2 : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    rw [hmemB] at hui huj
    exact hij (hui.symm.trans huj)

  have h3 : ∀ i u, u ∈ B i → ∃ p : List (Fin n), p.head? = some (a i) ∧ p.getLast? = some u ∧
      p.IsChain G.Adj ∧ ∀ v ∈ p, v ∈ B i := by
    intro i u hu
    rw [hmemB] at hu
    obtain ⟨p, _, hc, hh, hl, hwp⟩ := exists_shortest G w hconn (a i) u
    refine ⟨p, hh, hl, hc, ?_⟩
    intro v hv
    rw [hmemB]
    obtain ⟨p₁, p₂, hc1, hh1, hl1, hc2, hh2, hl2, hw12, _, _, _, _⟩ :=
      split_walk w hc hh hl hv
    have hd1 : wDist G w (a i) v ≤ walkWeight w p₁ := wDist_le_of_walk G w hc1 hh1 hl1
    have hd2 : wDist G w v u ≤ walkWeight w p₂ := wDist_le_of_walk G w hc2 hh2 hl2
    have htri : wDist G w (a i) u ≤ wDist G w (a i) v + wDist G w v u :=
      wDist_triangle G w hconn (a i) v u
    have hsum : wDist G w (a i) v + wDist G w v u = wDist G w (a i) u := by omega
    apply howner_eq_of_min
    intro j
    have htrj : wDist G w (a j) u ≤ wDist G w (a j) v + wDist G w v u :=
      wDist_triangle G w hconn (a j) v u
    have hmin_u : key u i ≤ key u j := hu ▸ howner_min u j
    dsimp only [key] at hmin_u ⊢
    have hmul : k * (wDist G w (a j) u) ≤ k * (wDist G w (a j) v + wDist G w v u) :=
      Nat.mul_le_mul_left k htrj
    have hmul2 : k * wDist G w (a i) u = k * wDist G w (a i) v + k * wDist G w v u := by
      rw [← hsum, Nat.mul_add]
    rw [Nat.mul_add] at hmul
    omega

  let J : SimpleGraph (Fin k) :=
    { Adj := fun r s => r ≠ s ∧ H.Adj r s ∧ ∃ u ∈ B r, ∃ v ∈ B s, G.Adj u v
      symm := ⟨fun r s ⟨hne, hadj, u, hu, v, hv, huv⟩ =>
        ⟨hne.symm, hadj.symm, v, hv, u, hu, huv.symm⟩⟩
      loopless := ⟨fun r ⟨hne, _⟩ => hne rfl⟩ }

  have h4 : ∀ i j, J.Adj i j → H.Adj i j ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v :=
    fun _ _ h => h.2

  have h5 : ∀ i j, H.Adj i j → ∃ p : List (Fin k), p.Nodup ∧ p.head? = some i ∧
      p.getLast? = some j ∧ p.IsChain J.Adj ∧
      ∀ v ∈ p, (v = i ∨ H.Adj i v) ∧ (v = j ∨ H.Adj j v) := by
    intro i j hij
    have hne : i ≠ j := H.ne_of_adj hij
    have hdistQ : wDist G w (a i) (a j) < Q := (hAdj_iff i j hne).mp hij
    obtain ⟨p, _, hc, hh, hl, hwp⟩ := exists_shortest G w hconn (a i) (a j)

    have hmem_ok : ∀ u ∈ p, (owner u = i ∨ H.Adj i (owner u)) ∧ (owner u = j ∨ H.Adj j (owner u)) := by
      intro u hu
      obtain ⟨p₁, p₂, hc1, hh1, hl1, hc2, hh2, hl2, hw12, _, _, _, _⟩ :=
        split_walk w hc hh hl hu
      have hd1 : wDist G w (a i) u ≤ walkWeight w p₁ := wDist_le_of_walk G w hc1 hh1 hl1
      have hd2 : wDist G w u (a j) ≤ walkWeight w p₂ := wDist_le_of_walk G w hc2 hh2 hl2
      have hvu_i : wDist G w (a (owner u)) u ≤ wDist G w (a i) u := howner_dist_le u i
      have hvu_j : wDist G w (a (owner u)) u ≤ wDist G w (a j) u := howner_dist_le u j
      have hsym_j : wDist G w (a j) u = wDist G w u (a j) := wDist_symm G w hconn hw_symm (a j) u
      have hsym_v : wDist G w u (a (owner u)) = wDist G w (a (owner u)) u :=
        wDist_symm G w hconn hw_symm u (a (owner u))
      constructor
      · by_cases he : owner u = i
        · exact Or.inl he
        · right
          rw [hAdj_iff i (owner u) (Ne.symm he)]
          have htr := wDist_triangle G w hconn (a i) u (a (owner u))
          omega
      · by_cases he : owner u = j
        · exact Or.inl he
        · right
          rw [hAdj_iff j (owner u) (Ne.symm he)]
          have htr := wDist_triangle G w hconn (a j) u (a (owner u))
          have hsym_i : wDist G w (a i) u = wDist G w u (a i) := wDist_symm G w hconn hw_symm (a i) u
          omega

    have hmap_chain : (p.map owner).IsChain (fun x y => x = y ∨ J.Adj x y) := by
      rw [List.isChain_iff_getElem]
      intro idx hidx
      simp only [List.length_map] at hidx
      simp only [List.getElem_map]
      have hGadj : G.Adj p[idx] p[idx + 1] := (List.isChain_iff_getElem.mp hc) idx hidx
      by_cases heq : owner p[idx] = owner p[idx + 1]
      · exact Or.inl heq
      · right
        obtain ⟨p₁, p₂, hc1, hh1, hl1, hc2, hh2, hl2, hwe⟩ :=
          split_edge w hc hh hl idx hidx
        have hd1 : wDist G w (a i) p[idx] ≤ walkWeight w p₁ := wDist_le_of_walk G w hc1 hh1 hl1
        have hd2 : wDist G w p[idx + 1] (a j) ≤ walkWeight w p₂ := wDist_le_of_walk G w hc2 hh2 hl2
        have ho1 : wDist G w (a (owner p[idx])) p[idx] ≤ wDist G w (a i) p[idx] :=
          howner_dist_le p[idx] i
        have ho2 : wDist G w (a (owner p[idx + 1])) p[idx + 1] ≤ wDist G w (a j) p[idx + 1] :=
          howner_dist_le p[idx + 1] j
        have hsym2 : wDist G w (a j) p[idx + 1] = wDist G w p[idx + 1] (a j) :=
          wDist_symm G w hconn hw_symm _ _
        have hsym_o2 : wDist G w p[idx + 1] (a (owner p[idx + 1])) =
            wDist G w (a (owner p[idx + 1])) p[idx + 1] := wDist_symm G w hconn hw_symm _ _
        have htr1 := wDist_triangle G w hconn (a (owner p[idx])) p[idx] p[idx + 1]
        have htr2 := wDist_triangle G w hconn (a (owner p[idx])) p[idx + 1] (a (owner p[idx + 1]))
        have hedge := wDist_edge G w hGadj
        have hH : H.Adj (owner p[idx]) (owner p[idx + 1]) := by
          rw [hAdj_iff _ _ heq]
          omega
        exact ⟨heq, hH, p[idx], (hmemB _ _).mpr rfl, p[idx + 1], (hmemB _ _).mpr rfl, hGadj⟩
    let q0 := dedupAdj (p.map owner)
    have hq0_chain : q0.IsChain J.Adj := dedupAdj_isChain (p.map owner) hmap_chain
    have hq0_head : q0.head? = some i := by
      rw [dedupAdj_head, List.head?_map, hh]
      simp [(hmemB i (a i)).mp (h1 i)]
    have hq0_last : q0.getLast? = some j := by
      rw [dedupAdj_getLast, List.getLast?_map, hl]
      simp [(hmemB j (a j)).mp (h1 j)]
    obtain ⟨q1, hnd1, hcq1, hhq1, hlq1, _, hsub1⟩ :=
      shortcut_nodup (fun _ _ => 0) q0.length q0 le_rfl hq0_chain hq0_head hq0_last
    refine ⟨q1, hnd1, hhq1, hlq1, hcq1, ?_⟩
    intro v hv
    have hv0 : v ∈ p.map owner := dedupAdj_mem (p.map owner) v (hsub1 v hv)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv0
    exact hmem_ok u hu
  exact ⟨J, B, h1, h2, h3, h4, h5⟩

end PEqualNP.Outside.L_lib_2141_aux

theorem PEqualNP.Outside.L_lib_2141 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat),
  let edges := fun {n : Nat} (G : SimpleGraph (Fin n)) =>
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) =>
    (Finset.univ.filter (fun v => G.Adj u v)).card
  let valid := fun {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) =>
    3 ≤ n ∧ G.Connected ∧ Function.Injective a ∧ ∀ u, degree G u = 1 ↔ ∃ i, a i = u
  let ok := fun {size : Nat} (host : SimpleGraph (Fin size)) (portAt : Fin k → Fin size)
      (limit : Fin size × Fin size → Nat) (demand : Nat) (pin : Fin k → Nat) =>
    ∃ x : Fin size → Fin size → Nat,
      (∀ u v, host.Adj u v → x u v ≤ demand ∧ demand ≤ x u v + x v u ∧
        x u v + x v u ≤ demand + limit (min u v, max u v)) ∧
      (∀ u v z, host.Adj u v → host.Adj u z → v ≠ z → demand ≤ x u v + x u z) ∧
      ∀ i j, host.Adj (portAt i) j → x (portAt i) j = pin i
  let independent := fun (H : SimpleGraph (Fin k)) (S : Finset (Fin k)) =>
    ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j
  let accepts := fun {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
      (b : Fin n × Fin n → Nat) (q : Nat) (S : Finset (Fin k)) =>
    ok G a b q (fun i => if i ∈ S then q else 0)
  ∀ (H : SimpleGraph (Fin k)) (q n : Nat) (G : SimpleGraph (Fin n))
    (a : Fin k → Fin n) (b : Fin n × Fin n → Nat), 0 < q → valid G a →
    (∀ S : Finset (Fin k), S.card ≤ 2 → (accepts G a b q S ↔ independent H S)) →
    ∃ (J : SimpleGraph (Fin k)) (B : Fin k → Finset (Fin n)),
      (∀ i, a i ∈ B i) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i u, u ∈ B i → ∃ p : List (Fin n), p.head? = some (a i) ∧ p.getLast? = some u ∧
        p.IsChain G.Adj ∧ ∀ v ∈ p, v ∈ B i) ∧
      (∀ i j, J.Adj i j → H.Adj i j ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) ∧
      ∀ i j, H.Adj i j → ∃ p : List (Fin k), p.Nodup ∧ p.head? = some i ∧
        p.getLast? = some j ∧ p.IsChain J.Adj ∧
        ∀ v ∈ p, (v = i ∨ H.Adj i v) ∧ (v = j ∨ H.Adj j v)) := by
  intro k edges degree valid ok independent accepts H q n G a b hq hval hacc
  refine PEqualNP.Outside.L_lib_2141_aux.main_proof k H q n G a b hq hval.2.1 hval.2.2.1 ?_
  intro S hS
  have h := hacc S hS
  convert h using 1
  simp only [accepts, ok, PEqualNP.Outside.L_lib_2141_aux.okPred, PEqualNP.Outside.L_lib_2141_aux.edgeW]
  exact exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => by
      by_cases hi : i ∈ S <;> simp [hi]
