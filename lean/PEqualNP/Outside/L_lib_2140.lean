import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

namespace PEqualNP.Outside.L_lib_2140_aux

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

section LowerBound

noncomputable section

private lemma dist_ge_of_ok_mem {k n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
    (b : Fin n × Fin n → ℕ) (q : ℕ) (S : Finset (Fin k))
    (hconn : G.Connected) (hinj : Function.Injective a)
    {i j : Fin k} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) {x : Fin n → Fin n → ℕ}
    (hx : okPred G a b q (fun r => if r ∈ S then q else 0) x) :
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
      have hadj : G.Adj (a i) v := (List.isChain_cons_cons.mp hc).1
      have h1 : x (a i) v = q := by
        have := hx.2.2 i v hadj
        simpa [hi] using this
      have h2 : lastBack x (a i :: v :: rest) = q := by
        apply lastBack_of_last (G := G) (t := a j) (pin_t := q)
        · intro w hw'; have := hx.2.2 j w hw'; simpa [hj] using this
        · exact hc
        · exact hl
      omega

private def graphOf {n : ℕ} (F : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def compOf {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.Reachable u v)

private def compSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (compOf G)

private def nComp {n : ℕ} (F : Finset (Fin n × Fin n)) : ℕ :=
  (compSet (graphOf F)).card

private lemma compOf_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    compOf G u = compOf G v ↔ G.Reachable u v := by
  constructor
  · intro h
    have hv : v ∈ compOf G v := by simp [compOf]
    rw [← h] at hv
    exact (Finset.mem_filter.mp hv).2
  · intro h
    ext w
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu => h.symm.trans hu, fun hv => h.trans hv⟩

private lemma nComp_empty (n : ℕ) : nComp (∅ : Finset (Fin n × Fin n)) = n := by
  unfold nComp compSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro u v h
    have hr := (compOf_eq_iff (graphOf (∅ : Finset (Fin n × Fin n))) u v).mp h
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons hadj _ => simp [graphOf] at hadj

private lemma graphOf_mono {n : ℕ} {F₁ F₂ : Finset (Fin n × Fin n)} (hsub : F₁ ⊆ F₂)
    {u v : Fin n} (hr : (graphOf F₁).Reachable u v) : (graphOf F₂).Reachable u v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    have hadj' : (graphOf F₂).Adj _ _ :=
      ⟨hadj.1, hadj.2.elim (fun h => Or.inl (hsub h)) (fun h => Or.inr (hsub h))⟩
    exact (SimpleGraph.Adj.reachable hadj').trans ih

private lemma reachable_insert_cases {n : ℕ} (F : Finset (Fin n × Fin n)) (e : Fin n × Fin n)
    {u v : Fin n} (hr : (graphOf (insert e F)).Reachable u v) :
    (graphOf F).Reachable u v ∨
      ((graphOf F).Reachable u e.1 ∨ (graphOf F).Reachable u e.2) ∧
      ((graphOf F).Reachable e.1 v ∨ (graphOf F).Reachable e.2 v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hadj _ ih =>
    have hstep : (graphOf F).Adj a b ∨ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
      rcases hadj.2 with h | h
      · rcases Finset.mem_insert.mp h with heq | hf
        · right; left; exact Prod.mk.inj heq
        · left; exact ⟨hadj.1, Or.inl hf⟩
      · rcases Finset.mem_insert.mp h with heq | hf
        · right; right; have := Prod.mk.inj heq; exact ⟨this.2, this.1⟩
        · left; exact ⟨hadj.1, Or.inr hf⟩
    rcases hstep with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with hbc | ⟨hb, hc⟩
      · exact Or.inl ((SimpleGraph.Adj.reachable hab).trans hbc)
      · exact Or.inr ⟨hb.imp (fun h => (SimpleGraph.Adj.reachable hab).trans h)
          (fun h => (SimpleGraph.Adj.reachable hab).trans h), hc⟩
    · rcases ih with hbc | ⟨_, hc⟩
      · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr hbc⟩
      · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), hc⟩
    · rcases ih with hbc | ⟨_, hc⟩
      · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl hbc⟩
      · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), hc⟩

private lemma nComp_insert_le {n : ℕ} (F : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    nComp F ≤ nComp (insert e F) + 1 := by
  by_cases hreach : (graphOf F).Reachable e.1 e.2
  · have heq : compSet (graphOf (insert e F)) = compSet (graphOf F) := by
      unfold compSet
      congr 1; funext u; ext v
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr
        rcases reachable_insert_cases F e hr with h | ⟨hu, hv⟩
        · exact h
        · rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
          · exact hu1.trans hv1
          · exact hu1.trans (hreach.trans hv2)
          · exact hu2.trans (hreach.symm.trans hv1)
          · exact hu2.trans hv2
      · exact graphOf_mono (Finset.subset_insert e F)
    unfold nComp; rw [heq]; omega
  · have hne : e.1 ≠ e.2 := fun h => hreach (h ▸ SimpleGraph.Reachable.refl _)
    have hadj_e : (graphOf (insert e F)).Adj e.1 e.2 :=
      ⟨hne, Or.inl (Finset.mem_insert_self e F)⟩
    let C₁ := compOf (graphOf F) e.1
    let C₂ := compOf (graphOf F) e.2
    have hC1_mem : C₁ ∈ compSet (graphOf F) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ e.1)
    have hC2_mem : C₂ ∈ compSet (graphOf F) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ e.2)
    have hC12_ne : C₁ ≠ C₂ := fun h => hreach ((compOf_eq_iff _ _ _).mp h)
    have hsub : ((compSet (graphOf F)).erase C₁).erase C₂ ⊆ compSet (graphOf (insert e F)) := by
      intro C hC
      have hne2 : C ≠ C₂ := (Finset.mem_erase.mp hC).1
      have hne1 : C ≠ C₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).1
      rcases Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).2 with ⟨u, _, rfl⟩
      have hu1 : ¬ (graphOf F).Reachable u e.1 := fun hr => hne1 ((compOf_eq_iff _ _ _).mpr hr)
      have hu2 : ¬ (graphOf F).Reachable u e.2 := fun hr => hne2 ((compOf_eq_iff _ _ _).mpr hr)
      have heqC : compOf (graphOf F) u = compOf (graphOf (insert e F)) u := by
        ext v
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact graphOf_mono (Finset.subset_insert e F)
        · intro hr
          rcases reachable_insert_cases F e hr with h | ⟨hu, _⟩
          · exact h
          · exact (hu.elim hu1 hu2).elim
      rw [heqC]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    let C₁₂ := compOf (graphOf (insert e F)) e.1
    have hC12_mem : C₁₂ ∈ compSet (graphOf (insert e F)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ e.1)
    have hC12_not : C₁₂ ∉ ((compSet (graphOf F)).erase C₁).erase C₂ := by
      intro hmem
      have hne1 : C₁₂ ≠ C₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
      rcases Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2 with ⟨u, _, hu⟩
      have he1_mem : e.1 ∈ C₁₂ := by simp [C₁₂, compOf]
      rw [← hu] at he1_mem
      have hru : (graphOf F).Reachable u e.1 := (Finset.mem_filter.mp he1_mem).2
      exact hne1 (hu.symm.trans ((compOf_eq_iff _ _ _).mpr hru))
    have hsub2 : insert C₁₂ (((compSet (graphOf F)).erase C₁).erase C₂) ⊆
        compSet (graphOf (insert e F)) :=
      Finset.insert_subset hC12_mem hsub
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem hC12_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hC12_ne.symm, hC2_mem⟩),
        Finset.card_erase_of_mem hC1_mem] at hcard
    have hge2 : 2 ≤ (compSet (graphOf F)).card := by
      have : ({C₁, C₂} : Finset (Finset (Fin n))) ⊆ compSet (graphOf F) :=
        Finset.insert_subset hC1_mem (Finset.singleton_subset_iff.mpr hC2_mem)
      have hc := Finset.card_le_card this
      rw [Finset.card_pair hC12_ne] at hc
      exact hc
    unfold nComp; omega

private lemma nComp_union_le {n : ℕ} (E₁ E₂ : Finset (Fin n × Fin n)) :
    nComp E₁ ≤ nComp (E₁ ∪ E₂) + E₂.card := by
  induction E₂ using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.card_insert_of_notMem he, Finset.union_insert]
    have hstep := nComp_insert_le (E₁ ∪ s) e
    omega

private lemma nComp_connected {n : ℕ} (hn : 0 < n) (F : Finset (Fin n × Fin n))
    (hconn : (graphOf F).Connected) : nComp F = 1 := by
  unfold nComp compSet
  rw [Finset.card_eq_one]
  let u₀ : Fin n := ⟨0, hn⟩
  refine ⟨compOf (graphOf F) u₀, ?_⟩
  ext C
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    exact (compOf_eq_iff _ v u₀).mpr (hconn v u₀)
  · rintro rfl
    exact ⟨u₀, rfl⟩

private lemma exists_unit_edge_of_walk_weight_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (b : Fin n × Fin n → ℕ) {p : List (Fin n)} {u v : Fin n}
    (hc : p.IsChain G.Adj) (hh : p.head? = some u) (hl : p.getLast? = some v)
    (hw : walkWeight (edgeW b) p = 1) :
    ∃ x y : Fin n, G.Adj x y ∧ edgeW b x y = 1 ∧
      wDist G (edgeW b) u x = 0 ∧ wDist G (edgeW b) y v = 0 := by
  induction p generalizing u with
  | nil => simp at hh
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases tl with
    | nil => simp [walkWeight] at hw
    | cons c rest =>
      simp only [List.isChain_cons_cons] at hc
      simp only [walkWeight] at hw
      by_cases h0 : edgeW b a c = 0
      · have hw' : walkWeight (edgeW b) (c :: rest) = 1 := by omega
        simp only [List.getLast?_cons_cons] at hl
        obtain ⟨x, y, hxy, h1, hcx, hyv⟩ := ih hc.2 rfl hl hw'
        refine ⟨x, y, hxy, h1, ?_, hyv⟩
        have huc : wDist G (edgeW b) a c = 0 := by
          have := wDist_edge G (edgeW b) hc.1; omega
        have htri := wDist_triangle G (edgeW b) hconn a c x
        omega
      · have h1 : edgeW b a c = 1 := by omega
        have hw' : walkWeight (edgeW b) (c :: rest) = 0 := by omega
        simp only [List.getLast?_cons_cons] at hl
        refine ⟨a, c, hc.1, h1, wDist_self G (edgeW b) a, ?_⟩
        have := wDist_le_of_walk G (edgeW b) hc.2 rfl hl
        omega

private lemma reachable_E0_iff_wDist_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (b : Fin n × Fin n → ℕ) (u v : Fin n) :
    let E0 := ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).filter (fun e => b e = 0)
    (graphOf E0).Reachable u v ↔ wDist G (edgeW b) u v = 0 := by
  intro E0
  have hE0_adj : ∀ x y : Fin n, (graphOf E0).Adj x y ↔ G.Adj x y ∧ edgeW b x y = 0 := by
    intro x y
    constructor
    · rintro ⟨hne, h | h⟩
      · simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at h
        refine ⟨h.1.2, ?_⟩
        unfold edgeW
        rw [min_eq_left (le_of_lt h.1.1), max_eq_right (le_of_lt h.1.1)]
        exact h.2
      · simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at h
        refine ⟨h.1.2.symm, ?_⟩
        unfold edgeW
        rw [min_eq_right (le_of_lt h.1.1), max_eq_left (le_of_lt h.1.1)]
        exact h.2
    · rintro ⟨hadj, hw0⟩
      refine ⟨hadj.ne, ?_⟩
      rcases lt_trichotomy x y with hlt | heq | hgt
      · left
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hlt, hadj⟩, ?_⟩
        unfold edgeW at hw0
        rwa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hw0
      · exact (hadj.ne heq).elim
      · right
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hgt, hadj.symm⟩, ?_⟩
        unfold edgeW at hw0
        rwa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hw0
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact wDist_self G (edgeW b) _
    | @cons x y z hadj _ ih =>
      have ⟨hxy, hw0⟩ := (hE0_adj x y).mp hadj
      have h1 : wDist G (edgeW b) x y = 0 := by
        have := wDist_edge G (edgeW b) hxy; omega
      have htri := wDist_triangle G (edgeW b) hconn x y z
      omega
  · intro hw0
    obtain ⟨p0, hnd0, hc0, hh0, hl0, hwp0⟩ := exists_shortest G (edgeW b) hconn u v
    have hpath : ∃ p : List (Fin n), p.IsChain G.Adj ∧ p.head? = some u ∧
        p.getLast? = some v ∧ walkWeight (edgeW b) p = 0 := ⟨p0, hc0, hh0, hl0, by omega⟩
    clear p0 hnd0 hc0 hh0 hl0 hwp0 hw0
    obtain ⟨p, hc, hh, hl, hwp0⟩ := hpath
    induction p generalizing u with
    | nil => simp at hh
    | cons a tl ih =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact SimpleGraph.Reachable.refl _
      | cons c rest =>
        simp only [List.isChain_cons_cons] at hc
        simp only [List.getLast?_cons_cons] at hl
        simp only [walkWeight] at hwp0
        have hstep : (graphOf E0).Adj a c := (hE0_adj a c).mpr ⟨hc.1, by omega⟩
        exact (SimpleGraph.Adj.reachable hstep).trans (ih c hc.2 rfl hl (by omega))

private lemma lower_bound_2140 (k n : ℕ) (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) (ports : Fin k → Fin n) (b : Fin n × Fin n → ℕ)
    (hval : 3 ≤ n ∧ G.Connected ∧ Function.Injective ports ∧
      ∀ u, (Finset.univ.filter (fun v => G.Adj u v)).card = 1 ↔ ∃ i, ports i = u)
    (hacc : ∀ S : Finset (Fin k), S.card ≤ 2 →
      ((∃ x, okPred G ports b 2 (fun i => if i ∈ S then 2 else 0) x) ↔
        ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j)) :
    let edgesG := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
    let edgesH := (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 < e.2 ∧ H.Adj e.1 e.2)
    let hood := fun i : Fin k => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := ((edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))).card
    let comp := fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    t ≤ (edgesG.filter (fun e => b e = 1)).card ∧ r ≤ edgesG.card + 1 - n := by
  intro edgesG edgesH hood t comp r
  have hconn : G.Connected := hval.2.1
  have hinj : Function.Injective ports := hval.2.2.1
  have hn3 : 3 ≤ n := hval.1
  have hx0_ex : ∃ x, okPred G ports b 2 (fun _ => 0) x := by
    have h := (hacc ∅ (by simp)).mpr (by intro i hi; simp at hi)
    simpa using h
  obtain ⟨x₀, hx₀⟩ := hx0_ex
  have hxi_ex : ∀ i : Fin k, ∃ x, okPred G ports b 2 (fun j => if j = i then 2 else 0) x := by
    intro i
    have h := (hacc {i} (by simp)).mpr (by
      intro u hu v hv
      simp only [Finset.mem_singleton] at hu hv
      subst hu; subst hv; exact H.loopless.irrefl _)
    simpa using h

  have hadj_iff : ∀ i j : Fin k, i ≠ j → (H.Adj i j ↔ wDist G (edgeW b) (ports i) (ports j) ≤ 1) := by
    intro i j hij
    constructor
    · intro hadj
      by_contra hge
      have hdist : 2 ≤ wDist G (edgeW b) (ports i) (ports j) := by omega
      obtain ⟨xᵢ, hxᵢ⟩ := hxi_ex i
      obtain ⟨xⱼ, hxⱼ⟩ := hxi_ex j
      have hpair := ok_pair_of_dist_ge G ports b 2 hconn hx₀ hxᵢ hxⱼ hdist
      have hind := (hacc {i, j} (by exact Finset.card_le_two)).mp hpair
      exact hind i (by simp) j (by simp) hadj
    · intro hle
      by_contra hna
      have hind : ∀ u ∈ ({i, j} : Finset (Fin k)), ∀ v ∈ ({i, j} : Finset (Fin k)), ¬ H.Adj u v := by
        intro u hu v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact H.loopless.irrefl _
        · exact hna
        · exact fun h => hna h.symm
        · exact H.loopless.irrefl _
      obtain ⟨x, hx⟩ := (hacc {i, j} (by exact Finset.card_le_two)).mpr hind
      have hdist := dist_ge_of_ok_pair G ports b 2 hconn hinj hij hx
      omega
  have hhood_iff : ∀ i j : Fin k, j ∈ hood i ↔ wDist G (edgeW b) (ports i) (ports j) ≤ 1 := by
    intro i j
    simp only [hood, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hij : i = j
    · subst hij
      simp [wDist_self]
    · simp only [Ne.symm hij, false_or]
      exact hadj_iff i j hij
  have hdist0_eq_hood : ∀ i j : Fin k,
      wDist G (edgeW b) (ports i) (ports j) = 0 → hood i = hood j := by
    intro i j h0
    ext l
    rw [hhood_iff i l, hhood_iff j l]
    have h1 := wDist_triangle G (edgeW b) hconn (ports i) (ports j) (ports l)
    have h2 := wDist_triangle G (edgeW b) hconn (ports j) (ports i) (ports l)
    have hsym := wDist_symm G (edgeW b) hconn (edgeW_symm b) (ports i) (ports j)
    omega

  let VQ : Finset (Finset (Fin k)) := Finset.univ.image hood
  let EQ : Finset (Finset (Finset (Fin k))) :=
    (edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))
  let CH : Finset (Finset (Fin k)) := Finset.univ.image comp

  have hrep_ex : ∀ C : Finset (Fin k), C ∈ VQ → ∃ i : Fin k, hood i = C := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨i, _, hi⟩
    exact ⟨i, hi⟩

  let E0 : Finset (Fin n × Fin n) := edgesG.filter (fun e => b e = 0)
  have hZ_iff : ∀ u v : Fin n, (graphOf E0).Reachable u v ↔ wDist G (edgeW b) u v = 0 :=
    fun u v => reachable_E0_iff_wDist_zero G hconn b u v
  let ZComp : Fin n → Finset (Fin n) := compOf (graphOf E0)
  have hZ_eq_iff : ∀ u v : Fin n, ZComp u = ZComp v ↔ wDist G (edgeW b) u v = 0 := by
    intro u v
    rw [compOf_eq_iff, hZ_iff]
  have hhood_adj : ∀ i i' j j' : Fin k,
      hood i = hood i' → hood j = hood j' → hood i ≠ hood j → (H.Adj i j ↔ H.Adj i' j') := by
    intro i i' j j' hi hj hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hi'j' : i' ≠ j' := fun h => hne (hi.trans (h ▸ hj.symm))
    have hi'j : i' ≠ j := fun h => hne (hi.trans (h ▸ rfl))
    have h1 : H.Adj i j ↔ j ∈ hood i := by
      simp [hood, Ne.symm hij]
    have h2 : j ∈ hood i' ↔ H.Adj i' j := by
      simp [hood, Ne.symm hi'j]
    have h3 : H.Adj i' j ↔ i' ∈ hood j := by
      simp [hood, hi'j, SimpleGraph.adj_comm]
    have h4 : i' ∈ hood j' ↔ H.Adj i' j' := by
      simp [hood, hi'j', SimpleGraph.adj_comm]
    rw [h1, hi, h2, h3, hj, h4]

  let rep : {C // C ∈ VQ} → Fin k := fun C => Classical.choose (hrep_ex C.1 C.2)
  have hrep_hood : ∀ C : {C // C ∈ VQ}, hood (rep C) = C.1 :=
    fun C => Classical.choose_spec (hrep_ex C.1 C.2)
  let ZC : {C // C ∈ VQ} → Finset (Fin n) := fun C => ZComp (ports (rep C))
  have hZC_inj : Function.Injective ZC := by
    intro C₁ C₂ heq
    have h0 : wDist G (edgeW b) (ports (rep C₁)) (ports (rep C₂)) = 0 :=
      (hZ_eq_iff _ _).mp heq
    have hheq := hdist0_eq_hood (rep C₁) (rep C₂) h0
    rw [hrep_hood C₁, hrep_hood C₂] at hheq
    exact Subtype.ext hheq

  have hEQ_edge_ex : ∀ P : Finset (Finset (Fin k)), P ∈ EQ →
      ∃ e ∈ edgesG.filter (fun e => b e = 1),
        ∃ C₁ C₂ : {C // C ∈ VQ}, C₁ ≠ C₂ ∧ P = {C₁.1, C₂.1} ∧
          ZComp e.1 = ZC C₁ ∧ ZComp e.2 = ZC C₂ := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨⟨i, j⟩, he, rfl⟩
    simp only [edgesH, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : hood i ≠ hood j := he.2
    have hCi_mem : hood i ∈ VQ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hCj_mem : hood j ∈ VQ := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let C₁ : {C // C ∈ VQ} := ⟨hood i, hCi_mem⟩
    let C₂ : {C // C ∈ VQ} := ⟨hood j, hCj_mem⟩
    have hC12_ne : C₁ ≠ C₂ := fun h => hne (congrArg Subtype.val h)
    have hadj_rep : H.Adj (rep C₁) (rep C₂) :=
      (hhood_adj i (rep C₁) j (rep C₂) (hrep_hood C₁).symm (hrep_hood C₂).symm hne).mp he.1.2
    have hdist_le : wDist G (edgeW b) (ports (rep C₁)) (ports (rep C₂)) ≤ 1 :=
      (hadj_iff _ _ hadj_rep.ne).mp hadj_rep
    have hdist_ne0 : wDist G (edgeW b) (ports (rep C₁)) (ports (rep C₂)) ≠ 0 := by
      intro h0
      have := hdist0_eq_hood _ _ h0
      rw [hrep_hood C₁, hrep_hood C₂] at this
      exact hne this
    have hdist_eq1 : wDist G (edgeW b) (ports (rep C₁)) (ports (rep C₂)) = 1 := by omega
    obtain ⟨p, _, hc, hh, hl, hwp⟩ :=
      exists_shortest G (edgeW b) hconn (ports (rep C₁)) (ports (rep C₂))
    obtain ⟨x, y, hxy, hbw1, hux, hyv⟩ :=
      exists_unit_edge_of_walk_weight_one hconn b hc hh hl (hwp.trans hdist_eq1)
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have hb1 : b (x, y) = 1 := by
        unfold edgeW at hbw1
        rwa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hbw1
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hxy⟩, hb1⟩,
        C₁, C₂, hC12_ne, rfl, ?_, ?_⟩
      · exact ((hZ_eq_iff _ _).mpr hux).symm
      · exact (hZ_eq_iff _ _).mpr hyv
    · exact (hxy.ne heq).elim
    · have hb1 : b (y, x) = 1 := by
        unfold edgeW at hbw1
        rwa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hbw1
      refine ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hxy.symm⟩, hb1⟩,
        C₂, C₁, hC12_ne.symm, Finset.pair_comm C₁.1 C₂.1, ?_, ?_⟩
      · exact (hZ_eq_iff _ _).mpr hyv
      · exact ((hZ_eq_iff _ _).mpr hux).symm

  let eQ : {P // P ∈ EQ} → Fin n × Fin n := fun P => Classical.choose (hEQ_edge_ex P.1 P.2)
  have heQ_spec : ∀ P : {P // P ∈ EQ},
      eQ P ∈ edgesG.filter (fun e => b e = 1) ∧
      ∃ C₁ C₂ : {C // C ∈ VQ}, C₁ ≠ C₂ ∧ P.1 = {C₁.1, C₂.1} ∧
        ZComp (eQ P).1 = ZC C₁ ∧ ZComp (eQ P).2 = ZC C₂ :=
    fun P => Classical.choose_spec (hEQ_edge_ex P.1 P.2)
  have heQ_inj : Function.Injective eQ := by
    intro P₁ P₂ heq
    obtain ⟨_, C₁, C₂, _, hP1, hZ11, hZ12⟩ := heQ_spec P₁
    obtain ⟨_, D₁, D₂, _, hP2, hZ21, hZ22⟩ := heQ_spec P₂
    rw [heq] at hZ11 hZ12
    have hC1 : C₁ = D₁ := hZC_inj (hZ11.symm.trans hZ21)
    have hC2 : C₂ = D₂ := hZC_inj (hZ12.symm.trans hZ22)
    apply Subtype.ext
    rw [hP1, hP2, hC1, hC2]

  have hbound1 : t ≤ (edgesG.filter (fun e => b e = 1)).card := by
    let EQ_img : Finset (Fin n × Fin n) := (Finset.univ : Finset {P // P ∈ EQ}).image eQ
    have hsub : EQ_img ⊆ edgesG.filter (fun e => b e = 1) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨P, _, rfl⟩
      exact (heQ_spec P).1
    have hcard : EQ_img.card = t := by
      rw [Finset.card_image_of_injective _ heQ_inj, Finset.card_univ, Fintype.card_coe]
    calc t = EQ_img.card := hcard.symm
      _ ≤ (edgesG.filter (fun e => b e = 1)).card := Finset.card_le_card hsub

  have hbound2 : r ≤ edgesG.card + 1 - n := by
    let EQ_img : Finset (Fin n × Fin n) := (Finset.univ : Finset {P // P ∈ EQ}).image eQ
    have hEQ_sub : EQ_img ⊆ edgesG := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨P, _, rfl⟩
      exact (Finset.mem_filter.mp (heQ_spec P).1).1
    have hEQ_disj : Disjoint E0 EQ_img := by
      rw [Finset.disjoint_left]
      intro e he0 heq
      have hb0 : b e = 0 := (Finset.mem_filter.mp he0).2
      rcases Finset.mem_image.mp heq with ⟨P, _, rfl⟩
      have hb1 : b (eQ P) = 1 := (Finset.mem_filter.mp (heQ_spec P).1).2
      omega
    have hEQ_card : EQ_img.card = t := by
      rw [Finset.card_image_of_injective _ heQ_inj, Finset.card_univ, Fintype.card_coe]
    let E1 := E0 ∪ EQ_img
    let E2 := edgesG \ E1
    have hE1_sub : E1 ⊆ edgesG := Finset.union_subset (Finset.filter_subset _ _) hEQ_sub
    have hE12_union : E1 ∪ E2 = edgesG := Finset.union_sdiff_of_subset hE1_sub
    have hE12_disj : Disjoint E1 E2 := disjoint_sdiff_self_right
    have hcard_edges : edgesG.card = E0.card + t + E2.card := by
      rw [← hE12_union, Finset.card_union_of_disjoint hE12_disj,
          Finset.card_union_of_disjoint hEQ_disj, hEQ_card]

    have hstep1 : n ≤ nComp E0 + E0.card := by
      have := nComp_union_le (∅ : Finset (Fin n × Fin n)) E0
      rw [Finset.empty_union, nComp_empty] at this
      exact this

    have hgraphG : graphOf edgesG = G := by
      ext u v
      simp only [graphOf, edgesG, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
        · exact h
        · exact h.symm
      · intro h
        refine ⟨h.ne, ?_⟩
        rcases lt_trichotomy u v with hlt | heq | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact (h.ne heq).elim
        · exact Or.inr ⟨hgt, h.symm⟩
    have hconn_edgesG : (graphOf edgesG).Connected := by rwa [hgraphG]
    have hstep2 : nComp E1 ≤ 1 + E2.card := by
      have h := nComp_union_le E1 E2
      rw [hE12_union, nComp_connected (by omega) edgesG hconn_edgesG] at h
      exact h

    let SQ : Finset (Finset (Fin n)) := Finset.univ.image ZC
    have hSQ_sub : SQ ⊆ compSet (graphOf E0) := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨C, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (ports (rep C)))
    have hSQ_card : SQ.card = VQ.card := by
      rw [Finset.card_image_of_injective _ hZC_inj, Finset.card_univ, Fintype.card_coe]
    have hVQ_le_nComp0 : VQ.card ≤ nComp E0 := by
      rw [← hSQ_card]; exact Finset.card_le_card hSQ_sub

    let CnonQ : Finset (Finset (Fin n)) := compSet (graphOf E0) \ SQ
    have hCnonQ_card : CnonQ.card = nComp E0 - VQ.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSQ_sub, hSQ_card]; rfl
    have hCnonQ_sub : CnonQ ⊆ compSet (graphOf E1) := by
      intro U hU
      have hU0 : U ∈ compSet (graphOf E0) := (Finset.mem_sdiff.mp hU).1
      have hUnQ : U ∉ SQ := (Finset.mem_sdiff.mp hU).2
      rcases Finset.mem_image.mp hU0 with ⟨u, _, rfl⟩
      have hno_touch : ∀ e ∈ EQ_img, ZComp u ≠ ZComp e.1 ∧ ZComp u ≠ ZComp e.2 := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨P, _, rfl⟩
        obtain ⟨_, C₁, C₂, _, _, h1, h2⟩ := heQ_spec P
        constructor <;> intro heq
        · exact hUnQ (Finset.mem_image.mpr ⟨C₁, Finset.mem_univ _, h1.symm.trans heq.symm⟩)
        · exact hUnQ (Finset.mem_image.mpr ⟨C₂, Finset.mem_univ _, h2.symm.trans heq.symm⟩)
      have hwalk_E0 : ∀ a b : Fin n, (graphOf E1).Reachable a b →
          ZComp a = ZComp u → (graphOf E0).Reachable a b := by
        intro a b hr ha
        obtain ⟨w⟩ := hr
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj _ ih =>
          have hstep0 : (graphOf E0).Adj x y := by
            rcases hadj.2 with h | h
            · rcases Finset.mem_union.mp h with h0 | hq
              · exact ⟨hadj.1, Or.inl h0⟩
              · exact ((hno_touch (x, y) hq).1 ha.symm).elim
            · rcases Finset.mem_union.mp h with h0 | hq
              · exact ⟨hadj.1, Or.inr h0⟩
              · exact ((hno_touch (y, x) hq).2 ha.symm).elim
          have hy : ZComp y = ZComp u := by
            have : ZComp x = ZComp y := (compOf_eq_iff _ _ _).mpr (SimpleGraph.Adj.reachable hstep0)
            exact this.symm.trans ha
          exact (SimpleGraph.Adj.reachable hstep0).trans (ih hy)
      have heq_comp : compOf (graphOf E1) u = ZComp u := by
        ext v
        simp only [compOf, ZComp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hr => hwalk_E0 u v hr rfl, graphOf_mono Finset.subset_union_left⟩
      change ZComp u ∈ compSet (graphOf E1)
      rw [← heq_comp]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)

    have hEQ_img_adj : ∀ x y : Fin n, ((x, y) ∈ EQ_img ∨ (y, x) ∈ EQ_img) →
        ∃ C₁ C₂ : {C // C ∈ VQ}, ZComp x = ZC C₁ ∧ ZComp y = ZC C₂ ∧ H.Adj (rep C₁) (rep C₂) := by
      intro x y hmem
      have hex : ∃ P : {P // P ∈ EQ}, (eQ P = (x, y) ∨ eQ P = (y, x)) := by
        rcases hmem with h | h <;> rcases Finset.mem_image.mp h with ⟨P, _, hP⟩
        · exact ⟨P, Or.inl hP⟩
        · exact ⟨P, Or.inr hP⟩
      obtain ⟨P, hPeq⟩ := hex
      obtain ⟨_, D₁, D₂, hDne, hPpair, hZ1, hZ2⟩ := heQ_spec P
      have hHadj : H.Adj (rep D₁) (rep D₂) := by
        rcases Finset.mem_image.mp P.2 with ⟨⟨i, j⟩, hij, hpair⟩
        simp only [edgesH, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        have heq_pair : ({hood i, hood j} : Finset (Finset (Fin k))) = {D₁.1, D₂.1} :=
          hpair.trans hPpair
        have hD1_in : D₁.1 ∈ ({hood i, hood j} : Finset (Finset (Fin k))) := by
          rw [heq_pair]; simp
        have hD2_in : D₂.1 ∈ ({hood i, hood j} : Finset (Finset (Fin k))) := by
          rw [heq_pair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD1_in hD2_in
        rcases hD1_in with h1 | h1 <;> rcases hD2_in with h2 | h2
        · exact (hDne (Subtype.ext (h1.trans h2.symm))).elim
        · exact (hhood_adj i (rep D₁) j (rep D₂)
            ((hrep_hood D₁).trans h1).symm ((hrep_hood D₂).trans h2).symm hij.2).mp hij.1.2
        · exact ((hhood_adj i (rep D₂) j (rep D₁)
            ((hrep_hood D₂).trans h2).symm ((hrep_hood D₁).trans h1).symm hij.2).mp hij.1.2).symm
        · exact (hDne (Subtype.ext (h1.trans h2.symm))).elim
      rcases hPeq with h | h
      · rw [h] at hZ1 hZ2
        exact ⟨D₁, D₂, hZ1, hZ2, hHadj⟩
      · rw [h] at hZ1 hZ2
        exact ⟨D₂, D₁, hZ2, hZ1, hHadj.symm⟩

    have hE1_to_H : ∀ u v : Fin n, (graphOf E1).Reachable u v →
        ∀ C₁ : {C // C ∈ VQ}, ZComp u = ZC C₁ →
          ∃ C₂ : {C // C ∈ VQ}, ZComp v = ZC C₂ ∧ H.Reachable (rep C₁) (rep C₂) := by
      intro u v hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil =>
        intro C₁ hC1
        exact ⟨C₁, hC1, SimpleGraph.Reachable.refl _⟩
      | @cons x y z hadj _ ih =>
        intro C₁ hC1
        have hstep : ∃ C' : {C // C ∈ VQ}, ZComp y = ZC C' ∧ H.Reachable (rep C₁) (rep C') := by
          have hdisj : (graphOf E0).Adj x y ∨ ((x, y) ∈ EQ_img ∨ (y, x) ∈ EQ_img) := by
            rcases hadj.2 with h | h <;> rcases Finset.mem_union.mp h with h0 | hq
            · exact Or.inl ⟨hadj.1, Or.inl h0⟩
            · exact Or.inr (Or.inl hq)
            · exact Or.inl ⟨hadj.1, Or.inr h0⟩
            · exact Or.inr (Or.inr hq)
          rcases hdisj with h0 | hq
          · refine ⟨C₁, ?_, SimpleGraph.Reachable.refl _⟩
            exact ((compOf_eq_iff _ _ _).mpr (SimpleGraph.Adj.reachable h0)).symm.trans hC1
          · obtain ⟨D₁, D₂, hZ1, hZ2, hHadj⟩ := hEQ_img_adj x y hq
            have hC1D1 : C₁ = D₁ := hZC_inj (hC1.symm.trans hZ1)
            subst hC1D1
            exact ⟨D₂, hZ2, SimpleGraph.Adj.reachable hHadj⟩
        obtain ⟨C', hC', hR1⟩ := hstep
        obtain ⟨C₂, hC2, hR2⟩ := ih C' hC'
        exact ⟨C₂, hC2, hR1.trans hR2⟩

    have hH_to_E1 : ∀ i j : Fin k, H.Reachable i j →
        (graphOf E1).Reachable
          (ports (rep ⟨hood i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
          (ports (rep ⟨hood j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)) := by
      intro i j hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c d hadj _ ih =>
        let Ca : {C // C ∈ VQ} := ⟨hood a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
        let Cc : {C // C ∈ VQ} := ⟨hood c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
        have hstep : (graphOf E1).Reachable (ports (rep Ca)) (ports (rep Cc)) := by
          by_cases hheq : hood a = hood c
          · have : Ca = Cc := Subtype.ext hheq
            rw [this]
          · have hPmem : ({hood a, hood c} : Finset (Finset (Fin k))) ∈ EQ := by
              rcases lt_trichotomy a c with hlt | heq | hgt
              · exact Finset.mem_image.mpr ⟨(a, c),
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, hheq⟩, rfl⟩
              · exact (hadj.ne heq).elim
              · exact Finset.mem_image.mpr ⟨(c, a),
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Ne.symm hheq⟩,
                  Finset.pair_comm (hood c) (hood a)⟩
            let P : {P // P ∈ EQ} := ⟨{hood a, hood c}, hPmem⟩
            obtain ⟨heP_mem, D₁, D₂, hDne, hPpair, hZ1, hZ2⟩ := heQ_spec P
            have heP_E1 : eQ P ∈ E1 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ P))
            have heP_ne : (eQ P).1 ≠ (eQ P).2 :=
              ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp heP_mem).1).2.1
            have heP_adj : (graphOf E1).Adj (eQ P).1 (eQ P).2 := ⟨heP_ne, Or.inl heP_E1⟩
            have h1_reach : (graphOf E1).Reachable (ports (rep D₁)) (eQ P).1 :=
              graphOf_mono Finset.subset_union_left ((compOf_eq_iff _ _ _).mp hZ1.symm)
            have h2_reach : (graphOf E1).Reachable (eQ P).2 (ports (rep D₂)) :=
              graphOf_mono Finset.subset_union_left ((compOf_eq_iff _ _ _).mp hZ2)
            have hD12 : (graphOf E1).Reachable (ports (rep D₁)) (ports (rep D₂)) :=
              h1_reach.trans ((SimpleGraph.Adj.reachable heP_adj).trans h2_reach)
            have hCa_in : Ca.1 ∈ ({D₁.1, D₂.1} : Finset (Finset (Fin k))) := by
              rw [← hPpair]; simp [P, Ca]
            have hCc_in : Cc.1 ∈ ({D₁.1, D₂.1} : Finset (Finset (Fin k))) := by
              rw [← hPpair]; simp [P, Cc]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hCa_in hCc_in
            rcases hCa_in with ha1 | ha2 <;> rcases hCc_in with hc1 | hc2
            · exact (hheq (ha1.trans hc1.symm)).elim
            · rw [show Ca = D₁ from Subtype.ext ha1, show Cc = D₂ from Subtype.ext hc2]; exact hD12
            · rw [show Ca = D₂ from Subtype.ext ha2, show Cc = D₁ from Subtype.ext hc1]; exact hD12.symm
            · exact (hheq (ha2.trans hc2.symm)).elim
        exact hstep.trans ih

    let liftD : Finset (Fin k) → Finset (Fin n) := fun D =>
      Finset.univ.filter (fun u : Fin n => ∃ C : {C // C ∈ VQ}, rep C ∈ D ∧ ZComp u = ZC C)
    let CQ : Finset (Finset (Fin n)) := CH.image liftD
    have hCQ_sub : CQ ⊆ compSet (graphOf E1) := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨D, hD, rfl⟩
      rcases Finset.mem_image.mp hD with ⟨i₀, _, rfl⟩
      let C₀ : {C // C ∈ VQ} := ⟨hood i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
      have hi0_reach : H.Reachable i₀ (rep C₀) := by
        have hmem : rep C₀ ∈ hood i₀ := by
          change rep C₀ ∈ C₀.1; rw [← hrep_hood C₀]; simp [hood]
        rcases (Finset.mem_filter.mp hmem).2 with heq | hadj
        · rw [heq]
        · exact SimpleGraph.Adj.reachable hadj
      have hWeq : liftD (comp i₀) = compOf (graphOf E1) (ports (rep C₀)) := by
        ext u
        simp only [liftD, compOf, comp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨C, hrepC, hZu⟩
          have hrH : H.Reachable (rep C₀) (rep C) := hi0_reach.symm.trans hrepC
          have hrE1 := hH_to_E1 (rep C₀) (rep C) hrH
          have hC0' : (⟨hood (rep C₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {C // C ∈ VQ}) = C₀ :=
            Subtype.ext (hrep_hood C₀)
          have hC' : (⟨hood (rep C), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {C // C ∈ VQ}) = C :=
            Subtype.ext (hrep_hood C)
          rw [hC0', hC'] at hrE1
          have hru : (graphOf E1).Reachable (ports (rep C)) u :=
            graphOf_mono Finset.subset_union_left ((compOf_eq_iff _ _ _).mp hZu.symm)
          exact hrE1.trans hru
        · intro hrE1
          obtain ⟨C, hZu, hRH⟩ := hE1_to_H (ports (rep C₀)) u hrE1 C₀ rfl
          exact ⟨C, hi0_reach.trans hRH, hZu⟩
      rw [hWeq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (ports (rep C₀)))
    have hCQ_disj : Disjoint CnonQ CQ := by
      rw [Finset.disjoint_left]
      intro W hW1 hW2
      have hW0 : W ∈ compSet (graphOf E0) := (Finset.mem_sdiff.mp hW1).1
      have hWnQ : W ∉ SQ := (Finset.mem_sdiff.mp hW1).2
      rcases Finset.mem_image.mp hW0 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hW2 with ⟨D, hD, hWeq⟩
      have hu_mem : u ∈ compOf (graphOf E0) u := by simp [compOf]
      rw [← hWeq] at hu_mem
      obtain ⟨C, _, hZu⟩ := (Finset.mem_filter.mp hu_mem).2
      exact hWnQ (Finset.mem_image.mpr ⟨C, Finset.mem_univ _, hZu.symm⟩)
    have hCQ_card : CQ.card = CH.card := by
      apply Finset.card_image_of_injOn
      intro D₁ hD₁ D₂ hD₂ heq
      rcases Finset.mem_image.mp hD₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hD₂ with ⟨i₂, _, rfl⟩
      let C₁ : {C // C ∈ VQ} := ⟨hood i₁, Finset.mem_image_of_mem _ (Finset.mem_univ i₁)⟩
      have hi1_reach : H.Reachable i₁ (rep C₁) := by
        have hmem : rep C₁ ∈ hood i₁ := by
          change rep C₁ ∈ C₁.1; rw [← hrep_hood C₁]; simp [hood]
        rcases (Finset.mem_filter.mp hmem).2 with h | h
        · rw [h]
        · exact SimpleGraph.Adj.reachable h
      have hmem1 : ports (rep C₁) ∈ liftD (comp i₁) := by
        simp only [liftD, comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨C₁, hi1_reach, rfl⟩
      rw [heq] at hmem1
      obtain ⟨C₂, hrep2, hZ12⟩ := (Finset.mem_filter.mp hmem1).2
      have hC12 : C₁ = C₂ := hZC_inj hZ12
      subst hC12
      have hreach12 : H.Reachable i₁ i₂ := hi1_reach.trans ((Finset.mem_filter.mp hrep2).2.symm)
      ext v
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hreach12.symm.trans h, fun h => hreach12.trans h⟩
    have hE1_ge : (nComp E0 - VQ.card) + CH.card ≤ nComp E1 := by
      have hsub : CnonQ ∪ CQ ⊆ compSet (graphOf E1) := Finset.union_subset hCnonQ_sub hCQ_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hCQ_disj, hCnonQ_card, hCQ_card] at hc
      exact hc
    dsimp only [r]
    change t + CH.card - VQ.card ≤ edgesG.card + 1 - n
    omega
  exact ⟨hbound1, hbound2⟩

end

end LowerBound

section UpperBound

noncomputable section

private def mkEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

private lemma mem_mkEdges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin n × Fin n} :
    e ∈ mkEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [mkEdges]

private def mkDeg {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v => G.Adj u v)).card

private lemma upper_k0 (H : SimpleGraph (Fin 0)) :
    let edgesH := mkEdges H
    let hood := fun i : Fin 0 => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := ((edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin 0))))).card
    let comp := fun i : Fin 0 => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : Fin 0 → Fin m) (c : Fin m × Fin m → ℕ),
      (3 ≤ m ∧ J.Connected ∧ Function.Injective d ∧ ∀ u, mkDeg J u = 1 ↔ ∃ i, d i = u) ∧
      (∀ v, mkDeg J v ≤ 3) ∧ (∀ e ∈ mkEdges J, c e ≤ 2) ∧
      ((mkEdges J).filter (fun e => c e = 1)).card = t ∧
      (2 ≤ 0 → (mkEdges J).card + 1 - m = r) ∧
      ∀ S : Finset (Fin 0),
        (∃ x, okPred J d c 2 (fun i => if i ∈ S then 2 else 0) x) ↔
          ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j := by
  intro edgesH hood t comp r
  let J : SimpleGraph (Fin 3) :=
    { Adj := fun u v => u ≠ v
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hdeg : ∀ u : Fin 3, mkDeg J u = 2 := by
    intro u
    unfold mkDeg
    trans (Finset.univ.erase u).card
    · congr 1; ext v; simp [J, ne_comm]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have ht0 : t = 0 := by
    have he : edgesH = ∅ := by
      ext e; exact e.1.elim0
    simp [t, he]
  refine ⟨3, J, Fin.elim0, fun _ => 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, ?_, fun i => i.elim0, ?_⟩
    · refine ⟨fun u v => ?_⟩
      by_cases h : u = v
      · rw [h]
      · exact SimpleGraph.Adj.reachable h
    · intro u
      rw [hdeg u]
      exact ⟨by omega, fun ⟨i, _⟩ => i.elim0⟩
  · intro v; rw [hdeg v]; omega
  · intro _ _; dsimp only; omega
  · rw [ht0]
    have : (mkEdges J).filter (fun _ : Fin 3 × Fin 3 => (2 : ℕ) = 1) = ∅ := by
      ext e; simp
    rw [this]; rfl
  · omega
  · intro S
    constructor
    · intro _ i; exact i.elim0
    · intro _
      refine ⟨fun _ _ => 1, ?_, ?_, ?_⟩
      · intro u v _; dsimp only [edgeW]; omega
      · intro u v z _ _ _; dsimp only; omega
      · intro i; exact i.elim0

private lemma upper_k1 (H : SimpleGraph (Fin 1)) :
    let edgesH := mkEdges H
    let hood := fun i : Fin 1 => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := ((edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin 1))))).card
    let comp := fun i : Fin 1 => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : Fin 1 → Fin m) (c : Fin m × Fin m → ℕ),
      (3 ≤ m ∧ J.Connected ∧ Function.Injective d ∧ ∀ u, mkDeg J u = 1 ↔ ∃ i, d i = u) ∧
      (∀ v, mkDeg J v ≤ 3) ∧ (∀ e ∈ mkEdges J, c e ≤ 2) ∧
      ((mkEdges J).filter (fun e => c e = 1)).card = t ∧
      (2 ≤ 1 → (mkEdges J).card + 1 - m = r) ∧
      ∀ S : Finset (Fin 1),
        (∃ x, okPred J d c 2 (fun i => if i ∈ S then 2 else 0) x) ↔
          ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j := by
  intro edgesH hood t comp r
  let J : SimpleGraph (Fin 4) :=
    { Adj := fun u v =>
        (u ≠ v ∧ u.val < 3 ∧ v.val < 3) ∨
        (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)
      symm := ⟨fun u v h => by
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h3, h2⟩
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let d : Fin 1 → Fin 4 := fun _ => ⟨3, by omega⟩
  let c : Fin 4 × Fin 4 → ℕ := fun e => if e.1.val < 3 ∧ e.2.val < 3 then 2 else 0
  have hdeg_val : ∀ u : Fin 4,
      mkDeg J u = if u.val = 3 then 1 else if u.val = 2 then 3 else 2 := by
    intro u
    unfold mkDeg
    rcases u with ⟨u, hu⟩
    match u with
    | 0 =>
      trans ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 4)).card
      · congr 1; ext ⟨v, hv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, J, ne_eq, Fin.ext_iff]
        omega
      · simp
    | 1 =>
      trans ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 4)).card
      · congr 1; ext ⟨v, hv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, J, ne_eq, Fin.ext_iff]
        omega
      · simp
    | 2 =>
      trans ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin 4)).card
      · congr 1; ext ⟨v, hv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, J, ne_eq, Fin.ext_iff]
        omega
      · simp
    | 3 =>
      trans ({⟨2, by omega⟩} : Finset (Fin 4)).card
      · congr 1; ext ⟨v, hv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, J,
          ne_eq, Fin.ext_iff]
        omega
      · simp
    | _ + 4 => omega
  have ht0 : t = 0 := by
    have he : edgesH = ∅ := by
      ext ⟨a, b⟩
      simp only [edgesH, mkEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hlt
      have ha := a.isLt; have hb := b.isLt; omega
    simp [t, he]
  refine ⟨4, J, d, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, ?_, fun i j _ => Subsingleton.elim i j, ?_⟩
    · refine ⟨fun u v => ?_⟩
      have h2 : ∀ w : Fin 4, J.Reachable w ⟨2, by omega⟩ := by
        intro w
        by_cases hw : w = ⟨2, by omega⟩
        · rw [hw]
        · apply SimpleGraph.Adj.reachable
          rcases w with ⟨w, hwlt⟩
          have : w ≠ 2 := fun h => hw (Fin.ext h)
          change ((⟨w, hwlt⟩ : Fin 4) ≠ ⟨2, by omega⟩ ∧ w < 3 ∧ 2 < 3) ∨ (w = 2 ∧ 2 = 3) ∨ (w = 3 ∧ 2 = 2)
          by_cases h3 : w = 3
          · exact Or.inr (Or.inr ⟨h3, rfl⟩)
          · exact Or.inl ⟨hw, by omega, by omega⟩
      exact (h2 u).trans (h2 v).symm
    · intro u
      rw [hdeg_val u]
      constructor
      · intro h
        have hu3 : u.val = 3 := by split_ifs at h <;> omega
        exact ⟨⟨0, by omega⟩, Fin.ext hu3.symm⟩
      · rintro ⟨_, rfl⟩; simp [d]
  · intro v; rw [hdeg_val v]; split_ifs <;> omega
  · intro e _; dsimp only [c]; split_ifs <;> omega
  · rw [ht0]
    have : (mkEdges J).filter (fun e => c e = 1) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h; dsimp only [c] at h; split_ifs at h <;> omega
    rw [this]; rfl
  · omega
  · intro S
    constructor
    · intro _ i _ j _
      rw [Subsingleton.elim j i]
      exact H.loopless.irrefl i
    · intro _
      by_cases h0 : (⟨0, by omega⟩ : Fin 1) ∈ S
      · let x : Fin 4 → Fin 4 → ℕ := fun u v =>
          if u.val = 3 ∧ v.val = 2 then 2
          else if u.val = 2 ∧ v.val = 3 then 0
          else if u.val = 2 ∨ v.val = 2 then 2
          else 1
        refine ⟨x, ?_, ?_, ?_⟩
        · intro u v huv
          have hcw : edgeW c u v = if u.val < 3 ∧ v.val < 3 then 2 else 0 := by
            unfold edgeW; dsimp only [c]
            by_cases hle : u ≤ v
            · rw [min_eq_left hle, max_eq_right hle]
            · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
              simp [and_comm]
          rw [hcw]
          dsimp only [x]
          rcases huv with ⟨hne, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
            split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
        · intro u v z huv huz hvz
          have hvz' : v.val ≠ z.val := fun h => hvz (Fin.ext h)
          dsimp only [x]
          rcases huv with ⟨h1, hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
          rcases huz with ⟨h2, hu2, hz2⟩ | ⟨hu2, hz2⟩ | ⟨hu2, hz2⟩ <;>
          (try have : u.val ≠ v.val := fun h => h1 (Fin.ext h)) <;>
          (try have : u.val ≠ z.val := fun h => h2 (Fin.ext h)) <;>
          (split_ifs <;> omega)
        · intro i j hij
          have hi : i = ⟨0, by omega⟩ := Subsingleton.elim i _
          subst hi
          simp only [h0, ite_true, d] at hij ⊢
          have hj : j.val = 2 := by
            rcases hij with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · simp at h1
            · simp at h1
            · exact h2
          simp [x, hj]
      · let x : Fin 4 → Fin 4 → ℕ := fun u v =>
          if u.val = 3 ∧ v.val = 2 then 0
          else if u.val = 2 ∧ v.val = 3 then 2
          else 1
        refine ⟨x, ?_, ?_, ?_⟩
        · intro u v huv
          have hcw : edgeW c u v = if u.val < 3 ∧ v.val < 3 then 2 else 0 := by
            unfold edgeW; dsimp only [c]
            by_cases hle : u ≤ v
            · rw [min_eq_left hle, max_eq_right hle]
            · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
              simp [and_comm]
          rw [hcw]
          dsimp only [x]
          rcases huv with ⟨hne, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> (split_ifs <;> omega)
        · intro u v z huv huz hvz
          dsimp only [x]
          rcases huv with ⟨h1, hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
          rcases huz with ⟨h2, hu2, hz2⟩ | ⟨hu2, hz2⟩ | ⟨hu2, hz2⟩ <;>
          (split_ifs <;> omega)
        · intro i j hij
          have hi : i = ⟨0, by omega⟩ := Subsingleton.elim i _
          subst hi
          simp only [h0, ite_false, d] at hij ⊢
          have hj : j.val = 2 := by
            rcases hij with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · simp at h1
            · simp at h1
            · exact h2
          simp [x, hj]

set_option maxHeartbeats 1200000 in
private lemma upper_ge2 (k : ℕ) (hk : 2 ≤ k) (H : SimpleGraph (Fin k)) :
    let edgesH := mkEdges H
    let hood := fun i : Fin k => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := ((edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))).card
    let comp := fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → ℕ),
      (3 ≤ m ∧ J.Connected ∧ Function.Injective d ∧ ∀ u, mkDeg J u = 1 ↔ ∃ i, d i = u) ∧
      (∀ v, mkDeg J v ≤ 3) ∧ (∀ e ∈ mkEdges J, c e ≤ 2) ∧
      ((mkEdges J).filter (fun e => c e = 1)).card = t ∧
      (2 ≤ k → (mkEdges J).card + 1 - m = r) ∧
      ∀ S : Finset (Fin k),
        (∃ x, okPred J d c 2 (fun i => if i ∈ S then 2 else 0) x) ↔
          ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j := by
  intro edgesH hood t comp r
  let VQ : Finset (Finset (Fin k)) := Finset.univ.image hood
  let EQ : Finset (Finset (Finset (Fin k))) :=
    (edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))
  let CH : Finset (Finset (Fin k)) := Finset.univ.image comp
  let NQ : ℕ := VQ.card
  have hNQ_pos : 1 ≤ NQ := by
    have h0 : hood ⟨0, by omega⟩ ∈ VQ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.card_pos.mpr ⟨_, h0⟩
  let eVQ : {C // C ∈ VQ} ≃ Fin NQ := VQ.equivFin
  let cls : Fin k → Fin NQ := fun i =>
    eVQ ⟨hood i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hcls_eq_iff : ∀ i j : Fin k, cls i = cls j ↔ hood i = hood j := by
    intro i j
    constructor
    · intro h
      have := eVQ.injective h
      exact congrArg Subtype.val this
    · intro h
      simp only [cls]; congr 1; exact Subtype.ext h
  have hcls_surj : ∀ a : Fin NQ, ∃ i : Fin k, cls i = a := by
    intro a
    rcases Finset.mem_image.mp (eVQ.symm a).2 with ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    have : (⟨hood i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : {C // C ∈ VQ}) = eVQ.symm a :=
      Subtype.ext hi
    simpa [cls, this] using eVQ.apply_symm_apply a
  have hhood_adj : ∀ i i' j j' : Fin k,
      hood i = hood i' → hood j = hood j' → hood i ≠ hood j → (H.Adj i j ↔ H.Adj i' j') := by
    intro i i' j j' hi hj hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hi'j' : i' ≠ j' := fun h => hne (hi.trans (h ▸ hj.symm))
    have hi'j : i' ≠ j := fun h => hne (hi.trans (h ▸ rfl))
    have h1 : H.Adj i j ↔ j ∈ hood i := by simp [hood, Ne.symm hij]
    have h2 : j ∈ hood i' ↔ H.Adj i' j := by simp [hood, Ne.symm hi'j]
    have h3 : H.Adj i' j ↔ i' ∈ hood j := by simp [hood, hi'j, SimpleGraph.adj_comm]
    have h4 : i' ∈ hood j' ↔ H.Adj i' j' := by simp [hood, hi'j', SimpleGraph.adj_comm]
    rw [h1, hi, h2, h3, hj, h4]
  have hsame_cls_adj : ∀ i j : Fin k, cls i = cls j → i ≠ j → H.Adj i j := by
    intro i j hceq hij
    have hheq := (hcls_eq_iff i j).mp hceq
    have hj : j ∈ hood j := by simp [hood]
    rw [← hheq] at hj
    rcases (Finset.mem_filter.mp hj).2 with h | h
    · exact (hij h.symm).elim
    · exact h

  let Q : SimpleGraph (Fin NQ) :=
    { Adj := fun a b => a ≠ b ∧ ∃ i j : Fin k, cls i = a ∧ cls j = b ∧ H.Adj i j
      symm := ⟨fun a b ⟨hne, i, j, hi, hj, hadj⟩ => ⟨hne.symm, j, i, hj, hi, hadj.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hQ_adj_iff : ∀ i j : Fin k, cls i ≠ cls j → (Q.Adj (cls i) (cls j) ↔ H.Adj i j) := by
    intro i j hne
    constructor
    · rintro ⟨_, i', j', hi', hj', hadj'⟩
      exact (hhood_adj i' i j' j ((hcls_eq_iff _ _).mp hi') ((hcls_eq_iff _ _).mp hj')
        (fun h => hne ((hcls_eq_iff i j).mpr (((hcls_eq_iff _ _).mp hi').symm.trans (h.trans ((hcls_eq_iff _ _).mp hj')))))).mp hadj'
    · intro hadj
      exact ⟨hne, i, j, rfl, rfl, hadj⟩
  have hQ_edges_card : (mkEdges Q).card = t := by
    change (mkEdges Q).card = EQ.card
    apply Finset.card_bij (fun e _ => ({(eVQ.symm e.1).1, (eVQ.symm e.2).1} : Finset (Finset (Fin k))))
    · intro ⟨a, b⟩ he
      have ⟨_, hne, i, j, hi, hj, hadj⟩ := mem_mkEdges.mp he
      have hi' : hood i = (eVQ.symm a).1 := by
        have := congrArg (fun x => (eVQ.symm x).1) hi
        simpa [cls] using this
      have hj' : hood j = (eVQ.symm b).1 := by
        have := congrArg (fun x => (eVQ.symm x).1) hj
        simpa [cls] using this
      have hhne : hood i ≠ hood j := fun h => hne (hi.symm.trans (((hcls_eq_iff i j).mpr h).trans hj))
      rcases lt_trichotomy i j with hlt | heq | hgt
      · refine Finset.mem_image.mpr ⟨(i, j), ?_, by rw [hi', hj']⟩
        exact Finset.mem_filter.mpr ⟨mem_mkEdges.mpr ⟨hlt, hadj⟩, hhne⟩
      · exact (hadj.ne heq).elim
      · refine Finset.mem_image.mpr ⟨(j, i), ?_, by rw [hi', hj', Finset.pair_comm]⟩
        exact Finset.mem_filter.mpr ⟨mem_mkEdges.mpr ⟨hgt, hadj.symm⟩, Ne.symm hhne⟩
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      have hlt1 : a1 < b1 := (mem_mkEdges.mp h1).1
      have hlt2 : a2 < b2 := (mem_mkEdges.mp h2).1
      have ha1_in : (eVQ.symm a1).1 ∈ ({(eVQ.symm a2).1, (eVQ.symm b2).1} : Finset (Finset (Fin k))) := by
        rw [← heq]; simp
      have hb1_in : (eVQ.symm b1).1 ∈ ({(eVQ.symm a2).1, (eVQ.symm b2).1} : Finset (Finset (Fin k))) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in hb1_in
      have hinj : ∀ x y : Fin NQ, (eVQ.symm x).1 = (eVQ.symm y).1 → x = y := fun x y h =>
        eVQ.symm.injective (Subtype.ext h)
      rcases ha1_in with ha | ha <;> rcases hb1_in with hb | hb
      · have h1' := hinj a1 a2 ha; have h2' := hinj b1 a2 hb; subst h1'; subst h2'; exact (lt_irrefl _ hlt1).elim
      · exact Prod.ext (hinj a1 a2 ha) (hinj b1 b2 hb)
      · have h1' := hinj a1 b2 ha; have h2' := hinj b1 a2 hb; subst h1'; subst h2'
        exact (lt_asymm hlt1 hlt2).elim
      · have h1' := hinj a1 b2 ha; have h2' := hinj b1 b2 hb; subst h1'; subst h2'; exact (lt_irrefl _ hlt1).elim
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨⟨i, j⟩, he, rfl⟩
      have ⟨heH, hne_h⟩ := Finset.mem_filter.mp he
      have ⟨_, hadj⟩ := mem_mkEdges.mp heH
      have hne : cls i ≠ cls j := fun h => hne_h ((hcls_eq_iff i j).mp h)
      have hQa : Q.Adj (cls i) (cls j) := (hQ_adj_iff i j hne).mpr hadj
      have hci : (eVQ.symm (cls i)).1 = hood i := by simp [cls]
      have hcj : (eVQ.symm (cls j)).1 = hood j := by simp [cls]
      rcases lt_trichotomy (cls i) (cls j) with hlt | heq | hgt
      · refine ⟨(cls i, cls j), mem_mkEdges.mpr ⟨hlt, hQa⟩, ?_⟩
        rw [hci, hcj]
      · exact (hne heq).elim
      · refine ⟨(cls j, cls i), mem_mkEdges.mpr ⟨hgt, hQa.symm⟩, ?_⟩
        rw [hci, hcj, Finset.pair_comm]
  have hQ_reach_iff : ∀ i j : Fin k, Q.Reachable (cls i) (cls j) ↔ H.Reachable i j := by
    intro i j
    constructor
    · intro hr
      have hgen : ∀ a b : Fin NQ, Q.Reachable a b →
          ∀ u v : Fin k, cls u = a → cls v = b → H.Reachable u v := by
        intro a b hr'
        obtain ⟨w⟩ := hr'
        induction w with
        | nil =>
          intro u v hu hv
          by_cases huv : u = v
          · rw [huv]
          · exact SimpleGraph.Adj.reachable (hsame_cls_adj u v (hu.trans hv.symm) huv)
        | @cons x y z hadj _ ih =>
          intro u v hu hv
          obtain ⟨y0, hy0⟩ := hcls_surj y
          have hxy : H.Reachable u y0 := by
            have hne : cls u ≠ cls y0 := by rw [hu, hy0]; exact hadj.1
            exact SimpleGraph.Adj.reachable ((hQ_adj_iff u y0 hne).mp (by rw [hu, hy0]; exact hadj))
          exact hxy.trans (ih y0 v hy0 hv)
      exact hgen (cls i) (cls j) hr i j rfl rfl
    · intro hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z hadj _ ih =>
        by_cases hceq : cls u = cls v
        · rw [hceq]; exact ih
        · exact (SimpleGraph.Adj.reachable ((hQ_adj_iff u v hceq).mpr hadj)).trans ih
  let CQ : ℕ := (compSet Q).card
  have hCQ_eq : CQ = CH.card := by
    apply Finset.card_bij (fun D _ => Finset.univ.filter (fun i : Fin k => cls i ∈ D))
    · intro D hD
      rcases Finset.mem_image.mp hD with ⟨a, _, rfl⟩
      obtain ⟨i, rfl⟩ := hcls_surj a
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      ext j
      simp only [comp, compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQ_reach_iff i j).symm
    · intro D1 hD1 D2 hD2 heq
      rcases Finset.mem_image.mp hD1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hD2 with ⟨a2, _, rfl⟩
      obtain ⟨i1, rfl⟩ := hcls_surj a1
      have hi1 : i1 ∈ Finset.univ.filter (fun i : Fin k => cls i ∈ compOf Q (cls i1)) := by
        simp [compOf]
      rw [heq] at hi1
      have hr : Q.Reachable a2 (cls i1) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).2).2
      exact (compOf_eq_iff Q (cls i1) a2).mpr hr.symm
    · intro D hD
      rcases Finset.mem_image.mp hD with ⟨i, _, rfl⟩
      refine ⟨compOf Q (cls i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      ext j
      simp only [comp, compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hQ_reach_iff i j
  have hCQ_pos : 1 ≤ CQ := by
    have h0 : compOf Q ⟨0, by omega⟩ ∈ compSet Q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.card_pos.mpr ⟨_, h0⟩

  let eCQ : {D // D ∈ compSet Q} ≃ Fin CQ := (compSet Q).equivFin
  have hrepC_ex : ∀ c : Fin CQ, ∃ a : Fin NQ, compOf Q a = (eCQ.symm c).1 := by
    intro c
    rcases Finset.mem_image.mp (eCQ.symm c).2 with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  let repC : Fin CQ → Fin NQ := fun c => Classical.choose (hrepC_ex c)
  have hrepC_spec : ∀ c : Fin CQ, compOf Q (repC c) = (eCQ.symm c).1 :=
    fun c => Classical.choose_spec (hrepC_ex c)
  have hrepC_not_reach : ∀ c1 c2 : Fin CQ, c1 ≠ c2 → ¬ Q.Reachable (repC c1) (repC c2) := by
    intro c1 c2 hne hr
    have heq := (compOf_eq_iff Q _ _).mpr hr
    rw [hrepC_spec c1, hrepC_spec c2] at heq
    exact hne (eCQ.symm.injective (Subtype.ext heq))
  have hrepC_inj : Function.Injective repC := by
    intro c1 c2 h
    by_contra hne
    exact hrepC_not_reach c1 c2 hne (h ▸ SimpleGraph.Reachable.refl _)
  let BQ : SimpleGraph (Fin NQ) :=
    { Adj := fun a b => ∃ (c : Fin CQ) (hc : c.val + 1 < CQ),
        (a = repC c ∧ b = repC ⟨c.val + 1, hc⟩) ∨ (b = repC c ∧ a = repC ⟨c.val + 1, hc⟩)
      symm := ⟨fun a b ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
      loopless := ⟨fun a ⟨c, hc, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hrepC_inj (h1.symm.trans h2); simp [Fin.ext_iff] at this
        · have := hrepC_inj (h1.symm.trans h2); simp [Fin.ext_iff] at this⟩ }
  have hBQ_disj : ∀ a b : Fin NQ, BQ.Adj a b → ¬ Q.Adj a b := by
    rintro a b ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hq
    · exact hrepC_not_reach c ⟨c.val + 1, hc⟩ (by simp [Fin.ext_iff]) (SimpleGraph.Adj.reachable hq)
    · exact hrepC_not_reach c ⟨c.val + 1, hc⟩ (by simp [Fin.ext_iff]) (SimpleGraph.Adj.reachable hq.symm)
  have hBQ_edges_card : (mkEdges BQ).card = CQ - 1 := by
    symm
    have hcard_fin : (Finset.univ : Finset (Fin (CQ - 1))).card = CQ - 1 := by simp
    rw [← hcard_fin]
    apply Finset.card_bij (fun (j : Fin (CQ - 1)) _ =>
      let u := repC ⟨j.val, by omega⟩
      let v := repC ⟨j.val + 1, by omega⟩
      (min u v, max u v))
    · intro j _
      let u := repC ⟨j.val, by omega⟩
      let v := repC ⟨j.val + 1, by omega⟩
      have huv_ne : u ≠ v := fun h => by
        have := hrepC_inj h; simp [Fin.ext_iff] at this
      have hj_lt : j.val + 1 < CQ := by have := j.isLt; omega
      have huv_adj : BQ.Adj u v := ⟨⟨j.val, by omega⟩, hj_lt, Or.inl ⟨rfl, rfl⟩⟩
      apply mem_mkEdges.mpr
      dsimp only
      rcases lt_trichotomy u v with hlt | heq | hgt
      · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact ⟨hlt, huv_adj⟩
      · exact (huv_ne heq).elim
      · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact ⟨hgt, huv_adj.symm⟩
    · intro j1 _ j2 _ heq
      have hpair : ({repC ⟨j1.val, by omega⟩, repC ⟨j1.val + 1, by omega⟩} : Finset (Fin NQ)) =
          {repC ⟨j2.val, by omega⟩, repC ⟨j2.val + 1, by omega⟩} := by
        have hp1 := Prod.mk.inj heq
        have hset : ∀ x y : Fin NQ, ({min x y, max x y} : Finset (Fin NQ)) = {x, y} := fun x y => by
          by_cases h : x ≤ y
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h), Finset.pair_comm]
        rw [← hset (repC ⟨j1.val, by omega⟩) (repC ⟨j1.val + 1, by omega⟩),
            ← hset (repC ⟨j2.val, by omega⟩) (repC ⟨j2.val + 1, by omega⟩), hp1.1, hp1.2]
      have hm1 : repC ⟨j1.val, by omega⟩ ∈ ({repC ⟨j2.val, by omega⟩, repC ⟨j2.val + 1, by omega⟩} : Finset (Fin NQ)) := by
        rw [← hpair]; simp
      have hm2 : repC ⟨j1.val + 1, by omega⟩ ∈ ({repC ⟨j2.val, by omega⟩, repC ⟨j2.val + 1, by omega⟩} : Finset (Fin NQ)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · have e1 := congrArg Fin.val (hrepC_inj h1); have e2 := congrArg Fin.val (hrepC_inj h2)
        dsimp at e1 e2; omega
      · exact Fin.ext (by have e1 := congrArg Fin.val (hrepC_inj h1); dsimp at e1; omega)
      · have e1 := congrArg Fin.val (hrepC_inj h1); have e2 := congrArg Fin.val (hrepC_inj h2)
        dsimp at e1 e2; omega
      · have e1 := congrArg Fin.val (hrepC_inj h1); have e2 := congrArg Fin.val (hrepC_inj h2)
        dsimp at e1 e2; omega
    · intro ⟨a, b⟩ hab
      have ⟨hlt, hadj⟩ := mem_mkEdges.mp hab
      rcases hadj with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨⟨c.val, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · refine ⟨⟨c.val, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
  let Q' : SimpleGraph (Fin NQ) := Q ⊔ BQ
  have hQ'_adj : ∀ a b : Fin NQ, Q'.Adj a b ↔ Q.Adj a b ∨ BQ.Adj a b := fun _ _ => Iff.rfl
  have hQ_to_Q' : ∀ x y : Fin NQ, Q.Reachable x y → Q'.Reachable x y := by
    intro x y hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (SimpleGraph.Adj.reachable (Or.inl hadj)).trans ih
  have hQ'_conn : Q'.Connected := by
    haveI : Nonempty (Fin NQ) := ⟨⟨0, by omega⟩⟩
    have hstep_rep : ∀ m : ℕ, (hm : m < CQ) → Q'.Reachable (repC ⟨0, by omega⟩) (repC ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hadj : BQ.Adj (repC ⟨m, by omega⟩) (repC ⟨m + 1, hm⟩) :=
          ⟨⟨m, by omega⟩, hm, Or.inl ⟨rfl, rfl⟩⟩
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inr hadj))
    have hto0 : ∀ a : Fin NQ, Q'.Reachable a (repC ⟨0, by omega⟩) := by
      intro a
      let c : Fin CQ := eCQ ⟨compOf Q a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
      have hca : Q.Reachable a (repC c) := by
        have hcomp : compOf Q a = compOf Q (repC c) := by
          rw [hrepC_spec c]; simp [c]
        exact (compOf_eq_iff Q a (repC c)).mp hcomp
      exact (hQ_to_Q' a (repC c) hca).trans (hstep_rep c.val c.isLt).symm
    exact ⟨fun a b => (hto0 a).trans (hto0 b).symm⟩

  let leafSet : Fin NQ → Finset (Fin k) := fun a => Finset.univ.filter (fun i => cls i = a)
  let nbrSet : Fin NQ → Finset (Fin NQ) := fun a => Finset.univ.filter (fun b => Q'.Adj a b)
  let L : Fin NQ → ℕ := fun a => (leafSet a).card
  let D : Fin NQ → ℕ := fun a => (nbrSet a).card
  let s : Fin NQ → ℕ := fun a => L a + D a
  have hL_pos : ∀ a : Fin NQ, 1 ≤ L a := by
    intro a
    obtain ⟨i, hi⟩ := hcls_surj a
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hs_ge2 : ∀ a : Fin NQ, 2 ≤ s a := by
    intro a
    by_cases h1 : NQ = 1
    · have hLa : leafSet a = Finset.univ := by
        ext i; simp only [leafSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hci' : (cls i).val < 1 := by have := (cls i).isLt; omega
        have ha' : a.val < 1 := by have := a.isLt; omega
        exact Fin.ext (by omega)
      have : L a = k := by simp [L, hLa]
      dsimp only [s]; omega
    · have hNQ2 : 2 ≤ NQ := by omega
      have hex_ne : ∃ b : Fin NQ, b ≠ a := by
        by_cases ha0 : a.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨b, hba⟩ := hex_ne
      obtain ⟨w⟩ := hQ'_conn a b
      cases w with
      | nil => exact (hba rfl).elim
      | @cons _ c _ hadj _ =>
        have hDa : 1 ≤ D a := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
        have hLa := hL_pos a
        dsimp only [s]; omega
  let spineLen : Fin NQ → ℕ := fun a => s a - 1
  have hsp_pos : ∀ a : Fin NQ, 1 ≤ spineLen a := fun a => by
    have := hs_ge2 a; dsimp only [spineLen]; omega
  let slotLeaf : (i : Fin k) → Fin (s (cls i)) := fun i =>
    ⟨((leafSet (cls i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val,
      by have := ((leafSet (cls i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
         dsimp only [s, L]; omega⟩
  let slotNbr : (a b : Fin NQ) → Q'.Adj a b → Fin (s a) := fun a b hab =>
    ⟨L a + ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).val,
      by have := ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).isLt
         dsimp only [s, D]; omega⟩
  let anchor : (a : Fin NQ) → Fin (s a) → Fin (spineLen a) := fun a j =>
    ⟨if j.val = 0 then 0 else j.val - 1,
      by have := j.isLt; have := hs_ge2 a; dsimp only [spineLen]; split_ifs <;> omega⟩
  let VType := Fin k ⊕ (Σ a : Fin NQ, Fin (spineLen a))
  let slotTarget : (a : Fin NQ) → Fin (s a) → VType := fun a j =>
    if hj : j.val < L a then
      Sum.inl ((leafSet a).equivFin.symm ⟨j.val, hj⟩).1
    else
      let b := (nbrSet a).equivFin.symm ⟨j.val - L a, by have := j.isLt; dsimp only [s, D] at *; omega⟩
      have hab : Q'.Adj a b.1 := (Finset.mem_filter.mp b.2).2
      Sum.inr ⟨b.1, anchor b.1 (slotNbr b.1 a hab.symm)⟩
  have hslotTarget_inj : ∀ a : Fin NQ, Function.Injective (slotTarget a) := by
    intro a j1 j2 heq
    dsimp only [slotTarget] at heq
    by_cases h1 : j1.val < L a <;> by_cases h2 : j2.val < L a
    · rw [dif_pos h1, dif_pos h2] at heq
      have hi := Sum.inl.inj heq
      have hsub : (leafSet a).equivFin.symm ⟨j1.val, h1⟩ = (leafSet a).equivFin.symm ⟨j2.val, h2⟩ :=
        Subtype.ext hi
      have hv := congrArg Fin.val ((leafSet a).equivFin.symm.injective hsub)
      exact Fin.ext hv
    · rw [dif_pos h1, dif_neg h2] at heq; cases heq
    · rw [dif_neg h1, dif_pos h2] at heq; cases heq
    · rw [dif_neg h1, dif_neg h2] at heq
      have hsig := Sum.inr.inj heq
      have hb : ((nbrSet a).equivFin.symm ⟨j1.val - L a, by have := j1.isLt; dsimp only [s, D] at *; omega⟩).1 =
          ((nbrSet a).equivFin.symm ⟨j2.val - L a, by have := j2.isLt; dsimp only [s, D] at *; omega⟩).1 :=
        congrArg Sigma.fst hsig
      have hv := congrArg Fin.val ((nbrSet a).equivFin.symm.injective (Subtype.ext hb))
      dsimp at hv
      exact Fin.ext (by omega)
  let JV : SimpleGraph VType :=
    { Adj := fun u v =>
        match u, v with
        | Sum.inl i, Sum.inr ⟨a, idx⟩ => ∃ ha : cls i = a, idx = ha ▸ anchor (cls i) (slotLeaf i)
        | Sum.inr ⟨a, idx⟩, Sum.inl i => ∃ ha : cls i = a, idx = ha ▸ anchor (cls i) (slotLeaf i)
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr ⟨a, idx⟩, Sum.inr ⟨b, idx'⟩ =>
            (∃ hab : a = b,
              (idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val)) ∨
            (∃ hab : Q'.Adj a b,
              idx = anchor a (slotNbr a b hab) ∧ idx' = anchor b (slotNbr b a hab.symm))
      symm := ⟨fun u v h => by
        rcases u with i | ⟨a, idx⟩ <;> rcases v with j | ⟨b, idx'⟩
        · exact h
        · exact h
        · exact h
        · rcases h with ⟨rfl, h1⟩ | ⟨hab, h1, h2⟩
          · exact Or.inl ⟨rfl, h1.symm⟩
          · exact Or.inr ⟨hab.symm, h2, h1⟩⟩
      loopless := ⟨fun u h => by
        cases u with
        | inl i => exact h
        | inr p =>
          rcases h with ⟨_, h1 | h1⟩ | ⟨hab, _, _⟩
          · omega
          · omega
          · exact Q'.loopless.irrefl p.1 hab⟩ }
  let cV : VType → VType → ℕ := fun u v =>
    match u, v with
    | Sum.inr ⟨a, _⟩, Sum.inr ⟨b, _⟩ => if Q.Adj a b then 1 else if BQ.Adj a b then 2 else 0
    | _, _ => 0
  have hcV_symm : ∀ u v : VType, cV u v = cV v u := by
    intro u v
    cases u <;> cases v <;> simp only [cV]
    rename_i p q
    by_cases h1 : Q.Adj p.1 q.1
    · have h1' : Q.Adj q.1 p.1 := h1.symm; simp [h1, h1']
    · have h1' : ¬ Q.Adj q.1 p.1 := fun h => h1 h.symm
      by_cases h2 : BQ.Adj p.1 q.1
      · have h2' : BQ.Adj q.1 p.1 := h2.symm; simp [h1, h1', h2, h2']
      · have h2' : ¬ BQ.Adj q.1 p.1 := fun h => h2 h.symm; simp [h1, h1', h2, h2']
  have hcV_le2 : ∀ u v : VType, cV u v ≤ 2 := by
    intro u v; cases u <;> cases v <;> simp only [cV] <;> try omega
    split_ifs <;> omega

  have hJV_spine_reach : ∀ (a : Fin NQ) (idx : Fin (spineLen a)),
      JV.Reachable (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩) (Sum.inr ⟨a, idx⟩) := by
    intro a ⟨idx, hidx⟩
    induction idx with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ idx ih =>
      have hadj : JV.Adj (Sum.inr ⟨a, ⟨idx, by omega⟩⟩) (Sum.inr ⟨a, ⟨idx + 1, hidx⟩⟩) :=
        Or.inl ⟨rfl, Or.inl rfl⟩
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hadj)
  have hJV_conn : JV.Connected := by
    let r0 : VType := Sum.inr ⟨⟨0, by omega⟩, ⟨0, by have := hsp_pos ⟨0, by omega⟩; omega⟩⟩
    have : Nonempty VType := ⟨r0⟩
    have hwalk_cls : ∀ x y : Fin NQ, Q'.Reachable x y →
        JV.Reachable (Sum.inr ⟨x, ⟨0, by have := hsp_pos x; omega⟩⟩)
          (Sum.inr ⟨y, ⟨0, by have := hsp_pos y; omega⟩⟩) := by
      intro x y hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        have hstep : JV.Reachable (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩)
            (Sum.inr ⟨b, ⟨0, by have := hsp_pos b; omega⟩⟩) := by
          have h1 := hJV_spine_reach a (anchor a (slotNbr a b hadj))
          have h2 : JV.Adj (Sum.inr ⟨a, anchor a (slotNbr a b hadj)⟩)
              (Sum.inr ⟨b, anchor b (slotNbr b a hadj.symm)⟩) :=
            Or.inr ⟨hadj, rfl, rfl⟩
          have h3 := (hJV_spine_reach b (anchor b (slotNbr b a hadj.symm))).symm
          exact h1.trans ((SimpleGraph.Adj.reachable h2).trans h3)
        exact hstep.trans ih
    have hto_r0_cls : ∀ a : Fin NQ,
        JV.Reachable r0 (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩) :=
      fun a => hwalk_cls ⟨0, by omega⟩ a (hQ'_conn ⟨0, by omega⟩ a)
    have hto_r0 : ∀ u : VType, JV.Reachable r0 u := by
      intro u
      cases u with
      | inl i =>
        have h1 := hto_r0_cls (cls i)
        have h2 := hJV_spine_reach (cls i) (anchor (cls i) (slotLeaf i))
        have h3 : JV.Adj (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩) (Sum.inl i) := ⟨rfl, rfl⟩
        exact h1.trans (h2.trans (SimpleGraph.Adj.reachable h3))
      | inr p =>
        exact (hto_r0_cls p.1).trans (hJV_spine_reach p.1 p.2)
    exact ⟨fun u v => (hto_r0 u).symm.trans (hto_r0 v)⟩

  have hJV_deg_leaf : ∀ i : Fin k,
      (Finset.univ.filter (fun v : VType => JV.Adj (Sum.inl i) v)).card = 1 := by
    intro i
    have hfilt : Finset.univ.filter (fun v : VType => JV.Adj (Sum.inl i) v) =
        {Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases v with
      | inl j => simp [JV]
      | inr p =>
        rcases p with ⟨a, idx⟩
        constructor
        · rintro ⟨rfl, rfl⟩; rfl
        · intro h
          have hp := Sum.inr.inj h
          cases hp
          exact ⟨rfl, rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hJV_deg_int : ∀ (a : Fin NQ) (idx : Fin (spineLen a)),
      2 ≤ (Finset.univ.filter (fun v : VType => JV.Adj (Sum.inr ⟨a, idx⟩) v)).card ∧
      (Finset.univ.filter (fun v : VType => JV.Adj (Sum.inr ⟨a, idx⟩) v)).card ≤ 3 := by
    intro a idx
    let S_sp : Finset VType :=
      (Finset.univ.filter (fun idx' : Fin (spineLen a) =>
        idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val)).image (fun idx' => Sum.inr ⟨a, idx'⟩)
    let S_sl : Finset VType :=
      (Finset.univ.filter (fun j : Fin (s a) => anchor a j = idx)).image (slotTarget a)
    have hunion : Finset.univ.filter (fun v : VType => JV.Adj (Sum.inr ⟨a, idx⟩) v) = S_sp ∪ S_sl := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, S_sp, S_sl]
      cases v with
      | inl i =>
        constructor
        · rintro ⟨ha, hidx⟩
          subst ha
          right
          refine ⟨slotLeaf i, ?_, ?_⟩
          · exact hidx.symm
          · dsimp only [slotTarget, slotLeaf]
            have hlt : ((leafSet (cls i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val < L (cls i) :=
              ((leafSet (cls i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
            rw [dif_pos hlt]
            have heq_f : (⟨((leafSet (cls i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val, hlt⟩ : Fin (L (cls i))) =
                (leafSet (cls i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ := Fin.ext rfl
            rw [heq_f, Equiv.symm_apply_apply]
        · rintro (⟨_, _, h⟩ | ⟨j, hj, h⟩)
          · cases h
          · dsimp only [slotTarget] at h
            by_cases hlt : j.val < L a
            · rw [dif_pos hlt] at h
              have hi := Sum.inl.inj h
              let sub := (leafSet a).equivFin.symm ⟨j.val, hlt⟩
              have hcls_i : cls i = a := by
                rw [← hi]; exact (Finset.mem_filter.mp sub.2).2
              refine ⟨hcls_i, ?_⟩
              subst hcls_i
              have hslot : slotLeaf i = j := by
                apply Fin.ext
                dsimp only [slotLeaf]
                have hsub_eq : (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : {x // x ∈ leafSet (cls i)}) = sub :=
                  Subtype.ext hi.symm
                rw [hsub_eq]
                have := congrArg Fin.val ((leafSet (cls i)).equivFin.apply_symm_apply ⟨j.val, hlt⟩)
                exact this
              rw [hslot, hj]
            · rw [dif_neg hlt] at h; cases h
      | inr p =>
        rcases p with ⟨b, idx'⟩
        constructor
        · rintro (⟨rfl, hstep⟩ | ⟨hab, hidx1, hidx2⟩)
          · left; exact ⟨idx', hstep, rfl⟩
          · right
            refine ⟨slotNbr a b hab, hidx1.symm, ?_⟩
            dsimp only [slotTarget, slotNbr]
            have hge : ¬ (L a + ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).val < L a) := by omega
            rw [dif_neg hge]
            have hsub_idx : (⟨L a + ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).val - L a, by
                have := ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).isLt
                dsimp only [D] at *; omega⟩ : Fin (D a)) =
                (nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ := Fin.ext (by dsimp; omega)
            have hbe : (nbrSet a).equivFin.symm ⟨L a + ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).val - L a, by
                have := ((nbrSet a).equivFin ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).isLt
                dsimp only [D] at *; omega⟩ = ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ := by
              rw [hsub_idx, Equiv.symm_apply_apply]
            have hsig_eq : ∀ {x y : {c : Fin NQ // c ∈ nbrSet a}}, x = y →
                (⟨x.1, anchor x.1 (slotNbr x.1 a (Finset.mem_filter.mp x.2).2.symm)⟩ : Σ c : Fin NQ, Fin (spineLen c)) =
                ⟨y.1, anchor y.1 (slotNbr y.1 a (Finset.mem_filter.mp y.2).2.symm)⟩ := by
              rintro x _ rfl; rfl
            congr 1
            rw [hsig_eq hbe, ← hidx2]
        · rintro (⟨idx'', hstep, h⟩ | ⟨j, hj, h⟩)
          · have hsig := Sum.inr.inj h
            have hab : a = b := congrArg Sigma.fst hsig
            subst hab
            have hidx_eq : idx'' = idx' := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
            subst hidx_eq
            exact Or.inl ⟨rfl, hstep⟩
          · dsimp only [slotTarget] at h
            by_cases hlt : j.val < L a
            · rw [dif_pos hlt] at h; cases h
            · rw [dif_neg hlt] at h
              have hsig := Sum.inr.inj h
              let nb := (nbrSet a).equivFin.symm ⟨j.val - L a, by have := j.isLt; dsimp only [s, D] at *; omega⟩
              have hnb_eq : nb.1 = b := congrArg Sigma.fst hsig
              have hab : Q'.Adj a b := hnb_eq ▸ (Finset.mem_filter.mp nb.2).2
              have hslot : slotNbr a b hab = j := by
                apply Fin.ext
                dsimp only [slotNbr]
                have hnb_sub : (⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ : {x // x ∈ nbrSet a}) = nb :=
                  Subtype.ext hnb_eq.symm
                rw [hnb_sub]
                have hv : ((nbrSet a).equivFin nb).val = j.val - L a := by
                  have := congrArg Fin.val ((nbrSet a).equivFin.apply_symm_apply
                    ⟨j.val - L a, by have := j.isLt; dsimp only [s, D] at *; omega⟩)
                  exact this
                rw [hv]; omega
              have hidx2 : idx' = anchor b (slotNbr b a hab.symm) := by
                have h2 := (Sigma.mk.inj_iff.mp hsig).2
                subst hnb_eq
                exact (eq_of_heq h2).symm
              exact Or.inr ⟨hab, by rw [hslot, hj], hidx2⟩
    have hdisj : Disjoint S_sp S_sl := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨idx', _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
      dsimp only [slotTarget] at h
      by_cases hlt : j.val < L a
      · rw [dif_pos hlt] at h; cases h
      · rw [dif_neg hlt] at h
        let nb := (nbrSet a).equivFin.symm ⟨j.val - L a, by have := j.isLt; dsimp only [s, D] at *; omega⟩
        have hab : nb.1 = a := congrArg Sigma.fst (Sum.inr.inj h)
        have hadj : Q'.Adj a nb.1 := (Finset.mem_filter.mp nb.2).2
        rw [hab] at hadj
        exact Q'.loopless.irrefl a hadj
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcard_sp : S_sp.card =
        (Finset.univ.filter (fun idx' : Fin (spineLen a) =>
          idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val)).card := by
      apply Finset.card_image_of_injective
      intro x y h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    have hcard_sl : S_sl.card =
        (Finset.univ.filter (fun j : Fin (s a) => anchor a j = idx)).card :=
      Finset.card_image_of_injective _ (hslotTarget_inj a)
    rw [hcard_sp, hcard_sl]
    have hsl_val : (Finset.univ.filter (fun j : Fin (s a) => anchor a j = idx)).card =
        if idx.val = 0 then 2 else 1 := by
      have hsa := hs_ge2 a
      by_cases h0 : idx.val = 0
      · rw [if_pos h0]
        have hf : Finset.univ.filter (fun j : Fin (s a) => anchor a j = idx) =
            ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (s a))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, anchor, Fin.ext_iff]
          split_ifs <;> omega
        rw [hf, Finset.card_pair (by simp [Fin.ext_iff])]
      · rw [if_neg h0]
        have hlt_s : idx.val + 1 < s a := by have := idx.isLt; dsimp only [spineLen] at *; omega
        have hf : Finset.univ.filter (fun j : Fin (s a) => anchor a j = idx) =
            ({⟨idx.val + 1, hlt_s⟩} : Finset (Fin (s a))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            anchor, Fin.ext_iff]
          split_ifs <;> omega
        rw [hf, Finset.card_singleton]
    have hsp_val : (Finset.univ.filter (fun idx' : Fin (spineLen a) =>
        idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val)).card =
        (if idx.val + 1 < spineLen a then 1 else 0) + (if 0 < idx.val then 1 else 0) := by
      have h1_lt : idx.val < spineLen a := idx.isLt
      by_cases hup : idx.val + 1 < spineLen a <;> by_cases hdn : 0 < idx.val
      · rw [if_pos hup, if_pos hdn]
        have hf : Finset.univ.filter (fun idx' : Fin (spineLen a) =>
            idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val) =
            ({⟨idx.val + 1, hup⟩, ⟨idx.val - 1, by omega⟩} : Finset (Fin (spineLen a))) := by
          ext idx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hf, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · rw [if_pos hup, if_neg hdn]
        have hf : Finset.univ.filter (fun idx' : Fin (spineLen a) =>
            idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val) =
            ({⟨idx.val + 1, hup⟩} : Finset (Fin (spineLen a))) := by
          ext idx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hf, Finset.card_singleton]
      · rw [if_neg hup, if_pos hdn]
        have hf : Finset.univ.filter (fun idx' : Fin (spineLen a) =>
            idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val) =
            ({⟨idx.val - 1, by omega⟩} : Finset (Fin (spineLen a))) := by
          ext idx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hf, Finset.card_singleton]
      · rw [if_neg hup, if_neg hdn]
        have hf : Finset.univ.filter (fun idx' : Fin (spineLen a) =>
            idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val) = ∅ := by
          ext idx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := idx'.isLt; omega
        rw [hf, Finset.card_empty]
    rw [hsl_val, hsp_val]
    split_ifs <;> omega

  let m : ℕ := Fintype.card VType
  let eV : VType ≃ Fin m := Fintype.equivFin VType
  let J : SimpleGraph (Fin m) :=
    { Adj := fun u v => JV.Adj (eV.symm u) (eV.symm v)
      symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
      loopless := ⟨fun u h => JV.loopless.irrefl (eV.symm u) h⟩ }
  let d : Fin k → Fin m := fun i => eV (Sum.inl i)
  let c : Fin m × Fin m → ℕ := fun p => cV (eV.symm p.1) (eV.symm p.2)
  have hm_eq : m = k + ∑ a : Fin NQ, spineLen a := by
    simp only [m, VType, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have hm_ge3 : 3 ≤ m := by
    have hsum_pos : 1 ≤ ∑ a : Fin NQ, spineLen a := by
      have h0 : (⟨0, by omega⟩ : Fin NQ) ∈ Finset.univ := Finset.mem_univ _
      calc 1 ≤ spineLen ⟨0, by omega⟩ := hsp_pos _
        _ ≤ ∑ a : Fin NQ, spineLen a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    omega
  have hJ_conn : J.Connected := by
    haveI : Nonempty (Fin m) := ⟨eV (Sum.inl ⟨0, by omega⟩)⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hJV_conn (eV.symm u) (eV.symm v)
    have hmap : ∀ x y : VType, JV.Reachable x y → J.Reachable (eV x) (eV y) := by
      intro x y hr
      obtain ⟨w'⟩ := hr
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x1 y1 _ hadj _ ih =>
        have hstep : J.Adj (eV x1) (eV y1) := by simpa [J] using hadj
        exact (SimpleGraph.Adj.reachable hstep).trans ih
    have := hmap (eV.symm u) (eV.symm v) ⟨w⟩
    simpa using this
  have hd_inj : Function.Injective d := fun i j h => Sum.inl.inj (eV.injective h)
  have hdeg_J : ∀ u : Fin m, mkDeg J u = (Finset.univ.filter (fun v : VType => JV.Adj (eV.symm u) v)).card := by
    intro u
    unfold mkDeg
    apply Finset.card_bij (fun v _ => eV.symm v)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro v1 _ v2 _ h; exact eV.symm.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [J] using hv⟩, eV.symm_apply_apply v⟩
  have hdeg1_iff : ∀ u : Fin m, mkDeg J u = 1 ↔ ∃ i : Fin k, d i = u := by
    intro u
    rw [hdeg_J u]
    cases hu : eV.symm u with
    | inl i =>
      rw [hJV_deg_leaf i]
      constructor
      · intro _; exact ⟨i, by simp [d, ← hu]⟩
      · intro _; rfl
    | inr p =>
      rcases p with ⟨a, idx⟩
      have ⟨h2, _⟩ := hJV_deg_int a idx
      constructor
      · intro h1; omega
      · rintro ⟨i, hi⟩
        have : eV.symm u = Sum.inl i := by rw [← hi]; simp [d]
        rw [hu] at this; cases this
  have hdeg_le3 : ∀ v : Fin m, mkDeg J v ≤ 3 := by
    intro v
    rw [hdeg_J v]
    cases eV.symm v with
    | inl i => rw [hJV_deg_leaf i]; omega
    | inr p => rcases p with ⟨a, idx⟩; exact (hJV_deg_int a idx).2
  have hc_le2 : ∀ e ∈ mkEdges J, c e ≤ 2 := fun e _ => hcV_le2 _ _

  let mkE : VType → VType → Fin m × Fin m := fun u v => (min (eV u) (eV v), max (eV u) (eV v))
  have hmkE_eq_iff : ∀ u1 v1 u2 v2 : VType,
      mkE u1 v1 = mkE u2 v2 ↔ (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
    intro u1 v1 u2 v2
    constructor
    · intro h
      have hp := Prod.mk.inj h
      have hset : ∀ x y : Fin m, ({min x y, max x y} : Finset (Fin m)) = {x, y} := fun x y => by
        by_cases hle : x ≤ y
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle), Finset.pair_comm]
      have hpair : ({eV u1, eV v1} : Finset (Fin m)) = {eV u2, eV v2} := by
        rw [← hset (eV u1) (eV v1), ← hset (eV u2) (eV v2), hp.1, hp.2]
      have hu1 : eV u1 ∈ ({eV u2, eV v2} : Finset (Fin m)) := by rw [← hpair]; simp
      have hv1 : eV v1 ∈ ({eV u2, eV v2} : Finset (Fin m)) := by rw [← hpair]; simp
      have hu2 : eV u2 ∈ ({eV u1, eV v1} : Finset (Fin m)) := by rw [hpair]; simp
      have hv2 : eV v2 ∈ ({eV u1, eV v1} : Finset (Fin m)) := by rw [hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1 hu2 hv2
      rcases hu1 with h1 | h1 <;> rcases hv1 with h2 | h2
      · have eu1 := eV.injective h1; have ev1 := eV.injective h2
        rcases hv2 with h3 | h3
        · exact Or.inl ⟨eu1, ev1.trans (eu1.symm.trans (eV.injective h3).symm)⟩
        · exact Or.inl ⟨eu1, (eV.injective h3).symm⟩
      · exact Or.inl ⟨eV.injective h1, eV.injective h2⟩
      · exact Or.inr ⟨eV.injective h1, eV.injective h2⟩
      · have eu1 := eV.injective h1; have ev1 := eV.injective h2
        rcases hu2 with h3 | h3
        · exact Or.inl ⟨(eV.injective h3).symm, ev1⟩
        · exact Or.inr ⟨eu1, (eV.injective h3).symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · simp only [mkE, min_comm, max_comm]
  have hmkE_mem : ∀ u v : VType, JV.Adj u v → mkE u v ∈ mkEdges J := by
    intro u v huv
    have hne : eV u ≠ eV v := fun h => JV.loopless.irrefl u ((eV.injective h) ▸ huv)
    simp only [mkEdges, mkE, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy (eV u) (eV v) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨hlt, by simpa [J] using huv⟩
    · exact (hne heq).elim
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      exact ⟨hgt, by simpa [J] using huv.symm⟩
  have hmkE_cost : ∀ u v : VType, c (mkE u v) = cV u v := by
    intro u v
    dsimp only [c, mkE]
    by_cases hle : eV u ≤ eV v
    · rw [min_eq_left hle, max_eq_right hle, eV.symm_apply_apply, eV.symm_apply_apply]
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle),
          eV.symm_apply_apply, eV.symm_apply_apply, hcV_symm]
  let E_leaf : Finset (Fin m × Fin m) :=
    Finset.univ.image (fun i : Fin k => mkE (Sum.inl i) (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩))
  let E_spine : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Σ a : Fin NQ, Fin (spineLen a - 1))).image
      (fun p => mkE (Sum.inr ⟨p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩⟩)
        (Sum.inr ⟨p.1, ⟨p.2.val + 1, by have := p.2.isLt; omega⟩⟩))
  let E_Q : Finset (Fin m × Fin m) :=
    (mkEdges Q).attach.image (fun ⟨e, he⟩ =>
      have hadj : Q'.Adj e.1 e.2 := Or.inl (mem_mkEdges.mp he).2
      mkE (Sum.inr ⟨e.1, anchor e.1 (slotNbr e.1 e.2 hadj)⟩)
        (Sum.inr ⟨e.2, anchor e.2 (slotNbr e.2 e.1 hadj.symm)⟩))
  let E_BQ : Finset (Fin m × Fin m) :=
    (mkEdges BQ).attach.image (fun ⟨e, he⟩ =>
      have hadj : Q'.Adj e.1 e.2 := Or.inr (mem_mkEdges.mp he).2
      mkE (Sum.inr ⟨e.1, anchor e.1 (slotNbr e.1 e.2 hadj)⟩)
        (Sum.inr ⟨e.2, anchor e.2 (slotNbr e.2 e.1 hadj.symm)⟩))
  have hE_leaf_card : E_leaf.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i1 i2 h
      rcases (hmkE_eq_iff _ _ _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · cases h1
  have hE_spine_card : E_spine.card = ∑ a : Fin NQ, (spineLen a - 1) := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_sigma]
    · intro ⟨a1, j1⟩ ⟨a2, j2⟩ h
      rcases (hmkE_eq_iff _ _ _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : a1 = a2 := congrArg Sigma.fst (Sum.inr.inj h1)
        subst ha
        have hj := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2)
        dsimp at hj
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
      · have ha : a1 = a2 := congrArg Sigma.fst (Sum.inr.inj h1)
        subst ha
        have hj1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2)
        have hj2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2)
        dsimp at hj1 hj2; omega
  have hE_Q_card : E_Q.card = t := by
    rw [Finset.card_image_of_injective, Finset.card_attach, hQ_edges_card]
    intro ⟨e1, he1⟩ ⟨e2, he2⟩ h
    have hlt1 : e1.1 < e1.2 := (mem_mkEdges.mp he1).1
    have hlt2 : e2.1 < e2.2 := (mem_mkEdges.mp he2).1
    rcases (hmkE_eq_iff _ _ _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (congrArg Sigma.fst (Sum.inr.inj h1)) (congrArg Sigma.fst (Sum.inr.inj h2)))
    · have ha : e1.1 = e2.2 := congrArg Sigma.fst (Sum.inr.inj h1)
      have hb : e1.2 = e2.1 := congrArg Sigma.fst (Sum.inr.inj h2)
      rw [ha, hb] at hlt1; exact (lt_asymm hlt1 hlt2).elim
  have hE_BQ_card : E_BQ.card = CQ - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_attach, hBQ_edges_card]
    intro ⟨e1, he1⟩ ⟨e2, he2⟩ h
    have hlt1 : e1.1 < e1.2 := (mem_mkEdges.mp he1).1
    have hlt2 : e2.1 < e2.2 := (mem_mkEdges.mp he2).1
    rcases (hmkE_eq_iff _ _ _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (congrArg Sigma.fst (Sum.inr.inj h1)) (congrArg Sigma.fst (Sum.inr.inj h2)))
    · have ha : e1.1 = e2.2 := congrArg Sigma.fst (Sum.inr.inj h1)
      have hb : e1.2 = e2.1 := congrArg Sigma.fst (Sum.inr.inj h2)
      rw [ha, hb] at hlt1; exact (lt_asymm hlt1 hlt2).elim
  have hE_union : mkEdges J = E_leaf ∪ (E_spine ∪ (E_Q ∪ E_BQ)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union]
    constructor
    · intro huv
      obtain ⟨hlt, hadj⟩ := mem_mkEdges.mp huv
      change JV.Adj (eV.symm u) (eV.symm v) at hadj
      have hmk : (u, v) = mkE (eV.symm u) (eV.symm v) := by
        simp only [mkE, eV.apply_symm_apply, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      rw [hmk]
      cases hu : eV.symm u with
      | inl i =>
        cases hv : eV.symm v with
        | inl j => rw [hu, hv] at hadj; exact hadj.elim
        | inr p =>
          rw [hu, hv] at hadj
          rcases p with ⟨a, idx⟩
          rcases hadj with ⟨rfl, rfl⟩
          left; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      | inr p =>
        cases hv : eV.symm v with
        | inl i =>
          rw [hu, hv] at hadj
          rcases p with ⟨a, idx⟩
          rcases hadj with ⟨rfl, rfl⟩
          left
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
          exact (hmkE_eq_iff _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
        | inr q =>
          rw [hu, hv] at hadj
          rcases p with ⟨a, idx1⟩
          rcases q with ⟨b, idx2⟩
          rcases hadj with ⟨rfl, hstep | hstep⟩ | ⟨hab, rfl, rfl⟩
          · right; left
            refine Finset.mem_image.mpr ⟨⟨a, ⟨idx1.val, by have := idx2.isLt; omega⟩⟩, Finset.mem_univ _, ?_⟩
            apply (hmkE_eq_iff _ _ _ _).mpr; left
            exact ⟨rfl, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))⟩
          · right; left
            refine Finset.mem_image.mpr ⟨⟨a, ⟨idx2.val, by have := idx1.isLt; omega⟩⟩, Finset.mem_univ _, ?_⟩
            apply (hmkE_eq_iff _ _ _ _).mpr; right
            exact ⟨rfl, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))⟩
          · rcases hab with hq | hbq
            · right; right; left
              rcases lt_trichotomy a b with hlt' | heq' | hgt'
              · have hmem : (a, b) ∈ mkEdges Q := mem_mkEdges.mpr ⟨hlt', hq⟩
                exact Finset.mem_image.mpr ⟨⟨(a, b), hmem⟩, Finset.mem_attach _ _, rfl⟩
              · exact (hq.ne heq').elim
              · have hmem : (b, a) ∈ mkEdges Q := mem_mkEdges.mpr ⟨hgt', hq.symm⟩
                refine Finset.mem_image.mpr ⟨⟨(b, a), hmem⟩, Finset.mem_attach _ _, ?_⟩
                exact (hmkE_eq_iff _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
            · right; right; right
              rcases lt_trichotomy a b with hlt' | heq' | hgt'
              · have hmem : (a, b) ∈ mkEdges BQ := mem_mkEdges.mpr ⟨hlt', hbq⟩
                exact Finset.mem_image.mpr ⟨⟨(a, b), hmem⟩, Finset.mem_attach _ _, rfl⟩
              · exact (hbq.ne heq').elim
              · have hmem : (b, a) ∈ mkEdges BQ := mem_mkEdges.mpr ⟨hgt', hbq.symm⟩
                refine Finset.mem_image.mpr ⟨⟨(b, a), hmem⟩, Finset.mem_attach _ _, ?_⟩
                exact (hmkE_eq_iff _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | h | h | h)
      · rcases Finset.mem_image.mp h with ⟨i, _, heq⟩
        rw [← heq]; exact hmkE_mem _ _ ⟨rfl, rfl⟩
      · rcases Finset.mem_image.mp h with ⟨p, _, heq⟩
        rw [← heq]; exact hmkE_mem _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
      · rcases Finset.mem_image.mp h with ⟨⟨e, he⟩, _, heq⟩
        rw [← heq]; exact hmkE_mem _ _ (Or.inr ⟨Or.inl (mem_mkEdges.mp he).2, rfl, rfl⟩)
      · rcases Finset.mem_image.mp h with ⟨⟨e, he⟩, _, heq⟩
        rw [← heq]; exact hmkE_mem _ _ (Or.inr ⟨Or.inr (mem_mkEdges.mp he).2, rfl, rfl⟩)

  have hc_leaf : ∀ e ∈ E_leaf, c e = 0 := by
    intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hmkE_cost _ _
  have hc_spine : ∀ e ∈ E_spine, c e = 0 := by
    intro e he; rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    rw [hmkE_cost]; simp [cV, Q.loopless.irrefl, BQ.loopless.irrefl]
  have hc_Q : ∀ e ∈ E_Q, c e = 1 := by
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨e', he'⟩, _, rfl⟩
    rw [hmkE_cost]; simp [cV, (mem_mkEdges.mp he').2]
  have hc_BQ : ∀ e ∈ E_BQ, c e = 2 := by
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨e', he'⟩, _, rfl⟩
    have hbq := (mem_mkEdges.mp he').2
    rw [hmkE_cost]; simp [cV, hbq, hBQ_disj _ _ hbq]

  have hdisj_Q_BQ : Disjoint E_Q E_BQ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have c1 := hc_Q e h1; have c2 := hc_BQ e h2; omega
  have hdisj_sp_QBQ : Disjoint E_spine (E_Q ∪ E_BQ) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have c0 := hc_spine e h1
    rcases Finset.mem_union.mp h2 with hq | hbq
    · have := hc_Q e hq; omega
    · have := hc_BQ e hbq; omega
  have hdisj_leaf_rest : Disjoint E_leaf (E_spine ∪ (E_Q ∪ E_BQ)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    have hnot : ∀ u v : (Σ a : Fin NQ, Fin (spineLen a)),
        mkE (Sum.inl i) (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩) ≠ mkE (Sum.inr u) (Sum.inr v) := by
      intro u v h
      rcases (hmkE_eq_iff _ _ _ _).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
    rcases Finset.mem_union.mp h2 with hsp | hq2
    · rcases Finset.mem_image.mp hsp with ⟨p, _, heq⟩; exact hnot _ _ heq.symm
    · rcases Finset.mem_union.mp hq2 with hq | hbq
      · rcases Finset.mem_image.mp hq with ⟨⟨e', _⟩, _, heq⟩; exact hnot _ _ heq.symm
      · rcases Finset.mem_image.mp hbq with ⟨⟨e', _⟩, _, heq⟩; exact hnot _ _ heq.symm
  have hunit_card : ((mkEdges J).filter (fun e => c e = 1)).card = t := by
    have hfilt : (mkEdges J).filter (fun e => c e = 1) = E_Q := by
      ext e
      rw [hE_union]
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2 | h3 | h4, hc1⟩
        · have := hc_leaf e h1; omega
        · have := hc_spine e h2; omega
        · exact h3
        · have := hc_BQ e h4; omega
      · intro h3
        exact ⟨Or.inr (Or.inr (Or.inl h3)), hc_Q e h3⟩
    rw [hfilt, hE_Q_card]
  have hrank : (mkEdges J).card + 1 - m = r := by
    rw [hE_union, Finset.card_union_of_disjoint hdisj_leaf_rest,
        Finset.card_union_of_disjoint hdisj_sp_QBQ,
        Finset.card_union_of_disjoint hdisj_Q_BQ,
        hE_leaf_card, hE_spine_card, hE_Q_card, hE_BQ_card, hm_eq]
    have hsum_sp : ∑ a : Fin NQ, spineLen a = (∑ a : Fin NQ, (spineLen a - 1)) + NQ := by
      have h1 : ∀ a : Fin NQ, spineLen a = (spineLen a - 1) + 1 := fun a => by
        have := hsp_pos a; omega
      conv_lhs => rw [Finset.sum_congr rfl (fun a _ => h1 a)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsum_sp]
    change k + ((∑ a : Fin NQ, (spineLen a - 1)) + (t + (CQ - 1))) + 1 -
        (k + ((∑ a : Fin NQ, (spineLen a - 1)) + NQ)) = t + CH.card - NQ
    rw [← hCQ_eq]
    omega

  have haccepts_iff : ∀ S : Finset (Fin k),
      (∃ x, okPred J d c 2 (fun i => if i ∈ S then 2 else 0) x) ↔
        ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j := by
    intro S
    have hedgeW_c : ∀ u v : VType, edgeW c (eV u) (eV v) = cV u v := by
      intro u v
      unfold edgeW
      exact hmkE_cost u v
    have hsp_dist0 : ∀ (a : Fin NQ) (p q : Fin (spineLen a)),
        wDist J (edgeW c) (eV (Sum.inr ⟨a, p⟩)) (eV (Sum.inr ⟨a, q⟩)) = 0 := by
      have hto0 : ∀ (a : Fin NQ) (p : Fin (spineLen a)),
          wDist J (edgeW c) (eV (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩)) (eV (Sum.inr ⟨a, p⟩)) = 0 := by
        intro a ⟨p, hp⟩
        induction p with
        | zero => exact wDist_self J (edgeW c) _
        | succ p ih =>
          have hadj : J.Adj (eV (Sum.inr ⟨a, ⟨p, by omega⟩⟩)) (eV (Sum.inr ⟨a, ⟨p + 1, hp⟩⟩)) := by
            simpa [J] using (Or.inl ⟨rfl, Or.inl rfl⟩ : JV.Adj _ _)
          have hed : wDist J (edgeW c) (eV (Sum.inr ⟨a, ⟨p, by omega⟩⟩)) (eV (Sum.inr ⟨a, ⟨p + 1, hp⟩⟩)) ≤ 0 := by
            have := wDist_edge J (edgeW c) hadj
            rw [hedgeW_c] at this
            simpa [cV, Q.loopless.irrefl, BQ.loopless.irrefl] using this
          have htri := wDist_triangle J (edgeW c) hJ_conn
            (eV (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩))
            (eV (Sum.inr ⟨a, ⟨p, by omega⟩⟩))
            (eV (Sum.inr ⟨a, ⟨p + 1, hp⟩⟩))
          have hih := ih (by omega)
          omega
      intro a p q
      have h1 := hto0 a p
      have h2 := hto0 a q
      have hsym := wDist_symm J (edgeW c) hJ_conn (edgeW_symm c)
        (eV (Sum.inr ⟨a, p⟩)) (eV (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩))
      have htri := wDist_triangle J (edgeW c) hJ_conn
        (eV (Sum.inr ⟨a, p⟩)) (eV (Sum.inr ⟨a, ⟨0, by have := hsp_pos a; omega⟩⟩)) (eV (Sum.inr ⟨a, q⟩))
      omega
    constructor
    · rintro ⟨x, hx⟩ i hi j hj hadj
      have hge := dist_ge_of_ok_mem J d c 2 S hJ_conn hd_inj hadj.ne hi hj hx
      have hdi_sp : wDist J (edgeW c) (d i) (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩)) = 0 := by
        have hadj_l : J.Adj (d i) (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩)) := by
          change JV.Adj (eV.symm (eV (Sum.inl i))) (eV.symm (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩)))
          rw [eV.symm_apply_apply, eV.symm_apply_apply]
          exact ⟨rfl, rfl⟩
        have hle := wDist_edge J (edgeW c) hadj_l
        have hcw0 : edgeW c (d i) (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩)) = 0 := by
          change edgeW c (eV (Sum.inl i)) (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩)) = 0
          rw [hedgeW_c]
        omega
      have hdj_sp : wDist J (edgeW c) (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩)) (d j) = 0 := by
        have hadj_l : J.Adj (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩)) (d j) := by
          change JV.Adj (eV.symm (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩))) (eV.symm (eV (Sum.inl j)))
          rw [eV.symm_apply_apply, eV.symm_apply_apply]
          exact ⟨rfl, rfl⟩
        have hle := wDist_edge J (edgeW c) hadj_l
        have hcw0 : edgeW c (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩)) (d j) = 0 := by
          change edgeW c (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩)) (eV (Sum.inl j)) = 0
          rw [hedgeW_c]
        omega
      have hsp_eq : ∀ (a b : Fin NQ), a = b →
          ∀ (p : Fin (spineLen a)) (q : Fin (spineLen b)),
            wDist J (edgeW c) (eV (Sum.inr ⟨a, p⟩)) (eV (Sum.inr ⟨b, q⟩)) = 0 := by
        rintro a _ rfl p q; exact hsp_dist0 a p q
      by_cases hceq : cls i = cls j
      · have hmid : wDist J (edgeW c) (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩))
            (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩)) = 0 :=
          hsp_eq (cls i) (cls j) hceq _ _
        have h1 := wDist_triangle J (edgeW c) hJ_conn (d i)
          (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩)) (d j)
        have h2 := wDist_triangle J (edgeW c) hJ_conn
          (eV (Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩))
          (eV (Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩)) (d j)
        omega
      · have hqadj : Q.Adj (cls i) (cls j) := (hQ_adj_iff i j hceq).mpr hadj
        have hq'adj : Q'.Adj (cls i) (cls j) := Or.inl hqadj
        let u1 : VType := Sum.inr ⟨cls i, anchor (cls i) (slotLeaf i)⟩
        let u2 : VType := Sum.inr ⟨cls i, anchor (cls i) (slotNbr (cls i) (cls j) hq'adj)⟩
        let u3 : VType := Sum.inr ⟨cls j, anchor (cls j) (slotNbr (cls j) (cls i) hq'adj.symm)⟩
        let u4 : VType := Sum.inr ⟨cls j, anchor (cls j) (slotLeaf j)⟩
        have hd12 : wDist J (edgeW c) (eV u1) (eV u2) = 0 := hsp_dist0 (cls i) _ _
        have hd34 : wDist J (edgeW c) (eV u3) (eV u4) = 0 := hsp_dist0 (cls j) _ _
        have hd23 : wDist J (edgeW c) (eV u2) (eV u3) ≤ 1 := by
          have hadj23 : J.Adj (eV u2) (eV u3) := by
            change JV.Adj (eV.symm (eV u2)) (eV.symm (eV u3))
            rw [eV.symm_apply_apply, eV.symm_apply_apply]
            exact Or.inr ⟨hq'adj, rfl, rfl⟩
          have hle := wDist_edge J (edgeW c) hadj23
          rw [hedgeW_c] at hle
          simpa [cV, u2, u3, hqadj] using hle
        have hdi_sp' : wDist J (edgeW c) (d i) (eV u1) = 0 := hdi_sp
        have hdj_sp' : wDist J (edgeW c) (eV u4) (d j) = 0 := hdj_sp
        have t1 := wDist_triangle J (edgeW c) hJ_conn (d i) (eV u1) (d j)
        have t2 := wDist_triangle J (edgeW c) hJ_conn (eV u1) (eV u2) (d j)
        have t3 := wDist_triangle J (edgeW c) hJ_conn (eV u2) (eV u3) (d j)
        have t4 := wDist_triangle J (edgeW c) hJ_conn (eV u3) (eV u4) (d j)
        omega
    · intro hind
      let isAct : Fin NQ → Prop := fun a => ∃ i ∈ S, cls i = a
      let actLeaf : (a : Fin NQ) → isAct a → Fin k := fun a h => Classical.choose h
      have hactLeaf_mem : ∀ (a : Fin NQ) (h : isAct a), actLeaf a h ∈ S :=
        fun a h => (Classical.choose_spec h).1
      have hactLeaf_cls : ∀ (a : Fin NQ) (h : isAct a), cls (actLeaf a h) = a :=
        fun a h => (Classical.choose_spec h).2
      have hactLeaf_uniq : ∀ (a : Fin NQ) (h : isAct a) (i : Fin k),
          i ∈ S → cls i = a → i = actLeaf a h := by
        intro a h i hi hci
        by_contra hne
        exact hind i hi (actLeaf a h) (hactLeaf_mem a h)
          (hsame_cls_adj i (actLeaf a h) (hci.trans (hactLeaf_cls a h).symm) hne)
      let actPos : (a : Fin NQ) → isAct a → ℕ := fun a h =>
        (anchor (cls (actLeaf a h)) (slotLeaf (actLeaf a h))).val
      let xV : VType → VType → ℕ := fun u v =>
        match u, v with
        | Sum.inl i, _ => if i ∈ S then 2 else 0
        | Sum.inr _, Sum.inl i => if i ∈ S then 0 else 2
        | Sum.inr ⟨a, idx⟩, Sum.inr ⟨b, idx'⟩ =>
            if a = b then
              if h : isAct a then
                if idx.val < idx'.val then
                  if actPos a h ≤ idx.val then 2 else 0
                else
                  if idx'.val < actPos a h then 2 else 0
              else 1
            else
              if isAct a then 2 else 1
      let x : Fin m → Fin m → ℕ := fun u v => xV (eV.symm u) (eV.symm v)
      have hxV_le2 : ∀ u v : VType, xV u v ≤ 2 := by
        intro u v
        cases u <;> cases v <;> dsimp only [xV] <;> (repeat split_ifs) <;> omega
      refine ⟨x, ?_, ?_, ?_⟩
      · intro u v huv
        change JV.Adj (eV.symm u) (eV.symm v) at huv
        have hcw : edgeW c u v = cV (eV.symm u) (eV.symm v) := by
          have := hedgeW_c (eV.symm u) (eV.symm v)
          simpa using this
        rw [hcw]
        change xV (eV.symm u) (eV.symm v) ≤ 2 ∧
          2 ≤ xV (eV.symm u) (eV.symm v) + xV (eV.symm v) (eV.symm u) ∧
          xV (eV.symm u) (eV.symm v) + xV (eV.symm v) (eV.symm u) ≤ 2 + cV (eV.symm u) (eV.symm v)
        refine ⟨hxV_le2 _ _, ?_⟩
        generalize hu_eq : eV.symm u = u' at huv ⊢
        generalize hv_eq : eV.symm v = v' at huv ⊢
        cases u' with
        | inl i =>
          cases v' with
          | inl j => exact huv.elim
          | inr p => simp only [xV, cV]; split_ifs <;> omega
        | inr p =>
          cases v' with
          | inl i => simp only [xV, cV]; split_ifs <;> omega
          | inr q =>
            rcases p with ⟨a, idx⟩
            rcases q with ⟨b, idx'⟩
            rcases huv with ⟨rfl, hstep | hstep⟩ | ⟨hab, _, _⟩
            · simp only [xV, cV, ↓reduceIte, Q.loopless.irrefl, BQ.loopless.irrefl]
              split_ifs <;> omega
            · simp only [xV, cV, ↓reduceIte, Q.loopless.irrefl, BQ.loopless.irrefl]
              split_ifs <;> omega
            · have hne : a ≠ b := hab.ne
              have hne' : b ≠ a := hne.symm
              simp only [xV, cV, hne, hne', ↓reduceIte]
              rcases hab with hq | hbq
              · have hnotboth : ¬ (isAct a ∧ isAct b) := by
                  rintro ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩
                  have hne_c : cls i ≠ cls j := by rw [hci, hcj]; exact hne
                  exact hind i hi j hj ((hQ_adj_iff i j hne_c).mp (by rw [hci, hcj]; exact hq))
                simp only [hq, ↓reduceIte]
                by_cases ha : isAct a <;> by_cases hb : isAct b
                · exact (hnotboth ⟨ha, hb⟩).elim
                · simp [ha, hb]
                · simp [ha, hb]
                · simp [ha, hb]
              · have hnq : ¬ Q.Adj a b := hBQ_disj a b hbq
                simp only [hnq, hbq, ↓reduceIte]
                split_ifs <;> omega
      · intro u v z huv huz hvz
        change JV.Adj (eV.symm u) (eV.symm v) at huv
        change JV.Adj (eV.symm u) (eV.symm z) at huz
        change 2 ≤ xV (eV.symm u) (eV.symm v) + xV (eV.symm u) (eV.symm z)
        have hvz' : eV.symm v ≠ eV.symm z := fun h => hvz (eV.symm.injective h)
        generalize hu_eq : eV.symm u = u' at huv huz ⊢
        generalize hv_eq : eV.symm v = v' at huv hvz' ⊢
        generalize hz_eq : eV.symm z = z' at huz hvz' ⊢
        have hval_cast : ∀ {a b : Fin NQ} (h : a = b) (p : Fin (spineLen a)),
            (h ▸ p : Fin (spineLen b)).val = p.val := by
          rintro a _ rfl p; rfl
        cases u' with
        | inl i =>
          cases v' with
          | inl _ => exact huv.elim
          | inr pv =>
            cases z' with
            | inl _ => exact huz.elim
            | inr pz =>
              rcases pv with ⟨av, idxv⟩
              rcases pz with ⟨az, idxz⟩
              rcases huv with ⟨rfl, rfl⟩
              rcases huz with ⟨rfl, rfl⟩
              exact (hvz' rfl).elim
        | inr p =>
          rcases p with ⟨a, idx⟩
          by_cases ha : isAct a
          · have hlt2_val : ∀ w : VType, JV.Adj (Sum.inr ⟨a, idx⟩) w →
                xV (Sum.inr ⟨a, idx⟩) w = 2 ∨
                (idx.val = actPos a ha ∧ w = Sum.inl (actLeaf a ha)) ∨
                (idx.val < actPos a ha ∧ ∃ hlt : idx.val + 1 < spineLen a, w = Sum.inr ⟨a, ⟨idx.val + 1, hlt⟩⟩) ∨
                (actPos a ha < idx.val ∧ ∃ hlt : idx.val - 1 < spineLen a, w = Sum.inr ⟨a, ⟨idx.val - 1, hlt⟩⟩) := by
              intro w hw
              cases w with
              | inl i =>
                rcases hw with ⟨hci, hidx⟩
                dsimp only [xV]
                by_cases hiS : i ∈ S
                · right; left
                  have hieq : i = actLeaf a ha := hactLeaf_uniq a ha i hiS hci
                  subst hieq
                  refine ⟨?_, rfl⟩
                  rw [hidx, hval_cast hci]
                · left; simp [hiS]
              | inr q =>
                rcases q with ⟨b, idx'⟩
                rcases hw with ⟨rfl, hstep | hstep⟩ | ⟨hab, _, _⟩
                · dsimp only [xV]
                  rw [if_pos rfl, dif_pos ha, if_pos (by omega : idx.val < idx'.val)]
                  by_cases hcmp : actPos a ha ≤ idx.val
                  · left; rw [if_pos hcmp]
                  · right; right; left
                    refine ⟨by omega, by have := idx'.isLt; omega, ?_⟩
                    congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
                · dsimp only [xV]
                  rw [if_pos rfl, dif_pos ha, if_neg (by omega : ¬ (idx.val < idx'.val))]
                  by_cases hcmp : idx'.val < actPos a ha
                  · left; rw [if_pos hcmp]
                  · right; right; right
                    refine ⟨by omega, by have := idx'.isLt; omega, ?_⟩
                    congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
                · left; dsimp only [xV]; rw [if_neg hab.ne, if_pos ha]
            rcases hlt2_val v' huv with hv2 | ⟨h1, rfl⟩ | ⟨h1, _, rfl⟩ | ⟨h1, _, rfl⟩
            · omega
            · rcases hlt2_val z' huz with hz2 | ⟨_, rfl⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩
              · omega
              · exact (hvz' rfl).elim
              · omega
              · omega
            · rcases hlt2_val z' huz with hz2 | ⟨h2, _⟩ | ⟨_, _, rfl⟩ | ⟨h2, _, _⟩
              · omega
              · omega
              · exact (hvz' rfl).elim
              · omega
            · rcases hlt2_val z' huz with hz2 | ⟨h2, _⟩ | ⟨h2, _, _⟩ | ⟨_, _, rfl⟩
              · omega
              · omega
              · omega
              · exact (hvz' rfl).elim
          ·
            have hge1 : ∀ w : VType, JV.Adj (Sum.inr ⟨a, idx⟩) w → 1 ≤ xV (Sum.inr ⟨a, idx⟩) w := by
              intro w hw
              cases w with
              | inl i =>
                rcases hw with ⟨hci, _⟩
                have hiS : i ∉ S := fun hi => ha ⟨i, hi, hci⟩
                simp [xV, hiS]
              | inr q =>
                rcases q with ⟨b, idx'⟩
                dsimp only [xV]
                by_cases hab : a = b
                · rw [if_pos hab, dif_neg ha]
                · rw [if_neg hab, if_neg ha]
            have h1 := hge1 v' huv
            have h2 := hge1 z' huz
            omega
      · intro i j hij
        change xV (eV.symm (eV (Sum.inl i))) (eV.symm j) = if i ∈ S then 2 else 0
        rw [eV.symm_apply_apply]
  exact ⟨m, J, d, c, ⟨hm_ge3, hJ_conn, hd_inj, hdeg1_iff⟩, hdeg_le3, hc_le2, hunit_card, fun _ => hrank, haccepts_iff⟩

private lemma upper_bound_2140 (k : ℕ) (H : SimpleGraph (Fin k)) :
    let edgesH := mkEdges H
    let hood := fun i : Fin k => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := ((edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))).card
    let comp := fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → ℕ),
      (3 ≤ m ∧ J.Connected ∧ Function.Injective d ∧ ∀ u, mkDeg J u = 1 ↔ ∃ i, d i = u) ∧
      (∀ v, mkDeg J v ≤ 3) ∧ (∀ e ∈ mkEdges J, c e ≤ 2) ∧
      ((mkEdges J).filter (fun e => c e = 1)).card = t ∧
      (2 ≤ k → (mkEdges J).card + 1 - m = r) ∧
      ∀ S : Finset (Fin k),
        (∃ x, okPred J d c 2 (fun i => if i ∈ S then 2 else 0) x) ↔
          ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j := by
  match k with
  | 0 => exact upper_k0 H
  | 1 => exact upper_k1 H
  | k + 2 => exact upper_ge2 (k + 2) (by omega) H

set_option maxHeartbeats 400000 in
private lemma main_2140 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∀ H : SimpleGraph (Fin k),
    let hood := fun i : Fin k => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := (((edges H).filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))).card
    let comp := fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    (∀ (n : Nat) (G : SimpleGraph (Fin n)) (ports : Fin k → Fin n) (b : Fin n × Fin n → Nat),
      valid G ports → (∀ S : Finset (Fin k), S.card ≤ 2 → (accepts G ports b 2 S ↔ independent H S)) →
      t ≤ ((edges G).filter (fun e => b e = 1)).card ∧ r ≤ (edges G).card + 1 - n) ∧
    ∃ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
      valid J d ∧ (∀ v, degree J v ≤ 3) ∧ (∀ e ∈ edges J, c e ≤ 2) ∧
      ((edges J).filter (fun e => c e = 1)).card = t ∧
      (2 ≤ k → (edges J).card + 1 - m = r) ∧
      ∀ S, accepts J d c 2 S ↔ independent H S) := by
  dsimp only
  intro k H
  have hcard_f_eq : ∀ {α : Type} {s1 s2 : Finset α}
      {p : α → Prop} {d1 d2 : DecidablePred p}, s1 = s2 →
      (@Finset.filter α p d1 s1).card = (@Finset.filter α p d2 s2).card := by
    intro α s1 s2 p d1 d2 hs; subst hs
    have hd : d1 = d2 := Subsingleton.elim _ _; subst hd; rfl
  have hcard_t_eq : ∀ {α β : Type} {s1 s2 : Finset α}
      {p1 p2 : α → Prop} {d1 : DecidablePred p1} {d2 : DecidablePred p2}
      {deq1 deq2 : DecidableEq β} {g1 g2 : α → β},
      s1 = s2 → (∀ e, p1 e ↔ p2 e) → (∀ e, g1 e = g2 e) →
      (@Finset.image α β deq1 g1 (@Finset.filter α p1 d1 s1)).card =
      (@Finset.image α β deq2 g2 (@Finset.filter α p2 d2 s2)).card := by
    intro α β s1 s2 p1 p2 d1 d2 deq1 deq2 g1 g2 hs hp hg
    subst hs
    have hp' : p1 = p2 := funext fun e => propext (hp e)
    subst hp'
    have hg' : g1 = g2 := funext hg
    subst hg'
    have hd : d1 = d2 := Subsingleton.elim _ _
    have hdeq : deq1 = deq2 := Subsingleton.elim _ _
    subst hd; subst hdeq; rfl
  have hpair_eq : ∀ {α : Type} {d1 d2 : DecidableEq α} {a1 a2 b1 b2 : α},
      a1 = a2 → b1 = b2 →
      @Insert.insert _ _ (@Finset.instInsert _ d1) a1 ({b1} : Finset α) =
      @Insert.insert _ _ (@Finset.instInsert _ d2) a2 ({b2} : Finset α) := by
    intro α d1 d2 a1 a2 b1 b2 ha hb
    subst ha; subst hb; have hd : d1 = d2 := Subsingleton.elim _ _; subst hd; rfl
  have hne_iff : ∀ {α : Type} {a1 a2 b1 b2 : α}, a1 = a2 → b1 = b2 → (a1 ≠ b1 ↔ a2 ≠ b2) := by
    intro α a1 a2 b1 b2 ha hb; subst ha; subst hb; exact Iff.rfl
  have hcard_img_eq : ∀ {α β : Type} {ft1 ft2 : Fintype α} {deq1 deq2 : DecidableEq β}
      {f1 f2 : α → β}, (∀ i, f1 i = f2 i) →
      (@Finset.image α β deq1 f1 (@Finset.univ α ft1)).card =
      (@Finset.image α β deq2 f2 (@Finset.univ α ft2)).card := by
    intro α β ft1 ft2 deq1 deq2 f1 f2 hf
    have hft : ft1 = ft2 := Subsingleton.elim _ _
    have hdeq : deq1 = deq2 := Subsingleton.elim _ _
    have hfeq : f1 = f2 := funext hf
    subst hft; subst hdeq; subst hfeq; rfl
  have hok_iff : ∀ {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
      (b : Fin n × Fin n → Nat) (S : Finset (Fin k))
      (d1 d2 : ∀ i : Fin k, Decidable (i ∈ S)),
      (∃ x, okPred G a b 2 (fun i => @ite ℕ (i ∈ S) (d1 i) 2 0) x) ↔
      (∃ x, okPred G a b 2 (fun i => @ite ℕ (i ∈ S) (d2 i) 2 0) x) := by
    intro n G a b S d1 d2
    have hd : d1 = d2 := funext fun i => Subsingleton.elim _ _
    subst hd; exact Iff.rfl
  constructor
  · intro n G ports b hval hacc
    have hlow := lower_bound_2140 k n H G ports b
      ⟨hval.1, hval.2.1, hval.2.2.1, fun u => hval.2.2.2 u⟩
      (fun S hS => by
        have h1 := hacc S hS
        have h2 := hok_iff G ports b S (fun i => Classical.propDecidable (i ∈ S))
          (fun i => @Finset.decidableMem (Fin k) (instDecidableEqFin k) i S)
        exact ⟨fun h => h1.mp (h2.mpr h), fun h => h2.mp (h1.mpr h)⟩)
    constructor
    · refine le_trans (le_of_eq ?_) (le_trans hlow.1 (le_of_eq ?_))
      · apply hcard_t_eq
        · ext e; simp
        · intro e; exact hne_iff (by ext v; simp) (by ext v; simp)
        · intro e; exact hpair_eq (by ext v; simp) (by ext v; simp)
      · apply hcard_f_eq; ext e; simp
    · refine le_trans (le_of_eq ?_) (le_trans hlow.2 (le_of_eq ?_))
      · refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · apply hcard_t_eq
          · ext e; simp
          · intro e; exact hne_iff (by ext v; simp) (by ext v; simp)
          · intro e; exact hpair_eq (by ext v; simp) (by ext v; simp)
        · apply hcard_img_eq; intro i; ext v; simp
        · apply hcard_img_eq; intro i; ext v; simp
      · exact congrArg (· - n) (congrArg (· + 1) (hcard_f_eq rfl))
  · obtain ⟨m, J, d, c, h1, h2, h3, h4, h5, h6⟩ := upper_bound_2140 k H
    refine ⟨m, J, d, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨h1.1, h1.2.1, h1.2.2.1, fun u => ?_⟩
      have hu := h1.2.2.2 u; dsimp only [mkDeg] at hu
      exact (Eq.congr_left (hcard_f_eq rfl)).trans hu
    · intro v
      have hv := h2 v; dsimp only [mkDeg] at hv
      exact le_trans (le_of_eq (hcard_f_eq rfl)) hv
    · intro e he
      exact h3 e (by simpa [mkEdges] using he)
    · refine Eq.trans ?_ (Eq.trans h4 ?_)
      · apply hcard_f_eq; ext e; simp [mkEdges]
      · symm; apply hcard_t_eq
        · ext e; simp [mkEdges]
        · intro e; exact hne_iff (by ext v; simp) (by ext v; simp)
        · intro e; exact hpair_eq (by ext v; simp) (by ext v; simp)
    · intro hk
      refine Eq.trans ?_ (Eq.trans (h5 hk) ?_)
      · exact congrArg (· - m) (congrArg (· + 1) (by dsimp only [mkEdges]; exact hcard_f_eq rfl))
      · refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · symm; apply hcard_t_eq
          · ext e; simp [mkEdges]
          · intro e; exact hne_iff (by ext v; simp) (by ext v; simp)
          · intro e; exact hpair_eq (by ext v; simp) (by ext v; simp)
        · symm; apply hcard_img_eq; intro i; ext v; simp
        · symm; apply hcard_img_eq; intro i; ext v; simp
    · intro S
      have h2 := hok_iff J d c S (fun i => Classical.propDecidable (i ∈ S))
        (fun i => @Finset.decidableMem (Fin k) (instDecidableEqFin k) i S)
      have h3 := h6 S
      exact ⟨fun h => h3.mp (h2.mp h), fun h => h2.mpr (h3.mpr h)⟩

end

end UpperBound

end PEqualNP.Outside.L_lib_2140_aux

theorem PEqualNP.Outside.L_lib_2140 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∀ H : SimpleGraph (Fin k),
    let hood := fun i : Fin k => Finset.univ.filter (fun v => v = i ∨ H.Adj i v)
    let t := (((edges H).filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))).card
    let comp := fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    (∀ (n : Nat) (G : SimpleGraph (Fin n)) (ports : Fin k → Fin n) (b : Fin n × Fin n → Nat),
      valid G ports → (∀ S : Finset (Fin k), S.card ≤ 2 → (accepts G ports b 2 S ↔ independent H S)) →
      t ≤ ((edges G).filter (fun e => b e = 1)).card ∧ r ≤ (edges G).card + 1 - n) ∧
    ∃ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
      valid J d ∧ (∀ v, degree J v ≤ 3) ∧ (∀ e ∈ edges J, c e ≤ 2) ∧
      ((edges J).filter (fun e => c e = 1)).card = t ∧
      (2 ≤ k → (edges J).card + 1 - m = r) ∧
      ∀ S, accepts J d c 2 S ↔ independent H S) :=
  PEqualNP.Outside.L_lib_2140_aux.main_2140
