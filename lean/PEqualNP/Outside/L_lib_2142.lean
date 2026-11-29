import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2142

open Classical

section ListWalks

variable {α : Type*}

private def walkWeight (w : α → α → ℕ) : List α → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + walkWeight w (v :: rest)

private theorem walkWeight_append (w : α → α → ℕ) (p q : List α) (u : α)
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

private theorem walkWeight_reverse (w : α → α → ℕ) (hsym : ∀ x y, w x y = w y x)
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

private theorem isChain_reverse {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    {p : List α} (hc : p.IsChain R) : p.reverse.IsChain R := by
  rw [List.isChain_reverse]
  exact hc.imp hsym

private theorem isChain_append_tail {R : α → α → Prop} {p q : List α} {u : α}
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

private theorem split_walk {R : α → α → Prop} (w : α → α → ℕ)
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

private theorem split_edge {R : α → α → Prop} (w : α → α → ℕ)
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

private theorem shortcut_nodup {R : α → α → Prop} (w : α → α → ℕ) :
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

private theorem walkWeight_scale (w : α → α → ℕ) (M : ℕ) (p : List α) (hp : p ≠ []) :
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

private theorem walkWeight_pos_of_ne (w : α → α → ℕ) (hw : ∀ u v, 1 ≤ w u v)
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

private theorem dedupAdj_head [DecidableEq α] : ∀ (l : List α), (dedupAdj l).head? = l.head?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [dedupAdj]
    split_ifs with h
    · subst h; exact dedupAdj_head (x :: rest)
    · rfl

private theorem dedupAdj_getLast [DecidableEq α] : ∀ (l : List α), (dedupAdj l).getLast? = l.getLast?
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

private theorem dedupAdj_mem [DecidableEq α] : ∀ (l : List α) (z : α), z ∈ dedupAdj l → z ∈ l
  | [], _, h => h
  | [_], _, h => h
  | x :: y :: rest, z, h => by
    simp only [dedupAdj] at h
    split_ifs at h with hxy
    · exact List.mem_cons_of_mem _ (dedupAdj_mem (y :: rest) z h)
    · rcases List.mem_cons.mp h with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (dedupAdj_mem (y :: rest) z hz)

private theorem dedupAdj_isChain [DecidableEq α] {R : α → α → Prop} :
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

private theorem list_of_walk {u v : Fin n} (W : G.Walk u v) :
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

private theorem wDist_le_of_walk {u v : Fin n} {p : List (Fin n)}
    (hc : p.IsChain G.Adj) (hh : p.head? = some u) (hl : p.getLast? = some v) :
    wDist G w u v ≤ walkWeight w p :=
  Nat.sInf_le ⟨p, hc, hh, hl, rfl⟩

private theorem exists_shortest (hconn : G.Connected) (u v : Fin n) :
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

private theorem wDist_self (u : Fin n) : wDist G w u u = 0 := by
  have hle : wDist G w u u ≤ walkWeight w [u] :=
    wDist_le_of_walk G w (List.isChain_singleton u) rfl rfl
  simp [walkWeight] at hle
  omega

private theorem wDist_edge {u v : Fin n} (h : G.Adj u v) : wDist G w u v ≤ w u v := by
  have hle := wDist_le_of_walk G w (List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton v⟩) rfl rfl
  simpa [walkWeight] using hle

private theorem wDist_symm (hconn : G.Connected) (hsym : ∀ x y, w x y = w y x) (u v : Fin n) :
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

private theorem wDist_triangle (hconn : G.Connected) (u x v : Fin n) :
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

private theorem nodup_length_le (p : List (Fin n)) (hnd : p.Nodup) : p.length ≤ n := by
  have h1 : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnd
  have h2 : p.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

end GraphDist

section OkDist

variable {k n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
  (b : Fin n × Fin n → ℕ) (q : ℕ)

private def edgeW (u v : Fin n) : ℕ := b (min u v, max u v)

private theorem edgeW_symm (u v : Fin n) : edgeW b u v = edgeW b v u := by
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

private theorem lastBack_of_last {x : Fin n → Fin n → ℕ} {t : Fin n} {pin_t : ℕ}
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

private theorem telescope_ok {x : Fin n → Fin n → ℕ} {pin : Fin k → ℕ}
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

private theorem dist_ge_of_ok_pair (hconn : G.Connected) (hinj : Function.Injective a)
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

private theorem dstep_flip {A B : DNode n} {c : ℕ} (h : DStep G b A B c) :
    DStep G b (flipNode B) (flipNode A) c := by
  cases h with
  | edge0 huv => exact DStep.edge0 huv.symm
  | edgeW huv =>
    rw [edgeW_symm b]
    exact DStep.edgeW huv.symm
  | star huv huz hne => exact DStep.star huz huv hne.symm

private theorem dpath_trans {A B C : DNode n} {c₁ c₂ : ℕ}
    (h1 : DPath G b A B c₁) (h2 : DPath G b B C c₂) : DPath G b A C (c₁ + c₂) := by
  induction h1 with
  | refl _ => simpa using h2
  | cons hs _ ih =>
    rw [Nat.add_assoc]
    exact DPath.cons hs (ih h2)

private theorem dpath_reverse {A B : DNode n} {c : ℕ} (h : DPath G b A B c) :
    DPath G b (flipNode B) (flipNode A) c := by
  induction h with
  | refl A => exact DPath.refl (flipNode A)
  | @cons A B C c₁ c₂ hs _ ih =>
    rw [Nat.add_comm]
    exact dpath_trans G b ih (DPath.cons (dstep_flip G b hs) (DPath.refl _))

private def dVal (x : Fin n → Fin n → ℕ) (A : DNode n) : ℕ :=
  if A.2.2 then x A.1 A.2.1 else q - x A.1 A.2.1

private theorem dstep_val_le {x : Fin n → Fin n → ℕ} {pin : Fin k → ℕ}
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

private theorem dpath_val_le {x : Fin n → Fin n → ℕ} {pin : Fin k → ℕ}
    (hx : okPred G a b q pin x) {A B : DNode n} {c : ℕ} (h : DPath G b A B c) :
    dVal q x B ≤ dVal q x A + c := by
  induction h with
  | refl _ => simp
  | cons hs _ ih =>
    have h1 := dstep_val_le G a b q hx hs
    omega

private theorem dpath_bdist_bound (hconn : G.Connected) (s : Fin n) {A B : DNode n} {c : ℕ}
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

private theorem dpath_to_bdist (hconn : G.Connected) {u v u' v' : Fin n} {c : ℕ}
    (huv : G.Adj u v) (h : DPath G b (u, v, false) (u', v', true) c) :
    wDist G (edgeW b) u u' ≤ c := by
  have h0 : wDist G (edgeW b) u v ≤ edgeW b u v := wDist_edge G (edgeW b) huv
  simpa using dpath_bdist_bound G b hconn u h (by simpa using h0)

private def isSrc (i j : Fin k) (A : DNode n) : Prop :=
  (A.2.2 = false ∧ (A.1 = a i ∨ A.1 = a j) ∧ G.Adj A.1 A.2.1) ∨
  (A.2.2 = true ∧ ∃ r : Fin k, r ≠ i ∧ r ≠ j ∧ A.1 = a r ∧ G.Adj A.1 A.2.1)

private noncomputable def pot (i j : Fin k) (A : DNode n) : ℕ :=
  sInf { c : ℕ | c = q ∨ ∃ S : DNode n, isSrc G a i j S ∧ DPath G b S A c }

private theorem pot_le_q (i j : Fin k) (A : DNode n) : pot G a b q i j A ≤ q :=
  Nat.sInf_le (Or.inl rfl)

private theorem pot_src (i j : Fin k) {S : DNode n} (hS : isSrc G a i j S) :
    pot G a b q i j S = 0 := by
  have hle : pot G a b q i j S ≤ 0 := Nat.sInf_le (Or.inr ⟨S, hS, DPath.refl S⟩)
  omega

private theorem pot_step (i j : Fin k) {A B : DNode n} {c : ℕ} (hs : DStep G b A B c) :
    pot G a b q i j B ≤ pot G a b q i j A + c := by
  have hne : { d : ℕ | d = q ∨ ∃ S, isSrc G a i j S ∧ DPath G b S A d }.Nonempty := ⟨q, Or.inl rfl⟩
  rcases Nat.sInf_mem hne with hq | ⟨S, hS, hp⟩
  · have := pot_le_q G a b q i j B
    change pot G a b q i j A = q at hq
    omega
  · have hle : pot G a b q i j B ≤ pot G a b q i j A + c :=
      Nat.sInf_le (Or.inr ⟨S, hS, dpath_trans G b hp (DPath.cons hs (DPath.refl B))⟩)
    exact hle

private theorem ok_pair_of_dist_ge (hconn : G.Connected) {i j : Fin k}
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

private theorem main_proof (k : ℕ) (H : SimpleGraph (Fin k)) (q n : ℕ)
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

section LowerBound

noncomputable section

private theorem dist_ge_of_ok_mem {k n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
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

private theorem compOf_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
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

private theorem nComp_empty (n : ℕ) : nComp (∅ : Finset (Fin n × Fin n)) = n := by
  unfold nComp compSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro u v h
    have hr := (compOf_eq_iff (graphOf (∅ : Finset (Fin n × Fin n))) u v).mp h
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons hadj _ => simp [graphOf] at hadj

private theorem graphOf_mono {n : ℕ} {F₁ F₂ : Finset (Fin n × Fin n)} (hsub : F₁ ⊆ F₂)
    {u v : Fin n} (hr : (graphOf F₁).Reachable u v) : (graphOf F₂).Reachable u v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    have hadj' : (graphOf F₂).Adj _ _ :=
      ⟨hadj.1, hadj.2.elim (fun h => Or.inl (hsub h)) (fun h => Or.inr (hsub h))⟩
    exact (SimpleGraph.Adj.reachable hadj').trans ih

private theorem reachable_insert_cases {n : ℕ} (F : Finset (Fin n × Fin n)) (e : Fin n × Fin n)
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

private theorem nComp_insert_le {n : ℕ} (F : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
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

private theorem nComp_union_le {n : ℕ} (E₁ E₂ : Finset (Fin n × Fin n)) :
    nComp E₁ ≤ nComp (E₁ ∪ E₂) + E₂.card := by
  induction E₂ using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.card_insert_of_notMem he, Finset.union_insert]
    have hstep := nComp_insert_le (E₁ ∪ s) e
    omega

private theorem nComp_connected {n : ℕ} (hn : 0 < n) (F : Finset (Fin n × Fin n))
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

private theorem exists_unit_edge_of_walk_weight_one {n : ℕ} {G : SimpleGraph (Fin n)}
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

private theorem reachable_E0_iff_wDist_zero {n : ℕ} (G : SimpleGraph (Fin n))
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

end

end LowerBound

section UpperDefs

noncomputable section

private def mkEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

private theorem mem_mkEdges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin n × Fin n} :
    e ∈ mkEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [mkEdges]

private def mkDeg {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v => G.Adj u v)).card

end

end UpperDefs

section UpperBound

noncomputable section

set_option maxHeartbeats 1200000 in
private theorem upper_q (k : ℕ) (hk : 2 ≤ k) (H : SimpleGraph (Fin k)) (qq : ℕ) (hqq : 2 ≤ qq) :
    let edgesH := mkEdges H
    let hood := fun i : Fin k => ({i} : Finset (Fin k))
    let t := ((edgesH.filter (fun e => hood e.1 ≠ hood e.2)).image
      (fun e => ({hood e.1, hood e.2} : Finset (Finset (Fin k))))).card
    let comp := fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v)
    let r := t + (Finset.univ.image comp).card - (Finset.univ.image hood).card
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → ℕ),
      (3 ≤ m ∧ J.Connected ∧ Function.Injective d ∧ ∀ u, mkDeg J u = 1 ↔ ∃ i, d i = u) ∧
      (∀ v, mkDeg J v ≤ 3) ∧ (∀ e ∈ mkEdges J, c e = 0 ∨ c e = qq - 1 ∨ c e = qq) ∧
      ((mkEdges J).card + 1 - m = r) ∧
      ∀ S : Finset (Fin k),
        (∃ x, okPred J d c qq (fun i => if i ∈ S then qq else 0) x) ↔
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
    have e1 : i = i' := Finset.singleton_injective hi
    have e2 : j = j' := Finset.singleton_injective hj
    rw [e1, e2]
  have hsame_cls_adj : ∀ i j : Fin k, cls i = cls j → i ≠ j → H.Adj i j := by
    intro i j hceq hij
    exact (hij (Finset.singleton_injective ((hcls_eq_iff i j).mp hceq))).elim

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
      have hr : Q.Reachable a2 (cls i1) := by
        have h2 := (Finset.mem_filter.mp hi1).2
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        exact h2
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
    | Sum.inr ⟨a, _⟩, Sum.inr ⟨b, _⟩ => if Q.Adj a b then qq - 1 else if BQ.Adj a b then qq else 0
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
  have hcV_val : ∀ u v : VType, cV u v = 0 ∨ cV u v = qq - 1 ∨ cV u v = qq := by
    intro u v
    rcases u with i | ⟨a, idx⟩ <;> rcases v with j | ⟨b, idx'⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · simp only [cV]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl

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
  have hc_val : ∀ e ∈ mkEdges J, c e = 0 ∨ c e = qq - 1 ∨ c e = qq := fun e _ => hcV_val _ _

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
  have hc_Q : ∀ e ∈ E_Q, c e = qq - 1 := by
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨e', he'⟩, _, rfl⟩
    rw [hmkE_cost]; simp [cV, (mem_mkEdges.mp he').2]
  have hc_BQ : ∀ e ∈ E_BQ, c e = qq := by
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
      (∃ x, okPred J d c qq (fun i => if i ∈ S then qq else 0) x) ↔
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
      have hge := dist_ge_of_ok_mem J d c qq S hJ_conn hd_inj hadj.ne hi hj hx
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
        have hd23 : wDist J (edgeW c) (eV u2) (eV u3) ≤ qq - 1 := by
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
        | Sum.inl i, _ => if i ∈ S then qq else 0
        | Sum.inr _, Sum.inl i => if i ∈ S then 0 else qq
        | Sum.inr ⟨a, idx⟩, Sum.inr ⟨b, idx'⟩ =>
            if a = b then
              if h : isAct a then
                if idx.val < idx'.val then
                  if actPos a h ≤ idx.val then qq else 0
                else
                  if idx'.val < actPos a h then qq else 0
              else (if idx.val < idx'.val then 1 else qq - 1)
            else
              if isAct a then qq else qq - 1
      let x : Fin m → Fin m → ℕ := fun u v => xV (eV.symm u) (eV.symm v)
      have hxV_le2 : ∀ u v : VType, xV u v ≤ qq := by
        intro u v
        cases u <;> cases v <;> dsimp only [xV] <;> (repeat split_ifs) <;> omega
      refine ⟨x, ?_, ?_, ?_⟩
      · intro u v huv
        change JV.Adj (eV.symm u) (eV.symm v) at huv
        have hcw : edgeW c u v = cV (eV.symm u) (eV.symm v) := by
          have := hedgeW_c (eV.symm u) (eV.symm v)
          simpa using this
        rw [hcw]
        change xV (eV.symm u) (eV.symm v) ≤ qq ∧
          qq ≤ xV (eV.symm u) (eV.symm v) + xV (eV.symm v) (eV.symm u) ∧
          xV (eV.symm u) (eV.symm v) + xV (eV.symm v) (eV.symm u) ≤ qq + cV (eV.symm u) (eV.symm v)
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
                · simp only [ha, hb, ↓reduceIte]; omega
                · simp only [ha, hb, ↓reduceIte]; omega
                · simp only [ha, hb, ↓reduceIte]; omega
              · have hnq : ¬ Q.Adj a b := hBQ_disj a b hbq
                simp only [hnq, hbq, ↓reduceIte]
                split_ifs <;> omega
      · intro u v z huv huz hvz
        change JV.Adj (eV.symm u) (eV.symm v) at huv
        change JV.Adj (eV.symm u) (eV.symm z) at huz
        change qq ≤ xV (eV.symm u) (eV.symm v) + xV (eV.symm u) (eV.symm z)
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
                xV (Sum.inr ⟨a, idx⟩) w = qq ∨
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
            have hgeI : ∀ w : VType, JV.Adj (Sum.inr ⟨a, idx⟩) w →
                qq - 1 ≤ xV (Sum.inr ⟨a, idx⟩) w ∨
                (xV (Sum.inr ⟨a, idx⟩) w = 1 ∧
                  ∃ hlt : idx.val + 1 < spineLen a, w = Sum.inr ⟨a, ⟨idx.val + 1, hlt⟩⟩) := by
              intro w hw
              cases w with
              | inl i =>
                rcases hw with ⟨hci, _⟩
                have hiS : i ∉ S := fun hi => ha ⟨i, hi, hci⟩
                have e : xV (Sum.inr ⟨a, idx⟩) (Sum.inl i) = qq := by simp [xV, hiS]
                left; omega
              | inr p' =>
                rcases p' with ⟨b, idx'⟩
                rcases hw with ⟨rfl, hstep | hstep⟩ | ⟨hab, _, _⟩
                · right
                  have e : xV (Sum.inr ⟨a, idx⟩) (Sum.inr ⟨a, idx'⟩) = 1 := by
                    dsimp only [xV]
                    rw [if_pos rfl, dif_neg ha, if_pos (by omega : idx.val < idx'.val)]
                  refine ⟨e, by have := idx'.isLt; omega, ?_⟩
                  congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
                · have e : xV (Sum.inr ⟨a, idx⟩) (Sum.inr ⟨a, idx'⟩) = qq - 1 := by
                    dsimp only [xV]
                    rw [if_pos rfl, dif_neg ha, if_neg (by omega : ¬ (idx.val < idx'.val))]
                  left; omega
                · have e : xV (Sum.inr ⟨a, idx⟩) (Sum.inr ⟨b, idx'⟩) = qq - 1 := by
                    dsimp only [xV]
                    rw [if_neg hab.ne, if_neg ha]
                  left; omega
            rcases hgeI v' huv with h1 | ⟨h1, _, rfl⟩ <;> rcases hgeI z' huz with h2 | ⟨h2, _, rfl⟩
            · omega
            · omega
            · omega
            · exact (hvz' rfl).elim
      · intro i j hij
        change xV (eV.symm (eV (Sum.inl i))) (eV.symm j) = if i ∈ S then qq else 0
        rw [eV.symm_apply_apply]
  exact ⟨m, J, d, c, ⟨hm_ge3, hJ_conn, hd_inj, hdeg1_iff⟩, hdeg_le3, hc_val, hrank, haccepts_iff⟩

end

end UpperBound

section LowerNew

private theorem tf_adj {k : ℕ} (H J : SimpleGraph (Fin k))
    (htf : ∀ i j z, H.Adj i j → H.Adj j z → ¬ H.Adj z i) (i j : Fin k) (hij : H.Adj i j)
    (p : List (Fin k)) (hnd : p.Nodup) (hh : p.head? = some i) (hl : p.getLast? = some j)
    (hc : p.IsChain J.Adj)
    (hv : ∀ v ∈ p, (v = i ∨ H.Adj i v) ∧ (v = j ∨ H.Adj j v)) : J.Adj i j := by
  have hmem : ∀ v ∈ p, v = i ∨ v = j := by
    intro v hvp
    rcases hv v hvp with ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (htf v i j h1.symm hij h2).elim
  cases p with
  | nil => simp at hh
  | cons u tl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact (hij.ne (hh.symm.trans hl)).elim
    | cons v rest =>
      have hadj : J.Adj u v := (List.isChain_cons_cons.mp hc).1
      rw [hh] at hadj
      rcases hmem v (by simp) with h | h
      · rw [h] at hadj; exact (J.loopless.irrefl _ hadj).elim
      · rw [h] at hadj; exact hadj

private theorem card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ u ∈ s, ∀ v ∈ s, f u = f v → g u = g v) : (s.image g).card ≤ (s.image f).card := by
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn
    (fun y : {y // y ∈ s.image g} => f (Classical.choose (Finset.mem_image.mp y.2)))
  · intro y _
    have hy := Classical.choose_spec (Finset.mem_image.mp y.2)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy.1)
  · intro y _ y' _ hyy
    have h1 := Classical.choose_spec (Finset.mem_image.mp y.2)
    have h2 := Classical.choose_spec (Finset.mem_image.mp y'.2)
    have h3 := h _ h1.1 _ h2.1 hyy
    exact Subtype.ext (h1.2.symm.trans (h3.trans h2.2))

private theorem graphOf_mkEdges {n : ℕ} (G : SimpleGraph (Fin n)) : graphOf (mkEdges G) = G := by
  ext u v
  constructor
  · rintro ⟨_, h | h⟩
    · exact (mem_mkEdges.mp h).2
    · exact (mem_mkEdges.mp h).2.symm
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact Or.inl (mem_mkEdges.mpr ⟨hlt, h⟩)
    · exact (h.ne heq).elim
    · exact Or.inr (mem_mkEdges.mpr ⟨hgt, h.symm⟩)

private theorem conn_edges {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) (hconn : G.Connected) :
    n ≤ 1 + (mkEdges G).card := by
  have h := nComp_union_le (∅ : Finset (Fin n × Fin n)) (mkEdges G)
  rw [nComp_empty, Finset.empty_union,
    nComp_connected hn _ (by rw [graphOf_mkEdges]; exact hconn)] at h
  exact h

private theorem minor_rank {k n : ℕ} (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (a : Fin k → Fin n) (hn : 0 < n) (hconn : G.Connected) (B : Fin k → Finset (Fin n))
    (hB1 : ∀ i, a i ∈ B i) (hB2 : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hB3 : ∀ i u, u ∈ B i → ∃ p : List (Fin n), p.head? = some (a i) ∧ p.getLast? = some u ∧
        p.IsChain G.Adj ∧ ∀ v ∈ p, v ∈ B i)
    (hB4 : ∀ i j, H.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) :
    (mkEdges H).card + (compSet H).card + n ≤ (mkEdges G).card + 1 + k := by
  have same : ∀ u i j, u ∈ B i → u ∈ B j → i = j := by
    intro u i j hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (hB2 i j hne) hi hj
  obtain ⟨lab, hlab1, hlab2⟩ : ∃ lab : Fin n → Fin k ⊕ Fin n,
      (∀ u i, u ∈ B i → lab u = Sum.inl i) ∧ (∀ u, (∀ i, u ∉ B i) → lab u = Sum.inr u) := by
    refine ⟨fun u => if h : ∃ i, u ∈ B i then Sum.inl (Classical.choose h) else Sum.inr u, ?_, ?_⟩
    · intro u i hu
      have h : ∃ i, u ∈ B i := ⟨i, hu⟩
      dsimp only
      rw [dif_pos h]
      exact congrArg Sum.inl (same u _ _ (Classical.choose_spec h) hu)
    · intro u hu
      have h : ¬ ∃ i, u ∈ B i := fun ⟨i, hi⟩ => hu i hi
      dsimp only
      rw [dif_neg h]
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin k × Fin k → Fin n × Fin n, ∀ e, H.Adj e.1 e.2 →
      χ e ∈ mkEdges G ∧
        (((χ e).1 ∈ B e.1 ∧ (χ e).2 ∈ B e.2) ∨ ((χ e).2 ∈ B e.1 ∧ (χ e).1 ∈ B e.2)) := by
    have h : ∀ e : Fin k × Fin k, ∃ p : Fin n × Fin n, H.Adj e.1 e.2 →
        p ∈ mkEdges G ∧ ((p.1 ∈ B e.1 ∧ p.2 ∈ B e.2) ∨ (p.2 ∈ B e.1 ∧ p.1 ∈ B e.2)) := by
      intro e
      by_cases he : H.Adj e.1 e.2
      · obtain ⟨u, hu, v, hv, huv⟩ := hB4 _ _ he
        rcases lt_trichotomy u v with hlt | heq | hgt
        · exact ⟨(u, v), fun _ => ⟨mem_mkEdges.mpr ⟨hlt, huv⟩, Or.inl ⟨hu, hv⟩⟩⟩
        · exact (huv.ne heq).elim
        · exact ⟨(v, u), fun _ => ⟨mem_mkEdges.mpr ⟨hgt, huv.symm⟩, Or.inr ⟨hu, hv⟩⟩⟩
      · exact ⟨(a e.1, a e.1), fun h => (he h).elim⟩
    choose χ hχ using h
    exact ⟨χ, hχ⟩
  obtain ⟨FI, hFI⟩ : ∃ FI : Finset (Fin n × Fin n),
      ∀ e, e ∈ FI ↔ e ∈ mkEdges G ∧ ∃ i, e.1 ∈ B i ∧ e.2 ∈ B i :=
    ⟨(mkEdges G).filter (fun e => ∃ i, e.1 ∈ B i ∧ e.2 ∈ B i), fun e => Finset.mem_filter⟩
  obtain ⟨Out, hOut⟩ : ∃ Out : Finset (Fin n), ∀ u, u ∈ Out ↔ ∀ i, u ∉ B i :=
    ⟨Finset.univ.filter (fun u => ∀ i, u ∉ B i), fun u => by simp⟩
  have hXcard : ((mkEdges H).image χ).card = (mkEdges H).card := by
    apply Finset.card_image_of_injOn
    intro e he e' he' heq
    have he1 := mem_mkEdges.mp (Finset.mem_coe.mp he)
    have he1' := mem_mkEdges.mp (Finset.mem_coe.mp he')
    have h1 := (hχ e he1.2).2
    have h2 := (hχ e' he1'.2).2
    rw [heq] at h1
    rcases h1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact Prod.ext (same _ _ _ p1 q1) (same _ _ _ p2 q2)
    · have e1 := same _ _ _ p1 q2
      have e2 := same _ _ _ p2 q1
      have h3 := he1.1
      rw [e1, e2] at h3
      exact absurd h3 (lt_asymm he1'.1)
    · have e1 := same _ _ _ p1 q2
      have e2 := same _ _ _ p2 q1
      have h3 := he1.1
      rw [e1, e2] at h3
      exact absurd h3 (lt_asymm he1'.1)
    · exact Prod.ext (same _ _ _ p1 q1) (same _ _ _ p2 q2)
  have hdisj : Disjoint FI ((mkEdges H).image χ) := by
    rw [Finset.disjoint_left]
    intro p hp hpX
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpX
    have he1 := mem_mkEdges.mp he
    obtain ⟨_, i, hi1, hi2⟩ := (hFI _).mp hp
    rcases (hχ e he1.2).2 with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact absurd ((same _ _ _ p1 hi1).trans (same _ _ _ p2 hi2).symm) he1.1.ne
    · exact absurd ((same _ _ _ p1 hi2).trans (same _ _ _ p2 hi1).symm) he1.1.ne
  obtain ⟨F0, hF0mem, hF0card⟩ : ∃ F0 : Finset (Fin n × Fin n),
      (∀ p, p ∈ F0 ↔ p ∈ FI ∨ p ∈ (mkEdges H).image χ) ∧
      F0.card = FI.card + (mkEdges H).card :=
    ⟨FI ∪ (mkEdges H).image χ, fun p => Finset.mem_union,
      by rw [Finset.card_union_of_disjoint hdisj, hXcard]⟩
  have hsub : F0 ⊆ mkEdges G := by
    intro p hp
    rcases (hF0mem p).mp hp with h | h
    · exact ((hFI p).mp h).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hχ e (mem_mkEdges.mp he).2).1
  have hG1 : nComp (mkEdges G) = 1 :=
    nComp_connected hn _ (by rw [graphOf_mkEdges]; exact hconn)
  have hstep1 : nComp F0 + F0.card ≤ 1 + (mkEdges G).card := by
    have h := nComp_union_le F0 (mkEdges G \ F0)
    rw [Finset.union_sdiff_of_subset hsub, hG1] at h
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hα : n ≤ nComp FI + FI.card := by
    have h := nComp_union_le (∅ : Finset (Fin n × Fin n)) FI
    rw [nComp_empty, Finset.empty_union] at h
    exact h
  have hadjFI : ∀ i u v, u ∈ B i → v ∈ B i → G.Adj u v → (graphOf FI).Adj u v := by
    intro i u v hu hv huv
    refine ⟨huv.ne, ?_⟩
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact Or.inl ((hFI (u, v)).mpr ⟨mem_mkEdges.mpr ⟨hlt, huv⟩, i, hu, hv⟩)
    · exact (huv.ne heq).elim
    · exact Or.inr ((hFI (v, u)).mpr ⟨mem_mkEdges.mpr ⟨hgt, huv.symm⟩, i, hv, hu⟩)
  have hpath : ∀ i (p : List (Fin n)), p.IsChain G.Adj → (∀ v ∈ p, v ∈ B i) →
      ∀ x y, p.head? = some x → p.getLast? = some y → (graphOf FI).Reachable x y := by
    intro i p
    induction p with
    | nil => intro _ _ x y hh _; simp at hh
    | cons u tl ih =>
      intro hc hm x y hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        rw [← hh, ← hl]
      | cons v rest =>
        have hc' := List.isChain_cons_cons.mp hc
        have h1 : (graphOf FI).Adj u v :=
          hadjFI i u v (hm u (by simp)) (hm v (by simp)) hc'.1
        rw [List.getLast?_cons_cons] at hl
        have h2 := ih hc'.2 (fun w hw => hm w (List.mem_cons_of_mem _ hw)) v y (by simp) hl
        rw [← hh]
        exact (SimpleGraph.Adj.reachable h1).trans h2
  have hreach : ∀ i u, u ∈ B i → (graphOf FI).Reachable (a i) u := by
    intro i u hu
    obtain ⟨p, hh, hl, hc, hm⟩ := hB3 i u hu
    exact hpath i p hc hm _ _ hh hl
  obtain ⟨IL, hIL⟩ : ∃ IL : Finset (Fin k ⊕ Fin n), IL = Finset.univ.image lab := ⟨_, rfl⟩
  obtain ⟨IG, hIG⟩ : ∃ IG : Finset (Finset (Fin k) ⊕ Fin n),
      IG = Finset.univ.image (fun u => Sum.map (compOf H) id (lab u)) := ⟨_, rfl⟩
  have hβ1 : nComp FI ≤ IL.card := by
    rw [hIL]
    unfold nComp compSet
    refine card_image_le_of_factor _ _ _ ?_
    intro u _ v _ huv
    by_cases hu : ∃ i, u ∈ B i
    · obtain ⟨i, hi⟩ := hu
      have hv : v ∈ B i := by
        by_contra hv
        by_cases hv' : ∃ j, v ∈ B j
        · obtain ⟨j, hj⟩ := hv'
          rw [hlab1 u i hi, hlab1 v j hj] at huv
          have hij : i = j := Sum.inl.inj huv
          exact hv (by rw [hij]; exact hj)
        · rw [hlab1 u i hi, hlab2 v (fun j hj => hv' ⟨j, hj⟩)] at huv
          cases huv
      exact (compOf_eq_iff _ u v).mpr ((hreach i u hi).symm.trans (hreach i v hv))
    · rw [hlab2 u (fun j hj => hu ⟨j, hj⟩)] at huv
      by_cases hv' : ∃ j, v ∈ B j
      · obtain ⟨j, hj⟩ := hv'
        rw [hlab1 v j hj] at huv
        cases huv
      · rw [hlab2 v (fun j hj => hv' ⟨j, hj⟩)] at huv
        rw [Sum.inr.inj huv]
  have hβ1' : IL.card ≤ k + Out.card := by
    have hsubset : IL ⊆ (Finset.univ : Finset (Fin k)).image Sum.inl ∪ Out.image Sum.inr := by
      intro y hy
      rw [hIL] at hy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hu : ∃ i, u ∈ B i
      · obtain ⟨i, hi⟩ := hu
        rw [hlab1 u i hi]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · have hu' : ∀ i, u ∉ B i := fun j hj => hu ⟨j, hj⟩
        rw [hlab2 u hu']
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hOut u).mpr hu'))
    exact (Finset.card_le_card hsubset).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_image_le))
  have hgadj : ∀ u v, (u, v) ∈ F0 →
      Sum.map (compOf H) id (lab u) = Sum.map (compOf H) id (lab v) := by
    intro u v huv
    rcases (hF0mem _).mp huv with h | h
    · obtain ⟨_, i, hi1, hi2⟩ := (hFI _).mp h
      rw [hlab1 u i hi1, hlab1 v i hi2]
    · obtain ⟨e, he, hee⟩ := Finset.mem_image.mp h
      have he1 := mem_mkEdges.mp he
      have hc : compOf H e.1 = compOf H e.2 :=
        (compOf_eq_iff H e.1 e.2).mpr (SimpleGraph.Adj.reachable he1.2)
      rcases (hχ e he1.2).2 with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · rw [hee] at p1 p2
        rw [hlab1 u _ p1, hlab1 v _ p2]
        simp only [Sum.map_inl, hc]
      · rw [hee] at p1 p2
        rw [hlab1 v _ p1, hlab1 u _ p2]
        simp only [Sum.map_inl, hc]
  have hgreach : ∀ u v, (graphOf F0).Reachable u v →
      Sum.map (compOf H) id (lab u) = Sum.map (compOf H) id (lab v) := by
    intro u v huv
    obtain ⟨w⟩ := huv
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨_, h | h⟩ := hadj
      · exact hgadj _ _ h
      · exact (hgadj _ _ h).symm
  have hβ2 : IG.card ≤ nComp F0 := by
    rw [hIG]
    unfold nComp compSet
    exact card_image_le_of_factor _ _ _
      (fun u _ v _ huv => hgreach u v ((compOf_eq_iff _ u v).mp huv))
  have hβ2' : (compSet H).card + Out.card ≤ IG.card := by
    have hsubset : (compSet H).image (Sum.inl : Finset (Fin k) → Finset (Fin k) ⊕ Fin n) ∪
        Out.image Sum.inr ⊆ IG := by
      intro y hy
      rw [hIG]
      rcases Finset.mem_union.mp hy with h | h
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
        refine Finset.mem_image.mpr ⟨a i, Finset.mem_univ _, ?_⟩
        simp only [hlab1 (a i) i (hB1 i), Sum.map_inl]
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
        simp only [hlab2 u ((hOut u).mp hu), Sum.map_inr, id_eq]
    have hd : Disjoint ((compSet H).image (Sum.inl : Finset (Fin k) → Finset (Fin k) ⊕ Fin n))
        (Out.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h2
      cases hu
    have hc := Finset.card_le_card hsubset
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective] at hc
    exact hc
  omega

private theorem handshake {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ u : Fin n, mkDeg G u = 2 * (mkEdges G).card := by
  have h1 : ∀ u : Fin n, mkDeg G u = ∑ v : Fin n, if G.Adj u v then 1 else 0 := by
    intro u
    unfold mkDeg
    rw [Finset.card_filter]
  have h2 : (mkEdges G).card =
      ∑ u : Fin n, ∑ v : Fin n, if (u < v ∧ G.Adj u v) then 1 else 0 := by
    unfold mkEdges
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have h3 : (∑ u : Fin n, ∑ v : Fin n, if (u < v ∧ G.Adj u v) then 1 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if (v < u ∧ G.Adj u v) then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := h.symm
      simp only [h, h', and_true]
    · have h' : ¬ G.Adj v u := fun hh => h hh.symm
      simp only [h, h', and_false]
  have h4 : 2 * (mkEdges G).card =
      ∑ u : Fin n, ∑ v : Fin n,
        ((if (u < v ∧ G.Adj u v) then 1 else 0) + (if (v < u ∧ G.Adj u v) then 1 else 0)) := by
    simp only [Finset.sum_add_distrib]
    rw [← h3, ← h2]
    omega
  rw [h4]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [h1 u]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases h : G.Adj u v
  · rcases lt_trichotomy u v with hlt | heq | hgt
    · simp only [h, hlt, lt_asymm hlt, and_true, if_true, if_false]
    · exact (h.ne heq).elim
    · simp only [h, hgt, lt_asymm hgt, and_true, if_true, if_false]
  · simp only [h, and_false, if_false]

private theorem deg_pos {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 2 ≤ n)
    (u : Fin n) : 1 ≤ mkDeg G u := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ u := by
    by_cases h0 : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact (hv rfl).elim
  | cons hadj _ =>
    unfold mkDeg
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩

private theorem deg3_count {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hn : 3 ≤ n) (hconn : G.Connected)
    (hk : (Finset.univ.filter (fun v => mkDeg G v = 1)).card = k)
    (h3 : ∀ v, mkDeg G v ≤ 3) :
    (Finset.univ.filter (fun v => mkDeg G v = 3)).card + 2 * n = k + 2 * (mkEdges G).card := by
  have hsum : ∑ u : Fin n, (mkDeg G u + if mkDeg G u = 1 then 1 else 0) =
      ∑ u : Fin n, (2 + if mkDeg G u = 3 then 1 else 0) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 := deg_pos G hconn (by omega) u
    have h2 := h3 u
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
    handshake, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hk] at hsum
  omega

private theorem leaves_card {k n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
    (hinj : Function.Injective a) (hleaf : ∀ u, mkDeg G u = 1 ↔ ∃ i, a i = u) :
    (Finset.univ.filter (fun v => mkDeg G v = 1)).card = k := by
  have h : Finset.univ.filter (fun v => mkDeg G v = 1) = Finset.univ.image a := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact hleaf u
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem lower_main (k n : ℕ) (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (a : Fin k → Fin n) (b : Fin n × Fin n → ℕ) (q : ℕ) (hq : 0 < q)
    (htf : ∀ i j z, H.Adj i j → H.Adj j z → ¬ H.Adj z i)
    (hn : 3 ≤ n) (hconn : G.Connected) (hinj : Function.Injective a)
    (hleaf : ∀ u, mkDeg G u = 1 ↔ ∃ i, a i = u)
    (hacc : ∀ S : Finset (Fin k), S.card ≤ 2 →
      ((∃ x, okPred G a b q (fun i => if i ∈ S then q else 0) x) ↔
        ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j)) :
    (mkEdges H).card + (compSet H).card - k ≤ (mkEdges G).card + 1 - n ∧
    ((∀ v, mkDeg G v ≤ 3) →
      k + 2 * ((mkEdges H).card + (compSet H).card - k) - 2 ≤
        (Finset.univ.filter (fun v => mkDeg G v = 3)).card) := by
  obtain ⟨J, B, hB1, hB2, hB3, hB4, hB5⟩ := main_proof k H q n G a b hq hconn hinj hacc
  have hB4' : ∀ i j, H.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v := by
    intro i j hij
    obtain ⟨p, hnd, hh, hl, hc, hv⟩ := hB5 i j hij
    exact (hB4 i j (tf_adj H J htf i j hij p hnd hh hl hc hv)).2
  have hrank := minor_rank H G a (by omega) hconn B hB1 hB2 hB3 hB4'
  have hEn := conn_edges G (by omega) hconn
  refine ⟨by omega, fun h3 => ?_⟩
  have hk := leaves_card G a hinj hleaf
  have hd := deg3_count G k hn hconn hk h3
  omega

end LowerNew

section Bridge

private theorem upper_final (k : ℕ) (hk : 2 ≤ k) (H : SimpleGraph (Fin k)) (qq : ℕ) (hqq : 2 ≤ qq) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → ℕ),
      (3 ≤ m ∧ J.Connected ∧ Function.Injective d ∧ ∀ u, mkDeg J u = 1 ↔ ∃ i, d i = u) ∧
      (∀ v, mkDeg J v ≤ 3) ∧ (∀ e ∈ mkEdges J, c e = 0 ∨ c e = qq - 1 ∨ c e = qq) ∧
      ((mkEdges J).card + 1 - m = (mkEdges H).card + (compSet H).card - k) ∧
      ((Finset.univ.filter (fun v => mkDeg J v = 3)).card =
        k + 2 * ((mkEdges H).card + (compSet H).card - k) - 2) ∧
      ∀ S : Finset (Fin k),
        (∃ x, okPred J d c qq (fun i => if i ∈ S then qq else 0) x) ↔
          ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j := by
  obtain ⟨m, J, d, c, h1, h2, h3, h4, h5⟩ := upper_q k hk H qq hqq
  have e1 : (Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))).card = k := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hf : (mkEdges H).filter (fun e => ({e.1} : Finset (Fin k)) ≠ {e.2}) = mkEdges H :=
    Finset.filter_true_of_mem
      (fun e he h => (mem_mkEdges.mp he).1.ne (Finset.singleton_injective h))
  have e2 : (((mkEdges H).filter (fun e => ({e.1} : Finset (Fin k)) ≠ {e.2})).image
      (fun e => ({{e.1}, {e.2}} : Finset (Finset (Fin k))))).card = (mkEdges H).card := by
    rw [hf]
    apply Finset.card_image_of_injOn
    intro e he e' he' heq
    have hlt := (mem_mkEdges.mp (Finset.mem_coe.mp he)).1
    have hlt' := (mem_mkEdges.mp (Finset.mem_coe.mp he')).1
    dsimp only at heq
    have g1 : ({e.1} : Finset (Fin k)) ∈ ({{e'.1}, {e'.2}} : Finset (Finset (Fin k))) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have g2 : ({e.2} : Finset (Fin k)) ∈ ({{e'.1}, {e'.2}} : Finset (Finset (Fin k))) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at g1 g2
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
    · exact absurd (g1.trans g2.symm) hlt.ne
    · exact Prod.ext g1 g2
    · rw [g1, g2] at hlt; exact absurd hlt (lt_asymm hlt')
    · exact absurd (g1.trans g2.symm) hlt.ne
  have e3 : (Finset.univ.image
      (fun i : Fin k => Finset.univ.filter (fun v => H.Reachable i v))).card =
      (compSet H).card := rfl
  have hr : (mkEdges J).card + 1 - m = (mkEdges H).card + (compSet H).card - k :=
    h4.trans (congrArg₂ (· - ·) (congrArg₂ (· + ·) e2 e3) e1)
  have hm := h1.1
  have hd := deg3_count J k h1.1 h1.2.1 (leaves_card J d h1.2.2.1 h1.2.2.2) h2
  have hEn := conn_edges J (by omega) h1.2.1
  exact ⟨m, J, d, c, h1, h2, h3, hr, by omega, h5⟩

private theorem edges_c {n : ℕ} (G : SimpleGraph (Fin n))
    (d : DecidablePred (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2)) :
    @Finset.filter _ (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2) d Finset.univ =
      mkEdges G := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mkEdges]

private theorem deg_c {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (d : DecidablePred (fun v => G.Adj u v)) :
    (@Finset.filter _ (fun v => G.Adj u v) d Finset.univ).card = mkDeg G u := by
  unfold mkDeg
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem comp_c {k : ℕ} (H : SimpleGraph (Fin k)) (dq : DecidableEq (Finset (Fin k)))
    (d : ∀ i : Fin k, DecidablePred (fun t => H.Reachable i t)) :
    (@Finset.image _ _ dq
      (fun i : Fin k => @Finset.filter _ (fun t => H.Reachable i t) (d i) Finset.univ)
      Finset.univ).card = (compSet H).card := by
  have h : @Finset.image _ _ dq
      (fun i : Fin k => @Finset.filter _ (fun t => H.Reachable i t) (d i) Finset.univ)
      Finset.univ = compSet H := by
    ext D
    simp only [compSet, compOf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  rw [h]

private theorem deg3_c {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℕ) (hf : ∀ u, f u = mkDeg G u)
    (d : DecidablePred (fun v => f v = 3)) :
    (@Finset.filter _ (fun v => f v = 3) d Finset.univ).card =
      (Finset.univ.filter (fun v => mkDeg G v = 3)).card := by
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf]

private theorem ok_c {k n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
    (b : Fin n × Fin n → ℕ) (q : ℕ) (S : Finset (Fin k))
    (d : ∀ i : Fin k, Decidable (i ∈ S)) :
    (∃ x : Fin n → Fin n → ℕ,
      (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u ∧
        x u v + x v u ≤ q + b (min u v, max u v)) ∧
      (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i j, G.Adj (a i) j → x (a i) j = @ite ℕ (i ∈ S) (d i) q 0) ↔
    ∃ x, okPred G a b q (fun i => @ite ℕ (i ∈ S) (Finset.decidableMem i S) q 0) x := by
  have hd : d = fun i => Finset.decidableMem i S := funext fun i => Subsingleton.elim _ _
  subst hd
  exact Iff.rfl

end Bridge

end PEqualNP.Outside.L_lib_2142

theorem PEqualNP.Outside.L_lib_2142 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∀ (H : SimpleGraph (Fin k)) (q : Nat), 2 ≤ k → 2 ≤ q →
    (∀ i j z, H.Adj i j → H.Adj j z → ¬ H.Adj z i) →
    let comp := fun i : Fin k => Finset.univ.filter (fun t => H.Reachable i t)
    let r := (edges H).card + (Finset.univ.image comp).card - k
    let t := k + 2*r - 2
    (∀ (n : Nat) (G : SimpleGraph (Fin n)) (ports : Fin k → Fin n) (b : Fin n × Fin n → Nat),
      valid G ports → (∀ S : Finset (Fin k), S.card ≤ 2 → (accepts G ports b q S ↔ independent H S)) →
      r ≤ (edges G).card + 1 - n ∧
        ((∀ v, degree G v ≤ 3) → t ≤ (Finset.univ.filter (fun v => degree G v = 3)).card)) ∧
    ∃ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
      valid J d ∧ (∀ v, degree J v ≤ 3) ∧ (∀ e ∈ edges J, c e = 0 ∨ c e = q-1 ∨ c e = q) ∧
      (edges J).card + 1 - m = r ∧ (Finset.univ.filter (fun v => degree J v = 3)).card = t ∧
      ∀ S, accepts J d c q S ↔ independent H S) := by
  intro k edges degree valid ok independent accepts H q hk hq htf comp r t
  have hE : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      edges G = PEqualNP.Outside.L_lib_2142.mkEdges G :=
    fun G => PEqualNP.Outside.L_lib_2142.edges_c G _
  have hD : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n),
      degree G u = PEqualNP.Outside.L_lib_2142.mkDeg G u :=
    fun G u => PEqualNP.Outside.L_lib_2142.deg_c G u _
  have hC : (@Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) comp
      Finset.univ).card = (PEqualNP.Outside.L_lib_2142.compSet H).card :=
    PEqualNP.Outside.L_lib_2142.comp_c H _ _
  have hA : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
      (b : Fin n × Fin n → ℕ) (S : Finset (Fin k)),
      accepts G a b q S ↔ ∃ x, PEqualNP.Outside.L_lib_2142.okPred G a b q
        (fun i => if i ∈ S then q else 0) x :=
    fun G a b S => PEqualNP.Outside.L_lib_2142.ok_c G a b q S _
  have hr : r = (PEqualNP.Outside.L_lib_2142.mkEdges H).card +
      (PEqualNP.Outside.L_lib_2142.compSet H).card - k := by
    have h0 : r = (edges H).card + (@Finset.image _ _
        (fun a b => Classical.propDecidable (a = b)) comp Finset.univ).card - k := rfl
    rw [h0, hE, hC]
  constructor
  · intro n G ports b hval hacc
    have key := PEqualNP.Outside.L_lib_2142.lower_main k n H G ports b q (by omega) htf
      hval.1 hval.2.1 hval.2.2.1
      (fun u => by rw [← hD]; exact hval.2.2.2 u)
      (fun S hS => (hA G ports b S).symm.trans (hacc S hS))
    rw [← hr] at key
    refine ⟨?_, fun h3 => ?_⟩
    · rw [hE]; exact key.1
    · have h := key.2 (fun v => by rw [← hD]; exact h3 v)
      exact h.trans (le_of_eq
        (PEqualNP.Outside.L_lib_2142.deg3_c G (degree G) (fun u => hD G u) _).symm)
  · obtain ⟨m, J, d, c, h1, h2, h3, h4, h5, h6⟩ :=
      PEqualNP.Outside.L_lib_2142.upper_final k hk H q hq
    rw [← hr] at h4 h5
    refine ⟨m, J, d, c, ⟨h1.1, h1.2.1, h1.2.2.1, fun u => by rw [hD]; exact h1.2.2.2 u⟩,
      fun v => by rw [hD]; exact h2 v, fun e he => h3 e (by rw [← hE]; exact he),
      by rw [hE]; exact h4, ?_, fun S => (hA J d c S).trans (h6 S)⟩
    exact (PEqualNP.Outside.L_lib_2142.deg3_c J (degree J) (fun u => hD J u) _).trans h5
