import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61299

abbrev Cell := Fin 5 × Fin 5
abbrev Gt := Set Cell × Set Cell × Bool

def out (g : Gt) : Set Cell := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def nx (A : Set (Set Cell)) (g : Gt) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = out g}

def Up (L : List (Set Cell)) (x y : Cell) : Prop := ∀ u ∈ L, x ∈ u → y ∈ u

theorem out_up (g : Gt) (x y : Cell) (h1 : x ∈ g.1 → y ∈ g.1) (h2 : x ∈ g.2.1 → y ∈ g.2.1) :
    x ∈ out g → y ∈ out g := by
  unfold out
  split
  · exact fun h => ⟨h1 h.1, h2 h.2⟩
  · rintro (h | h)
    · exact Or.inl (h1 h)
    · exact Or.inr (h2 h)

theorem back (gs : List Gt) : ∀ (A : Set (Set Cell)) (L : List (Set Cell)),
    (∀ u ∈ L, u ∈ gs.foldl nx A) →
    ∃ K : List (Set Cell), K.length ≤ L.length + gs.length ∧ (∀ u ∈ K, u ∈ A) ∧
      ∀ x y, Up K x y → Up L x y := by
  classical
  induction gs with
  | nil => intro A L h; exact ⟨L, by simp, h, fun _ _ h => h⟩
  | cons g gs ih =>
    intro A L h
    obtain ⟨K, hlen, hK, hup⟩ := ih (nx A g) L h
    by_cases hall : ∀ u ∈ K, u ∈ A
    · exact ⟨K, by simp only [List.length_cons]; omega, hall, hup⟩
    · have key : ∀ u ∈ K, u ∉ A → g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = out g := by
        intro u hu hn
        rcases hK u hu with h' | h'
        · exact absurd h' hn
        · exact h'
      have ex : ∃ t ∈ K, t ∉ A := by
        by_contra hno
        exact hall (fun u hu => by_contra (fun hn => hno ⟨u, hu, hn⟩))
      obtain ⟨t, ht, htA⟩ := ex
      have hlt : (K.filter (fun u => decide (u ∈ A))).length < K.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨t, ht, by simpa using htA⟩
      obtain ⟨ha, hb, -⟩ := key t ht htA
      refine ⟨g.1 :: g.2.1 :: K.filter (fun u => decide (u ∈ A)), ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro u hu
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hu
        rcases hu with rfl | rfl | ⟨_, h⟩
        · exact ha
        · exact hb
        · exact h
      · intro x y hU
        apply hup
        intro u hu hx
        by_cases huA : u ∈ A
        · exact hU u (by simp [hu, huA]) hx
        · obtain ⟨-, -, rfl⟩ := key u hu huA
          exact out_up g x y (hU g.1 (by simp)) (hU g.2.1 (by simp)) hx

def srcs : Set (Set Cell) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def Mono (r : List (Set (Fin 5))) (i j : Fin 5) : Prop := ∀ a ∈ r, i ∈ a → j ∈ a

theorem split (K : List (Set Cell)) (hK : ∀ u ∈ K, u ∈ srcs) :
    ∃ r c : List (Set (Fin 5)), r.length + c.length = K.length ∧
      (∀ i j k, Mono r i j → Up K (i, k) (j, k)) ∧ (∀ i j k, Mono c i j → Up K (k, i) (k, j)) := by
  induction K with
  | nil => exact ⟨[], [], rfl, fun _ _ _ _ u hu => by simp at hu, fun _ _ _ _ u hu => by simp at hu⟩
  | cons u K ih =>
    obtain ⟨r, c, hl, hr, hc⟩ := ih (fun v hv => hK v (List.mem_cons_of_mem _ hv))
    rcases hK u List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨a :: r, c, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hm a List.mem_cons_self hx
        · exact hr i j k (fun b hb => hm b (List.mem_cons_of_mem _ hb)) v hv hx
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact hc i j k hm v hv hx
    · refine ⟨r, a :: c, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact hr i j k hm v hv hx
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hm a List.mem_cons_self hx
        · exact hc i j k (fun b hb => hm b (List.mem_cons_of_mem _ hb)) v hv hx

abbrev B3 := Bool × Bool × Bool

def lq (p q : B3) : Bool := (!p.1 || q.1) && (!p.2.1 || q.2.1) && (!p.2.2 || q.2.2)

theorem imp_of (x y : Bool) (h : (!x || y) = true) : x = true → y = true := by
  cases x <;> cases y <;> simp_all

def rq : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
def rpairs : List (Fin 5 × Fin 5) := [(0, 4), (1, 0), (1, 4), (2, 0), (2, 1), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)]

theorem rsep : ∀ p ∈ rpairs, ∃ k : Fin 5, Nat.testBit 31956065 (5 * (rq p.1).val + k.val) = true ∧ Nat.testBit 31956065 (5 * (rq p.2).val + k.val) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rcube : ∀ a0 a1 a2 a3 a4 : B3, ∃ p ∈ rpairs, lq (![a0, a1, a2, a3, a4] p.1) (![a0, a1, a2, a3, a4] p.2) = true := by
  decide +kernel

theorem rpinch (r : List (Set (Fin 5))) (hr : r.length ≤ 3) :
    ∃ p ∈ rpairs, Mono r (rq p.1) (rq p.2) := by
  classical
  let f : Fin 5 → Nat → Bool := fun i k => decide (rq i ∈ r.getD k ∅)
  let v : Fin 5 → B3 := fun i => (f i 0, f i 1, f i 2)
  obtain ⟨p, hp, h⟩ := rcube (v 0) (v 1) (v 2) (v 3) (v 4)
  have hv : ∀ i : Fin 5, ![v 0, v 1, v 2, v 3, v 4] i = v i := by intro i; fin_cases i <;> rfl
  rw [hv, hv] at h
  simp only [lq, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have key : ∀ k < 3, f p.1 k = true → f p.2 k = true := by
    intro k hk3
    interval_cases k
    · exact imp_of _ _ h0
    · exact imp_of _ _ h1
    · exact imp_of _ _ h2
  refine ⟨p, hp, ?_⟩
  intro a ha hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have := key k (by omega) (by simp [f, hk, hi])
  simpa [f, hk] using this

def cq : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
def cpairs : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 0), (3, 4), (4, 0)]

theorem csep : ∀ p ∈ cpairs, ∃ k : Fin 5, Nat.testBit 31956065 (5 * k.val + (cq p.1).val) = true ∧ Nat.testBit 31956065 (5 * k.val + (cq p.2).val) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ccube : ∀ a0 a1 a2 a3 a4 : B3, ∃ p ∈ cpairs, lq (![a0, a1, a2, a3, a4] p.1) (![a0, a1, a2, a3, a4] p.2) = true := by
  decide +kernel

theorem cpinch (r : List (Set (Fin 5))) (hr : r.length ≤ 3) :
    ∃ p ∈ cpairs, Mono r (cq p.1) (cq p.2) := by
  classical
  let f : Fin 5 → Nat → Bool := fun i k => decide (cq i ∈ r.getD k ∅)
  let v : Fin 5 → B3 := fun i => (f i 0, f i 1, f i 2)
  obtain ⟨p, hp, h⟩ := ccube (v 0) (v 1) (v 2) (v 3) (v 4)
  have hv : ∀ i : Fin 5, ![v 0, v 1, v 2, v 3, v 4] i = v i := by intro i; fin_cases i <;> rfl
  rw [hv, hv] at h
  simp only [lq, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have key : ∀ k < 3, f p.1 k = true → f p.2 k = true := by
    intro k hk3
    interval_cases k
    · exact imp_of _ _ h0
    · exact imp_of _ _ h1
    · exact imp_of _ _ h2
  refine ⟨p, hp, ?_⟩
  intro a ha hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have := key k (by omega) (by simp [f, hk, hi])
  simpa [f, hk] using this

def tgt : Set Cell := {p | Nat.testBit 31956065 (5 * p.1.val + p.2.val) = true}

theorem need (gs : List Gt) (hit : tgt ∈ gs.foldl nx srcs) : 7 ≤ gs.length := by
  obtain ⟨K, hK, hsrc, hup⟩ := back gs srcs [tgt] (by simpa using hit)
  obtain ⟨r, c, hl, hr, hc⟩ := split K hsrc
  simp only [List.length_singleton] at hK
  have rr : 4 ≤ r.length := by
    by_contra hlt
    obtain ⟨p, hp, hm⟩ := rpinch r (by omega)
    obtain ⟨k, h1, h2⟩ := rsep p hp
    have h3 := hup (rq p.1, k) (rq p.2, k) (hr _ _ k hm) tgt (by simp) h1
    exact Bool.false_ne_true (h2.symm.trans h3)
  have cc : 4 ≤ c.length := by
    by_contra hlt
    obtain ⟨p, hp, hm⟩ := cpinch c (by omega)
    obtain ⟨k, h1, h2⟩ := csep p hp
    have h3 := hup (k, cq p.1) (k, cq p.2) (hc _ _ k hm) tgt (by simp) h1
    exact Bool.false_ne_true (h2.symm.trans h3)
  omega

end PEqualNP.Outside.L_meta_61299

theorem PEqualNP.Outside.L_meta_61299 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31956065 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hle, hit⟩
  have hn := PEqualNP.Outside.L_meta_61299.need gs hit
  omega
