import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61461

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

def rq : Fin 4 → Fin 5 := ![0, 1, 3, 4]
def rpairs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

theorem rsep : ∀ p ∈ rpairs, ∃ k : Fin 5, Nat.testBit 30227649 (5 * (rq p.1).val + k.val) = true ∧ Nat.testBit 30227649 (5 * (rq p.2).val + k.val) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rcube : ∀ a0 a1 a2 a3 : B3, ∃ p ∈ rpairs, lq (![a0, a1, a2, a3] p.1) (![a0, a1, a2, a3] p.2) = true := by
  decide +kernel

theorem rpinch (r : List (Set (Fin 5))) (hr : r.length ≤ 3) :
    ∃ p ∈ rpairs, Mono r (rq p.1) (rq p.2) := by
  classical
  let f : Fin 4 → Nat → Bool := fun i k => decide (rq i ∈ r.getD k ∅)
  let v : Fin 4 → B3 := fun i => (f i 0, f i 1, f i 2)
  obtain ⟨p, hp, h⟩ := rcube (v 0) (v 1) (v 2) (v 3)
  have hv : ∀ i : Fin 4, ![v 0, v 1, v 2, v 3] i = v i := by intro i; fin_cases i <;> rfl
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

def cq : Fin 4 → Fin 5 := ![0, 1, 2, 3]
def cpairs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

theorem csep : ∀ p ∈ cpairs, ∃ k : Fin 5, Nat.testBit 30227649 (5 * k.val + (cq p.1).val) = true ∧ Nat.testBit 30227649 (5 * k.val + (cq p.2).val) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ccube : ∀ a0 a1 a2 a3 : B3, ∃ p ∈ cpairs, lq (![a0, a1, a2, a3] p.1) (![a0, a1, a2, a3] p.2) = true := by
  decide +kernel

theorem cpinch (r : List (Set (Fin 5))) (hr : r.length ≤ 3) :
    ∃ p ∈ cpairs, Mono r (cq p.1) (cq p.2) := by
  classical
  let f : Fin 4 → Nat → Bool := fun i k => decide (cq i ∈ r.getD k ∅)
  let v : Fin 4 → B3 := fun i => (f i 0, f i 1, f i 2)
  obtain ⟨p, hp, h⟩ := ccube (v 0) (v 1) (v 2) (v 3)
  have hv : ∀ i : Fin 4, ![v 0, v 1, v 2, v 3] i = v i := by intro i; fin_cases i <;> rfl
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


noncomputable def x0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xaaaaaaaaaaaaaaaa : Nat) 64) (0xaaaaaaaaaaaaaaaa : Nat)) 64) (0xaaaaaaaaaaaaaaaa : Nat)) 64) (0xaaaaaaaaaaaaaaaa : Nat))
noncomputable def y0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff0000ffff0000 : Nat) 64) (0xffff0000ffff0000 : Nat)) 64) (0xffff0000ffff0000 : Nat)) 64) (0xffff0000ffff0000 : Nat))
noncomputable def x1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xcccccccccccccccc : Nat) 64) (0xcccccccccccccccc : Nat)) 64) (0xcccccccccccccccc : Nat)) 64) (0xcccccccccccccccc : Nat))
noncomputable def y1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffff00000000 : Nat) 64) (0xffffffff00000000 : Nat)) 64) (0xffffffff00000000 : Nat)) 64) (0xffffffff00000000 : Nat))
noncomputable def x2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf0f0f0f0f0f0f0f0 : Nat) 64) (0xf0f0f0f0f0f0f0f0 : Nat)) 64) (0xf0f0f0f0f0f0f0f0 : Nat)) 64) (0xf0f0f0f0f0f0f0f0 : Nat))
noncomputable def y2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff : Nat) 64) (0x0 : Nat)) 64) (0xffffffffffffffff : Nat)) 64) (0x0 : Nat))
noncomputable def x3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xff00ff00ff00ff00 : Nat) 64) (0xff00ff00ff00ff00 : Nat)) 64) (0xff00ff00ff00ff00 : Nat)) 64) (0xff00ff00ff00ff00 : Nat))
noncomputable def y3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff : Nat) 64) (0xffffffffffffffff : Nat)) 64) (0x0 : Nat)) 64) (0x0 : Nat))
noncomputable def xv (k : Nat) : Nat := if k = 0 then x0 else if k = 1 then x1 else if k = 2 then x2 else x3
noncomputable def yv (k : Nat) : Nat := if k = 0 then y0 else if k = 1 then y1 else if k = 2 then y2 else y3

noncomputable def okb (r c : Nat) : Bool := (r == 1 && c == 0) || (r == 0 && c == 1) || (1 ≤ r && 1 ≤ c)

noncomputable def splits (r c : Nat) : List (Nat × Nat) :=
  ((List.range (r + 1)).flatMap (fun r1 => (List.range (c + 1)).map (fun c1 => (r1, c1)))).filter
    (fun p => okb p.1 p.2 && okb (r - p.1) (c - p.2) && (p.1 < r - p.1 || (p.1 == r - p.1 && p.2 ≤ c - p.2)))

noncomputable def allT : Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, r, c, xo, yo, k =>
    if r = 1 ∧ c = 0 then k (xv xo)
    else if r = 0 ∧ c = 1 then k (yv yo)
    else if 1 ≤ r ∧ 1 ≤ c then
      (splits r c).all (fun p => allT n p.1 p.2 xo yo (fun a =>
        allT n (r - p.1) (c - p.2) (xo + p.1) (yo + p.2) (fun b => k (Nat.land a b) && k (Nat.lor a b))))
    else true

noncomputable def frc (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

noncomputable def sel (b : Bool) (cm : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.xor 65535 cm) cm b

noncomputable def st (b : Bool) (c cm : Nat) (k : Nat → Bool) : Bool :=
  frc (Nat.land c (sel b cm)) (fun v => Bool.rec (motive := fun _ => Bool) (k v) false (Nat.beq v 0))

noncomputable def tq (t : Nat) (b0 b1 b2 b3 b4 : Bool) (nxt : Nat → Nat → Nat → Nat → Nat → Bool)
    (c0 c1 c2 c3 c4 : Nat) (q : Nat) : Bool :=
  frc (Nat.land (Nat.shiftRight t (16 * q)) 65535) (fun cm =>
    st b0 c0 cm (fun v0 => st b1 c1 cm (fun v1 => st b2 c2 cm (fun v2 =>
      st b3 c3 cm (fun v3 => st b4 c4 cm (fun v4 => nxt v0 v1 v2 v3 v4))))))

noncomputable def anyq (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun q ih => Bool.rec (motive := fun _ => Bool) ih true (f q)) n

noncomputable def lvl (t : Nat) (b0 b1 b2 b3 b4 : Bool) (nxt : Nat → Nat → Nat → Nat → Nat → Bool)
    (c0 c1 c2 c3 c4 : Nat) : Bool :=
  anyq (tq t b0 b1 b2 b3 b4 nxt c0 c1 c2 c3 c4) 16

noncomputable def tb (i j : Nat) : Bool := Nat.testBit 30227649 (5 * i + j)

noncomputable def fits (t : Nat) : Bool :=
  lvl t (tb 0 0) (tb 1 0) (tb 2 0) (tb 3 0) (tb 4 0)
    (lvl t (tb 0 1) (tb 1 1) (tb 2 1) (tb 3 1) (tb 4 1)
      (lvl t (tb 0 2) (tb 1 2) (tb 2 2) (tb 3 2) (tb 4 2)
        (lvl t (tb 0 3) (tb 1 3) (tb 2 3) (tb 3 3) (tb 4 3)
          (lvl t (tb 0 4) (tb 1 4) (tb 2 4) (tb 3 4) (tb 4 4) (fun _ _ _ _ _ => true)))))
    65535 65535 65535 65535 65535

noncomputable def KK (t : Nat) : Bool := !fits t

noncomputable def rootK (p : Nat × Nat) : Bool :=
  allT 7 p.1 p.2 0 0 (fun a => allT 7 (4 - p.1) (4 - p.2) p.1 p.2 (fun b => KK (Nat.land a b) && KK (Nat.lor a b)))

theorem s0 : rootK (0, 1) = true := by
  decide +kernel

theorem s1 : rootK (1, 0) = true := by
  decide +kernel

theorem s2 : rootK (1, 1) = true := by
  decide +kernel

theorem s3 : rootK (1, 2) = true := by
  decide +kernel

theorem s4 : rootK (1, 3) = true := by
  decide +kernel

theorem s5 : rootK (2, 1) = true := by
  decide +kernel

theorem s6 : rootK (2, 2) = true := by
  decide +kernel


inductive Tr where
  | lf : Set Cell → Tr
  | nd : Bool → Tr → Tr → Tr

def Tr.ev : Tr → Set Cell
  | .lf s => s
  | .nd b l r => if b then l.ev ∩ r.ev else l.ev ∪ r.ev

def Tr.lv : Tr → List (Set Cell)
  | .lf s => [s]
  | .nd _ l r => l.lv ++ r.lv

theorem tr_up (t : Tr) (x y : Cell) (h : Up t.lv x y) : x ∈ t.ev → y ∈ t.ev := by
  induction t with
  | lf s => exact h s (by simp [Tr.lv])
  | nd b l r ihl ihr =>
    have hl : Up l.lv x y := fun u hu => h u (by simp [Tr.lv, hu])
    have hr : Up r.lv x y := fun u hu => h u (by simp [Tr.lv, hu])
    intro hx
    cases b
    · simp only [Tr.ev, Bool.false_eq_true, if_false, Set.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (ihl hl hx)
      · exact Or.inr (ihr hr hx)
    · simp only [Tr.ev, if_true, Set.mem_inter_iff] at hx ⊢
      exact ⟨ihl hl hx.1, ihr hr hx.2⟩

noncomputable def inA (A : Set (Set Cell)) (u : Set Cell) : Bool := @decide (u ∈ A) (Classical.propDecidable _)

theorem inA_iff (A : Set (Set Cell)) (u : Set Cell) : inA A u = true ↔ u ∈ A := by
  simp [inA]

theorem fsplit (A : Set (Set Cell)) (l : List (Set Cell)) :
    (l.filter (inA A)).length + (l.filter (fun u => !inA A u)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : inA A a
    · simp [List.filter_cons, h]; omega
    · simp [List.filter_cons, h]; omega

theorem subst_tree (A : Set (Set Cell)) (g : Gt)
    (key : ∀ u, u ∈ nx A g → u ∉ A → g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = out g) :
    ∀ t : Tr, (∀ u ∈ t.lv, u ∈ nx A g) → ∃ t' : Tr, t'.ev = t.ev ∧ (∀ u ∈ t'.lv, u ∈ A) ∧
      t'.lv.length = t.lv.length + (t.lv.filter (fun u => !inA A u)).length := by
  intro t
  induction t with
  | lf s =>
    intro h
    by_cases hs : s ∈ A
    · have hi : inA A s = true := (inA_iff A s).mpr hs
      refine ⟨.lf s, rfl, ?_, ?_⟩
      · intro u hu
        simp only [Tr.lv, List.mem_singleton] at hu
        rw [hu]; exact hs
      · simp [Tr.lv, hi]
    · obtain ⟨ha, hb, hso⟩ := key s (h s (by simp [Tr.lv])) hs
      refine ⟨.nd g.2.2 (.lf g.1) (.lf g.2.1), ?_, ?_, ?_⟩
      · rw [hso]; rfl
      · intro u hu
        simp only [Tr.lv, List.singleton_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ha
        · exact hb
      · have hi : inA A s = false := by
          cases h' : inA A s
          · rfl
          · exact absurd ((inA_iff A s).mp h') hs
        simp [Tr.lv, hi]
  | nd b l r ihl ihr =>
    intro h
    obtain ⟨l', hl1, hl2, hl3⟩ := ihl (fun u hu => h u (by simp [Tr.lv, hu]))
    obtain ⟨r', hr1, hr2, hr3⟩ := ihr (fun u hu => h u (by simp [Tr.lv, hu]))
    refine ⟨.nd b l' r', ?_, ?_, ?_⟩
    · simp only [Tr.ev, hl1, hr1]
    · intro u hu
      simp only [Tr.lv, List.mem_append] at hu
      rcases hu with hu | hu
      · exact hl2 u hu
      · exact hr2 u hu
    · simp only [Tr.lv, List.length_append, List.filter_append, hl3, hr3]
      omega

theorem back2 (T : Set Cell) (gs : List Gt) : ∀ A : Set (Set Cell), T ∈ gs.foldl nx A →
    (∃ K : List (Set Cell), K.length ≤ gs.length ∧ (∀ u ∈ K, u ∈ A) ∧
      ∀ x y, Up K x y → x ∈ T → y ∈ T) ∨
    (∃ t : Tr, t.ev = T ∧ (∀ u ∈ t.lv, u ∈ A) ∧ t.lv.length ≤ gs.length + 1) := by
  classical
  induction gs with
  | nil =>
    intro A h
    refine Or.inr ⟨.lf T, rfl, ?_, by simp [Tr.lv]⟩
    intro u hu
    simp only [Tr.lv, List.mem_singleton] at hu
    rw [hu]; exact h
  | cons g gs ih =>
    intro A h
    have key : ∀ u, u ∈ nx A g → u ∉ A → g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = out g := by
      intro u hu hn
      rcases hu with h' | h'
      · exact absurd h' hn
      · exact h'
    rcases ih (nx A g) h with ⟨K, hlen, hK, hup⟩ | ⟨t, hev, hlv, hlen⟩
    · left
      by_cases hall : ∀ u ∈ K, u ∈ A
      · exact ⟨K, by simp only [List.length_cons]; omega, hall, hup⟩
      · have ex : ∃ w ∈ K, w ∉ A := by
          by_contra hno
          exact hall (fun u hu => by_contra (fun hn => hno ⟨u, hu, hn⟩))
        obtain ⟨w, hw, hwA⟩ := ex
        obtain ⟨ha, hb, -⟩ := key w (hK w hw) hwA
        have hlt : (K.filter (fun u => decide (u ∈ A))).length < K.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨w, hw, by simpa using hwA⟩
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
          · obtain ⟨-, -, rfl⟩ := key u (hK u hu) huA
            exact out_up g x y (hU g.1 (by simp)) (hU g.2.1 (by simp)) hx
    · by_cases hc : 2 ≤ (t.lv.filter (fun u => !inA A u)).length
      · left
        have hsp := fsplit A t.lv
        obtain ⟨w, hw⟩ : ∃ w, w ∈ t.lv.filter (fun u => !inA A u) := by
          rcases hq : t.lv.filter (fun u => !inA A u) with _ | ⟨w, _⟩
          · rw [hq] at hc; simp at hc
          · exact ⟨w, by simp⟩
        rw [List.mem_filter] at hw
        have hwA : w ∉ A := by
          intro hw2
          have := (inA_iff A w).mpr hw2
          rw [this] at hw
          exact absurd hw.2 (by simp)
        obtain ⟨ha, hb, -⟩ := key w (hlv w hw.1) hwA
        refine ⟨g.1 :: g.2.1 :: t.lv.filter (inA A), ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro u hu
          simp only [List.mem_cons, List.mem_filter] at hu
          rcases hu with rfl | rfl | ⟨_, h⟩
          · exact ha
          · exact hb
          · exact (inA_iff A u).mp h
        · intro x y hU hx
          rw [← hev] at hx ⊢
          refine tr_up t x y ?_ hx
          intro u hu hxu
          by_cases huA : u ∈ A
          · exact hU u (by simp [hu, (inA_iff A u).mpr huA]) hxu
          · obtain ⟨-, -, rfl⟩ := key u (hlv u hu) huA
            exact out_up g x y (hU g.1 (by simp)) (hU g.2.1 (by simp)) hxu
      · right
        obtain ⟨t', h1, h2, h3⟩ := subst_tree A g key t hlv
        refine ⟨t', h1.trans hev, h2, ?_⟩
        simp only [List.length_cons]
        omega

inductive Cd where
  | xl : (Fin 5 → Bool) → Cd
  | yl : (Fin 5 → Bool) → Cd
  | nd : Bool → Cd → Cd → Cd

def Cd.ev : Cd → Fin 5 → Fin 5 → Bool
  | .xl a, i, _ => a i
  | .yl b, _, j => b j
  | .nd o l r, i, j => if o then (l.ev i j && r.ev i j) else (l.ev i j || r.ev i j)

def Cd.xs : Cd → List (Fin 5 → Bool)
  | .xl a => [a]
  | .yl _ => []
  | .nd _ l r => l.xs ++ r.xs

def Cd.ys : Cd → List (Fin 5 → Bool)
  | .xl _ => []
  | .yl b => [b]
  | .nd _ l r => l.ys ++ r.ys

theorem conv : ∀ t : Tr, (∀ u ∈ t.lv, u ∈ srcs) →
    ∃ d : Cd, (∀ i j, (i, j) ∈ t.ev ↔ d.ev i j = true) ∧ d.xs.length + d.ys.length = t.lv.length := by
  classical
  intro t
  induction t with
  | lf s =>
    intro h
    rcases h s (by simp [Tr.lv]) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨.xl (fun i => decide (i ∈ a)), fun i j => by simp [Tr.ev, Cd.ev],
        by simp [Cd.xs, Cd.ys, Tr.lv]⟩
    · exact ⟨.yl (fun j => decide (j ∈ a)), fun i j => by simp [Tr.ev, Cd.ev],
        by simp [Cd.xs, Cd.ys, Tr.lv]⟩
  | nd b l r ihl ihr =>
    intro h
    obtain ⟨dl, hl1, hl2⟩ := ihl (fun u hu => h u (by simp [Tr.lv, hu]))
    obtain ⟨dr, hr1, hr2⟩ := ihr (fun u hu => h u (by simp [Tr.lv, hu]))
    refine ⟨.nd b dl dr, fun i j => ?_, ?_⟩
    · cases b
      · simp [Tr.ev, Cd.ev, hl1, hr1]
      · simp [Tr.ev, Cd.ev, hl1, hr1]
    · simp only [Cd.xs, Cd.ys, Tr.lv, List.length_append]
      omega

def MonoB (r : List (Fin 5 → Bool)) (i j : Fin 5) : Prop := ∀ a ∈ r, a i = true → a j = true

theorem cd_mr (d : Cd) (i i' k : Fin 5) (hm : MonoB d.xs i i') : d.ev i k = true → d.ev i' k = true := by
  induction d with
  | xl a => exact hm a (by simp [Cd.xs])
  | yl b => exact id
  | nd o l r ihl ihr =>
    have hl : MonoB l.xs i i' := fun a ha => hm a (by simp [Cd.xs, ha])
    have hr : MonoB r.xs i i' := fun a ha => hm a (by simp [Cd.xs, ha])
    intro h
    cases o
    · simp only [Cd.ev, Bool.false_eq_true, if_false, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihl hl h)
      · exact Or.inr (ihr hr h)
    · simp only [Cd.ev, if_true, Bool.and_eq_true] at h ⊢
      exact ⟨ihl hl h.1, ihr hr h.2⟩

theorem cd_mc (d : Cd) (j j' k : Fin 5) (hm : MonoB d.ys j j') : d.ev k j = true → d.ev k j' = true := by
  induction d with
  | xl a => exact id
  | yl b => exact hm b (by simp [Cd.ys])
  | nd o l r ihl ihr =>
    have hl : MonoB l.ys j j' := fun a ha => hm a (by simp [Cd.ys, ha])
    have hr : MonoB r.ys j j' := fun a ha => hm a (by simp [Cd.ys, ha])
    intro h
    cases o
    · simp only [Cd.ev, Bool.false_eq_true, if_false, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihl hl h)
      · exact Or.inr (ihr hr h)
    · simp only [Cd.ev, if_true, Bool.and_eq_true] at h ⊢
      exact ⟨ihl hl h.1, ihr hr h.2⟩

theorem noy (d : Cd) (h : d.ys = []) (i j j' : Fin 5) : d.ev i j = d.ev i j' := by
  induction d with
  | xl a => rfl
  | yl b => simp [Cd.ys] at h
  | nd o l r ihl ihr =>
    simp only [Cd.ys, List.append_eq_nil_iff] at h
    simp only [Cd.ev, ihl h.1, ihr h.2]

theorem nox (d : Cd) (h : d.xs = []) (i i' j : Fin 5) : d.ev i j = d.ev i' j := by
  induction d with
  | xl a => simp [Cd.xs] at h
  | yl b => rfl
  | nd o l r ihl ihr =>
    simp only [Cd.xs, List.append_eq_nil_iff] at h
    simp only [Cd.ev, ihl h.1, ihr h.2]

def cle (l r : Cd) : Bool :=
  decide (l.xs.length < r.xs.length) || (decide (l.xs.length = r.xs.length) && decide (l.ys.length ≤ r.ys.length))

def ord (o : Bool) (l r : Cd) : Cd := if cle l r = true then .nd o l r else .nd o r l

def Cd.pr : Cd → Cd
  | .xl a => .xl a
  | .yl b => .yl b
  | .nd o l r =>
    if l.pr.ys.length + r.pr.ys.length = 0 then .xl (fun i => (Cd.nd o l.pr r.pr).ev i 0)
    else if l.pr.xs.length + r.pr.xs.length = 0 then .yl (fun j => (Cd.nd o l.pr r.pr).ev 0 j)
    else ord o l.pr r.pr

theorem ord_ev (o : Bool) (l r : Cd) (i j : Fin 5) : (ord o l r).ev i j = (Cd.nd o l r).ev i j := by
  unfold ord
  split
  · rfl
  · cases o <;> simp [Cd.ev, Bool.and_comm, Bool.or_comm]

theorem ord_xs (o : Bool) (l r : Cd) : (ord o l r).xs.length = l.xs.length + r.xs.length := by
  unfold ord; split <;> simp [Cd.xs]; omega

theorem ord_ys (o : Bool) (l r : Cd) : (ord o l r).ys.length = l.ys.length + r.ys.length := by
  unfold ord; split <;> simp [Cd.ys]; omega

theorem pr_ev (d : Cd) (i j : Fin 5) : d.pr.ev i j = d.ev i j := by
  induction d generalizing i j with
  | xl a => rfl
  | yl b => rfl
  | nd o l r ihl ihr =>
    have e : ∀ i j, (Cd.nd o l.pr r.pr).ev i j = (Cd.nd o l r).ev i j := by
      intro i j; simp only [Cd.ev, ihl, ihr]
    simp only [Cd.pr]
    split
    · rename_i h
      have h0 : (Cd.nd o l.pr r.pr).ys = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [Cd.ys, List.length_append]; omega
      simp only [Cd.ev] at e ⊢
      rw [← e i j]
      exact (noy (Cd.nd o l.pr r.pr) h0 i 0 j)
    · split
      · rename_i _ h
        have h0 : (Cd.nd o l.pr r.pr).xs = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [Cd.xs, List.length_append]; omega
        simp only [Cd.ev] at e ⊢
        rw [← e i j]
        exact (nox (Cd.nd o l.pr r.pr) h0 0 i j)
      · rw [ord_ev]; exact e i j

theorem sz_pos (d : Cd) : 1 ≤ d.xs.length + d.ys.length := by
  induction d with
  | xl a => simp [Cd.xs, Cd.ys]
  | yl b => simp [Cd.xs, Cd.ys]
  | nd o l r ihl ihr => simp only [Cd.xs, Cd.ys, List.length_append]; omega

theorem pr_sz (d : Cd) : d.pr.xs.length + d.pr.ys.length ≤ d.xs.length + d.ys.length := by
  induction d with
  | xl a => simp [Cd.pr]
  | yl b => simp [Cd.pr]
  | nd o l r ihl ihr =>
    have hl := sz_pos l
    simp only [Cd.pr]
    split
    · simp only [Cd.xs, Cd.ys, List.length_append, List.length_singleton, List.length_nil]; omega
    · split
      · simp only [Cd.xs, Cd.ys, List.length_append, List.length_singleton, List.length_nil]; omega
      · rw [ord_xs, ord_ys]; simp only [Cd.xs, Cd.ys, List.length_append]; omega

def Gd : Cd → Prop
  | .xl _ => True
  | .yl _ => True
  | .nd _ l r => Gd l ∧ Gd r ∧ okb l.xs.length l.ys.length = true ∧ okb r.xs.length r.ys.length = true ∧
      1 ≤ l.xs.length + r.xs.length ∧ 1 ≤ l.ys.length + r.ys.length ∧ cle l r = true

theorem gd_okb (d : Cd) (h : Gd d) : okb d.xs.length d.ys.length = true := by
  cases d with
  | xl a => simp [Cd.xs, Cd.ys, okb]
  | yl b => simp [Cd.xs, Cd.ys, okb]
  | nd o l r =>
    obtain ⟨-, -, -, -, h1, h2, -⟩ := h
    simp only [Cd.xs, Cd.ys, List.length_append, okb]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

theorem ord_gd (o : Bool) (l r : Cd) (hl : Gd l) (hr : Gd r) (h1 : 1 ≤ l.xs.length + r.xs.length)
    (h2 : 1 ≤ l.ys.length + r.ys.length) : Gd (ord o l r) := by
  unfold ord
  split
  · rename_i hc
    exact ⟨hl, hr, gd_okb l hl, gd_okb r hr, h1, h2, hc⟩
  · rename_i hc
    refine ⟨hr, hl, gd_okb r hr, gd_okb l hl, by omega, by omega, ?_⟩
    simp only [cle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hc ⊢
    omega

theorem pr_gd (d : Cd) : Gd d.pr := by
  induction d with
  | xl a => trivial
  | yl b => trivial
  | nd o l r ihl ihr =>
    simp only [Cd.pr]
    split
    · trivial
    · split
      · trivial
      · apply ord_gd o _ _ ihl ihr <;> omega

theorem gd_app_l {α : Type} (l l' : List α) (d : α) : ∀ n, n < l.length → (l ++ l').getD n d = l.getD n d := by
  induction l with
  | nil => intro n h; simp at h
  | cons a l ih =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => exact ih n (by simp at h; omega)

theorem gd_app_r {α : Type} (l l' : List α) (d : α) (n : Nat) : (l ++ l').getD (l.length + n) d = l'.getD n d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, show l.length + 1 + n = (l.length + n) + 1 by omega]
    exact ih

theorem frc_eq (w : Nat) (k : Nat → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem b65535 : ∀ p < 16, Nat.testBit 65535 p = true := by decide

theorem xv_bit : ∀ k < 4, ∀ p < 16, ∀ q < 16, (xv k).testBit (16 * q + p) = p.testBit k := by
  decide +kernel

theorem yv_bit : ∀ k < 4, ∀ p < 16, ∀ q < 16, (yv k).testBit (16 * q + p) = q.testBit k := by
  decide +kernel

theorem anyq_of (f : Nat → Bool) : ∀ n q, q < n → f q = true → anyq f n = true := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq hf
    show Bool.rec (motive := fun _ => Bool) (anyq f n) true (f n) = true
    by_cases h : q = n
    · subst h; rw [hf]
    · have := ih q (by omega) hf
      cases f n
      · exact this
      · rfl

theorem st_of (b : Bool) (c cm : Nat) (k : Nat → Bool) (p : Nat) (hc : c.testBit p = true)
    (hs : (sel b cm).testBit p = true) (hk : ∀ v, v.testBit p = true → k v = true) : st b c cm k = true := by
  unfold st
  rw [frc_eq]
  have hv : (Nat.land c (sel b cm)).testBit p = true := by
    show (c &&& sel b cm).testBit p = true
    rw [Nat.testBit_land, hc, hs]; rfl
  cases h : Nat.beq (Nat.land c (sel b cm)) 0
  · exact hk _ hv
  · have h0 := Nat.eq_of_beq_eq_true h
    rw [h0] at hv
    simp at hv

theorem sel_of (b : Bool) (cm p : Nat) (hp : p < 16) (h : cm.testBit p = b) : (sel b cm).testBit p = true := by
  cases b
  · show (65535 ^^^ cm).testBit p = true
    rw [Nat.testBit_xor, b65535 p hp, h]; rfl
  · exact h

theorem cm_bit (t q p : Nat) (hp : p < 16) :
    (Nat.land (Nat.shiftRight t (16 * q)) 65535).testBit p = t.testBit (16 * q + p) := by
  show ((t >>> (16 * q)) &&& 65535).testBit p = t.testBit (16 * q + p)
  rw [Nat.testBit_land, b65535 p hp, Bool.and_true]
  exact Nat.testBit_shiftRight t

theorem lvl_of (t : Nat) (b0 b1 b2 b3 b4 : Bool) (nxt : Nat → Nat → Nat → Nat → Nat → Bool)
    (c0 c1 c2 c3 c4 q p0 p1 p2 p3 p4 : Nat) (hq : q < 16)
    (hp0 : p0 < 16) (hp1 : p1 < 16) (hp2 : p2 < 16) (hp3 : p3 < 16) (hp4 : p4 < 16)
    (hc0 : c0.testBit p0 = true) (hc1 : c1.testBit p1 = true) (hc2 : c2.testBit p2 = true)
    (hc3 : c3.testBit p3 = true) (hc4 : c4.testBit p4 = true)
    (hb0 : t.testBit (16 * q + p0) = b0) (hb1 : t.testBit (16 * q + p1) = b1)
    (hb2 : t.testBit (16 * q + p2) = b2) (hb3 : t.testBit (16 * q + p3) = b3)
    (hb4 : t.testBit (16 * q + p4) = b4)
    (hn : ∀ v0 v1 v2 v3 v4 : Nat, v0.testBit p0 = true → v1.testBit p1 = true → v2.testBit p2 = true →
      v3.testBit p3 = true → v4.testBit p4 = true → nxt v0 v1 v2 v3 v4 = true) :
    lvl t b0 b1 b2 b3 b4 nxt c0 c1 c2 c3 c4 = true := by
  unfold lvl
  apply anyq_of _ 16 q hq
  unfold tq
  rw [frc_eq]
  refine st_of _ _ _ _ p0 hc0 (sel_of _ _ _ hp0 ((cm_bit t q p0 hp0).trans hb0)) (fun v0 h0 => ?_)
  refine st_of _ _ _ _ p1 hc1 (sel_of _ _ _ hp1 ((cm_bit t q p1 hp1).trans hb1)) (fun v1 h1 => ?_)
  refine st_of _ _ _ _ p2 hc2 (sel_of _ _ _ hp2 ((cm_bit t q p2 hp2).trans hb2)) (fun v2 h2 => ?_)
  refine st_of _ _ _ _ p3 hc3 (sel_of _ _ _ hp3 ((cm_bit t q p3 hp3).trans hb3)) (fun v3 h3 => ?_)
  refine st_of _ _ _ _ p4 hc4 (sel_of _ _ _ hp4 ((cm_bit t q p4 hp4).trans hb4)) (fun v4 h4 => ?_)
  exact hn v0 v1 v2 v3 v4 h0 h1 h2 h3 h4

theorem fits_of (t : Nat) (φ ψ : Fin 5 → Nat) (hφ : ∀ i, φ i < 16) (hψ : ∀ j, ψ j < 16)
    (hT : ∀ i j : Fin 5, t.testBit (16 * ψ j + φ i) = tb i.val j.val) : fits t = true := by
  have f0 : ∀ i : Fin 5, Nat.testBit 65535 (φ i) = true := fun i => b65535 _ (hφ i)
  unfold fits
  refine lvl_of t _ _ _ _ _ _ _ _ _ _ _ (ψ 0) (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hψ 0) (hφ 0) (hφ 1) (hφ 2) (hφ 3) (hφ 4)
    (f0 0) (f0 1) (f0 2) (f0 3) (f0 4) (hT 0 0) (hT 1 0) (hT 2 0) (hT 3 0) (hT 4 0) ?_
  intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4
  refine lvl_of t _ _ _ _ _ _ _ _ _ _ _ (ψ 1) (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hψ 1) (hφ 0) (hφ 1) (hφ 2) (hφ 3) (hφ 4)
    h0 h1 h2 h3 h4 (hT 0 1) (hT 1 1) (hT 2 1) (hT 3 1) (hT 4 1) ?_
  intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4
  refine lvl_of t _ _ _ _ _ _ _ _ _ _ _ (ψ 2) (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hψ 2) (hφ 0) (hφ 1) (hφ 2) (hφ 3) (hφ 4)
    h0 h1 h2 h3 h4 (hT 0 2) (hT 1 2) (hT 2 2) (hT 3 2) (hT 4 2) ?_
  intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4
  refine lvl_of t _ _ _ _ _ _ _ _ _ _ _ (ψ 3) (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hψ 3) (hφ 0) (hφ 1) (hφ 2) (hφ 3) (hφ 4)
    h0 h1 h2 h3 h4 (hT 0 3) (hT 1 3) (hT 2 3) (hT 3 3) (hT 4 3) ?_
  intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4
  refine lvl_of t _ _ _ _ _ _ _ _ _ _ _ (ψ 4) (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hψ 4) (hφ 0) (hφ 1) (hφ 2) (hφ 3) (hφ 4)
    h0 h1 h2 h3 h4 (hT 0 4) (hT 1 4) (hT 2 4) (hT 3 4) (hT 4 4) ?_
  intro _ _ _ _ _ _ _ _ _ _
  rfl

theorem allT_x (n xo yo : Nat) (k : Nat → Bool) : allT (n + 1) 1 0 xo yo k = k (xv xo) := by
  simp [allT]

theorem allT_y (n xo yo : Nat) (k : Nat → Bool) : allT (n + 1) 0 1 xo yo k = k (yv yo) := by
  simp [allT]

theorem allT_nd (n r c xo yo : Nat) (k : Nat → Bool) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    allT (n + 1) r c xo yo k = (splits r c).all (fun p => allT n p.1 p.2 xo yo (fun a =>
        allT n (r - p.1) (c - p.2) (xo + p.1) (yo + p.2) (fun b => k (Nat.land a b) && k (Nat.lor a b)))) := by
  have h1 : ¬ (r = 1 ∧ c = 0) := by omega
  have h2 : ¬ (r = 0 ∧ c = 1) := by omega
  have h3 : 1 ≤ r ∧ 1 ≤ c := ⟨hr, hc⟩
  simp only [allT, if_neg h1, if_neg h2, if_pos h3]

theorem mem_splits (l r : Cd) (okl : okb l.xs.length l.ys.length = true)
    (okr : okb r.xs.length r.ys.length = true) (hc : cle l r = true) :
    (l.xs.length, l.ys.length) ∈ splits (l.xs.length + r.xs.length) (l.ys.length + r.ys.length) := by
  unfold splits
  rw [List.mem_filter]
  constructor
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨l.xs.length, by omega, l.ys.length, by omega, rfl, rfl⟩
  · simp only [Nat.add_sub_cancel_left, okl, okr, Bool.true_and]
    simp only [cle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega

theorem tab_of (φ ψ : Fin 5 → Nat) (hφ : ∀ i, φ i < 16) (hψ : ∀ j, ψ j < 16) :
    ∀ (d : Cd), Gd d → ∀ (n xo yo : Nat) (k : Nat → Bool),
    d.xs.length + d.ys.length ≤ n → xo + d.xs.length ≤ 4 → yo + d.ys.length ≤ 4 →
    (∀ m, m < d.xs.length → ∀ i, (d.xs.getD m (fun _ => false)) i = (φ i).testBit (xo + m)) →
    (∀ m, m < d.ys.length → ∀ j, (d.ys.getD m (fun _ => false)) j = (ψ j).testBit (yo + m)) →
    allT n d.xs.length d.ys.length xo yo k = true →
    ∃ t, k t = true ∧ ∀ i j, d.ev i j = t.testBit (16 * ψ j + φ i) := by
  intro d
  induction d with
  | xl a =>
    intro _ n xo yo k hn hxo _ hx _ hk
    simp only [Cd.xs, Cd.ys, List.length_singleton, List.length_nil] at hn hxo hk
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [allT_x] at hk
    refine ⟨xv xo, hk, fun i j => ?_⟩
    rw [xv_bit xo (by omega) (φ i) (hφ i) (ψ j) (hψ j)]
    have := hx 0 (by simp [Cd.xs]) i
    simp only [Cd.xs, List.getD_cons_zero, Nat.add_zero] at this
    simpa [Cd.ev] using this
  | yl b =>
    intro _ n xo yo k hn _ hyo _ hy hk
    simp only [Cd.xs, Cd.ys, List.length_singleton, List.length_nil] at hn hyo hk
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [allT_y] at hk
    refine ⟨yv yo, hk, fun i j => ?_⟩
    rw [yv_bit yo (by omega) (φ i) (hφ i) (ψ j) (hψ j)]
    have := hy 0 (by simp [Cd.ys]) j
    simp only [Cd.ys, List.getD_cons_zero, Nat.add_zero] at this
    simpa [Cd.ev] using this
  | nd o l r ihl ihr =>
    intro hg n xo yo k hn hxo hyo hx hy hk
    obtain ⟨gl, gr, okl, okr, h1, h2, hcle⟩ := hg
    have sl := sz_pos l
    have sr := sz_pos r
    simp only [Cd.xs, Cd.ys, List.length_append] at hn hxo hyo hk
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [allT_nd n' _ _ xo yo k h1 h2, List.all_eq_true] at hk
    have hp := hk _ (mem_splits l r okl okr hcle)
    simp only [Nat.add_sub_cancel_left] at hp
    have hxl : ∀ m, m < l.xs.length → ∀ i, (l.xs.getD m (fun _ => false)) i = (φ i).testBit (xo + m) := by
      intro m hm i
      have := hx m (by simp [Cd.xs]; omega) i
      rw [Cd.xs, gd_app_l _ _ _ m hm] at this
      exact this
    have hyl : ∀ m, m < l.ys.length → ∀ j, (l.ys.getD m (fun _ => false)) j = (ψ j).testBit (yo + m) := by
      intro m hm j
      have := hy m (by simp [Cd.ys]; omega) j
      rw [Cd.ys, gd_app_l _ _ _ m hm] at this
      exact this
    have hxr : ∀ m, m < r.xs.length → ∀ i, (r.xs.getD m (fun _ => false)) i = (φ i).testBit (xo + l.xs.length + m) := by
      intro m hm i
      have := hx (l.xs.length + m) (by simp [Cd.xs]; omega) i
      rw [show xo + (l.xs.length + m) = xo + l.xs.length + m by omega, Cd.xs, gd_app_r] at this
      exact this
    have hyr : ∀ m, m < r.ys.length → ∀ j, (r.ys.getD m (fun _ => false)) j = (ψ j).testBit (yo + l.ys.length + m) := by
      intro m hm j
      have := hy (l.ys.length + m) (by simp [Cd.ys]; omega) j
      rw [show yo + (l.ys.length + m) = yo + l.ys.length + m by omega, Cd.ys, gd_app_r] at this
      exact this
    obtain ⟨a, ha, hla⟩ := ihl gl n' xo yo _ (by omega) (by omega) (by omega) hxl hyl hp
    obtain ⟨b, hb, hrb⟩ := ihr gr n' (xo + l.xs.length) (yo + l.ys.length) _ (by omega) (by omega)
      (by omega) hxr hyr ha
    rw [Bool.and_eq_true] at hb
    refine ⟨if o then Nat.land a b else Nat.lor a b, ?_, ?_⟩
    · cases o
      · exact hb.2
      · exact hb.1
    · intro i j
      cases o
      · simp [Cd.ev, hla, hrb, Nat.testBit_lor]
      · simp [Cd.ev, hla, hrb, Nat.testBit_land]

def pat (l : List (Fin 5 → Bool)) (i : Fin 5) : Nat :=
  (l.getD 0 (fun _ => false) i).toNat + 2 * (l.getD 1 (fun _ => false) i).toNat +
    4 * (l.getD 2 (fun _ => false) i).toNat + 8 * (l.getD 3 (fun _ => false) i).toNat

theorem pat4 : ∀ b0 b1 b2 b3 : Bool, b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat < 16 ∧
    (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat).testBit 0 = b0 ∧
    (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat).testBit 1 = b1 ∧
    (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat).testBit 2 = b2 ∧
    (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat).testBit 3 = b3 := by
  decide

theorem pat_lt (l : List (Fin 5 → Bool)) (i : Fin 5) : pat l i < 16 := (pat4 _ _ _ _).1

theorem pat_bit (l : List (Fin 5 → Bool)) (i : Fin 5) (m : Nat) (hm : m < 4) :
    (pat l i).testBit m = l.getD m (fun _ => false) i := by
  obtain ⟨_, e0, e1, e2, e3⟩ := pat4 (l.getD 0 (fun _ => false) i) (l.getD 1 (fun _ => false) i)
    (l.getD 2 (fun _ => false) i) (l.getD 3 (fun _ => false) i)
  unfold pat
  interval_cases m
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem dim_r (d : Cd) (hT : ∀ i j : Fin 5, d.ev i j = tb i.val j.val) : 4 ≤ d.xs.length := by
  by_contra hlt
  obtain ⟨p, hp, hm⟩ := rpinch (d.xs.map (fun a => {i | a i = true})) (by simp; omega)
  obtain ⟨k, h1, h2⟩ := rsep p hp
  have hmb : MonoB d.xs (rq p.1) (rq p.2) := by
    intro a ha hi
    have := hm {i | a i = true} (List.mem_map.mpr ⟨a, ha, rfl⟩) hi
    simpa using this
  have h3 := cd_mr d _ _ k hmb (by rw [hT]; exact h1)
  rw [hT] at h3
  unfold tb at h3
  rw [h2] at h3
  exact Bool.false_ne_true h3

theorem dim_c (d : Cd) (hT : ∀ i j : Fin 5, d.ev i j = tb i.val j.val) : 4 ≤ d.ys.length := by
  by_contra hlt
  obtain ⟨p, hp, hm⟩ := cpinch (d.ys.map (fun a => {i | a i = true})) (by simp; omega)
  obtain ⟨k, h1, h2⟩ := csep p hp
  have hmb : MonoB d.ys (cq p.1) (cq p.2) := by
    intro a ha hi
    have := hm {i | a i = true} (List.mem_map.mpr ⟨a, ha, rfl⟩) hi
    simpa using this
  have h3 := cd_mc d _ _ k hmb (by rw [hT]; exact h1)
  rw [hT] at h3
  unfold tb at h3
  rw [h2] at h3
  exact Bool.false_ne_true h3

theorem nofit : allT 8 4 4 0 0 KK = true := by
  rw [show (8 : Nat) = 7 + 1 from rfl, allT_nd 7 4 4 0 0 KK (by norm_num) (by norm_num)]
  have hs : splits 4 4 = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2)] := by decide +kernel
  rw [hs]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨s0, s1, s2, s3, s4, s5, s6⟩

def tgt : Set Cell := {p | Nat.testBit 30227649 (5 * p.1.val + p.2.val) = true}

theorem final (gs : List Gt) (hle : gs.length ≤ 7) (hit : tgt ∈ gs.foldl nx srcs) : False := by
  rcases back2 tgt gs srcs hit with ⟨K, hK, hsrc, hup⟩ | ⟨t, hev, hlv, hlen⟩
  · obtain ⟨r, c, hl, hr, hc⟩ := split K hsrc
    by_cases hrr : r.length ≤ 3
    · obtain ⟨p, hp, hm⟩ := rpinch r hrr
      obtain ⟨k, h1, h2⟩ := rsep p hp
      have h3 := hup (rq p.1, k) (rq p.2, k) (hr _ _ k hm) h1
      exact Bool.false_ne_true (h2.symm.trans h3)
    · obtain ⟨p, hp, hm⟩ := cpinch c (by omega)
      obtain ⟨k, h1, h2⟩ := csep p hp
      have h3 := hup (k, cq p.1) (k, cq p.2) (hc _ _ k hm) h1
      exact Bool.false_ne_true (h2.symm.trans h3)
  · obtain ⟨d, hd, hsz⟩ := conv t hlv
    have hT : ∀ i j : Fin 5, d.pr.ev i j = tb i.val j.val := by
      intro i j
      rw [pr_ev]
      have := hd i j
      rw [hev] at this
      unfold tb
      cases h : d.ev i j
      · cases h' : Nat.testBit 30227649 (5 * i.val + j.val)
        · rfl
        · have h2 := this.mp h'
          rw [h] at h2
          exact absurd h2 (by simp)
      · exact ((this.mpr h : Nat.testBit 30227649 (5 * i.val + j.val) = true)).symm
    have hs2 := pr_sz d
    have hr4 := dim_r d.pr hT
    have hc4 := dim_c d.pr hT
    have ex : d.pr.xs.length = 4 := by omega
    have ey : d.pr.ys.length = 4 := by omega
    have hk : allT 8 d.pr.xs.length d.pr.ys.length 0 0 KK = true := by rw [ex, ey]; exact nofit
    obtain ⟨tt, htt, hmatch⟩ := tab_of (pat d.pr.xs) (pat d.pr.ys) (pat_lt _) (pat_lt _) d.pr (pr_gd d)
      8 0 0 KK (by omega) (by omega) (by omega)
      (fun m hm i => by rw [Nat.zero_add, pat_bit _ _ _ (by omega)])
      (fun m hm j => by rw [Nat.zero_add, pat_bit _ _ _ (by omega)]) hk
    have hf := fits_of tt (pat d.pr.xs) (pat d.pr.ys) (pat_lt _) (pat_lt _)
      (fun i j => by rw [← hmatch i j, hT i j])
    unfold KK at htt
    rw [hf] at htt
    exact Bool.false_ne_true htt


end PEqualNP.Outside.L_meta_61461

theorem PEqualNP.Outside.L_meta_61461 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30227649 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hle, hit⟩
  exact PEqualNP.Outside.L_meta_61461.final gs hle hit
