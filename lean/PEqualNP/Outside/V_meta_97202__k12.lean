import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97202__k12_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x115f3f7f115f3f7f115f3f7f115f3f7f115f3f7f115f3f7f115f3f7f115f3f7f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1f5f1f5f3f7f3f7f1f5f1f5f3f7f3f7f1f5f1f5f3f7f3f7f1f5f1f5f3f7f3f7f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x555f5f5f555fffff555f5f5f555fffff555f5f5f555fffff555f5f5f555fffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x1f1f3f3f1f1f3f3f5f5f7f7f5f5f7f7f1f1f3f3f1f1f3f3f5f5f7f7f5f5f7f7f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0x333f3f3f333f3f3f33ff3fff33ff3fff333f3f3f333f3f3f33ff3fff33ff3fff
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0x111111113f3f3f3f5f5f5f5f7f7f7f7f111111113f3f3f3f5f5f5f5f7f7f7f7f
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0x333333333f3f3f3f3fff3fff3fff3fff333333333f3f3f3f3fff3fff3fff3fff
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0x555555555f5fffff5f5f5f5f5f5fffff555555555f5fffff5f5f5f5f5f5fffff
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x115f1f5f115f3f7f115f1f5f115f3f7f115f1f5f115f3f7f115f1f5f115f3f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x55555555555fffff555f5f5f555fffff55555555555fffff555f5f5f555fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x111f3f3f111f3f3f115f3f7f115f3f7f111f3f3f111f3f3f115f3f7f115f3f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x111111113f3f3f3f1f5f1f5f3f7f3f7f111111113f3f3f3f1f5f1f5f3f7f3f7f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x111111111f1f3f3f5f5f5f5f5f5f7f7f111111111f1f3f3f5f5f5f5f5f5f7f7f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x33333333333f3f3f33ff3fff33ff3fff33333333333f3f3f33ff3fff33ff3fff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x11111111111f3f3f115f1f5f115f3f7f11111111111f3f3f115f1f5f115f3f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (21, 5), (7, 6), (14, 6), (25, 9), (14, 10), (26, 10), (15, 11), (27, 11), (14, 12), (15, 13), (29, 13), (21, 17), (25, 17), (26, 18), (23, 19), (27, 19), (21, 20), (23, 22), (30, 22), (25, 24), (26, 24), (29, 28), (30, 28)]
def r1sG : List Nat := [7, 7, 21, 7, 14, 25, 14, 26, 15, 27, 14, 15, 29, 21, 25, 26, 23, 27, 21, 23, 30, 25, 26, 29, 30]
def r2sG : List Nat := [3, 5, 5, 6, 6, 9, 10, 10, 11, 11, 12, 13, 13, 17, 17, 18, 19, 19, 20, 22, 22, 24, 24, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557350781699]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaffff0000ff00ff00f0f0f0f0cccccccc55555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2346ac6885
  | 6, 0, 0 => 0x468d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x15ef65ffff2a4f96ff8674f57eb71fb75084d0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6f64fffe000f00ff067070783707b3fc84d8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (37, 5), (7, 6), (14, 6), (14, 10), (15, 11), (14, 12), (15, 13), (45, 13), (37, 33), (39, 35), (37, 36), (39, 38), (46, 38), (45, 41), (46, 42), (47, 43), (45, 44), (46, 44)]
def r1sG : List Nat := [7, 7, 37, 7, 14, 14, 15, 14, 15, 45, 37, 39, 37, 39, 46, 45, 46, 47, 45, 46]
def r2sG : List Nat := [3, 5, 5, 6, 6, 10, 11, 12, 13, 13, 33, 35, 36, 38, 38, 41, 42, 43, 44, 44]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe04fc3f0fffffb69fb6bf4f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c739e3687928f47
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_87 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_87 : Lower dom_87 roots_87 goal_87 6 :=
  lower_iso isoMv_87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_103 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_103 : Lower dom_103 roots_103 goal_103 7 :=
  lower_iso isoMv_103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_110 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_117 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (21, 5), (37, 5), (7, 6), (14, 6), (25, 9), (14, 10), (26, 10), (15, 11), (27, 11), (14, 12), (15, 13), (29, 13), (45, 13), (21, 17), (25, 17), (26, 18), (23, 19), (27, 19), (21, 20), (23, 22), (30, 22), (25, 24), (26, 24), (29, 28), (30, 28), (37, 33), (39, 35), (37, 36), (39, 38), (46, 38), (45, 41), (57, 41), (46, 42), (58, 42), (47, 43), (59, 43), (45, 44), (46, 44), (53, 49), (57, 49), (58, 50), (55, 51), (59, 51), (53, 52), (55, 54), (62, 54), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 7, 21, 37, 7, 14, 25, 14, 26, 15, 27, 14, 15, 29, 45, 21, 25, 26, 23, 27, 21, 23, 30, 25, 26, 29, 30, 37, 39, 37, 39, 46, 45, 57, 46, 58, 47, 59, 45, 46, 53, 57, 58, 55, 59, 53, 55, 62, 57, 58, 61, 62]
def r2sG : List Nat := [3, 5, 5, 5, 6, 6, 9, 10, 10, 11, 11, 12, 13, 13, 13, 17, 17, 18, 19, 19, 20, 22, 22, 24, 24, 28, 28, 33, 35, 36, 38, 38, 41, 41, 42, 42, 43, 43, 44, 44, 49, 49, 50, 51, 51, 52, 54, 54, 56, 56, 60, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 4
  | 6 => 24
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa1a3cad522059dba0f85d14e0683cc49
  | 6, 0 => 0xfdf4a2a0e4e004dee3963e6dce00b9e2bbc01f92b0b62913a8fc3611a59a5c9e90c0e8458b974f2d7efd0f3a764d3db560c081b754aaa4ce53ab05634ae5bac33cc117773818317e27b164f523a42b1a21f40ce02039fdd71ae554350ed48efb
  | 7, 0 => 0xf61649e1ba47a138b158ad0fb03b1c5fa42346309437159c8f8b65ae8302b3d63ef2c9303e51fe3b3ba45360242a74e0196926bf043aed2d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0f0f0f0f0f0f0f0ee00ee00ee00ee00fffff0f0fffff0f0ff00ff00ff00ff00f0f0f0f0f0f00000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0x3333333333333333ffffffff000000000f0f0f0f0f0f0f0f0000ffff0000ffffffffffff55555555eeeeeeeeeeeeccccaaaaaaaaaaaa8888ffffffffcccccccc
  | 0, 2 => 0xfafafafafafafafaa0a0a0a0a0a0a0a0000000000000ffff00ff00ff00ff00ffffffffffffff00005555555555555555ffffffffffffccccaaa0aaa0aaa0aaa0
  | 0, 3 => 0xffaaffaaffaaffaaffffaaaaffffaaaaff00cc00ff00cc00ffa0ffa0ffa0ffa0fff0fff0fff0fff0f000f000f000f000aaaaa0a0aaaaa0a0f0f0f0f0c0c0c0c0
  | 0, 4 => 0xeeeeeeeeeeeeeeeeffffff00ffffff00aa00aa00aa00aa00ffffccccffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1c318a01470c6049520718501440c20405
  | 6, 0, 0 => 0x20718101461c319804061c318204063870d7056638704035461c318101564c40c6040620318100c638604050c64c70c605264470c604063870c605063870c03cd6387185040638304034c62c70c60406
  | 6, 0, 1 => 0x3831803cc638774604062c70c605264c70c100d638770604063876da04063870c148d63870c60596
  | 7, 0, 0 => 0xe1c6040518e1c31a304073870c604051c038318100c63a21c318101ce1c318101673870d718101ce1c318102173a01c318101c03870c605263877c318101ce7870c604073870c604049c02070c60406
  | 8, 0, 0 => 0x3870c60406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2a07ffa544ce9d5fe74fabff96ff87cb7fe0ffffffffffffff96ff87cb7fe0ce9d5fe74e00cadcbcd56e1fb357b737abdf65f
  | 0, 1 => 0x523432a91e04cffffff80040083162a018b0540000d5f8005abbffffffd4249a8fffffffffffff57b737abdf65fffffffd6e5fbb
  | 0, 2 => 0xdfbf7fefdfeff469517a34f21f0000000001ab3069007834801ffffffffffe54ca848c854209a0fffffffffffff57b737abdf65f
  | 0, 3 => 0xffffffffffffffff7b7ffff75ff96be87cb3fe0ffffffffffffffffffffffffffc80d586407aa057b737abdf65fce9d5fc645abb
  | 0, 4 => 0xffffffffffffffffff87ffffe45127302897640fffbed7ffbff7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ff8000ce0c0e670783e0003f000077c0fffc0e7fff83ef00ff07807fc0ce0c0e67000000dc3cd06e07b101b33180df64f
  | 0, 1 => 0xf23c32f91f84effffff800000031f3f198f87c1000fff8007fffffffffff209b00df3fd86f87b101b33180d8601ffffff86e07b1
  | 0, 2 => 0xcfbf3fe7dfe7f000000000700e0000000007fff0ff00f87f803ffffffffff8000fe4cce7f209b0fffffffff87b1000330000764e
  | 0, 3 => 0xf1bff1f8dffcffff331ffff64ff003c07800780f00ff07807fcefe0ffe7f07ffec00c00600780001b00000df00ece0c0e0600030
  | 0, 4 => 0xdf3fd86ff7fffffff07ffffc00003300007640fff3cd7ff87b1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 24
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x1f49891f
  | 6, 0 => 0xbd15572dabd3209dab271925979421728e6a85208b02f4387a98c06569904ec96014a9d058bcfd23571cea8351f4736e4323f83b3d7b1e3a3c394efb3c153f9034bd92e3325683a630b17a1b2ad82ba31acafc521658ec56107ac0640eccb740
  | 7, 0 => 0xf9554771ee12c54dc708d5a6b40748eea5d0888e69904ec95d017f514e31041e46d9577144efaef6448b5842358f846f1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x9840000040000000000005c200000050802840000000001308000008000121009080384000004000200008000142000001
  | 7, 0 => 0x400000000000000000000000000000000000002000100000000000040002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 17, 25)] (by decide +kernel) (by decide +kernel) low_117

def isoMv_95 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_95 : Lower dom_95 roots_95 goal_95 9 :=
  lower_iso isoMv_95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def isoMv_111 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_111 : Lower dom_111 roots_111 goal_111 9 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def isoMv_119 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]
theorem low_119 : Lower dom_119 roots_119 goal_119 9 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def isoMv_126 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (21, 5), (37, 5), (7, 6), (14, 6), (70, 6), (25, 9), (14, 10), (26, 10), (15, 11), (27, 11), (14, 12), (15, 13), (29, 13), (45, 13), (21, 17), (25, 17), (26, 18), (23, 19), (27, 19), (21, 20), (23, 22), (30, 22), (86, 22), (25, 24), (26, 24), (29, 28), (30, 28), (37, 33), (97, 33), (98, 34), (39, 35), (99, 35), (37, 36), (39, 38), (46, 38), (102, 38), (45, 41), (57, 41), (105, 41), (46, 42), (58, 42), (106, 42), (47, 43), (59, 43), (107, 43), (45, 44), (46, 44), (53, 49), (57, 49), (113, 49), (58, 50), (114, 50), (55, 51), (59, 51), (115, 51), (53, 52), (55, 54), (62, 54), (118, 54), (57, 56), (58, 56), (61, 60), (62, 60), (97, 65), (70, 66), (98, 66), (71, 67), (99, 67), (70, 68), (71, 69), (85, 69), (101, 69), (89, 73), (105, 73), (78, 74), (90, 74), (106, 74), (79, 75), (91, 75), (107, 75), (78, 76), (79, 77), (93, 77), (109, 77), (85, 81), (89, 81), (113, 81), (86, 82), (90, 82), (114, 82), (87, 83), (91, 83), (115, 83), (85, 84), (86, 84), (89, 88), (90, 88), (93, 92), (94, 92), (97, 96), (98, 96), (101, 100), (102, 100), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (114, 112), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 7, 21, 37, 7, 14, 70, 25, 14, 26, 15, 27, 14, 15, 29, 45, 21, 25, 26, 23, 27, 21, 23, 30, 86, 25, 26, 29, 30, 37, 97, 98, 39, 99, 37, 39, 46, 102, 45, 57, 105, 46, 58, 106, 47, 59, 107, 45, 46, 53, 57, 113, 58, 114, 55, 59, 115, 53, 55, 62, 118, 57, 58, 61, 62, 97, 70, 98, 71, 99, 70, 71, 85, 101, 89, 105, 78, 90, 106, 79, 91, 107, 78, 79, 93, 109, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 89, 90, 93, 94, 97, 98, 101, 102, 105, 106, 109, 110, 113, 114, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [3, 5, 5, 5, 6, 6, 6, 9, 10, 10, 11, 11, 12, 13, 13, 13, 17, 17, 18, 19, 19, 20, 22, 22, 22, 24, 24, 28, 28, 33, 33, 34, 35, 35, 36, 38, 38, 38, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 49, 49, 49, 50, 50, 51, 51, 51, 52, 54, 54, 54, 56, 56, 60, 60, 65, 66, 66, 67, 67, 68, 69, 69, 69, 73, 73, 74, 74, 74, 75, 75, 75, 76, 77, 77, 77, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 88, 88, 92, 92, 96, 96, 100, 100, 104, 104, 108, 108, 112, 112, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffffffff
def pool6G : List Nat := [51881007449347]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 45
  | 7 => 639
  | 8 => 1046
  | 9 => 285
  | 10 => 16
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7c6bb76e25987a53
  | 6, 0 => 0xc5b84c3dc42b8e0dc001035db8593e64b1a81b05a65d06e09ce84a788b7316c98ab3b0c9897aadd67bbf0e8a7766c5c66f40b2376ddfda536d8bc81d687219a366e55b7361a11b245c212fce587410654e9b09ab413a41b53add70a338c36de42c0753bf2be1399a2ad61bbb2a57481d2882ed6116af01511397ed89127b6f2d0f45afa60d715fd00c08692906d22b7806ca445006484155061285380426ad3f0371be50026911f401d3e9c6018be55f009776d9
  | 7, 0 => 0x70d34ae06f2b13c06c1a4c806ad1b8d069217a3068296ec0678ccf9067617ac06475711063025d7061cefd0060ad7c905b1850005a88ce10524bfa105192bee04ef747a04e6e86a04dea8de04b8dfac0495ab130464e5f004645328045813860439d8180414e15403f84ea203e0564c03c684d6033c0e0102f0838a02de583002c18c3402b896370296e84b0292defd025758fa0246b29b0240f0390238f260022d096202266eef02250a4802212550020ba78102076f1701fce76d01ea157601e247a6019218d80164145d014a4519014766770106ddc200f8fbde00f2aa6a00cf5eb5009a5016006590fa004e7310003f76d500191f4100133e8e00108de8
  | 7, 1 => 0xfa59e720f4eb3680f1340b40eef58b40ee64f7e0eca679e0eb750d60e7cba150e60ccde0e43f38a0e0893790dedfb0a0da5aa500d4c3a940d055a430ce6c87a0ca002b90c7128950c5c20ae0c4960830c3136010c305a5e0c2bd6c40be83ace0bd3a58e0bd0f58f0b7acf2a0b46183b0b3e090a0af40c290adf1f010ad821750ad1e09d0ab9221e0a9d8ab40a9847b80a953f860a94a2160a8003200a47fd150a112f8909f5579a09d48a9809a9178a099a9088098954bf097358b10963bc3b0933a30c091c8ff908f72c5608f1ed690890f53c08873f0a0879a494085206a00844c575081bd2f6080234d807f410b507ab2eda075b0a0b07440b13071d98dc
  | 7, 2 => 0x19a372361945e9e71941ce5d19099a6618fd1b2618c6294d18bd8bd518a6e6bb18a3f34a187f30ae185216e417f3691517d4744a17c4581e17be076017afb09017ad0263173058b71728830417249d8c1710834516cb56b416b18aab1676c0c31654558815c29e3c15b8a55f15b6183f15234d0d1511de111503cb2214e9d91d14de5c7414acca06147501e314679ee513ec391f13eb1ef313c3b1ce13a304de138d7e2413606c5f131b8f0813026d8012f65be012f574e312cf98fc12aa840f12a945a412442f0711cf7fd4119a95d9116d64af115564f0114e68451139a5f211249bc110cd9aa510c3bdba1025601a10127d65100c2165100154ea0fc89075
  | 7, 3 => 0x23f5d19523f41423239a22152373e6c5231ceed722f5fd9722e99c2a2207f346219294de21830a36216dfb072131183a20fe7a9320b9faf5209e22a6203abd732001a77c1ff8ba6e1fe560891fc8ac481f8337991f704c911f5847b61f3600311ef82c0f1ef558ab1ee2af271ec4b8bb1eb8397b1e8bbf7d1e7d722d1e7171a81e68b9331e2776191d9f15da1d82b3c01d3fb6901ce8c9c71cdeffd41cd809461cb1b5ee1c9c059d1c8b3b971c8322ab1c791a461c5b8e121c56d5241c51f3d91c3d297c1c22781b1be51f061bb05bba1ba9d6651b76e73d1b7502471b46097b1b13de531a670aeb1a4689271a35a33b1a33a4eb1a1c6d1c1a0d8df319e9c8a7
  | 7, 4 => 0x31dd55e131c35caf315bd806314ffcd031387c8f30bcea1b30ad51682fef25e12f6f322c2f6af2082f633f292f2409da2ef2bcd52ecca7572e93880f2e5516082df7d7e62de5f1622d97f9c32d7283d52d46e0ab2d25b9232cbf9b8b2c8b5fb22c0753bf2b94de7b2b897fe82ae9c2792a7b92b02a4260a52a36ac4829bb486029689b0728d1583c2840abbd282ad30d2815fbcf27aa5087275d35db2737c2492704e4b827035a9726ae7222268b92f526605067262a08582607c2a325e4cfc825deaef6259f58ed259649a5254d36b02517739d251726d924c6ffb924c34a27247d0664247cebf02475c62a246ec6542456ec3f2422558d24159e7823fbb37b
  | 7, 5 => 0x3fced2d33f7599993f63bee73f3826683ef252733eb2fb733e94cbae3e467acd3e1da6093dc368b63da3b5ad3d1888583d0d0f033cc77f943ca08e573c6a8add3bee2c803bb67a763b71bd133b1323123ad3cc123ab1d6873a34616e39c698fb3991bc4939851c923907dde438ee7c8338e4a24038d4113138ca7733389f3c75389d27f0386287b437f1989f37928db23790dd543789176b377e7b04370e1365368245f93678b96235ffb9e935d9d6fb35c1d73c35bd8b9c35b52cd335239c4f34bac4ed346bc05c344ad0ef340c500c34083cfc33d6815233af20c6339b4b8233793a7432f9a12e328ed43132344ea3321b92e732018fe931f646f431df4b30
  | 7, 6 => 0x53e341235361fc605315ce7752de23725244694650f2d34b50a51c2350956775504e238250309818501d4bc5500150c74fa507b64f7600214f67f70d4f4fb2754eca0a724e62df724e33647f4e2374924d58848a4c290a274c06cf184b6ba5ba4b45c7014b0ab7354af0b8b44a8134554a8060074a35b99f49cae3cf48ef43ad47e8511d47c55967478aea5a4740deaa463e011e45ef7c8245e22bf245db0dc045da50f345c49ccf45c1ac8d45a5226d4527f56a4439813543dfa64b43dbbc9e43267a4742d5943c42b335f442771df2421a853c4211d02241fb5acd41d0ca3241655a024138577a40ec3e6440c821be405da8f84047db9840428f653fe94d88
  | 7, 7 => 0x6e17b0eb6dd0295b6dcb398c6da334986cf3e7d96c7588336bd75e8d6bd309ec6bc43f606b5b424a6a7c762168fc4e6968f7912e67f3c9dc679faaf96796693866dc3c3a66c4ae3e66b2793465c8685665977d336571a13d64b6cdd46466b75a6458354f63917cf062efbf1f625f5e8861cbf308610b621b60ec77a56082409b607eafc26022ecc25f8f6a405ea635955e8d99115ddc1afa5da459e45d38c1db5c61a86b5b9e187f5b2216705ac6d0375a6ce45f5a11bf5759c7e22459a157b859a1546b598c45635975b9ad59712375590e47e05801086957fb2ee857bc6f7556d4298756c441905690d3a95679d0515614dc44558459445500ec33545a7a66
  | 7, 8 => 0x929d94d09283489f91cec83891a85616907e80cf900edac38fab4f038f098f498ef7f5b28eb596d78e38d0678d4c808f8caa353e8c0c1d458ad0031487d3cd4886ef692b86b60b158612a8a985d1afab85b27d1384a8e145843e4db28324e19082af60f1818ec2128120dd6480f0e332801691567ed2a0cb7ec0693a7df8d90f7d9134e17d611ae37d3eed087cfc4a5f7c69b82a7b74575e7b38e2c37a7985077a493fa9792055d278dc887c785940817855e36a780e0ac677bc33d3778afe4f777194f6775c4dc67737321276775f2c7514e98d7504f17b73f6855872166dba71d572e17169041e709ed6f66fd6f4c36f9552416f4c4a386f0ae9546e21e0e0
  | 7, 9 => 0xf680959fe4cb9d88df14c84ed6cd2523d668ee2cd5530de5d543e1fbd53430d9d017d0d4cdb093dacacfc935c7cfa6d1c764e310c73f5ef3c4c1c0acc3435ffac2dfd697c0f0e62ac0082b6dc001035dbe74452dbb7bfa2bbb4a9728b8720e7ab7aee422b764446fb5266e6fb4cabdb1b4c7ab95b284ad8faf5bfe9caf238574ae7b8085ae74ff27acb94250ac103d0cab1fc994aa9eb724aa78855da9568216a94ec2f0a851b66aa6c8dad4a62d05baa60de37aa4e76e44a1258e86a1218fbaa0be6cae9ef6249b9bde07429bc0cb159b5983369a9ef43d99d8ccf999457553993a63059926505797f6545595140d6d93e6efd993cc7e8d93976116
  | 8, 0 => 0x547bf9c0537b252053350d304c0635404bcb8c0047956e30449746d043661530435a7ed0431094e03f6a3ba03e28af403b5535603aad4cd039c6667038164bb0372146c0361a3e2035d92250347b70103428b23032927940323f093031902ed030c788303050f3102dc89a502bd309902a59c1c02a2a010027925ad02729c97025bbd0002568cbd023009f601fcb17901f4609401e7195101e6f68c01e017f901d7c72701d5e8e401aae092019e1a4e0177f7380167c51f01516d57013c92600138ef80012102db00fb7c6200fa056f00f9212f00f377db00f0aa7a00ddf2a300ddacaa00a51e47008cde57008b95ba0077fe40006676f3006590fa0028d9b3
  | 8, 1 => 0x9ca4fe409b4ba4f099612180993a06b099062db098f8486098abd56097a0f92097613030965e7200950be82094fb51d094afb18093cb8bb093c8310093af6b709380fd40930f265092c451c09295a3209169e9608ee1e9e08ebaecd08cf885a08cbec6308c3bb3e08c2e2a90896de450829e5770800c97f07f5809107e939ee07e0926907dcfb6c07d9609507b2c9a207ab214507a9443d07a4b9b607a43e71079fc8e607718648073af61f0735fb680732408c06f871cf06e80a53069fcbed069217a30681cf7106642aaa06517279064d355e0642040b06182c4a060a760b060a6a3f05f60d8505d8e9a605bebc2205ab8df505856565056a421705572699
  | 8, 2 => 0xf86dd0f0f68df790f6707fe0f3bcac20ee969c00ee4ba390ee0730e0ed5b0fc0ebbf1ec0e991f1d0e6256b80e4986cb0e2a78f80e150fb00e0121850df7700b0df241750deb6a120dd270540dcb36fc0dab51630d82bce40d7648900d75b4520d2ca49d0cdc48880cbb5c920cba6e830caeb7bb0ca7f0250ca328a80ca232bd0c873a630c5ee0b10c38dc840c2ea1cd0c2bd6c40c1f48ff0c1a278b0c0cd89b0be888430ba0ec6e0b8f56290b8a50a60b8663100b25606c0b0fdbe20b03acfb0ac739b40aba6c650a9406040a7efb4e0a6e11d80a5670110a53b4da0a39349c0a38c10a0a35e04f0a2567f90a23dc700a21f2240a10275909d77ec909d68ccf
  | 8, 3 => 0x14b0c712149c0fbe14977fb214880ee2147b640e1476822214759c3514354051142f42ef1407855c1406e93613f6a8cf13b9c5ac13a2696813914da3138108e91371acc213626712134e95b213393620131e30fb131b8f081313e1d112ecfbb912d22cca12d2285312ac1ba7128be494124b448c12418619123fb68412373fbc1226779e1219ff061218129f1217d218120f5f4b11d84ff611d5ebdf11cce27f11ca997311acfad111811c6e11681b9911538b73113db027113351f8110fc3d010ffcc9c10b0efe110825809107b89f810778df210748591106eadd31034997b103117df102d81d90fe0d6590fd6ec0a0fc52a140fb21e420fa15c680f8f32d1
  | 8, 4 => 0x1bd7173a1b9f82841b8c8cd11b89f81e1b82662a1b3048661b25e74a1b1b60c31b0628461b02b2151af7d7731a887ddd1a64efd41a60640f1a572e131a35a33b1a2d06671a20fa6919a37236196136411953ab93194f3bc0192b9da318f7057518e3e84518de9e0718cd792518c6294d187a8f69186be7741865a7ae18544aef1845bf9c17ffdbee17f3691517c4581e17a8b378176efa591761af3d1752937f17344040172d7aa416f3113216dcec3216d6ef0a16b15c2b16acfb2016880dc5167d2013166030cc16556741164dd706161a7094160d5ddb15bdb96715921ac2158ed35a156ccb0f15638d1f1560919c15604bcf154858aa152e9f2315263eaa
  | 8, 5 => 0x249ed5922496b87724932982245183262444f18e241b22452413c49a23f4142323daaaca23d50e5023cf6cdf23ba557223a8cd8423a5c82c2396864e2386adf623779f582373e6c522ff32aa22edca3d22d2b22f22aa56352292f1e9225eb2ef225bdaea225af69c20ee8f1020d5384d2067feb8205018d920166f681f84bb8b1f7a521c1f74aa8e1f49472f1f3cf4561f35bb351f0b598c1ee80eb81eb7c4051e7661da1e6e51ce1e3e88b51e3438ac1e186e901dde8d891ddb67f91dbfa7cc1dbba91b1da582511d969a591d3c2d0e1d1278251d009b621cf2c79c1cc06ea51ca7f2821c66d6301c5b8e121c50aa661c429a3b1c1b4f211c0bd0931be51b77
  | 8, 6 => 0x2b4d2cc72b3a25122b25aeb42b0242992afb0e742afa62812aee41bd2adf8aaa2adbcf102ac1a7b62abcfc622a8355262a712aca2a702b682a6cb1bf2a2fb4c92a179b7c2a0ca17b29f5fdd329e7686029bd37e22975bcfe296eb5a229689b0729610f8d295e65122956e8bd29385fa52935b4e82932bdad2930456f28f9a69e28f7c21628f77a1d28cc027a289e289f2890f6602883e41e2860bc67284b57d2283ccd232839d1f92816f93f27a60413279a17622788f8a42765642e274d6fbf270f125c26ccf99e26978f392690fc0726865a622669b49e265e059626567d66265111f52605387b25e8f896255db365254daaeb254d36b0252fc8e324cd4fdd
  | 8, 7 => 0x3489f5c53479a598347299f2346bc05c3452b47f3446ab2f341521d833135a1332f7a62632eae60d32a36d47328181fc322d611f321b92e7320b0aeb31ea8a1731ac5d6c3197c5623193fabf3176ec2030bda6f8309aa8ff307bb90d3078c95a30521452304a14c4302360543010db45300092462f7480c22f591bec2f3ba28f2ed428022ea2529b2e93880f2e85d6ed2e7ed7252e68f6ca2e4d59812e2983f72dfcd5272df7d7e62dc0f1182d6add1a2d3c4e342d33fffc2d25d3642d180fc42cde318d2ccc113b2cc011f22cbb2ebb2c8c02542c8b76e52c6fd17b2c6d3bcb2c5d904e2c5b0ae52c33b6af2c21f1e72bea9bd32ba727992b603c4d2b5545fe
  | 8, 8 => 0x3c8bffb43c7fe1103c74f6c03c5a87423c26f2b63bfa4fbe3bee47303bb9c1273b9bd5ef3b5fb5253b5a51643b4b59773b3098bf3b1154f33b03edf83af777e13ad05e103ac5d0cf3ab187753aac7a6b3a93fdb63a6de3913a3950bc3a2e2c183a1308193a0aab5a39ddd23339bce0e43984aa57398475d33978cc5139529d45394a2f0e393a6562392f0d98391d395e38e1339038da85b038c3bcbd3887afc33855100c3831e3e0381295533809d38f37e0545b37cd6ab037bba0f4378aa3473783e456376c2a1636d8f68d36ccb0d9369c03fe35e02f1c35bbb09b357635e23565096934fa3e9534dc94b534db201f34c8f9ad34c7606534b18b0734a10bc7
  | 8, 9 => 0x45b45ced45b2252e459bdfe94585bf80452cbd4a450c4f1944c92aa844b323a1448018be4477653e446036eb442f350e4422a5764411cdd243d8bd6b43c02be143bab977438049b44361f6b4432644cd431fc200430f921042e5da0542dd2a2042a8acd54247da45423015154219a0314211d02241f11aa541b52574418fb1e941578631410cda6740fbaa5140eb757040d3487c40cdead140c88db740c821be406d017d4054352440438986404376154017d8034016ac37400e680b3ff6d58c3fdb8a163fa551503f8c8f403f5fe3633eea2bed3ed0feb33e43a00d3e42ce183e16fa483e062aa93da00ce33d57fbb23d0a58a03cb0883f3c993ef13c936906
  | 8, 10 => 0x5095ad6e508f69315047e2f850054e3c4feab28b4fdeff2c4fa36d4d4f81ceb84f746b474f6eb4e54f6a6fb34f22d6224f1656e24edb1dae4ecdbb904ea4dd984e95e4e64dffff484df77efa4dd2c7374db5bc5a4d9cb7bb4d6571b74cfd66d14cd43e924cb52f924c197ce34c14aa044c016d844bfd28e44bccc1914bb4ed494b84c85f4b4d6d844b2125724afde1c14afbee4d4ae7db9f4ab374354a4791e74a35adce4994a27f498dc1364982a83a495ef23b4918ce3148bdf5724886e5c0486c255348404e56481f881c4814ccd447e1996647d773a947bb90f74767bfc34719203d470744204701616b46b6c8a6466ef9cd464c7f794620df3b45f85489
  | 8, 11 => 0x5d6d76fb5d3a77af5c7a04c55c5c0e495c4f4d0e5c18c6095c14c4b05bed004a5be67b195b81b7ff5b6f40065b642e405a5a86da5a3152b359e7a0b159d56d845973518c595554ac58ebdfe758d6503158cb2a4f58ab15bd58970cdb587ec84358574d805821e31b57e05e9957c64b065799cbbf579352935753714956f5dd6156cc60e756a8d2af567a7a075650cbc3563e87505636272f5603014d55b6daba55b34ba6559b2fb855844cb45500863154b2c9bb549477ef54781e1f5460c2dd545fe28b542b245f541a4f2f540da38353fefac85376a955536f711e5256f7ce524dc72052157d8951d0c5c3517637875172352b51629b5d5125056c50c18bd1
  | 8, 12 => 0x6cc48d826c5fe3e26bfce85a6bf038816bcd3d4c6bb97e8b6b50c2586adb7c336ad045df6a872f4a6a20cf3969fd21e769982383698bc2366965b1de691dd8c968fc4e6968bd2aa9688a04c7687bb064680bba6067754d6767746cf967509cc566ee084766a86a5166a4c58d66849277661830c265977d336559722865117ce665049e0c64c47fc56491e581642ae2ac642007c564127536631e3fe362cee67262ccf2c46252f1c8620695ee61c150cf6188e3d561622128613baa3360ec3c3c60e7071c60ccd9bc60b7654760647cc05fa9eca05f94f24e5f8ecfdd5f5927685f447db95e9c005b5e6b3fb45e26b8435e24253d5e126bd55e1180a65d9cec8a
  | 8, 13 => 0x8184e78d817b67e981535cc780ee9b8480a63fe6803321407fcc33c47f4a57827eccae567e9c3b4b7e05144c7dda6e267d6d98b07d1801c77c9303807c91547d7c1146bc7bf9df4d7ba725b87a92bdda7a637a417a529d457a32410679e22ef479a3ed417974f2ad7933c059792e56d378273e627810d7e277c4b50777714a897714236176d9f1cc755e7600752dfe1d7438db527432ff52740fe74f73d806ef7341e1d97319bf8a72dcb33c71f582b971d572e1718a0afb712d0e9c707355bf7069e7a8705d5e416ff5963e6fd984676fc189276fb0e3a36f38fbed6f0732816ef820296ebaab946eb8d5ac6e4978ec6e12baec6dfa218a6d11a6126cd0c544
  | 8, 14 => 0x9bf2543b9bb9284f9b23cbb59b1735ec9afac34c99a889eb998db8769981e9329980045f993a63059894e5919835329698270b809762411b96ffa27396c005f196b8d4d295aa703c950add2994d28b5b949d26b39437d3899399d9c792897848924d17ee90b3651c901bcc5b8fa19c7f8e4841488d2a47b48d0917748cffaea68cb286098c9813f08c781dbc8c4e34758bd594e98a4bb8818a02164f89fbecbd89b41fc0898530ae894a343488d1c31788c6299d88b61313886a77a3882a7974875bae168714693286eaf69c866c56b38612a8a985bcac0c850a06d484ce6eac848271ae84789ef982af60f18278ac338248fb69822ecf4281f1bb20819e5f1e
  | 8, 15 => 0xd03455aacc55f2caca7bd1dbca3065f7c6e4d711c58b9ffcc5056ea5c4b3b081c4473fe7c4191416c3cac511c38bd214c3003f47c2dfd697c070f234bfd69af8be137c31bc7da3cab8aa60dab89a4bd5b83dc5c6b7a1f54db794a450b6dab736b6acee94b607cc63b5c4e797b5aef606b56815b5b4fd9949b4b636c1b359f854b247a315b09659a2b05a1409b00db1fdafc077b3afb0ccd5af0a273eae7c9fedae5378fcac905a35ac0707d9aa5d9dd5a79437f6a6c8dad4a658f42ca4e76e44a3b549c8a34a3284a2d4b0bba11e81bca11191f4a0c5923b9f361d509f06742e9e24b0d29e0f56289d46516d9d30bf249c773fae9c38a9ed9c26e7f19bf59c73
  | 8, 16 => 0xf4bc46daf48a9329f0c94cbfece18426ebb09d95e9c11186e96044b6e6b46655e4cb9d88e37f8d43e250396ee1068b0adda19263dd6b54dbdc798e1cdafe2259d8114513d6d9413cd59c3612d3d15293d2a62d92d259fc33
  | 9, 0 => 0x13ab5aa2139cb6f413172ba7127e084312034bf411aa665d113f09bd10cf47f7100673930fd78a7a0fccaf800fc3b1df0f87b7560e4252850e1e05440dcb36fc0d82bce40d25b9880cdb76c20c5d09e50c51f0e90c0d30c80b5fc9d00ade4b3c0a7b81a90a6e173a0a39349c09e36e6309d68ccf08f35af208ef394508a9e3090833f08107db97c8074f616d072f7f9a072dabad06c2fbc3069910f8068a02260642e70006313f6305dedabf053879fc04dcbd2404d9263804d682d404c0635404b659880487c3020449746d03b7b653038f5dbf034b3afc02e8416a02c61e3b02aad2c5029f3d030275b6fd01db85a700ddf2a300d5075b0085bda400274461
  | 9, 1 => 0x32f7a626323b40d331cd2cc230c8194d2f7ff2802ee480802e96285a2e65e9f02e4d59812dbc729b2d504eb02cd39c3a2b4e1fdd2adb030f29f2890c29bd37e2278082fa2768b492273b1ed926c574dd2629e4ba2617efd525f5452f25050bbd24ebbc02247054db245f8e4924582c84238643e12337f35b23013e4f22643afd21da1d342158ba2d21467f8a20d44a15206ccf5c1ff5d5fc1fa127401f598dcd1e3e88b51dfcd0841dedaf2f1db95c4a1d8ec8941d1de21f1d15af381c429a3b1b7a5e6c1b5837d81b23c1681a69146e1a0a50b219adf71319056fde18d249fc18a4f360173b990e15b7fcdd1584740014f1ed4f14e4c6381480c30914722333
  | 9, 2 => 0x57071c3856323c7655e31dcd55cccda355ca6f1f5457cbee5450c69a53294e9152f4ce4050ee793f50db4ec84fd860234ef8d9b44ea4dd984c7f976f4c197ce34be66abd4b68370a4982a83a495d046447aa86504751ba5d4747e7a84719203d47135003470c16e7460f73274553225e454ab35b4487ef4e445ffbd14291700b4253599642178d96416b83fa41063c8740fbaa5140c7e70740c6068640bb7374404f1c0b3f5b22933e7de5923e74f39a3d48c3e73d2f19f03d01460f3cecc7523c5a87423bba9d363a93fdb63a74c38c3a6348c138e1339038d28ff338bbdbcc38b9dc40375cae6736dafc013644442c353ad8eb34fa3e953420a59d3415ef49
  | 9, 3 => 0xa390573ea11191f49fc5eb309deff6499c9227ce9a24df7599a889eb9980045f92e93b1e925f47ca9222e7709087ed368caef56c8c18df7f89b41fc08379858d82912c537e582d197d7af2fe7cb2bb1c7cb16c777c6873027b6994847b34b1e67a7cac547a75bc6879a5093b79480e1778e4da72758707e3748f851c745588a97433b9e77380a7b373424b7671747ada7135a93b6d1cf28e6b54d7926998238367c38335673efb346684927765a3f96a64ac708d64092e5d63edca6b631487cc62d1c5196184731e60de9ed75fe8db155ec4e5225e10b92b5d3c4ef45c4f4d0e5b642e405b5f44915b104e75598c0c5658afec955895d9fb586cdc5d5743b8f6
  | 9, 4 => 0xfba2978cf4d53b27f4062968f0c94cbff03c7df9ed538c8de9c11186dd5b127fd6d9413ccaa8a944c9d952acc3cac511c1947f05c18cd97ebe137c31bcd15b43b681ee9cb42bc77bb2f317fab2eae545afb0ccd5ac905a35ac0707d9ab618a65aa2ddf2fa9dcb0daa8c924b6a64c1e71a4fecca0
  | 10, 0 => 0xbe137c31b2f317faac905a35a11191f49222e7707be7163e6aa6156163e0daa35c4f4d0e586cdc5d2efa42272a92cbe4120d0f3e0ebf39420c51f0e90a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffa0c080ffa0c080ffa0c080ffa0c080eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffff0000000000000000fffffffffff00000fff0f0f0fff00000ffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0x33333333333333333333333333333333cccccccccccccccccc80cc80cc80cc80ffff0000ffff0000ffff0000ffff0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c300ff00ff00ff00ff00ff00ff00ff00ffffa00000ffa00000ffa00000ffa00000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffff00000000ffffffff00000000
  | 0, 2 => 0xff00f000ff00f000ff00f000ff00f000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00ff00ff00ff00ff00ff005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccccccccccccc88cc88cc88cc88ff00c000ff00c000ff00c000ff00c000aaaa8080aaaa8080aaaa8080aaaa8080fff00000fff00000fff00000fff0000099999999999999999999999999999999eeeeeeeeeeeeeeee0000000000000000fffffffff0f0c0c0fffffffff0f0c0c0
  | 0, 4 => 0x88888888888888888888888888888888fffffffffff0f0f0ff00f000ff00f000ff00f000ff00c000ff00f000ff00c000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0eeeec0c0eeeec0c0eeeec0c0eeeec0c0eeeeeeee00000000eeeeeeee00000000ee00ee00ee00ee00ee00ee00ee00ee00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xeeeeeeeeeeeeeeeea0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffc0c0c0c0a0a0a0a080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffc0c0c0c0aaaaaaaa80808080eeee0000eeee0000eeee0000eeee0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 6 => 0xeeeeeeeeeeeecccceeeeeeeeeeeecccc666666666666666666666666666666660f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ffffffffff00ff00ffffffffffffffffffff0000ffff0000ffffffffffff0000ff00ff00ff0000000000ffff0000ffff0000ffff0000fffffff0f0f0fff0f0f0ffa0f0a0ffa0f0a0
  | 0, 7 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e91919191919191919191919191919191f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff11111111ffffffff11111111aaaaaaaa88888888aaaaaaaa88888888fffffffff0f0f0f00000000000000000fffffffffffffffff0a0f0a0f0a0f0a0
  | 0, 8 => 0xff00ff00ff00ff00ff00ff0fff00ff0ff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33030303030303030303030303030303000000000ffffffff00000000ffffffff03030303030303030303030303030303ff00cc00ff00cc00ff00cc00ff00cc00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea55555555555555555555555555555555
  | 0, 9 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffffff00000000aaaaaaaa000000003131313131313131313131313131313100000000ffffffff00000000aaaaaaaaf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e05f5f5f5f5f5f5f5f0000000000000000fffff0f0ffff5050fffff0f0ffff5050ff00ff33ff00ff33ff00ff33ff00ff33
  | 0, 10 => 0xffffffff40404040ffffffff40404040f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0ffff5555ffff5555ffff5555ffff55550000000000000000ffffffffffffffffffff0050ffff0050ffff0050ffff0050ffffffff00000000eeeeeeee0000000000cf00cf00cf00cf00cf00cf00cf00cfccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 0, 11 => 0xffff0055ffff0055ffff0055ffff0055aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000550055005500550055005500550055eea0eea0eea0eea0eea0eea0eea0eea0fcfcececfcfcececfcfcececfcfcececfffffffff0f0f0f0fffffffff0f0f0f0ffffffffccccccccf0f0f0f0c0c0c0c0ffeeffee00000000ffeeffee00000000
  | 0, 12 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0eff00ff00ff00ff00ee00ee00ee00ee0000ff00fa00ff00fa00ff00fa00ff00fafcfcfcfcfcfcfcfcecececececececec11111111111111111111111111111111ff00ff00ff00f000ff00ff00ff00f000fffffffffffff0f00000000000000000
  | 0, 13 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f000000003f3f3f3f000000003f3f3f3fff005500ff005500ff005500ff005500ffffffffcccccccc0000000000000000cfcfcfcfcfcfcfcf0000000000000000000000003333333300000000333333330000ffaa0000ffaa0000ffaa0000ffaaecececececececececececececececec
  | 0, 14 => 0xfffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888aaaa8888cececececececececececececececececececececececece0000000000000000ffffffffffffffff3030303030303030ffffffff000000003030303000000000fafafafafafafafafafafafafafafafa
  | 0, 15 => 0xfefefefefefefefe00000000000000008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cffffffffccccccccffffffffccccccccffffffff00000000fff0fff000000000ffffffffeeeeeeee0000000000000000cccccccccccccccc8888888888888888aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa05d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d
  | 1, 0 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f00ff005500ff005500ff005500ff0055aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae0000000000000000ffffffffffccffcc00ff00f000ff00f000ff00f000ff00f0fe00fe00fe00fe00fe00fe00fe00fe00
  | 1, 1 => 0xffffffff00000000ffffffff0f0f0f0f00000000ffffeeee00000000ffffeeee0f0f0f0f0f0fffff0f0f0f0f0f0fffff55555050555550505555505055555050aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ff00fa00ff00fa00ff00fa00ff00fa00ffffffffffccffcc0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 2 => 0x55555555555544445555555555554444ffffffff00000000ffaaffaa00000000fefe0000fefe0000fefe0000fefe0000fffffffffcfcfcfc00000000000000000000eeee0000eeee0000eeee0000eeee80808080808080808080808080808080ffffffffc0c0c0c00000000000000000ffff0000ffff0000ffff1111ffff1111
  | 1, 3 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ff11ff11ff11ff11ff11ff11ff11ff11ffffffffffffffff1111111111111111f0f0f0f0f1f1f1f1f0f0f0f0f1f1f1f1ff00ff00ff00ff00cf00cf00cf00cf00f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffff0101ffff0101ffff0101ffff0101
  | 1, 4 => 0xffffffff00000000fcfcfcfc00000000ffffccccffffccccffffccccffffcccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff000fffff000fffff000fffff000ffefefefe00000000fefefefe00000000
  | 1, 5 => 0xff00c000ff00c000ff00c000ff00c0aaaaaaaaaaaabbbbaaaaaaaaaaaabbbbfffffffffffffffff0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaa05050505050505050505050505050505f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffff1111ffff1111ffff1111ffff1111afaf0000afaf0000afaf0000afaf0000
  | 1, 6 => 0xafafafaf00000000afafafaf00000000ffffffff50505050ffffffff50505050ffffffff0000000033333333000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffff00001111ffffffff00001111ff00ff03ff00ff03ff00ff03ff00ff03ff00ff0fff00ff0fff00ff0fff00ff0faaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 7 => 0xddddddddddddddddddddddddddddddddbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffff00000000ffffffff5f5f5f5f00000000000000005f5f5f5f5f5f5f5feeeee0e0eeeee0e0eeeee0e0eeeee0e011111111111133331111111111113333ffffffffffffffff0f0f0f0f0f0f0f0fffffffff00000000ffffffff55555555
  | 1, 8 => 0xff00cc00ff00cc00ff00cc00ff00cc000000000000000000ff00ff00ff00ffffaac080ffaac080ffaac080ffaac080ffee0000ffee0000ffee0000ffee0000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffff00000000ffffaaaa00000000f0f0f0f0f0f0f0f03030303030303030
  | 1, 9 => 0xeeeeeeee00000000eeeeeeee005f005f005f005f005f005f005f005f00000000afafafaf00000000afafafafaaaaaaaaaaaaafafaaaaaaaaaaaaafafffaf0000ffaf0000ffaf0000ffaf00000000fff00000fff00000fff00000fff0fffc0000fffc0000fffc0000fffc000000ee00ee00ee00ee00ee00ee00ee00ee
  | 1, 10 => 0xcfcfcfcfcfcfcfcf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a77777777777777777777777777777777ffffffff00000000a0a0a0a00000000055555555555555555555505055555050ffff0000ffff0000ffaa0000ffaa0000ffffffffffffffff0000000000003333ffff005fffff005fffff005fffff005f
  | 1, 11 => 0x3f3f3f3f000000003f3f3f3f00000000ffffffffffffffff1010101010101010aeae0000aeae0000aeae0000aeae0000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ce00ce00ce00ce00ce00ce00ce00ce0000003f3f00003f3f00003f3f00003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffaacc88ffaacc88ffaacc88ffaacc88
  | 1, 12 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0f0f0f0f050505050f0f0f0f05050505000000000ffffffff00000000a0a0a0a0f0f0f0f0f0f0f0f0f0e0f0e0f0e0f0e0fffff0f0ffffc0c0fffff0f0ffffc0c0ffaaffaaffaaffaaffaaffaaffaaffaaffff0000eeee0000ffff0000eeee0000
  | 1, 13 => 0xff00fc00ff00fc00ff00fc00ff00fc00c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c400000000fefefefe00000000fefefefef0f0f0f0f0f0f0f0f0f0e0e0f0f0e0e0ffffffffffffffffffaaffaaffaaffaaafafafafafafafafafafafafafafafafff80ff80ff80ff80ff80ff80ff80ff80e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0
  | 1, 14 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffcfcfffffcfcf0000000000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2ffaaffaacc88cc88ffaaffaacc88cc880000fffa0000fffa0000fffa0000fffaffffffffa0a0a0a0ffffffffa0a0a0a000000000ffffffff00000000eeeeeeee
  | 1, 15 => 0xffff0000ffff0000ffff5050ffff5050ffff0000ffff5050ffff0000ffff505000ff00ff00ff00f000ff00ff00ff00f0ffffffffffffcccc0000000000000000ffffffffffffffff0000000033333333eeeecccceeeecccceeeecccceeeeccccaaaaaaaa80808080aaaaaaaa80808080ffff5050ffff5050ffff5050ffff5050
  | 2, 0 => 0xf0f0f0e0f0f0f0e0f0f0f0e0f0f0f0e00000000000000000eeeeeeeeeeeeeeeefefefefefefefefefefefefefefefefea8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff30ff30ff30ff30ff30ff30ff30ff30cf00cf00cf00cf00cf00cf00cf00cf000000000000000000ffffffffccccccccfffffffffff0fff00000000000000000
  | 2, 1 => 0xffff0f0fffff0f0fffff0f0fffff0f0ffff0c0c0fff0c0c0fff0c0c0fff0c0c0eeeeeeee00000000eeaaeeaa00000000ffffffffffff0000ffffffffffff00003b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3bffe00000ffe00000ffe00000ffe00000ff00ff00ee00ee00ff00ff00ee00ee00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 2, 2 => 0xffff0003ffff0003ffff0003ffff0003f0f0f0f0f0f0f0f0f0f5f0f5f0f5f0f5fff0fff0fff00000fff0fff0fff00000ffffffff00000000ffffffff111111110f0f0f0f0f0f0f0f0f5f0f5f0f5f0f5fefefefefefefefef0000000000000000000f000f000f000f000f000f000f000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 2, 3 => 0x33333333333330303333333333333030fcfcfcfcfcfcccccfcfcfcfcfcfccccc0000ffff0000ffff0000ffaa0000ffaa8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fff00ff00ff00ff00ff00ff33ff00ff33151515151515151515151515151515150000000000000000fffffffff0f0f0f044444444444444444444444444444444
  | 2, 4 => 0xff00ff00ff00cc00ff00ff00ff00cc00fcfcfcfcfcfc0000fcfcfcfcfcfc0000ffecffecffecffecffecffecffecffeccc80cc80cc80cc80cc80cc80cc80cc80aaaaaaaaaaaa8080aaaaaaaaaaaa8080ccccccccccccccccccc0ccc0ccc0ccc0ff300000ff300000ff300000ff300000e0e0e0e0e0e0c0c0e0e0e0e0e0e0c0c0
  | 2, 5 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a3f3f00003f3f00003f3f00003f3f0000cccccccccccfcccfcccccccccccfcccf00000000000000000f0f0f0f0f0f0f0fffffffffffffffffffa0ffa0ffa0ffa055555555555550505555555555555050cccccccccccccccccc00cc00cc00cc00eeaeeeaeeeaeeeaeeeaeeeaeeeaeeeae
  | 2, 6 => 0xffffd0d0ffffd0d0ffffd0d0ffffd0d0ffffffff55555555000000000000000000000f0f00003f3f00000f0f00003f3f0000ffff0000fff00000ffff0000fff0ffffffffffffffff0000000000000f0fffff0000fff00000ffff0000fff00000ccccccccccc0ccc0ccccccccccc0ccc0ccccccccccccc0c0ccccccccccccc0c0
  | 2, 7 => 0xaaaaaaaaaaaaaaaaaaafaaafaaafaaaf70707070707070707070707070707070ccccccccccccccccccccc0c0ccccc0c0ff220000ff220000ff220000ff220000f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f40f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1fffffeeeeffffeeee0000000000000000ffa0eca0ffa0eca0ffa0eca0ffa0eca0
  | 2, 8 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffff00000000ff0fff0fff0fff0fff0fff0fff0fff0fffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffff00ffffffffffffff0055505550555055505550555055505550ffccffccffccffccffccffccffccffcc0000ffff0000ffff0000eeee0000eeee
  | 2, 9 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffffffffeeeeeeeeeeeeeeeeffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffffffaaaaaaaaffffffffaaaaaaaaff55ff55ff55ff55ff55ff55ff55ff55ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffffffffffff0000ffff0000ffff0000eeee0000eeee0000
  | 2, 10 => 0x3333333333333333ffffeeee00000000ffffeeee00000000eeeeeeeeeecceecceeeeeeeeeecceecc00000f0f00000f0f00000f0f00000f0fffeeffeeffeeffeeffeeffeeffeeffeecc88cc88cc88cc88cc88cc88cc88cc8833333333330033003333333333003300ffffccccffffccccffffc0c0ffffc0c0
  | 2, 11 => 0x22222222222222222222222222222222ffffffffffffffaaffffffffffffffaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffffaaaaffffffffffffaaaaffffffff30303030ffffffff3030303033303330333033303330333033303330fff8fff8fff8fff8fff8fff8fff8fff8f0f05050f0f05050f0f05050f0f05050
  | 2, 12 => 0xffffffffffffccccffffffffffffccccffffffa0ffffffa0ffffffa0ffffffa00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f000f0f0f000fcfcfcfcececececfcfcfcfcececececfffffffffffffffffffff0f0fffff0f0
  | 2, 13 => 0xffff000000000000ffffffffffffffffffffffffa0a0ffffa0a032323232323232323232323232323232f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccccc0000cccc00000000000011111111000000001111111100003333000033330000333300003333f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 2, 14 => 0xcccccccc44444444cccccccc44444444fffcfffcfffcfffcfffcfffcfffcfffcff88ff88ff88ff88ff88ff88ff88ff88fffffff0fffffff0fffffff0fffffff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff00ff00ff00ff00f000ff00f000ffffffffeeeeeeeeffffffffeeeeeeeecccfcccfcccfcccfcccfcccfcccfcccf
  | 2, 15 => 0xffffcc88ffffcc88ffffcc88ffffcc88fafafafafafaaaaafafafafafafaaaaafcfcfcfcfcccfcccfcfcfcfcfcccfcccaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbcccccccccccccccc0c0c0c0c0c0c0c0cffffff0fffffff0fffffff0fffffff0f0000000000f000f00000000000f000f0
  | 3, 0 => 0xfafafafafafafafafa00fa00fa00fa00ffffffffffffffffecececececececec00000000000000000505050505050505ffff3333ffff3333ffff3333ffff33330f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffcfcfcfcfcfcfcfcffff0fff0fff0fff0ffa0ffa0ffa0ffa0ffffffffffffffff000f000f000f000f
  | 3, 1 => 0xfafaeaeafafaeaeafafaeaeafafaeaeafffffcfcfffffcfcfffffcfcfffffcfcfffffffffffffffffafafafafafafafaaaaaaaaa22222222aaaaaaaa2222222233333333303030303333333330303030ffffffffececececffffffffececececffffffffffff0000aaaaaaaaaaaa0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 3, 2 => 0xfffffffff0f0f0f0ffffffffa0a0a0a0ffff8888ffff8888ffff8888ffff8888fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8ffffffffffffffffccccccccccccccccfffffffffcfcfcfcfffffffffcfcfcfc0000000000000000303030303030303000000000000000000000000000ff00fffffffffffffffffff0f0c0c0f0f0c0c0
  | 3, 3 => 0xfffffffffafafafafffffffffafafafa00000000000055550000000000005555efefefefefefefefefefefefefefefef8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8affffffffffffffffffccffccffccffccdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcffffffffffffffffffff8888ffff8888ffffffff55555555ffffffff55555555
  | 3, 4 => 0xcccc8888cccc8888cccc8888cccc8888f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0fffffffffffcfffcfffffffffffcfffc5555444455554444555544445555444400330033003300330033003300330033ffaaffaaffaaffaaffaaff00ffaaff00ffff0000ffaa0000ffff0000ffaa0000
  | 3, 5 => 0x33333333333333332222222222222222fffff0f0ccccc0c0fffff0f0ccccc0c0ffff4444ffff4444ffff4444ffff4444fffffffffffffffff0f0a0a0f0f0a0a013131313131313131313131313131313fafaf8f8fafaf8f8fafaf8f8fafaf8f8fffafffafffafffafffafffafffafffafffa0000fffa0000fffa0000fffa0000
  | 3, 6 => 0xf050f050f050f050f050f050f050f05033333333333300003333333333330000ffffffffffaaffaaffffffffffaaffaa55555555505050505555555550505050ffffffff000f000fffffffff000f000fffaaffaaff88ff88ffaaffaaff88ff88eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa000000000f0f0f0f000000000f0f0f0f
  | 3, 7 => 0xffffcfcfffffcfcfffffcfcfffffcfcffffffffffafafafa0000000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffffffffff5555555555555555ccccccccc0c0c0c0ccccccccc0c0c0c0fffff0f0fffff000fffff0f0fffff000fffffffffffffafafffffffffffffafaffffffff0f0f0f0fffffffff0f0f0f0f
  | 3, 8 => 0xfffffffffff0fff0fffffffffff0fff0555555555555000055555555555500001010101010101010101010101010101055555555555555555500550055005500ffffffff03030303ffffffff03030303ffffffffffffffffffffffffeeeeeeeeffffffff33333333ffffffff33333333ff0aff0aff0aff0aff0aff0aff0aff0a
  | 3, 9 => 0xfffffffffffffffffffffffffcfcfcfcffffffffffffffffffffffffffffff00ff33ff33ff33ff33ff33ff33ff33ff33ffffffffffffffffffffffffaaaaaaaaf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffff88888888ffffffff88888888fffffafafffffafafffffafafffffafafffffffffffffffffcfcfcfcfcfcfcfc
  | 3, 10 => 0xffffffffffffffffffc0ffc0ffc0ffc00f0f0f0f0f0f0f0f0fff0fff0fff0fffffff2222ffff2222ffff2222ffff2222fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000000000000f0f00000f0ffffffffffffffff0fffffffffffffff0fffffffff0f0f0f0ff00ff00f000f000
  | 3, 11 => 0xffffffffffffffffffffaaaaffffaaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0afff0ccc0fff0ccc0fff0ccc0fff0ccc0ffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffffffffffffcccccccc08080808080808080808080808080808cccccccc0c0c0c0ccccccccc0c0c0c0c0000000000ff00ff0000000000ff00ff
  | 3, 12 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ffffccccffffccccaaaa8888aaaa8888aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffccccffffc0c0ffffccccffffc0c0ffffffffffffffccffffffffffffffcc33333333222222223333333322222222aaafaaafaaafaaafaaafaaafaaafaaafcccccccccccc0000cccccccccccc0000
  | 3, 13 => 0xfffffffffffff0f0fffffffffffff0f0ffffffffffffffffffffeeeeffffeeeeffffffffccccccccaaaaaaaa8888888800000000000000000000ffff0000ffffffffffffffffffff000000000f0f0f0ffffffffff0f0f0f0ffffffffc0c0c0c0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0fffffefefffffefefffffefefffffefe
  | 3, 14 => 0xfcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0ffffffffff0fff0fffffffffff0fff0ffcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8000000000033003300000000003300330f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affff3030ffff3030ffff3030ffff3030eeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaaaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 3, 15 => 0xffffffffffff8888ffffffffffff8888eee0eee0eee0eee0eee0eee0eee0eee0ffaaffaaffaaff00ffaaffaaffaaff00ffffffffffffffffffeeffeeffeeffeeffffffffafafafafffffffffafafafaf0000000000000000000f000f000f000fffffffffffffffffffffccccffffccccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 4, 0 => 0x505000005050000050500000505ffff0000ffff3333ffff0000ffff3333ffffffffffffffffafafafafafafafafffffccc0ffffccc0ffffccc0ffffccc0ffffffffffffffffffffc0c0ffffc0c000005555000055550000555500005555eeeeececeeeeececeeeeececeeeeecec00000000000033330000000000003333
  | 4, 1 => 0xffffffffffff0f0fffffffffffff0f0fffff0000ffff0000ffff00ffffff00fffff0fff0fff0fff0ffc0ffc0ffc0ffc000000000555555550000000055555555fffffffff0f0f0f0fffffffff000f00000000000000000005555555555555555ffffffffc8c8c8c8ffffffffc8c8c8c8fff0fff0ccc0ccc0fff0fff0ccc0ccc0
  | 4, 2 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0f0f0f0f0f0f0f0f0f0f00000f0f000000000000303030300000000030303030ffffffffffffffff3333333333333333ffffffffffffffffffffffff88888888ff0cff0cff0cff0cff0cff0cff0cff0cfffffffffffffcfcfffffffffffffcfcffffccccffff8888ffffccccffff8888
  | 4, 3 => 0xfffffffffffffffffffffffff0f0f0f00f0f0f0f0f0f00000f0f0f0f0f0f00000f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffcfcfcfcfcfcfcfcfc00fc00fc00fc00aaaaaaaaaaaaffffaaaaaaaaaaaaffffff03ff03ff03ff03ff03ff03ff03ff03ff00ff00ff33ff33ff00ff00ff33ff3320202020202020202020202020202020
  | 4, 4 => 0xf0f0000000000000f0f000000055000000550000005500000055d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0f030f030f030f030f030f030f030f0300000000000000000000000000f0f0f0ff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffaaffffffaaffffffaaffffffaa54545454545454545454545454545454
  | 4, 5 => 0xffffffffffccffccffffffffffccffccffffffccffffffccffffffccffffffcccccccccccc00cc00cccccccccc00cc00aaaaaaaaaaaaaaaa8888888888888888ccccccccccccffffccccccccccccffff07070707070707070707070707070707eeeeeeeeeeeeeeeeee00ee00ee00ee0001010101010101010101010101010101
  | 4, 6 => 0xffffffffffffffffffffff00ffffff00ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffffffffffff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20070080601540400c02004005
  | 6, 0, 0 => 0x2025090010000560200d0081a02c0560201100823000196034220842007c0560201b0081e0000560201d0080607005606c03008130040060200d044020681960200d0041002c05606017008010000560200d058150180560341404c120040060200d0441003c0560200a0080e0000560200d0300002c0560200a02401000056
  | 6, 0, 1 => 0x200a0083800400602017008370000560200d0441a0d40560200d044360d40560d0330c80200400602011030000c40560200d0c0010000560200d008210042f604402088290042e603411008010002d60202c058020180560200d044010ac0560200d058010ac05603411008060a8056020110a42809c1960200d09802004006
  | 6, 0, 2 => 0x200d044280680560200d044280d80560200d044020680560200d044020f80560f00d058020180560200d0842809c1960200d0443d0680560f02c0440607c0560ec0d0440206805603411008060e83960200d0442b03c0560200d0842007c1960341104c09004006
  | 7, 0, 0 => 0x200d0444b01827015c0803411004000d44a7020490440200400015c08034480080110005702011004000d431065c0d00822084010001970200d11c0200400015c0d04446000451100570200d0443802401001c3c034110800010c0570200d044410041f015c08034420084003c0570200d058410041f015c08034110a00003c19703411008010003a0e5c0803411004400fc057
  | 7, 0, 1 => 0x200d0445600400015c08154170080100005715008034111000f0d5c0d0440207800138057044020044e10031015c0814c110080100005702016008060a401015c08034010003502c39703411008520000f015c08034020000f144057034110082214000015c4f04402004001380570f02c044010001f015c08034110080013405703411004000d44c015c08034020183a02c057
  | 7, 0, 2 => 0x200d0080100064015c11008060a4271100570200d0446308000015c08034110801f1880570200d1840200400181c0817c11004000d40570200d008011785d015c0803402170010000570200d0445b08000015c08044020000f0c43970200d0a0010000b065c08034110042e1003571680d0445900400015c0d16011004000d405715c0d0440200440015c08008290000f02c057
  | 7, 0, 3 => 0xec0d0440201827015c08034111c06f03c0570b011008010006e015c540200d1b4020044070200d0580201801015c0803411004400d46c70200d04402004401adc540200d004400d40b703411008010006a0e5c11008010006911005715008044020a401101c08034160080100039715008034111a020001c0803467084010000570200d0440100066015c0803465004000d4057
  | 7, 0, 4 => 0x1f40803411008060b9c7c06c1100801000057160110080100031015c0d04420000431100570200d1b40100035015c0803411004000d47b703411008061387a015c54020110084003c3171500803411008011e5c540204f044020000f70200d044011e035015c08008010000b0c4397020770440200476015c0803411008751880570200d04474000351cdc0d044020000f1c8717
  | 7, 0, 5 => 0x200d1c0011bc0b015c0803411008011008970200d044022208703dc540200d044860804070200d0440609c85015c0803402004002100571500803411004830d5c540200d05802004407208080341100801001c0d008220840003c0570200d04402004401c9c0803411004000fc1970202c044020181c015c0d00801000811100570200d20002004001fdc08034110187e0d4057
  | 7, 0, 6 => 0x34110082209c62015c8f034110080110005703411008010008e015c08034160182800405715008008011000b0c5c081dc11004002340570200d0580100035015c08034110a0010003970200d044020e006005c08034110081a1880570ec0d0443d00400015c0815411008012300570200d0440122c35015c080348a1c00107c0570200d0443d09c62015c0d044020000f1b8057
  | 7, 0, 7 => 0x200d0440200497015c0d258110080003c0570200d0440206827015c0d044060a02711005702011254020000f015c08044060a42007c057034020040002c6e015c08034020048821c0b70200d0440200440251c5402011008010009370f00d0440110035015c080341100892188057034110f40100044015c0803411004000d4917020900440200400015c08034280000f02c057
  | 7, 0, 8 => 0x44020a4010004e015c08034110189e07c0571500d0082100400111c3c03411018000d40570200d04438004000d5c080349d004000d4057034110082200400271c080341126c010000570200d044990000f015c0803411008060b80f7034110880100085015c540200d044280044070200d2680100035015c08034111c00107c7f7034111489900400015c082601100801000057
  | 7, 0, 9 => 0x44020004e03c31015c0803402018010b80b7020020a42100440015c0829817004000d40570200d0440229483015c0d050a4004001100570f0110080110031015c081dc1128c011000570f04f0440200400015c080b011288010000570200d044060801f015c0d004001383502c057150082841100801001c08034160182007c057044a00082900400015c080449f004000c4057
  | 7, 0, 10 => 0x200d04402004ae015c08034112b4022b00170201100838004000c5c0d04486080001380570209d0080100031015c08034110042b2ac05704402018220a427015c08034010003f02c0570eca90440200400015c0803417004002a8057020a90440209c62015c08034420080100039702011004a810035015c0d1f0110080003c0570200d264010000b015c0d044a70080003c057
  | 7, 0, 11 => 0x200d044a5000b4015cb303411008010000570200d0443d01827015c08034110000f0d46c7150080340003c3502dc080340208401100057008010004e02c31015c0803411008060d805715008044020a40003dca904402004001100570200d2c80200400015c08034b1008010000570200d04409004b0015c0804428004000c40570200d00801000af015c540200d044020183a7
  | 7, 0, 12 => 0x200d044022fcbe015c08044020002e03c3172f40d04402004002f1c080341700801000197020a6044022ec00015c0803411008002e80570200d044060a075015c080b01128c010000570341104c01000b90d5c082a411008010009c70200d004000b83502dcb803411008010000570200d044020181a015c11004b7000350c40572d80d0440110035015c1100801000b50c4057
  | 7, 0, 13 => 0x200d04486080000b9cc103411004000d40570202c0740200440015c08034112b401000c0702011008290041f065c08034010003502c6c70200d008010000b1adc0d044a00a001000057034110a0010004e015c08008210040024c057020770440201875015c54020020a4010000b70f02c0440100035015c08034110080003c727034110081e00044015c0d044ad04801000447
  | 7, 0, 14 => 0x2002004000b80b0c5c0d044010003511019702011004000d4311adcb604402004400c40570200d0442020c35015c0d0443d088010000570200d00801100c7015c0d0440204c01000c6723c0d044020000f015c083141100801000057310110080100044015c08044020000f0c46c7150080080003c0b0c5c0803411118a50000570200d0842800440015c080341130cc203c057
  | 7, 0, 15 => 0x200d04428004000b9c0803411090010000571500d0082208401001c0803402004003380570341100801000cd015c080341100801330057020cb0440100035015c080341101828248057020a603411008060b9c080440100035328057324110080100044015c080b01d0080600005715008034860800002dc0d044060882809c0570200d00801100c8015c0803402004001c80b7
  | 7, 1, 0 => 0x200d0440635435015c0d008010002e3500b70200d04402004d3015c08034110041f2ac0570201112c2900400015c0834811024010000570200d008010000b251c080341100801000d17020d00440200400015c5403411008010006e70200d044700042b015c3c034010003502c057020d00580200400015c0d044020044033c0570f0110082900400015c080341402401000057
  | 7, 1, 1 => 0x200d0444b00400015c5f04402004001100570f00d0580200400015c0d04422004400d40570200d0842800400065c08044a80000f0d405703411008131000f015c08034110181f3640570200d3601100806015c54034110084003c4470200d044d7004000d5c540200d0a0010000b70200d0440120cd6015c081dc1128c0003c0570200d008060843a015c080440201823000057
  | 7, 1, 2 => 0x200d0440209c62015c1100822004400c4057020e00444b00400015c0d0440037c0f0d40570200d044a410401015c080341100801000de70200d04402104010b9c08044020048337405700008034110042b01580803411018270d4197020012a0000d40b015c0829811370000d40570200d36c0100035015c3b044020a4010000570200d00801000c8065c080740200400368057
  | 7, 1, 3 => 0x200d044ac3a001015c0d04422004000d41970341127c0100044015c0804402018270c41970200d008740000b015c08034110080039c057310110082200400015c08034e60080003c0571680d044e500440015c08034112b406004aa703411008010002e391c080341138c01000057020e204402004001b1c08034e1044020dc0570ec0d0440200400015c08044020a4010009c7
  | 7, 1, 4 => 0x20700041f02c31015cb603411008010000570ec0d0442800400015c0d04402004003b405703411008060887a015c08034113b0010000570200d0442809c62015c0806ceb008010000570200d1082400400015c08034020dc0002c0570200d044150181f015c080504f290010000570200d0440100085015c08044013a8d60c40570200d3a40100035015c08034020000f31c057
  | 7, 1, 5 => 0x168e20440200400015c080340609c3502c0573c40d0441500400015c08034110084003c197044012dca800035015c0d04402004003c0057044020880100031065c080b011008060001970200d3bc0100035015c3c38811008010000570201100801100da015c0d044020e0010004470349d0080100044015c0d04402004002a8d47020d20440100035015c08034113b8400d4057
  | 7, 1, 6 => 0x200d04401000353d9c0806c03004000d40570200d008011000b065c0803411008f503c05703411008000b80f111c0d044220000f0d40571503c03411004000d5c08034110041f0fc0570201100806000da015c0803411004f40d40570200d3cc1100806015c0804402004003c80570200d0440900440015ca605c02004001100570200d00806084010b9c5a0341128c01000397
  | 7, 1, 7 => 0x150081dc1128c01001c0803411008060802e70202c044023e800015c0803411008401340570200d008013d40b015c0d008010002e02c447020490440200440015c08028110080003c057020020182702c31015c0d008130000f02c0570341100801000f9245c083e0020040002c0570200d044700b81f03dc08034113dc010002e70200d044740003f015c080b0110084003c057
  | 7, 1, 8 => 0x341127c2200400015c0803402408010006b7034112182208000015d0102011008010003170200d0440100035401c08034110182809c057020ff0440200400015c083f811008010000570200d00801000fd015c0803411008011e43970200d1c0010b81f02dc08034110f40100005734811008010004e015c08034020040002cfc70201100801000313edc081541700801100057
  | 7, 1, 9 => 0x3411008ac43401015c080340200440210057020e20940200400015d0c02017008011000570200d044021010b015c1100801000ca1100570210a0442800400015c0803509008010006c70200d0440142035015c0803411030200000570200d1b40110035015c080341141c010000570200d009060040002dc0803411414204100570200d40c02004001c9c080b0020180002c057
  | 7, 1, 10 => 0x20110a40100035065c080350912c010000570200d0440203000015c0843c170080100005702011004000d493015c08034140e0a40040070202c044410041f015c08034110240003c057020011003502c31015c0d0440228c010003970210e0440200400015c0804468080000c405715008044700041f0c5c0d05c0100035110057150080b01d00801001c583101100801000057
  | 7, 1, 11 => 0x1500804402018270c5c0803411004000d51270200d00801000bc02dc54020f8044020040070200d2900100111015c080341400400440057020a92740200400015c08034110087603c0571500d044020040033dc0803411000d910c0570200d0444107c0f015c0d04402018271101970204f0449f00400015c08044013a8a8358057020112182010031015c080440120c350c4057
  | 7, 1, 12 => 0x200d008bf4600b015c08034110084003c727021170440200400015c0d044ad004002a84470200d0451600400015c08034020840009c197020774541100400015c08310110a0010000570200d044a5100b4015c08034110183a0d405716808034110e001001c58044020a4010000571dc113dc0100044015d1403411008010000570200d0440100113015c083e01130c01308057
  | 7, 1, 13 => 0x202c0440210118015c1b00c02004001100570200d0082100440065c0d008210040033c057020110a00100031065d0c1dc110080100039702011008010011d015c08034110191c0d40570200d05c02004f5015c080351b008010000570200d0440107d1a015c3c0341100800188057464080341100801101c5404402088010003174300805c020000f015c540202c04402018007
  | 7, 1, 14 => 0xf00d0440200523015c0803411009224200570200d0182007c0b015c08484110080003c0570f00d0440200440015c0803411480010000570200d0442401800015c08034110080047c0570200d0589f00400015c0d04401000351b80570200d0451e08000015c08034650a001000057034110080608827065c5402011004400d43170d00d0c80200400015c0d160110a001000057
  | 7, 1, 15 => 0x34110081300529001c0803416008000b80f70347c0440100035015c0d044a7004000d405746408034110080003dc540202c008010000b70200d0452800435015c110084003c311100570ec0d0440200440015c080a0010000b0c40571f4080340208400065c0803411008380040070200d49c02004003f1c080341149820000057020112540100035015c080352500924000057
  | 7, 2, 0 => 0x15008004000d40b0c5c0803411008000680570200d05c02004000e5ca104402004001100570200d04401000720d5c080341107c0f2ac057430340cc0300801001c08034020840003c1970200d008010002e02dc0d4ac1100801000d470200d044020052a015c0803411008011009c70202c0442400400015c0803411004402140570200d0440235462015c08034020040002c607
  | 7, 2, 1 => 0x200d044010012f015c08044020182724c057034110a00100044065c0806c022900100005704402004004b844015c540200d05c020044070200d044024b400015c0d044010002e350357020f8008011000b015c080341112c0003c057020d20440207800015c08034111d0ea0d40570201b384020000f015c0803411048010012c70200d050ad04801001c08034240040002c057
  | 7, 2, 2 => 0x200d0082100487015c08034110048307c0570200d0447400035015c1100813004400c40570200d004002140b015c0803411104011bc0570200d050a400440015c0803411018283540570200d0447007c0f015c080340209c6202c0571500804428004000c5c0803411009301000570341104c0110035015c08044020182909c1971680d0441500440015c08034110f401100057
  | 7, 2, 3 => 0x341104c0003c35015c0804402004004d4057008220a4010000b015c0804402004004d00570000803411000e7015854020f8044020044070200d0800010c0b015c0d044220a00100019702011008f403c31015c0d1f011009220000570200d04402004004cdc0840d210080100005702132044024c400015c1125402004001100570201406ca400400015c08034110dc000d4057
  | 7, 2, 4 => 0x200d045050801f015c0803402084200001970200d04402004404e5c54008010000b0c44470200d4e00200400015c0803411018270fc057034112181308000015c0803402194011000570200d008210041f065c08034111000f0d405704422004000d431015c084c8110080003c057021370440200400015c08034110084003d3670200d044013d435015c08035030080003c727
  | 7, 2, 5 => 0x20e20440200440015c08034112fd180d40570200d044a520cb4015c082981700806000057020110a42800400065c08034111c001040057020110a00100093015c08034110004d0d40570213c044020000f015c0803411004760d40570200d0453b08040015c08034110a0011000570200d044020e001101c0803411004004e8057020110080100093015c080341104801420057
  | 7, 2, 6 => 0x200d0447410035015c0803411004000fc0570200d0442400476015c08034110093d22c05700008034110081a0158000200d044020d80560ec0d044021000f015c0d04486080001b80570200d008010000b245c08034110f40107c05704402018270c444015c0803411004ea0fc0570f02c0440201800015c0803411008064700570200d0440222c0f015c080b01600801000057
  | 7, 2, 7 => 0x8034110a04003c0570200d0440609c35015c112182000031110057020110080100140015c080341109c620d4057150082981700801001c0803411008014fc0570200d044020193e015c08034114142809c0570200d0443d1000f015c0803421004000d419702011294002d031015c08034110040c000057034110080003c44065c0803411018920d4057
  | 8, 0, 0 => 0x1680803442008010000585180804401000350c40580200d044060a0011000580200d51411004400d40580f00d04402018200000580448600801000311100580200d044022fc012200580200d04401000400d40580000803411008011d80571dc0d044020040013805802144034110080110005802011008060a401000198151430200d044020040080200d044020044050805800008034111040107c0570200d50411008010006c8
  | 8, 0, 1 => 0xf14c03411008010000585280d0440204c010000580200d52c02004001740581514a03411008010004485240803411008011000581500803411008a50040080201100948004880000581f408044020182900005803411008060041f1100580201b04402018010000580200d008010004502c05802077034b10080100005802055034110084003c0580200d04428004200000580200d0500304801000058035470440204c01000058
  | 8, 0, 2 => 0x200d044860089e0000584300803411008013d4058530080341112c010000580200d008010006202c0581500d044020040003c4480200d05c020040007c05802077298113dc01000058000080b0020040002c0570214f034110080609c058150080341100801000c2815008034111c0020044080200d044025380609c05803402018210040011005802033034110000f0d40580200d38411024010000580214d0341100801000058
  | 8, 0, 3 => 0x5594a03411008010000580200d044025540100005802011008be0000f0c40580200d04470004000d40580200d0440227c010000580341100801001541100580200d044860082000005803411008010012c1100580207703411008010006080200d51c11008014200580201100806004270c40580200d54c11009520000580200d044020000f54405802150034110080100005803411008130040003c0581505a0200d04401000358
  | 8, 0, 4 => 0x8034160080600405702033034010003502c0580200d044010003510c0581f40803411008680000584305a0cc11008010000580200d56411008010000581500d04402018220040080200d04402560011000580000803411008bf4600570d0080cc0d00c020040080d008034111c00107c0580341100801080401100580200d044ea0000f0d405802011008290a0010000580200d04401001570d405802055034020044002c058
  | 8, 0, 5 => 0x20a60341119c010000580200d04402588010000580200d51c11008011000580200d045610080100005802160034110080003c0580200d044700080121c0580200d0440207c0f57c058578080341100801000058035530440200400110058034110040007c351100580341100801574001100585700803411004000d405856c0803411008010000580200d04402004005680580200d044ad0000f0d4058150081dc0d044020000f8
  | 8, 0, 6 => 0xd04402018271100571f40806c1100801000058020e104402018290040580200d044020047a1000580216603416008010000580200d0440200400594058034110094e0880100005843008034110084003c0580200d00c02004004440580200d04402004005903981500803411009630040080203303403044020000f80214d034110a0010000580000804429004000d40570200d044003640f0d40580207703411008010002e8
  | 8, 0, 7 => 0x341100801140001100580202c04402018010000580200d04402004005a80580207704402004005a4058020110040009c350c4058020f803411008011000580200d004ea0003502c05802011008060a40003c0580200d045680080100005802033034110080122c05803411008060800011005859c0803411004000d40580200d04402018015900580216603411008010000581505a020110080100031853c0d0440208801000058
  | 8, 0, 8 => 0x200d2b4010003502c0580216e03411008010000580200d044060a001000198150081dc0d008010000b8020112b4020a4010000580200d044020000f5b40580203303416008010000580200d044020044003c058034110096c00400110058000080440003c350c405702144034110080100019803411008015ac001100580200d044ad008880000f80010c02017008010000570200d008210040007c0580200d044020a001000058
  | 8, 0, 9 => 0x200d5d811218200000580200d5d411004000d4058150085d00d0440200400803411008012dc000d40580000803416004000d40570201100801000430c40580200d044025cc010000585c40803411008010007b81f40803411018280000580216003572008010000580200d04401000350fc05802160034020040002c0585c408044020a4010000580201100801001570c40580200d044025c0010000580203304402004005bc058
  | 8, 0, 10 => 0x1680d04402004005bc0580200d044021a00003c0580200d04401000355e80580200d044020180003c0580200d044ad0080122c0580200d04402004ea0000580200d3ac11024010000580217903411004000d4058044020040007c311100580200d00c112b4020000f80200d04402018001e80580200d04402004005e005843008034020044002c058034110080614801000058020112b4020000f0c40580200d0440200577100058
  | 8, 0, 11 => 0x200d04402004002e52c8034111c002004001380580200d0457e008010000580d008034110080609c0580200d044862b4200000580200d04401001640d40580200d0457d008010000580200d00c11008014200580200d044022900003c0580200d058ad008010000580200d044020017c03c05802077034170080003c0580200d044020057b00005800008004000d40b0c40570200d2b402004880000b80200d04401080001bc058
  | 8, 0, 12 => 0x540201b04402004007021840341100801100058020ad008010000b0c40580200d044020040060c0580200d04402608010000580200d60411008010000580200d044a2004000d40580214f03411004400d405802033034110a001000058020a603411008001880581f40803411008060e805802014044020000f0c40580200d04402004006000580210f034110080003c0580217f0341100801000058034112807000801000058
  | 8, 0, 13 => 0x200d044020040062c0580217504402004000c40580200d008a5408010000580000803417008011000576280803411008010000580341100801000aa1100580200d04402004006240580200d05016008010000580200d008680040002c058150086200d044020040081500803411008001000f80200d04587008010000580200d04402618010002e80200d044020040061405815008034e1044020044081f4080b01100801000058
  | 8, 0, 14 => 0x200d04402640010000580200d0458f008010000580341100801548001100581500804402004200003180218e03411004000d405800008034110182007c05702144034110080003c0580341163402004001100580200d044860084003c0580200d52c11008060040580200d044020018c03c0580214a03411008010001980200d10802004005a40580200d008010017c02c0580200d504111c00107c0580000804486080000c4057
  | 8, 0, 15 => 0x201101801000350c40580200d04594004400d40580200d41480008010000580cc0d044020044011005852408034110080003c0580200d044ad0a00100005864c0803411008011000580200d04402004006480580b0110080108000110058150a603411008010004485c408380110080100005803411004000d4b41100580200d044020040064405803411008060880107c0580210f034020040002c0580200d514110000f0d4058
  | 8, 1, 0 => 0x219903411008010000580000d04401100351100570201b04402004880000580200d044020008703c05866008034020044002c05865c0803411008010000580000803411008061d405703411004ea2dc000d40585c408034110a0010000580200d04402004001006c815008034111c0020000f8150086580d044020040081500803402004001000b80200d044020040065405802160034110093d0000580200d0458d1c00107c058
  | 8, 1, 1 => 0x3411008200000f1100580200d044026740100005800008034b1008010000570000804428004000c40570200d044010019c0d40580200d04401100353580580200d018280040002c058558a603411008010000580200d04470290010000580200d66c110092900005802144034020040002c0580200d04402668010000580200d04402004001c84580200d218020044002c0580200d04470008010002e8150080354b04402004408
  | 8, 1, 2 => 0x200d008010008702c0580204f04402650010000580000803411294002d005702011254020180100005867c0803411008010003980200d04470008010006c80200d04402004006780580341141402004001100584300803411008011d8058000540202c04402004007034112b402004401100580000803402084011000570200d3ac11008060040580200d52c11004000d40580200d04486008003640580200d044a3004000d4058
  | 8, 1, 3 => 0x803442004000d40570200d04406264010000580200d045a5008010000585180803417008010000580341100801000ab1100580200d045051c00107c0586900803411008010000580341100806088200000580200d044020044068c0580000d044020182209c0570201100801001a20c40580200d68411008010000585300868011008010000580200d51c110080003c0580201100994004400c4058000b80341100801000057
  | 8, 1, 4 => 0x200d044700041f2ac0580200d04402004006ac0580200d05c02004000d4058001190200d044020040070200d04406004000fc0580205503411004000d40580f00d04402004001000580200d045aa00801000058021a96a011008010000580200d0440169c000d405800008034110080003c7270000803411008062480570200d045a6008010000580001100801100311100571f40804401000350c40580004f0440200400110057
  | 8, 1, 5 => 0x200d044022fc0146005867c0803411004000d40580200d04402004006bc058021ae034110080100005843008034020000f02c0580200d0440207c4003c058021ad03411008010000580200d04402018011740580200d044020042e1000580200d044026b0010000580000803411008010002e70202c04402004880000580000803416008010002e759c0803411008010006c80200d04406004880d4058034e10440200400138058
  | 8, 1, 6 => 0x5300803411004400d40580000803402004003380570200d04402004006d80580200d044700081f03c0580200d05002005290000583844f04402004001100580501b04402004001100580000803402084010001976d40803411004000d40580200d04402004406d00580202c00c11008010000580f00d04470008010000586cc0803411008010000580200d6c811008010000580200d044026c4010000580200d044ad004006c0058
  | 8, 1, 7 => 0x8034170080003c057020a603411008010001980200d045050080609c0580200d04401000351740580200d00821004000d4058021ba03411008010000580200d04402004ea3580580000803411090010000570005402011004000d43176e4080341100801000058020eb04402004000c405815008034e1044020000f86e00804402004000c4058020110040003c350c40580201100806004880c40580200d044026dc01000058
  | 8, 1, 8 => 0xcc0d044020000f1100580200d1c0020041f02c0580200d044020041f1880580200d04402100c203c0580200d6a411008011000580200d044016f0400d40581687d03411009bb0000580207703402004002040580200d044021d0000d405802077034110080609c0580215313c11008010000580207729811008060000580200d044c30042010005800008034110041f2ac05767c0804402004000c40580200d2007000801000058
  | 8, 1, 9 => 0x2d80d04402004001000580200d05011054010000580200d0447000801001be80000806ce1008010000570003c03411218200000570341100806004881380581500803411008a40040080200d045bd008010000581dc0d05011004001100580200d04486008010003986d40804402004000c40580200d38411008010006c804402004000d43111005859c5a03411008010000580200d00821004001880580202c0440200400368058
  | 8, 1, 10 => 0x21bf034110080100005802011008010005d0c40580200d0440003c353580580200d04486104200000580200d044021040100005802077044023dc01000058020a60b01100801000058000080341112c010000570003c03411008010009170200d04401080003580581500843c0d044020040080200d218020000f02c058020e204402054010000585300804402004400c40580201100488000350c4058021600341700801000058
  | 8, 1, 11 => 0x8034020840003c0570200d0440200440710058430081dc11004000d40580200d650010003502c05870c0803411008010000587080803411008010000580cc0d008010000b1100581f40803411004000d46c864c08034020040002c0580341141402088010000580214f0341121820000058020a6034420080110005870408034110084003c0580200d00801100c202c0580214f03416008010000580200d7001100801000058
  | 8, 1, 12 => 0x2011009940000f0c40580200d04401080004100580f00803411008011000581680803411008011e4058021c903411008015f00580200d044060042007c0580201172002004000c405800011008290040011005771c0803403008010000580200d04402004007180581dc0d0440208801000058035471f011008010000580200304401000350c40580201121801080000c40580200d04402004004700580200d0440200400714058
  | 8, 1, 13 => 0x200d0580265001000058000110080003c311100570003b03411008010000570214104402004400c4058020a903411008010000581687d03411008010003980200d04402004404600580200d0440272c01000058044020040009c311100580000803411008271880570200d044020040007cbc80207703411009300000580000803411009220000577280804402004000c4058150080354504401000358021a906c1100801000058
  | 8, 1, 14 => 0x355316011008010000580204f04402005520000580200d044460040007c0580200201829084010000587380803411008010000581f40804402004000c46c80200d051cd0080003c0580200d044460084003c0580f00803411008060000580214f034110a0010000580200d05002048010000584303403411004000d40587300803411004000d40580200d044410a0010000580000803411008ac0040570200d044bf004400d4058
  | 8, 1, 15 => 0x1687d03411004000d40580200d044020040074805803411008060880109c058000b6034110080100005702077298110080003c0580200d04401100352ac0580000803411118001140570200d044a5004002d005800008034111c00107c0577440803411008010000580200d045d000801000058000020040002c311100570200d108023dc0100005800008034110040021405773c0803411008010000581500d0440200420000448
  | 8, 2, 0 => 0x200d044020040075805851808034110084003c058021d5034110080003c0580200d045d4008010000580d00803416008010000580200d74c03008010000587300804402004000c40581680806c11008010000580200d04486080004100580200d044020180107c0580200d008010002e02c05803411008a2004001100580200d044700080609c0580200d04401000750d40580200d044286500100005853c0d0440200440110058
  | 8, 2, 1 => 0x200d04401000357680581f40803411008004600580200d0440003d5f0d40580440201801000311100580200d04402004201000581510c0200d008010000b80200d04401764000d40580200d04401000357600580200d75c110080100005802077298020040002c0580200d044022f8001140580200d044020049e10005802011004200001f0c40583c408034110080003c0580200d04402005291000586380d0440200400110058
  | 8, 2, 2 => 0x202c03411004000d40580200d05003008011000580200d044060a00107c0580200d77411008010000580200d044010001f0d40580200d058010001f0d40580200d044010003577005876c0803411008011000580345850411008010000580200d044700001f03c05853008034010003502c0580200d384111c00107c05853008044020a40100005816808034112b4011000580200d044021000f0d40580000804402004001a4057
  | 8, 2, 3 => 0x200d04401080002a80580200d04402018013080581680803411004000d439800008034110080609c057169b803411008010000584300803411090010000580200d044010003577805853008044020000f0c40580200d044020189e0000580200d54c1127c010000580200d04401000920d405851808034020044002c0580f0080b011008010000580200d044c3004002ac0580200d4ac11008010002e8034111c00208801000058
  | 8, 2, 4 => 0x200d0440209c4003c0580200d04402005e100005850c0803411004000d4058020a66201100801000058020110080003d5f0c40580205f0341100801000058000540200d05c020040070201100801000317600580200d04401780000d4058020a603448008010000580200d00806004003200580200d008011003502c058020a6034420080003c05877cc103411008010000580200d044021000f1880580200d044021a020000058
  | 8, 2, 5 => 0x201406c030080100005802141044020000f0c40580200d044a5004000d40580200d04402004ea2ac058034110080169c001100580200d04402004007980580200d04402001e503c05800008034110f4010000574303c0341100801000058021e403411008010000580000d10802004001100570200d044c30080003c058020e104402004001a405878c0803411008010000580200d044020000f7880580200d04402004405a4058
  | 8, 2, 6 => 0x200d0080109c4002c05867c080341100801001be81f40803411008061000580f008034020040002c0580200d384110080609c0580200d0440279c011000580000d04413004000d40571500803486008010000b81f40803411009290000580341100806004881100581680804402004000c43980200d04401000c20d405800008034110182809c0570200d04470004400d40581f40803527008010000580005a0341105401000057
  | 8, 2, 7 => 0x2077034110000f0d4058169ca03411008010000580200d04402018dc0000580200d04486008500000580341101822004000d40580200d04402048011000580200d04402004007adb087a80803411008010000580200d04402004be1000580200d044027a40003c05800008034021000f02c0570000803411008011013670200d30c020040002c0580200d04401080000b81f8021e80341100801000058000080341100930000057
  | 8, 2, 8 => 0x200d00801001f002c0580000d044220a0010000570219b04402004000c40580200d044022200f57c0580341100488000351100580200d04563004000d40580200d05011008010010080200d04402004271880580200d04401000352d00580200d044020a001100058020770341400c0100005802011008a5004000c40587bc08034020040002c058021ee03411008010000580200d04402004007b40584300804402004007b0058
  | 8, 2, 9 => 0x21f2034110080003c0580217403411004000d405803411720020040011005843008034111c00107c0580200d044020184003c0580440201822004000c40580200d04402004ea1000580200d00821004880000580200d044027c4010000580200d04486294000d40580200d5d811008011000580000803411004400d40574305a1dc11008010000581687d03411008010006c803411008010005d110058034140440204c01000058
  | 8, 2, 10 => 0x200d04470008013a80580200d04402004407b0058150081dca6044020040080200d04402004007d00580207703411218200000580440200488000311100580207703416008010000580200d04402004403640580201100801000b40c405876c08034110080003c0580200d04505008010000580200d04401000357cc0580200d04446004000d40581699803411008010000580200d04402004004f80587040804402004000c4058
  | 8, 2, 11 => 0x200d044001000f0d40580200d04402018003640580200d38411004400d40587d80803411004000d40580202c04486008200000580200d0080003c3502c0581514c0200d044010003580000803411008ee00005700008034112b41200400703402650010000b1100580200d045f5008010000580200d044020040007c6c815008034020040007c0b80200d008060044002c0580200d044020000f2e40580200d04402004002ac058
  | 8, 2, 12 => 0x200d04402004007e80580000d044020044e1000570200d04401000353180580200d04402668011000580200d04474000353580587e40d04402004001100580200d044027e00003c0581f408034110084003c0580201100420000350c40580200d04402004406c00580200d045050a0010000580200d045f700801000058150f10200d044020040080200d0080003c4502c0580200d0440107c353580580218803411004000d4058
  | 8, 2, 13 => 0x200d04402004007ac0580f00d044020040007c0580200d7f4110080100005802011008001000f0c40580200d384110081e0000581f408034020044002c058020e104402004400c40580200d7f0110080100005802011004002e4350c40581f408034e1044020180580200d044010800010c0580200d044861c00107c0587ec0803411004000d40580200d044020180003c1980200d044700000f0d405843008034110080609c058
  | 8, 2, 14 => 0x200d045a6008011000580200d04402004003ec6a81503c0200d044020040080000804402004000c41970200d04406004ea0d40580214a034110084003c0580200d04486080001000580200d0440120c000d40580200d1c0010003502c0580200d04401000620d40580200d218020800002c0587fc0803411008010000581dc0d04402004401100580200d044020480003c0580200d044027f8010000580200d0440261801000058
  | 8, 2, 15 => 0x200d008280040002c0580200d044023a80003c058020f804402004403080580341100801002021100580200d0447000801000058021ad03411008011000580200d5d8110080003c0580200d04402804010000580200d04402054060000580200d044060a00109c0580000803411008010b84070200d04401000270d40580200d04402004404440580205503411004400d40580200d04402004008000580201100801000c60c4058
  | 8, 3, 0 => 0x200d40c11008010000581514f03411008010004480200d044026dc011000580216003411004000d405803411008010004e0d40580d00803403008011000580200d044a200420000058150081dc0d044010003580220603411008010000587bc080341128c010000580200d04401814000d40580220403411008010000580200d044280040010005802070008010000b0c40580000803411008011006c7022030b01100801000058
  | 8, 3, 1 => 0x2179034110080100005802077035450440100005803411218020880100005882408034110080100005802011004ea000350c40580200d82011008010000580200d04402004000fc0580200d384110000f0d405800008034110080122c0570200d044a5000352d00580200d044700a0010000580200d044020040081c0584300803411004400d40580200d008060000f02c0580200d3ac110081e0000580201b0440200400444058
  | 8, 3, 2 => 0x803411008380040071f408034020000f02c058020e1044020000f0c40580200d008010000b6c0058021df03411008011000580200d044a4004000d40580200d044a3004200000580200d008010020a02c0580200d04402004000b8358021cd04402004000c40580200d04468004000d40580200d04406004000d40580200d04505008014100580003c0341100801100057020a603411008060001986d40813c1100801000058
  | 8, 3, 3 => 0x221003411008010000580201100868004000c405883c0803411004000d40580000d044012dc000d40570214403411004000d40580220e034110080100005802003044ad008010003180200d044020540003c0580200d38411218200000580200d83411008010000581dc0d044020000f1100580200d008010006f02c05800008034110a0010000570200d04402004407180580200d044020000f83005882c080341100801000058
  | 8, 3, 4 => 0x201100801002140c40580200d384110a0010000581500804402004001003180200d698020040002c0580200d384110083800400884c0803411008010000580207743c11004000d40580200d04401000870d40580200d044c3008013080580200d008150040002c0580200d05002005520000580202c044023dc010000580214a0341100801000398020a6034e1044020180580200d84811004000d4058844080341100801000058
  | 8, 3, 5 => 0x200d0440285c0100005815008034e1044020180180202c04402104010000586200d04402004001100580200d044010003585805802016028110080100005843008034110000f0d40581500804470008010003184303403403008010000580200d51c11004000d40580200d04402004008540580214504401000350c40580000803402004000b80b764c0803411009bb0000580341100806004001380586e00803411004002e4058
  | 8, 3, 6 => 0x4300803411218200000580200d044022fc001880580200d044700041f0d4058021df034110080003c0580ec0d04402004001880587bc0803411008013d40580218e03442008010000580200d86811008010000580200d04402018201000580200d044021040003c05859c0803411009e00000581680803411008013d40580000803411218003640570200d86411008010000580200d0440107c400d40580200d044020000f860058
  | 8, 3, 7 => 0x200d044020000f3580580200d04402004008740580200d30c020044002c0580200d044023544003c0580200d4ac11008010000580202c04402004000700581f40803411008010002e80200d04401100c20d40580200d0461c0080100005816808034110084003c0580200d044021011803c0580200d0094e0040002c0580000803411008063540571f408034110080607c0580200d044020061b0000580200d0080608401000198
  | 8, 3, 8 => 0x11004000d4311100570200d04402000b003c0580200d0458d004002a80580200d044010003587805800008034111d0000d40570cc0d00c11008010004480200d04402018270d40580200d0451e008010000580202c04402004201000580200d04402004405bc05800008034111c01f03c0570000829811008dc0000570200d04402004001b80581500838411008010003180200d218010003502c05843008034110a001000058
  | 8, 3, 9 => 0x803411008ee1000570200d0443d004001880580200d008010804002c0580200d04406004002140580200d04402004402ac0580200d0440007c0f0d405803403044ad0080100044815008034020040003c0b80200d044010800007c05800008034e9008010000570200d04505008011000580200d008010010402c0580ec0d0440201801000058150085280d008010000b802011004000d4d60c40580200d0440201827188058
  | 8, 3, 10 => 0x1687d034112b4010000585180813c1100801000058034112b40204c0003c058150088840d044020040080200d008010015f02c0580200d044022f84003c0580200d04402004008800580202c03411218200000580200d044860800007c0580200d044a50000f0d40580200d044a500420000058021a804470008010000581500803411008010003a80200d044700180107c05887c0803411008011000580200d0453b00801000058
  | 8, 3, 11 => 0x200d04402024010000580200d044460000f0d40580200d044020044010c0580200d044020040088c0580200d0443d018010000580200d04402004003080580200d04401001180d40580200d04401001e50d40580200d044700080110005800008034111000f0d40570200d0440109c400d40580200d044410042007c0580200d04402000f403c05802033034110084003c0580200d044020000f5bc0580200d0440288801000058
  | 8, 3, 12 => 0x200d04406004400d40580200d04401278000d405800008008011000b0c40570200d5d411008011000580000803411008011000570200d00c11008ac0040580200d0440200400100198020eb34811008010000580200d384020040044405859c0803411008011000580200d04401001f00d40580200d008bf0040002c0580200d04401000d50d40580200d04402890010000580200d04406000270d4058570080341100801100058
  | 8, 3, 13 => 0x200d04428004000d405859c08034110080003c0580200d04402018013a80580200d04402004830000580200d044012f8000d40580200d04402004001880580201100400100350c405857008034110080003c05802002004000d40b0c40580200d04402004000d40580200d044700080003c0585180803416008010000587d808034110080100005800008034110a00110005700008044020a40100019700008044020040024c057
  | 8, 3, 14 => 0x200d0440201801000058034112180204c010000580200d044280040009c0580005402011008011003170200d04401000d90d405800008034860800002c0570200d04402004008980580200d00806194010000580200d04486008001140580201100812004000c40580200d04468004200000580200d04402894010000580200d0442800400188058034580440201801000058020020040009c0b0c40580200d044020182007c058
  | 8, 3, 15 => 0x200d04402004008a00580200d04401000b435805815008044020040009c3180200d0453b008011000580200d044010801f1000580200d044020041f2ac0580200d044020040089c0580200d045a6004000d405802055034110080003c0581500804402004000d43180200d044060a00100005883c0803411008010000580200d045050080107c0580000803411004000fc0570200d0459d004000d405802002018010000b0c4058
  | 8, 4, 0 => 0x200d04402000c203c0580200d044022b0010000580000803411018270d40570200d04402004008a80580200d044020182809c0580200d0443d008010000580000803411008740000570200d044060041f0d40580201100801101180c40580200d04432008010000580200d04428004002140580200d04402004403080581500804402018010003180200d044010011c0d40580200d044028a4010000580200d0440200400214058
  | 8, 4, 1 => 0x200d045a60080609c0580200d04505004000d405800008034110084003c0570200d04402004401880580200d044028ac010000580200d04402004400d4058
  | 9, 0, 0 => 0x5180803411008060040001654c0214f0341100801000059000080341121802080000160000200d044027e0010000580200d00c11008010001f016408034112b4020040010005902033034111c002004000164000200d04402004005a405800008034110080009c0f0160001f40803411008011000580200d3841100801080000164340200d04402650010000590000803411004001003501600803411008012200007c059021f92980d04402004000164000200d008010003502c058
  | 9, 0, 1 => 0x8035cd044020000f0160000200d04402048010000580000803411008012f80001600000008034020000f02c0570200d044702b402004000164080341100806004000d4059000080440200400100310160000200d008010002702c058020a60341100801000750164001f40803411008060000580000803411009e7004000160000200d04402004008b0058000080341100806004000660000200d04402004dc00005867c5a0200d04402004000164000200d04470004000d4058
  | 9, 0, 2 => 0x803411008013a80001600803411008060040009c059430080341100801001f00164000200d5d81100801000058000000200d0440100035015c000200d044020062d0000580200d66c0304402004000165ef43008034110080100005900008044700080100031016000000540200d044020044070000803411008011000f016008034110080600400188059000080341100828004000160000214a03411008011000585300803411009940040001640843c0d04402004000d4059
  | 9, 0, 3 => 0x5180803411008010000f0165c70d008034110080100005900008034e104401000350160000200d00c1100801100058000088b80d04402004000160000200d008060040002c05802033034e104402004000164000200d04402004007b00580000d5041100801000440160005c4080341100801000058000080341100801000d90160000200d04402004881000580200d04402004000b81f0164080354104402650010000591f4080341100801000350164000200d044020180003c058
  | 9, 0, 4 => 0x85280d044020000f0160000200d5141100801000058000080341100815004000160001dc0d04402004001100580200d54d4104402004000164000200d04402004008300580007d0200d008010000b016000020e104402004000c40580207703411009940040001640803411008010000f1140590200d044020040003c35016408034e1044ad008010000598bc340200d04402004000164000200d04402004006c00581f4080341100801000270164085280d04402004000d4059
  | 9, 0, 5 => 0x8c0340200d044020040001662f0200d504110080100005902077034110080100154016400000540200d008010000b70d0081dc0d044020040001645a0200d044020040007c0591f4080341100806004000164000214a034020040002c058000000200d04402004000b9c080340304402004000d4059001b80200d04401000350160080341121802004200000590214403411008060040001654c0200d50411008010000590200d00c1100801000c60164000200d045a600801000058
  | 9, 0, 6 => 0x530081dc0d0440200400016408034111c002650010000590200d04402018010000f01650c0200d044ad008010000590000803402004880000b0160000200d04402006310000580214a0341100806004000164000200d00c110080003c0580000803411008010003a016146020a603411008010000590200d00c1100801000270164004300803411004000d40580200d04402650010004001640002184034110080003c0580214f034111c002004000164000d0080340300801000058
  | 9, 0, 7 => 0x200d044700041f015c088840d3841100801000059000080341100801000d601600803411218ad008010000590200d00c1100806004000164001680803411008011000581f40803411008010000f016408035760448600801000059000080341100801101180160000200d044c3008011000581f4085280d04402004000164081dc0d50411008010000590d008034110080100040016400021df03411008010000580200d04402004200001f0164000200d0440210401000058
  | 9, 0, 8 => 0x200d0440201827015c0803411008012200003c05900008034110040007c350160085280d0440200488000059168080341100801000350164000200d044020042010005864c7d0200d04402004000164080cc0d044020040007c0595714c0200d04402004000164000200d04402004002c00581f40803403044020040001654c0200d0447000801000059000080341100801001040160000200d044020180107c0581f4080341100801220000164000201121802004000c4058
  | 9, 0, 9 => 0x518080341100801080000164081dc0d04402004001000590005a0200d044020000f0160000200d044020040057c058000080341129401000350160000200d04402004006f00581680803411008010002701640071c08034110080100005800008044020040007c3101607d020a603411008010000590200d0458d1c0020040001640803403044020040003c059021442980d04402004000164085280d00c11008010000590200d044ad008010001f0164000200d0440200450000058
  | 9, 0, 10 => 0x168080341100806004000164000200d044020800003c058000000200d0440110035015c08034117200265001000059000080cc0d04402004400160000202c04402004200000580000803411008010016f0160000200d04401000352d00580200d0447000801000ab016408034112b4020063200005900008034116340200400016000034112b40204c010000580005a0200d008010000b0160080341141470008010000590200d0440200420000350164004305a0341100801000058
  | 9, 0, 11 => 0x803411008be0000f01600803411008013a8000d40590200d044020180108000016400020e113c11008010000580000803411008060042701600863877034110080100005902077034e104402004000164080cc0d04402004000d4059001460200d04401000350160085d00d05011008010000590200d04470008010004001640087c080341100801000058002300200d04402004000160000200d04402004002ac058020a60341100801220000164000200d0450500801000058
  | 9, 0, 12 => 0x2160034112b402004000165cc530080341100801000059001670200d044020040001600000008034010003502c0570015c0200d044020040001600002033034020040002c0580200d04402650010001f0164000200d044700080100005800008034110040009c35016000020770341404401000058000541680803411008010020080cc0d044020040009c059001460201100801000310161460200d050110080100005900008034110080100040016008034112180200400410059
  | 9, 0, 13 => 0x85280d044010003501607d0200d05011008010000590214f034110080100035016408034112b4020040021c0595180853c0d04402004000164080340304402004200000590200d045a6008010002701640000008034110a0010000570000853c0d04402004400160088cc0d00c11008010000590000803411018010003501600000008008010000b0c40570203303411008060040001640803411008060a00100005900008035750440200400016008034e10447000801000059
  | 9, 0, 14 => 0x803402650010000b016008034112187000801000059000080341121801080000160082980d04402004005a40591f408034110081500400016408034eb3841100801000059000001500804402004000c5c0002011008010000f0c40580200d04402004000d4d60164080341121802004001000590214f03411008010002701640803403044020480100005959d0c0200d044020040001640803547044ad00801000059000081540d044020040001610c0200d0447000801000059
  | 9, 0, 15 => 0x80341111802004000160000000803411008011000571680803414044020040001650c0200d044860080100005916808034112b402004000164001680803411004000d4058000080341100801000c20160000200d0447000801100058000080341100801000920160000202c03411008010000580000803411008010001f01607d0200d04402650010000590200d3841121802004000164001687d03411008010000580000803411004200001f0160000200304402004000c4058
  | 9, 1, 0 => 0x200d0440210401080000164000200d04402018010000580200d050112b40200400016408034111c002018010000590200d04486008010001f0164000200d044020040009c058000080cc0d04401000350160000200d0440200400188058000080341100801000350160000200d044700080003c0580200d04470008010002701640803411008010000f57c059000080440200420000310160080340304402004002c00590200d045050080600400016408034111c002004000d4059
  | 9, 1, 1 => 0x80341100801000270d4059000080341100801001f00160000200d0440200400354058000000200d044021000f015c08034110080108000100059430080340304402004000164000200d04402004400d40580d0080cc0d04402004000164000200d0440200440308058000080354704402004000160080340304402004001000590000803411018280040001600803411008010004003c059
  | 10, 0, 0 => 0x200d04402018010000580200d044020040009c0580200d04402004000d40580000803411008011000570200d044020040007c0584300803411008010000580200d38411008010000580000803411008010000570200d04470008010000580200d04402004001000580200d04402650010000580214f03411008010000580000804402004000c40570200d044ad008010000580000803411004000d4057020330341100801000058
  | 11, 0, 0 => 0x80341100801000057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 94
  | 10 => 84
  | 11 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf480f5a6edac8f76b9b4c8f7fbfdbffffffffffffffffffffffffffffffffffffffffffc2250924582000081ffffffff36f2bffffffffffffca8cffffffffffffffcdefff96fcb7ff066666649f24f56790e49f4e7a7d5feaaaaafc1fe1fabbe2fc772bb87ee6aaaaaf1fb8fb2a7cef1cf6a7bec9f
  | 0, 1 => 0x5555540f80781510740e23511e046555555f83fc3f577c5f8ee5770fdcffc03fffa24a03fffc49003ffe950933333138c9cd73c4d13b953ca35f30f0f0eda001ff0bb50017f0b4802ffa007ad3449407bb5892007bfd2a133333324f927ab3c8724fa73d3eafffffe049224a2bffffffffe0008008
  | 0, 2 => 0xf0c0f125eda00f44adb680f4b7fd07a7a7ad3fffe47bb5fff74fbfffeff33322245925ab3c8724fa63916af7f9f9fb6ffffd5fed7fffd3fffffffffff024912515cfb5edbff000400466666649f24f56600649c06603d583c3c3c497ff803d12bffa03d2dff413333363871c67398d63b2539219e0
  | 0, 3 => 0x44444483c41c8432148269434f20fd55555f83fc3f577c5f8ee5770fdcfc203c493b6803d12a6d203d2cff40aa00af1d98590a7ce30890a7b6c97fc00fdb689280ff6b12400fffa542000001c02e02c01701c02c0160b04fffffffffffffc2250924582000081ffff9db7edbfffffffffff9e9f57f
  | 0, 4 => 0x3805c05802e03805802c1609ffffffffffffffe6f7ffcb7e5bff83c303c497b6803d12b6da03d2dff4199999927c93d59e43927d39e9f57fff88fffeedaeaffff9b5c8fffbffbffff81248928afffffffff80020023c3c3c497ff803d12bffa03d2dff4111111120c90d51c41123911c83573
  | 0, 5 => 0xfffffffffffff4bb56cb7f4b4f22ffffffffffffffa5dab65bfa5a7917ffffe2b65db5fd2ed5b2dfc29148b7ff11fffddb5d5ffff36b91fff7ff7666664e3c71cc63394e26d636f30fffffc56cbb6bfadfbbe7bf8522916ffc03fffa24a03fffc49003ffe950999999927c93d59e43927d39e9f57f
  | 0, 6 => 0xffffffffffffffffffffffffffffffffffe3fd1fd3fe8fe3fd3fe9f4fb0cccccdb06d854c378db058c2c1501ffffe6dbffe2bfffffffffe96ffa8fffffffffffffffff36d16fffa5627fffffffcdbcafe6f7ffcb7e5b2a0003fc0005db5fc0003b6ffc0016af7f999fb6fdb7d5fed7b6fd3fffffff
  | 0, 7 => 0x3333336c1b61530de36c1630b054000000040220240110040240120904f3333324f927ab3c8724fa73d3eaffffff15b2edafffffffffff1c8b57bffff024912515fffffffff00040042aaa81c4ae2aca9f3bc73d8162b06fffff3b6fdb7fc2250924582000081fffffffffffff9f6bdb7ff9e9f57f
  | 0, 8 => 0xf0f0f125ffe00f44affe80f4b7fd06eeeee4ff27f5ef93e4ff5efafd7fd1111100e0060104050088504380180001fb6ddb5d4000000001fff7ff71111100c00601100600c021010040785078927fd007a255fa407a59fe8377777e7ff3fef7f9fe7fef7f7fbff555550e04704d58310e3095841360
  | 0, 9 => 0xf500f7ae89280f7ef12400f7fa5427fff81248928aadfbbe7bf800200211111100e0060104050088504380180001fb6ddb5d4000000000b7b6cd7cccccc93e49eacf21c93e9cf4fabfddddddbe1df1b844a1248b04000103ff33fffea6e8bffff6dfa7fffb7d9e1ebe24bffe03e895ffd47e96ffa8
  | 0, 10 => 0xffff8a5932d37fffffffff8c048b466666649f24f56790e49f4e7a7d5fffeabfffaaea9bfffe5d613ffeb7c80000000000001eed7b6dd3effffbfff08fffe892a2ffff12500fffa5627fff81248928afffffffff800200202c2c2b60001fc2ad00057829000a751515360ff0d55cd17e3915dc3f73
  | 0, 11 => 0xff0afffe892a6ffff12504fffa5622a2a2ac3ee3e429b1bc734a9efb27c28282140000982040004102000081e9e9eb4ffff91eed7ffdd3effffbfeeeeeff3ff9feeff9ff3fdefeffbfffffe76dfb6fffffffffffe7a7d5fffffeafe5ff5ff3ed7b6ffe3916af7fffe049224a2bffffffffe0008008
  | 0, 12 => 0xcccccc93e49eacf21c93e9cf4fabf999999b60db0a986f1b60b18582a03c3c3c497ff803d12bffa03d2dff401e1a1db4003f6176a002f6169005feeeeeff3ff9feeff9ff3fdefeffbf800000000000000000000000000003c3c3c497ff803d12bffa03d2dff41ffffffffffffe11284922c1000040
  | 0, 13 => 0xbbbbbb7c3be37bcdeb7d96bcb0df000003a934494000000000038dd2a13c283c492ae803d12a5d203d2cb741ffff57f2ffafe11284922c1000040bbbbbbfc7fe7f089424916080002000002a0340140000000000288d021003d40005db5640003b6bec0016a77dddddfe7ff3fddff3fe7fbdfdff7f
  | 0, 14 => 0xffccffffedbeaffffdb7e9fffffffaaaaabc7ee3eca9f3bc73da9efb27d54015e3b70b614f9ce11614f6d92f777777f8ffcff7dfd7fbbd7de3ff3bbbbbbfc7fe7f08942491608000207ffffffffffffa4cab259ba4870133fffc092449455265592cdc0010011bbbbbf3ff9ff7bfcff3ff7bfbfdff
  | 0, 15 => 0xfffffffffffff0894249160800020111111f02f82e117c1f02e1170b84ffffeafe5ff5ffffffffffebb97ef7fffe049224a2bffffffffe0008008fffffffffffff0894249160800020555555f83fc3f05781e0ae0560b14d55555e3f71f654f9de39ed4f7d93f555556e07706d59b16e3295941b60
  | 1, 0 => 0x5555578fdc7d943a568a7b434f20ff77777f9ffcff77fcff9fef7f7fdfccccccdb06d854c378db058c2c15001e141db40014c176a002081690044777777efdf7dd73ff7ee7f73ff74f80000000000007bb5edb74fb7bfeec3c303b68007a82ed4005a42d200bfe1e1e24bffc01e895ffd01e96ffa0
  | 1, 1 => 0xffff024912515fffffffff30b454400007edb76d750000000007ffdffdccccccdb1ff9fcc378db058c2c7fe7551150e04304558310630158413605555578fdc7d953e778e7b53df64ff8687892fef007a257df407a5bfe83ffffeff7ffdfc2250924582000081ffffffffffffeb7eef9efeb7becdf
  | 1, 2 => 0xaaaaa87023826ac1887184ac209b07fff81248928afffffffff80020023fc03fffa24a03fffc49003ffe9509ffffdff7ffbfe11284922c100004000ff000176d7f0000edbff0005abd80000040220240110040240120904ffffe2b65db5fc2250924582000081fe01fffd12501fffe24801fff4a84
  | 1, 3 => 0xcccccc93e49eacf21c93e9cf4fabfc44445c83e43d47705c8ec4760f5cfc3c3c497ff803d12bffa03d2dff41ffffffffffffe11284922c1000040cccccc93e49eacf21c93e9cf4fabff8787892fff005a255fe405a58fe833333324f927ab3c8724fa73d3eafffe01fffd12501fffe24801fff4a84
  | 1, 4 => 0xffff024912515effdffbff00040047fd57fff7fd7f7fffdfaee7ffdffdeeeeeeff1ff9fefbfaff77afbc7fe789898907c93918e43925d38e9f53fcccccc9380180cf21c93e9cf4e00666226649e20e46790a4134e7a7907ffc0ffffa24a57fffc4905bffe9509fffe049224a2bffffffffe0008008
  | 1, 5 => 0xf080eda000ea0bb5001480b4802baaaaabc7ee3eca9f3bc73da9efb27ffffffffffffff3ed7b6fff3d3eafffffffffffffffffffffffffffffff2222206003004201806004202010066666649f24f52590a41b4a5a7917ffc03fffa24a03fffc49003ffe9508ee00efdd12500e7fe24800e7f4a84
  | 1, 6 => 0x777702491251573ff7ee7f00040047fffc52c9969bfffffffffc60245a3fffc092449455665d93cdc0010010444446c03602841b06c0284140a00ffff024912515fffffffff00040047878f892fff00fa257ff417a5bfe83c3cfc497ff857d12bffa5bd2dff40aaaaaf1fb8fb2a18cf1c24a12ec80
  | 1, 7 => 0xaaaaabf07f87eaef8bf1dcaee1fb9aaaaabc7ee3eca9f3bc73da9efb27ffffc092449457ffffffffed2d375000000000000016895269016961ba0ffccffffedbeaffffdb7e9fffffff800000000000000000000000000003ffffffffffffce378db458e2c1581fffe049224a2bfffffffff4849328
  | 1, 8 => 0xf0a0eda000fe0bb50015c0b4802b800000000000001908003481a4007fd603debbb6b23dfbe6d323dfeff6ffe01fffd12501fffe24801fff4a84eeeeecf3e79eeef39cf3edef6fbbfc4444408104114600408c046004583fffc092449457fffdfbdfc001001199999927c93d4920280642921c04c
  | 1, 9 => 0xfdb6edaea000000000fffbffb8585852c0001b844a0008b040001000001d69b34b20000000001cfedd2eaaaaaf1fb8fb2a7cef1cf6a7bec9ff700f7ee89280f7ff12400f7fa542007e0000bb6b5000076df48002d5eff803ffda24a03ffec49003ffe95081e1e1db4003fe176a002fe169005f
  | 1, 10 => 0xb66a9b4c8b6f1fd9888889860c30888631860908482203fffff1fe8fe9ff47f1fe9ff4fa7d9fffe049224a2a976ad96fe0008008aaaaa87023826ac1887184ac209b07f807fff449407fff892007ffd2a13ffffffffffffc2250924582000081fe17fffd1256ffffe24a2dfff4ac4
  | 1, 11 => 0x777702491251571df76e3700040047ffffffffffff844a1248b04000101dc01dfba24a01cffc49001cfe9509551157e0db0d55df1363915dc3f73b0b0b1247fe00b44abfc80b4b1fd0003b80008928a80003251b80020021ddddddbe6de55c77ddb8ddc6f9519eb41ef5dff5b1efdf7e9b1eff7fb7
  | 1, 12 => 0x666667639b19461d97623561ae5067a7a7ad3fffe47bb5fff74fbfffeff333220448248b3c8724fa630122d00001fb6ddb5d40000000009696457cccccc93e49eacf21c93e9cf4fabfffe67ffff6df57fffedbf4ffffffffd7d7debffff67dfbfffbefdffff7ffe01fffd12501fffe24801fff4a84
  | 1, 13 => 0xf0e0f125ffa00f44aff680f4b7fd05555547833c37571c478e65730ddcc0003f6dbb6ba8000000003ffeffef99999927c93d59e43927d39e9f57ffffffffffffffffffffffffffffffbbbbbbf7efbeeb9ffbf73fb9ffba7fc3c3c697ff923d9abffb23dbdff6799999927c93d59e43927d39e9f57f
  | 1, 14 => 0xcc88cc92e48eacf21891c8cf4babbffddffff7ff7f844a1248b0400010155555e3f71f654f9de39ed4f7d93eaaaaa91f88f92a64e91cd6a6be49ff5f5a3a97fd59f7efffefba6e5f9d807e8000bb6bd800076dfd8002d5effffd1b2f59777ffffffffd0d3c83e0001fb6ddb5d4000000001fff7ff7
  | 1, 15 => 0xff00fffe89280ffff93480fffadd27f807fff54d517fff892007ffd6f903c3c3b68007fc2ed4005fc2d200bfffffffffffffe11284922c1000040fffffffffffff089424916591a0627fd57fff7fd7f7fffdfaee7ffdffdd55540a25515654f9de39ec0914837ff11fffd53545ffff26b01fff5be4
  | 2, 0 => 0xcccccc93e49eacf21c93e9cf4fabf80000000000007bb5edb74fbfffeffffffffffffffffffffffffffffffe88888f07b83b087c2f04f2879ec1ff4f4f527fff80f54bffea1f5bffd6585858923ff005a255fe405a58fe800000000000003ddaf6dba69b97e77ffffffffffffe11284922c1000040
  | 2, 1 => 0xff33fffe9b695ffff36c16fffa5427e447edb76d757fb5cdae47ffdffdffffc092449457ffffffffc0010011ffffffff36f2bffffffffffffca8c5555570f9879151c770e33519e4467e007edb449407fb5892007ffd2a13c3c3c497ff803d12bffa03d2dff40aaaaaf1fb8fb2a7cef1cf6a7bec9f
  | 2, 2 => 0xff01fffe89281ffff12402fffa54266666649f24f56790e49f4e7a7d5fff3f3f6de6de03fdaffffa7fff9519fffe049224a2bffffffffe00080083333336c1b61530de36c1630b05407ffffffffffff844a1248b040001000c0c0920000540250000580000000767676f836c6e71bc6da2c7160ac0
  | 2, 3 => 0x5555540f80781510740e23511e046777777f9ffcff77fcff9fef7f7fdfc03fc0005db5fc0003b6ffc0016af6666667d8becba65fc7d8bc65e2e93f0f0f125ffe00f44affea1f4b7fd41111103001802100c03002101008000000000000003ddaf6dba71d3ea7f555550e04704d58310e3095841360
  | 2, 4 => 0xf0f0f125ffe00f44affe80f4b7fd0777777f9cd8ca77fcff9fef7f72833fbfbffdfffffbffefffff7fffffff41414340ff0914cd17e1914dc3f335555578fdc7d953e778e7b53df64fd55555f83fc3f577c5f8ee5770fdcfd003d49a24a03d52c49003d6e950999999927c93d59e43927d39e9f57f
  | 2, 5 => 0x3333336c1b61530de36c1630b05403b803bb74494038ef8920038dd2a12aaaaafc1fe1fabbe2fc772bb87ee600000000000006094248006160a80fffffffffffffffffffffffffffffd555543811c13560c438c256104d82aaaaafc1fe1fab362fc652b287ec1efefefdffffbbefffffdffeffffbf
  | 2, 6 => 0xff88fffeedaeaffff9b5c8fffbffbffffd53c99e9b844a1248b0400010000cc000049054000092058000000001fe0002edafe0001db7fe000b57bfffffffffffff08942491608000207f807fff449407fff892007ffd2a12aaaaafc1fe1fabbe2fc772bb87ee7555557e0ff0fd5df17e3b95dc3f73
  | 2, 7 => 0x5555578fdc7d953e778e7b53df64fe6666609d04d16680e09d0e68745b2aaaaafc1fe1fabbe2fc772bb87ee7ea01ea5d12501ea9e24801eb74a84eeeeecf3e79eeef39cf3edef6fbbf999999b60db0a986f1b60b18582a03ffffffffffffc2250924582000081e9c9eb4fff791eed7fedd3effffbf
  | 2, 8 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffff84020123cfcfcdb7ff857d37bffa5bd2dff41ffffffffffffffffffffffffffffffffffffffff95ffffffffffffffd65454541811c115604438c056104d83ebebefd7ff9fbfbebfff73fbdffe601fe0002edafe0001db7fe000b57b
  | 2, 9 => 0xfff0ffffffe80ffffffe80fffffd27fffffffffffffffffffffffffffffff33ffffb6fabffff6dfa7ffffffffffeaf9fbcfbbffffffffea7bec9ffafaf975ffe26fc5afff84fcb7ff07faaffffeebecffffbd73dffffba7ffffffffffffffffffffffffff9599fe01fffd12501fffe24801fff4a84
  | 2, 10 => 0x510340621511e0467fff81248928afffffffff80020023ffffeff7ffdffffffffffffbdfff6006600002482a00004902c0000000fffffffffffffffffffffffffffffd05051d03fc2c53745f86c5370fccd5555403601c05441d0388d4058111ff55fffdff5fdffff7ebb9fff7ff7
  | 2, 11 => 0x5555540f80781510740e23511e0467ffffffffffeeffffffffffffffeff3333324f927aa3882247223906ae7ffffffffbefbbffffffffffffee9fffff464b92595fffffffff410e0062a2a2a03c03c02881a0710a88f0233f3f3fedffffebffaffffe7fffffff99119925411459e43023019e95164
  | 2, 12 => 0xffffffffffffffffffffffffffffffffa7ffffffe47ffffff74fffffefcc4c4ccb06d844c338db048c2c1500aaaa8d17a8bb2a7cef1cf6869e41fccccc001e4900cf21c93e9c407a9466666649f24f56790e49c067a7d593bbbbbfcffe7fbbfe7fcff7bfbfefffffffffffffffffffffffffffffff
  | 2, 13 => 0x6486a0000000000001ab9fffffffffffffffffbf7bfffffbb7d5555503e01e05441d0388d447811991919123c90d59c41927919c8f573aaaaabf07f87eaef836114aee0520000000000000000000000000000000015400040140400010288c00100119999b92fc97d59e43927d3bebf5ff
  | 2, 14 => 0xaaaaaa7033836aef8bf1dcac209b07f7f7ffbfffff7ffdffffeffffffffc3c3ce97ff963dbabffb63dbdff67fff9fffffffd5fffffffd3fffffffccccc483e49c8cf21c93e9c74fa9ff8787892fff007a257ff407a5bfe83fffffffffffffffffffffffffffff575757f0ff0ff5df97e3bd5dc3f73
  | 2, 15 => 0xffa0fffeffad8ffffbf4d8fffbfdbeeeeefcfee3eceff3fcffdefefb27fbbbbafc7fe5fbbfe7fcff7bb9fef6aa88af1f98790a7ceb0cd2a7bec9f5555578fdc7d953e778e7b53df64fd55555f83fc3f146c1b08a14502903ffcfffffffa57ffffffa5bfffff4800001924001d40000000001690057
  | 3, 0 => 0xdddddf9ffcffbdcc6f9f92dc97ef07fffffffffffff7feffdfff7f7fdfc00000000000008020080008080401feabffff12f03fffea5c47fffca8c3333336c1b61530de36c1630b05407ffffffffffffdf7f5feef5f78ffcff3f3f6dffffabfdaffffa7fffffffffffffffffffe11284922c1000040
  | 3, 1 => 0xdddddf9ffcffbdfe7f9ffbdfdfefffff77fffffdff7fffffbfefffffffffffffffffffff7fdff7fff7f7fbfeaaaaac1f20f22a7cef1cf6a23c08c5555440b80581510740e23410e0067ffff7fdffeffffffffffff7f7fdfffffffffe6de556fddf3dfd6f79119fe89ffff9a791fffeb4cd3fffee9f
  | 3, 2 => 0xffffcedbf6dfffffffffff4b4f22fff807fff6e96c7fff9d22c7ffdba5fbbbbbfcffe7f92fc5f0df52f3d8bffffffffffffff5df97f3bd5dc3f73ffffeffbffdfffffffffffefeffbf80000000000002080a0110a087003000000000000000000000000d2002ffffffffffffff9f6b5b3bd9e97577
  | 3, 3 => 0xffffdfdffeffffffffffffdfdfeff800000001041100000000000004583ffffffffffffffffffffffffffffe22222718b8cb225cc718b425a2c93ffffffffffffffefefffdefef7ff9d55555f83fc3f577c5f8ee5770fdcfffffffffffffffffcfb57bffeddafffff54f267a6ffffffffff5849368
  | 3, 4 => 0xaa00abf05d058aef83a058aee1709e66667c9fe4fd67f0fc9fce7e7f5ffbbbbbfcffe7fbbfe7fcff7bfbfefffffffffffffffffffffffffffffffaaaaa87023826ac1887184ac209b002828205000c080828001180840033d7d7debffff67dfbfffa4bdffff49fe01efdd12501fffe24801eff4a84
  | 3, 5 => 0x5555540f80781510740e23511e0467fe655fcb6cb57fffedbf4d772fdeffeabfffaaea9bfffe5d613ffeb7c9fffffffffffff9f6ad96ff9e9e45f1111100c00601100600c0210100406ee66fcffe5fd6ff3fcbfcefeff7fff7f7fefffffefffbffffefffffffffa01ff7d12501ffde24801fff4a84
  | 3, 6 => 0xc8c8c811e4822cc00c9380cc07ab02aaaaa07c03c0a883a0711a88f0233ffffdfbffff77fffffffffdffff7f555510a04504d58310e3091801160ffff024912515fffffffff00040047afaf9d6fffacfbf7fff7dfb7bfeefffffffff7df77ffffffffffffdd3e00006248124000000000006160a80
  | 3, 7 => 0xffbbfffeffeffffffbfddefffbffbffffefefff7ff844a1248b040001033333324f927ab3c8724fa73d3eafffffffffffffff59394f32d5841360aaaa8ad07687eaef8bf1dc8e41ab9ffe67ffff6dc07fffedbf4fffffeb3ffffffffffffffffffffffffffffffffe66da36e2bffffffffe6168a88
  | 3, 8 => 0xfffffffffffffffffffffffffffffd555543801802560c438c25610080000000000000000000000000000001555550e04704d58310e3095841360ffff124d12715fffffffff10140447ffffffffffffffffffffffffffffffffd593e49e57ffffffffd4478119e3e3e65bffc23e99dffd25e96ffa0
  | 3, 9 => 0xffffffffffffffffffffffefeffbfffffffffffffffffffffffffffffb3d7d7d4bfffe07d53fffa8fd6fff59fffffffffffffffffffffeb7becdfccc8cc93e48eacf21c93c8cf4fabbffff81e4af2aefffffffff8162b06fff77fffff7fefffffeffefffffffffffffffffffffdffbff7ffdfdff7f
  | 3, 10 => 0xffffffffffffffefefffdefef7ff9999999b60db0a99ff9b63f99fc2a7ffd57fffe25e07fffd4b88ffff9519dddddfe7ff3fddff3fe7fbdfdff7ff8f8f9b5ffe6afe6afffc8fef7ff9800000000000000000000000000003fffffffffffffffffffffffffffffffff9db7edbfff9bdfff2d980f560
  | 3, 11 => 0xfffffffffffffffff7ef7fffff76f998899b60cb08986f1960918582a03f2a3f6dbfebabfdaefd723ffeffefffffffffffffe31ac69a2c31208c0ffffffffffffffffffffffaee5fbd800001800c00800601800800402002aaa88d806c052bbe2fc770828140000001924001d40000000001690057
  | 3, 12 => 0xcccccc93e49eacf2100100cf4a0227fd57fff7fd7f2dfb9e2ae2dedb35d55554c3771c454f9de39ed425d911ff55fffdff5fdffff7ebb9fff7ff7fffffffffffffffffffffffffffffaaaaaa07c03c0a883a0711a88f02315d5d5f3f71f754fdde39fd4f7d93f555557e0360295df17e3b95dc0a00
  | 3, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeafe5ff5fd6fddf3dfc2b158b600000000000000001925d2000b53bfffffffffffff08942491638b05607fffe76dfb6fffffffffffc722d5ed1111120f107210c85209a50d3c83ffffffffffffffffffffffffffffff
  | 3, 14 => 0xeeeeeff3ff9feeff9ff3fdefeffbffffff9b6fff8affffffffffa5bfea3bb33bfcff67ebbfe7ecfe7bfbfefe000008040010000000000002100043333336c1b61510d634c1610904407fa27fffc49c07fffa9310ffff2a33ffff7f7ffbffffffffffff7f7fbfeaaaaaf1f30f22a7cef1cf6a7bc88c
  | 3, 15 => 0xffffffffdf7ddfffffffffffff74ffe7e7edbffff57fb5ffff4ffffffffd7d7debfffe47dfbfffbefdffff59fffffffffffffffffffffffffffffffff77efdf7ddfffffffff73ff74f800000000000000000000000000003ffffffffffffffffeff77bffeffef99988907883919e43927d2869e41f
  | 4, 0 => 0x2200000200400000400400000007f807fff449407fff892007ffd2a13ffffffffffffdeffdfbdfdeffddbfff51fffdff5d5ffff7eb91fff7ff7fffffffffffffffffbfddefffbffb80550000114130000428c200004583ffbbfffffeffbfffffdff7ffffffe00000000000000000000000000000
  | 4, 1 => 0xffffffff9b795ffffffffffffe5467f807fff449407fff89234fffd2a7ff3f3f6dffffabf9abfff23fbdffe600015060430440000000015841360ffffcedbf6dfffffffffffcc07ab4000000000000052044184052104c83fffe2f65fb5ffffffffffe3b17af7f9f95362ffad5fed7fffd35dcbf7b
  | 4, 2 => 0xaaaaabf07f87eaef8bf1dcaee1fb9999999b60db0a986f1b60b18582a000001100a002000000000010428009ffffffffffffeb32ec9e6eb23c0ccffffffffffffffffffffff0ac562df97979b2fff0a7a6d7ff4a7a5bfe83fffffffffffffffffffffffffffffff55fffdbe5b9ffff7ebb9fff6e97
  | 4, 3 => 0xffffffffffffffffffffffcf4fabf999999b60db0a986f1b60b18582a00cddccdb46dc54c379db8dcc2d1511dddddfe7ff3fdd9b1fe729d94ff605555578ffcffb53e778e7b53dfefff8f8f896fff00fa277ff417a5bfe83c3c3d49fffa03d12bffa03d6fff488888880700300820280442821c00c
  | 4, 4 => 0x6486a0000000000001ab980050000000130000000820000010222222241921aa3882247223906ae789898807c93018a03925438a1f52c000000000000000000000030b054066666649f24f56710649e46723d5cfffd7fffffff67ffffffbeffffff7f555550e04704d58310e3095841360
  | 4, 5 => 0xfffffbfdfff7fffffffffffef7ffdfffd7ffffff7f7ffffffee7fffffdeaaaa8d81fe052bbe2fc7729287e40aaaaaf1fb8fb205c8710b40582c13aaaaabf07f87eaef8bf1dcaee1fb99999983601b02980f0360318180a03ffffffffffffff37bffe5bf2dffc000000000000000000000000000000
  | 4, 6 => 0xffffffffffffffffffff96ffffff2555555f83fc3f4758568ee4720d5cfffffffffffffe3ad2b677a3906ae7fffffffffffffffffffffff96ffe8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f00000000f000000000001ffeffef877f9ffef877fbfffffffffffffffc0000000000000001fffff80000001fe01803c1fe00000ffffffffffffff000ffe00f007fc066666600f00f06780600f06783c1f800000fc07e0783be0fc7703b81ee20000071fb8fb201ce71c3601bec8f
  | 0, 1 => 0xfffffc0fe07e1f107c0e23f11f847000001f80fc0f00001f80000003c03fc03fff800003fffc00003ffe00006666601c00c027c0e01f867c300f00f0f0ffe001ff0fff001ff0ff803ff800780000000780000000780000033333300780783000300003001e01dfffe000000001ffffffffe0000000
  | 0, 2 => 0xf0c0f001e0000f000c0000f00780078787800fffe078007ff007803fe3b33300000000033c030078038000e1f9f9f803fffc1fe01fffc1fe0fffeffff000000000cf00c01e0000000066666600f00f06000600006003c003c3c3c007ff803c003ff803c01ff0199999f1c78c739fcff1ff79fb1cf1
  | 0, 3 => 0x1c01c00000000000007007000001f80fc0f00701f80c00603c07c003c00000003c00000003c0000000000071c0000001ce0000001b0000fc00fc0000000ff0000000ff000007fffffc01e01c78f07c01c78e0700400000fff7ff7c0000000000000001ffff980000001fffffffff9e00070
  | 0, 4 => 0x3801c01800e03801800c0600fffffe00f00f07800600007803c003c303c00000003c00300003c00000199999800000019e01803c19e00070000003fe000000eff001c00ef80380000000000000077f9ffef80000000000000077f8000000ff800001df0000000000000001c00003801c00070
  | 0, 5 => 0x3ffdffdf00000000000070077ffffffffffff8000000000003803bfffc0000000000000000000000001fe01fffc00001fffe00381fff007033333071c39c630180700430271877fff80000000000739c70d8000000000000ff8000003bfc000003be000000000003803801c00003801c0e07e
  | 0, 6 => 0x3fe1f81e0eff3ffdf0ef87b88000003fe1fe3870f83fe3871f8ff8cccccff87f87cc3fcff87cc3e1f03ffffe003ffc01fffffffffe00ff80fffffffffffffffff00000fff80007fffffff0000078007ff007800000003fc0007ffffc0003ffffc001fffff999f803c03c1e00180001e00f00e
  | 0, 7 => 0x3fe1fe1f00ff3fe1f00f87c0fffffe001001078806001078804003fffff00780783fc0300783fc1e0fdfffe000000001ffffffffe1c00070fffffc0020020ffffffffff100800000001c00e00c00739c70d80603007ffff3007807800000000000000001fffffffffffff800180001800f00e
  | 0, 8 => 0xf0f0f001ffe00f000ffe1ff007fc0fffffe07f03f0ff83e07f1ff8fc3fb3333300780783040300083041e01c0001ffffffffe000000001fffffff3333300e00601300700e033018040780078000fc0078001f80078003c0000000e3f71f643b9ce3f6c3b7d9fffffff8e04704dfe318e3c9fe41370
  | 0, 9 => 0xf000f38e00000f0e700000f0d80007fff80000000000739c70d80000003fffff00780783c40300083c41e01c0001ffffffffe00000000001bec8fcccc0001c01c0cf00c01e00e0703f7fffffff1ff1f80000000000000003ff33fff880083ffff00783ffe20e1e1ffe003fffc3e001ffc47e00ff8e
  | 0, 10 => 0xffff000000000fffffffff0e0003866666600f00f06780600f06003c03bfffffff88e09bffff1c793ffe26e00000000000001ffffffffffffffffff0cfffe00020ffff001e0fff80387fff800000000077f9ffef800000000c0c0ff80007c3bfc0077c3be00e2000000003f0001c007e3801c00f70
  | 0, 11 => 0xff0ffffe00026ffff001e4fff803800000000ee3e000001c7000003b2383c3c31c0000983c60007903c800e000000003bff8000007fc00000ef8ecc00cff1df9decff83f1dccfe77bfffffe600f00f07ffffffffe783c1fbfffc0fc07e07b3c030078038000e1e1e0000000001fdfffffbe0000000
  | 0, 12 => 0xcc00cc01c01c0cf00001c0cf0703f198019ff0ff0f987f9ff0f987c3e07c3c3c007ff8000000ff800001df001e181ffc003f21ffe003f61ff007fcccccff1ff9fe0ef83f1dc0ee77bffffffe001001078806001078804003c3c3c00780003c003ff803c01e001ffffffffc03c00000000000000000
  | 0, 13 => 0xfffffffe3fe3fffffffffffff8ff880007ffffffff80000000078fffe3fc3c3c0008e003c0031c003c002601fffe07e03f03c0000000000000000333333fe1fe1f000000000000000000007e07f03f0800000000788fc23803c00007fff640003ff86c001ff1e000007e3bf3bc1df07e3b81dcef7f
  | 0, 14 => 0xffccffffe01e0ffffc01e0ffff83f000001c70e00c00739c70d806c300400000e3870060039ce00600361802000007fc3fc3e1dfe7ffbe1df0ff1000003fe1fe1f00000000000000007ffffffffffffe080600106083c03bfffc000000003040300080000000199999f1ff8ff39fcff1ff79fbfcff
  | 0, 15 => 0xcccccffffffff0000000000000000000001f80fc0f007c1f80e00703c07fffc0fc07e07bffffffffc3b81ee3fffe000000001fe01fffc00000000ffff03ffdffdf0000000000000000000001f80fc0f00701c00c006030040000000771f00039ce386c001d91dffffffe07f07dfff1fe3f9ffc1f71
  | 1, 0 => 0x38fdc7d90000000000007007666667f8ffcff67fc7f8fe67f3fdfffffffff8ff8ffc7ffff8ffc7e3f021e1e1ffc0004c1ffe003c81ff0070000003ffdffdf00ff3fe1f00ff7c780000000000007ffffffffff73ffc43c303ff8007803ffc007803fe00fd81818003ffc018001ffc01800ff80
  | 1, 1 => 0xffff000000000fffffffff30f87c080007fffeffef8000000007fffbffccccccfffffffcc3fcff87cc3fffffff99f8e040041fe31803c1fe410700000038fdc7d900e70000000df00778607800fe30078007c7007803f203ffffcfc7ff8780000000000000001ffffffffffffe01ce71c3601bec8f
  | 1, 2 => 0xfffffc7003806ff18c71e4ff201b87fff8000000007873fff0d8000000330033ff8000033ffc000033fe0001ffff9fe3ff3fc000000000000000000000001dffdf00003ffdf00077ff800000000000000000000000000003fffc0000000000000000000000001fe01fffc00001ffff80041fff1000
  | 1, 3 => 0xc0c0c001e01c0ce00c01c0ce0783f000001c00e00c07701c0ec076031c7fffff007ff883c403ff883c41ff01fffffffffffffe20180041e201000ccccfc01e01e0cf00c01e0ff0783f78787800fff0018001ff0018003e033333300780780380000700381c0fdfe67fffc00001fffe00001fff0000
  | 1, 4 => 0xffff000000000cff8ff1fc00000007f807fff0fc0f7fff9f8ee7ffc3dc4cccccff87f87cfbfcfff7cfbe1fe381818003c0381800180001800f00ecccccc0000000cf00c01e0cf0000066006600e00e06780000006783803bfc0ffff80007ffffc0007fffe000399980000000019fffffffe0000000
  | 1, 5 => 0xf000ffe000000fff001c00ff8038000001c7fe3fc80739c70d806ff23ffffffffffffff3c03007833c1e0fc000007ffbffbe01ce7fc3601bef8f3333307003806301807004302018066666600f00f00000000000003803bfffffff880083ffff00083ffe2000660067fc0000061fe0000061f0000
  | 1, 6 => 0x333300000000030ff3fe1f00000007fffe600100107ffffffffe78041c3fffc000000003c41f0388c0000000000007e03f03c01f07e03801c0f01ffff000020020fffffffff00008007879f800fff00f8007ff01f803fe03c3cfc007ff87fc003ff87fc01ff020000071fb8fb2000071c00000ec80
  | 1, 7 => 0xfffffff03f83efff8ff1fcffe0fb8ffffffc7fe3fcf8f3fc71df8eff23ffffc000000003fffffffffffe3fe20000000000001ffffffffffff1ff1000003ffc01c00eff001c00eff03f7ffffe00f03f0f880600107883c23bffffffffffffcc3fcff87cc3e1f03fffe000000001ffffffffffe41370
  | 1, 8 => 0xf000ffe0001e0fff001dc0ff8038800000000000007ff800ff87fc01ffc003ce3800003c39c00003c360001e001e7fc00001fdfe00001fdf0000fffffc71e39e6ff18c71e4ff279bf66666600100106780600f0678041c3fffc000000003fffce386c000000199999803c03c1820180041820f00e
  | 1, 9 => 0x3ffdffdf0000000000eff7ff878787ff0001f87ff800ff87fc01c40000cfff7ff7c000000000c3fdf1e0000071fbffbe01ce71c3601bef8ff300f3fe00000f0ff00000f0f8000007e0000ffff000007fff00003fffbf003ffc000003ffe000003ff80000000007fc003be1dfe003be1df007f
  | 1, 10 => 0x3eff3ffdf3ef87f8800001c70e30c80739c70d806c3207fffff1ff8ff9ffc7f1ff9ffcfe7fdfffe0000000000000000000000000fffffc7023826ff18c01e0ff208387f807fff00000787380000786c0003ffffffffffffc000000000001e11dfe1ffffc0007ffffe003fffff0071
  | 1, 11 => 0xffff000000000f1ffffe3f00000007ffffffffffffe080600106080400000000ff80000003fc0000003e0000000007e0000001df0003801dc0070000000001fe0000003fe0000007c0007f8000fffff80007ff1f8003fe3ffffffffffffffc7ffff8ffc7fff1fe001e71c3f031e1ce7e031e1b0f01
  | 1, 12 => 0xcccccff1ff9fec1f8ff03cc1e7f87fe7e7e00ffff078807ff107883fe3b33333000800833c03007833c020e00001ffffffffe000000000000e00ecccccc01e01e0ce00c01c0ce0783f7fe67fff000007fffe00f07ffc01c3c3c3ce3ffff67c39fff86fc37ff1ffe0007fc00001fffe000001df0000
  | 1, 13 => 0xf0c0f001ff800f000ff000f007f800000003801c03070c038e207100dc000033fffffffc0000000033ffffff99999803c03c19e00003819e0e07effffffffffffff0e7ffe1bf0dffc7999999ffeffef987f9ff0f987fbe3fc3c3c007ff803c003ff803c01ff000000000380380000000000000e00e
  | 1, 14 => 0xcc00cc0000000cf00001c0cf000387f99ffff0ff0f8000000000000000000000e3f00700039ce386c037c01c0000001f80f82000e01c06003e08ef0f003801f818f0e7ffe1b00c0780807e0000ffffc80007fffd8003fffffffc000700703ffffffffc001c01c0001ffffffffe0000000001dfefff
  | 1, 15 => 0xff00fffe00000ffffc01e0fff88387f807fff100107fff800007ffc41c03c3c3ff8007803ffc007fc3fe00fdfffffffc3f03c0000000000000000fffffffffffff000000000f11f847000001ff0fc0f077f9f8ee077c3dc40000000000000039ce386c0000001ff99fffc40041ffff803c1fff1070
  | 2, 0 => 0xccc0cc01e01c0cf00c01c0cf0783f0000000000000077f9ffef877fbfff33333ffffffff3ffffffff3fffffe00000703b83b001c070030018ec0ffcfcfc01fffe0f100ffe20f107fc7181818000ff0018001ff0018003e000000000000003ffffffffc3b81ee3fffff803fffc00000000000000000
  | 2, 1 => 0xff33fffe1fe1fffff3fe1ffff87c0fe007e00000007f80000e07f8001c00000000000000039cff86c0000001fffffffc00001ffffffffffff0000ffffff8ffc7f9f1e7f8e3bf1dfe47f8007800000007f00000007f000003c3c000077f803c003ff800001df000000071fb8fb2000071c00000ec8e
  | 2, 2 => 0xff03fffe00001ffff00003fff800066666600f00f0678c600f26793c1fbf3f3f00000003fc03fff83fc00001fffe000000001fffffffffe201000333333fe1fe1f3fff3ffff3ff87f8999999ffeffef800000000000000000c0c0ff80007c03fc0007c03e00027e7e7ffc3fc7e7ffe7fffe7ff0ff1
  | 2, 3 => 0xfffffc0fe01e0f107c0e23f11f807666667f80fc0f67fc7f8fe67f03dc403fc0007ffffc0003ff86c001ff1e666667fc3fc3e61fe7fc3e61f0f81f0f0f001ffe00f000ffe23f007fc77ffffe3811c13788c6381278904c000000000000003fffffffff3c1e0fc000000e00700c1c300e3881c40370
  | 2, 4 => 0xf0f0f0001f800f000ffe00f000780666667f80000067fc7f8fe67f00003c3c3cfc7fff7bfbe3fff73fb9fffe000000003f00000007e0000000f000000038e0000000e738e1b00d8000000001f80fc0f07001f8e007003dc3f003f00000003c40000003c40000000000000000001c00003801c00070
  | 2, 5 => 0x333333fe1fe1f30e73fe1b30d87c0ff807fff0000078ff8000078fc000000000ff87e07c3be0fc7703be1ee2000000000000061fe7fc3e61f0f81ffffffffffffff000ffe00f007fc77ffffe38100107f8c638f27f9041c000000fc07e0780000fc0000001e00000007ffbffbe01fe7fc3e01fef8f
  | 2, 6 => 0xffccfffe20020ffffc01e0fff88387ffffe3811c130000000000000000000cc0007ffffc0000ff87c001ff1e01fe0003fffc00001ffffe000fffefffffffffffff00000000000007c0ff807e00000007fff800007f800000000000007e0003be0fc7703801ee0000007e0000001df07e3b81dc0070
  | 2, 7 => 0x38fdc7d900ff38e1f00ff647e6666600f00f06780600f06783c1f800000fc07e0783be0007003b800e1e001e01c00001e00e00001e030000cccccc71e39e6cf18c71e4cf279bf199999ff0ff0ff8fffff1ff8fc7e07fc03ffff7ff7c0000000000000001e001e003bf381e0007e001e00ef0e
  | 2, 8 => 0xfffffffffffffff00fffe0ff07fff7fffffffffffffffffffff80000003cfcfcfffff87fc3ffff87fc3fff03fe01ffffbffbffffe7ffbffffefffffffffffffe00ffffffffffffffc07e7e7e0011c107f80638f07f804dc3c3c3cfc7ff87bfbe3fff73fb9ffe201fe0003ffffe00007ffbe000efff
  | 2, 9 => 0xfff0ffffffe00ffffffe00fffffc07ffffffffffff877f9ffef877fbffffc03ffff00703fffc00703fffc0fdfffe071fb8fb3ffffffffe01bec8ffffffc71ffe26ff18fffe4ff27ff87f807fffee3ecffff9c70dffffb23fffffffffffffffffffffffffe0001fe01fffc000001dfe000001df0000
  | 2, 10 => 0xf107c0e23f11f8477f800000000007fff9ffef8000000000000fc77f8783bfcfff7c3b9dfe2006600003fc3e00007fc3e0000f81f0f0f3fffffdffefffffdffefffff800001c00fc0c00701f80c00603c07ffffc00781803c41f0388fc01e101fe01fffc3f03dfffe00381fff0070
  | 2, 11 => 0xfc07c1000700e03001f0477ffffffffffecffffffffffffffe3f333330078078038000070038000e1ffffffffb8fb3ffffffffffffec8fffffcc01e01e0fffffffffc1078077e7e7e00f03f07880607107883c23bf3f3fe07fffe3ff83fffe3ff1ffff99999800400419e01803c19e01070
  | 2, 12 => 0xfffffffe1f81effffffffffff87b8fff87ffffffe07ffffff007ffffe38c0c0ce387f864c39cff86cc361f02000000038038001ce71c36000e00eccccc001e0000cf00c01e0c00780066666600f00f06780600006783c00333300fc77e77b3fe3fc7f03b9defffffffffffffffffff803c1ffff07e
  | 2, 13 => 0x1fffff0000000000007ffffffffffffffffffff800007fff803b3333303f81f87041f0388f047e11d81818003c00019c01803819c0f070000003f01f81e0ef8000000ee000000007e00100100000000007880400003fc000781f8400030388c001e11d9999f81fc0fc39e01803c1fe3f0fe
  | 2, 14 => 0x70038060ef83f1dc0e201b87e7e7ff8fffff7ffc7fffe7ff3ffffc3c3ce07ff863c383ff863c31ff03fff9fffffffc1fffffffc1ffffffeccccc001e01c0cf00c01e0c00780778787800fff007800600007803c003fffc0fff7ff7fffffffffc3bfdffe060607fc3f03e1dfe7e3be1df0f71
  | 2, 15 => 0xff00fffe1f818ffff3f018fff8780e66667c7ee3ece7f3fc7fde7efb23f33330fc7fe07b3fe3fc7f33b9fee20000071f8038001ce0000001be00e0000ff8ffc7f900e738e1bf1dfe47800001f80fc0f007c1f80e00703c07ffcfffffff87fffffff87ffffff0200001800003c00000000001e0007e
  | 3, 0 => 0xcccccf8ffc7f9c000f8e00c007e407ffffffffffff877c1f8ee0773bdfc0000000000000c0601c010c080601ffffffffc0fc3ffff81c47ffff08e333333fe1fe1f30003fe0030007c07ffffffffffff9f7f9ffef9f7c3fc7f3f3f007fff83c003ff803c01ff1dffffffffffffe01fe0003e01f0001
  | 3, 1 => 0xcc00cf8fdc7d9cfe738fdbcfdf67fffe67fffffcff7fffff8fe7ffffdfffffffffffffff3f9fe3fef3f7f9fe0000001f80f8201ce71c36003e08effffcc01e01e0f107c0e23c1078077fff81f8efcef7ffffffff8773bdfffffffff800000039ce386c0360001fe01ffff80381fffe00001fffe00e
  | 3, 2 => 0xffffcc01e01e0fffffffff00070077f807fff0e00c7fff9c00c7ffc300733333fc7fe7f80380e0060031d81fffffffffffffe1df07e3b81dc0f71ffffcff1ff9fefffffffffcfe7fbf80000000000006080600106083c03800000000000000000000003fe00fffffffffffffff9e00003819e00070
  | 3, 3 => 0xffffcf8ffc7f9fffffffffcfdfe7f8000000011c1300000000000004dc0cccccfff7ff7cfbfcfff7cfbfdffe0000071c38c3201ce71c3601b0c81ffffffffffffffef8fffdcfee7ff8e66667f81fc1f67fc7f8fe67f07dc7ffffffffffffffffce0063ffe1803fffff8e04704dffffffffffe41370
  | 3, 4 => 0x3f01c0180ef8380180ee0600e66667c0fe0fc67f07c0fc67e3f1ff33333fc7807833fe3fc7f33f9e0fdffffffe3ffffdfffffffffffcffffff00fc7003806ff18071c4ff201b807878607000f0808380011808c003bc3c3ce3ffff67c39fff803c37ff01fe01e71c00001fffe00001e1b0000
  | 3, 5 => 0xfffffc0fe07e1000700e03001f0477fe601f8000007fffe00f0077001c3fc03fff80e01bfffc1c713ffe06e1fffffffffffff9e00000019e0e00efffffc0e20621f107c0e23f118840666667c7fe0fc67f3fc0fc67eff1fff3f3fe3ffffe7ff9ffffefff7fffff801ff1c00001ffce00001ffb0000
  | 3, 6 => 0xcccccc01e0020cf00c01e0cf078387ffffe07000007883e0711f88c0003ffffce3ffff67fffffffffc37ff1fffff980040041fe318e3c99e01070ffff03fe0001ffffffffff00f8000f87879c0fff0c7873fff0df863fe0400000fff71f643bfcfff7c3bfd91e000067fc3fc3e00000000061f0f81
  | 3, 7 => 0xff33fffe1fe1fffff3ffdffff87f8ffffe7c7fe3fc8000000000000000333333007807833fff007ff3ffe0ffffffffffffffffe318e3c9fe4137000000000000000ef83f1dc0e000387fe67ffff00007fffe00f07fffc003fffffffff1fe7fffffffffffff9fffffe67fc3fc3fffffffffe61f0f81
  | 3, 8 => 0xfffffc01fffe0fffffffffff07fff7ffffe38000007f8c638f27f90000333333000800830403000830402001fffff8e04704de0018e001e001300ffff300e00601fffffffff30180407fffffffffffffffffffff877fbffffffff03f81f87fffffffffc47e11de1e1e71fffc33e1cfffc37e1bff81
  | 3, 9 => 0xffffffffffffffffffffffcfe7fbffffffffffffffffffffffffffffe03fffff03ffff87c41fff88fc47ff1dfffffffffffffffffffffe01bec8fccc0cc01e0000cf00c01c0cf078387fff81c00e00c7ffffffff80603007ff33fffff1fe7ffffe3fefffff9fffffffffffffff9ff1fe3f99fcff7f
  | 3, 10 => 0xffffffffffffffe00fffc0fe07ff8199999ff0ff0f9fff9ffff9ffc3ffffc03ffff01f07fffc0380ffffc11d99999fe3ff3fd9ff1803c19fcf07ef0f0f001ffe00fe00fffc0fe07ff8000000000000000001ff0f80003e07fffffffffff83fffffffffffffffdffff9803c03c1e001ffc01800f000
  | 3, 11 => 0xfffffffffffffffff38e1bffff647998019ff0e30c987f9c70d987c3207f003f0007e003fc00fc703fc01ee1ffffffffffffe01ce71c3601b0c81ffffffffffffffffffffff0ee07b8800001c00e00c00701c00c0060300400000fc07e0783be0fc7700381e0200001ffc003fe0000000001ff007f
  | 3, 12 => 0xcccccc01e01e0cf0000000cf000007f807fff0fc0f00739c00c006c30040000000771800039ce386c001d901fe01fffc00001fffe7e3b9fff0070ffffffffffe1efffffffffffffff8ffff8007e03e0f883e0711800f82380c0c0fff71f7c03fce387c03fd91e000007e0000001df07e3b81dc0000
  | 3, 13 => 0xffffffffe01e0fffffffffffff83f7ffffffffffffffff9ffefffffbffffffc0fc07e078039ce386c030180200000000000000001ffffe000fffffffffffffffff00000000030f87c0ffffe600f00f07ffffffff870001c33333300780783040300083041e01dff99fffffffffffffffffffffffff
  | 3, 14 => 0xcccccff1ff9fecf00ff1e0cf07fbf7ffff9fffff0fffffffffff87ffe0733333fc7f07e33fe3e07e33f9f8fe0000181c003c2000000000023000e333333fe1fe1f00e738e1b00d8640ffe67ffff00f07fffe00107fffc03800000e3f71f643bfcfff7c3b7d9fe0000071c0000001ce71c3601b0000
  | 3, 15 => 0xfffffffe1c018ffffffffffff860080000000effe007001ffe00703bffbc3c3ce3fff803c39fff86fc37ff01ffffffffffffffdfffffbffdfffffffff33ffdffdffffffffff30ff7c78000000000000007f8000f807c0007ffffffffffffffffcfc773ffe1ee399980003803819e01803c0000e00e
  | 4, 0 => 0x3300000380600000700400001807f807ffff03f0ffff800007fffc23bffffffffffffcc3fcff87cc3fdf1ffe01fffc3f001fffe7e381fff0f70fffffffffffffffff001c0fff8038007f800011c130000638f200004dc000000fff7e7783bfcfc7703bfdefe00000003c0fc2000000000000f08e
  | 4, 1 => 0xfffffffe1fe1fffffffffffff87c0ff807fff000007fff800fffffc01fff3f3f007fff83f803fff03f81ffe00001f8e04704c000000001fe41370ffffcc01e01e0fffffffffc00780000000000000007f8c638f27f904dc3fffc0e0070063ffffffffc3b018e3f9f800003f001fe01fffc01c00f70
  | 4, 2 => 0x333333f01f81e3ef83f1dc3ee07b8999999ff0ff0f987f80000187c00000003300780780000000003041e01dfffffffffffffe20f81c47e23f08effffffffffffffffffffff00c0600f87879f8fff0f787c7ff0e7873fe07fffffffffe7fbfffffffffffffefffe01fffc38031fffe7e3b9fff0c01
  | 4, 3 => 0xffffffffffffffffffffffcf0783f199999ff00000187f9ff0f987c0000cffccfffffffcc3ffff8fcc3fff1f99999fe3ff3fd8001fe001800ff000000038ffffff00e738e1b00dfffff9f9f807fff00f803fff01f80ffe03c3c3f03ffff87c003ff803c47ff1c0000000380380000000000000e00e
  | 4, 4 => 0x1e01e0000000000000783f00078000000130000000f2000001c333333000800833c03007833c020e199999803c03c1820180041820f00e000000000000000000000030f87c0e6666600f00f06700600e06703c1c3ffc3fffffff67ffffff86ffffff1f999998e04704d9e318e3c99e41370
  | 4, 5 => 0xfffff3f1ffe1effffffffffee7ff8fff87ffffff0f7ffffffee7fffffc4000000007e0003be0fc7700001e000000071fb8fb201c0700300180c01000003f1fffff0ef83f1dc0ee7fff9999983f01f03980f83f03981c0e0000000fff7ff7c0000ff800001df0066666000000006000000006000000
  | 4, 6 => 0xfffffffffffffffffffe00fffffc0000001f80fc0f0700000e0070001c3ffffffffffffc38000070038000e1ffffffffffffffffffffffe00ff80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 117 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 117 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 564 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 564 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 564 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 564 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 11
  | 7 => 696
  | 8 => 1464
  | 9 => 338
  | 10 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xbe74452d907e80cf83980dad74c9e3266d02208760dd8bc441d197882d2e5eeb120b2f59053d862002910060
  | 7, 0 => 0x7461b62072f7f9a0712631e06fe7dbd06f83f5106ce324e06c5bff306c27be406b8d07106835a7f067a3e4606753969065f4847065b226c0630f1ee060c38c3060a6a3f05f7d5a605c5798505be8e4505b3e30b05b1e5be05b1b11805a8e0e1058b868b0589cc94053acd6504e8c91c04d9106a04d88a1104d2702c044b90da0432dfb40419cc5703ccf1ed037dda2f0373ca110347a71a0343336b03190ff0031902ed02f743d102960a08028ada97026759ff026504040262d5a302608f56025b60010259af9e023b32ae022621de01e79c5001dfca8401cab950015d74740127aec400e0728100ddacaa00afd98c008faf5a008c2c80005a23dd000f72eb
  | 7, 1 => 0xf4c529b0f3926120ee9cb8e0e801bb10e793edd0e66c31f0e64204b0e6381c70e2044a50e114c2f0dd2de740db1666d0d7c3a5b0d7761d90d58eb0b0d26de490d23cb500cfe0b220cbd516a0ca825df0c57941b0c51f0e90c355c9b0c0781970bfb02570b7b03e30b2a5a530ae9aa680ae96dfa0add463c0ad1dc5c0ab960760a963eb10a72075e0a6e173a0a35e04f0a16a9650a11fd3809ca623009c4dcd609b6b717099b74a109881042097254070970b7e9096540f70959526e094eb69209380fd4091edbc1090d49cd08f9507008e944b208d5e63408bac938088a5c4d084617200817d8360810c5da0800c97f07ef21f907a8405c079ed75607909eab
  | 7, 2 => 0x1720c066171d444a17160c67170edcb41706e8aa16fa6d0e16f5e14616dc0ffe16d2945416a1bd5b169b4711169a74ff16996551166030cc1610ad8b1609131d15f0e2f715c9321815c8d61a159795da1569955f151a8df7151a838314ee014c14ea121414c99940149ee9cb1456e900145379781412aec313ef056513d1489313b6162713ad918513a352691364ad5b13142117130758e9130573ed12e01efe12c3dc4612c1e7f012373fbc120ca5cb11a8fb9d11a6ff30119fd0f9116c91fd111e052411185160110cbda010f9275f10ea566010d7f8a610bfba6a1082fe7f1043cb45103f31d1102d25b3102ccf64101384530ffb28550fc1a8130fb9cddc
  | 7, 3 => 0x1f9d80b51f6c4aea1f57deaf1f153ce81eef069d1eeb8a901ea8aeca1e719e881e40a38b1e3e88b51e1e5e681db907401d5f57751d4025981d3cc52c1d3c2d0e1d30932f1cb6346d1c936e531c8fa1eb1c8b21171c8875101c885ade1c7068a41c5f574a1c50aa661c3ad4831c2a90411bb85ecc1b9e06471b68deb61b02b2151af18ddb1ae869901ad86c5d1ad249b41a2730301a1c04a719feee5819ed614b19baa5c5198d4cbd195949ad1925afe3191fcbb01909aae31908ce8518fa936918e9980618de9e0718a2803c18963a66187b8bd01865da191831ba231819b153180f6c9e17ff82fc17e3e00e17cd161517a6adb11784a68a177a2358174a17cc
  | 7, 4 => 0x29a447c4298b400b29859e3a297c6ad42971b85a29610f8d2951e19b2921787928e021cf28dcacca28c8089a2890f660288b19f9284cc898283964392823051f27c826362791034f27873a2b27813f842736b01a2733fa082724fed426eaae9e26ddec7a26d03ecc26ae3ae726a564ac268a1ac9265e21852615a8b825dde09a259bb01b258534d62548852c24f02ae323dd9c3723c112e223bf1de623a99a1e23a126b0236f66942354caa7234df87122f79af422d62e0e22d180cf22c6354b22a7680922a68c10224a56fa224593cc224393652231ca9a21ed9c6721e4168121b671e2210a8de820e7d05820d44a1520d2e17c208858e5206245c11feb8acd
  | 7, 5 => 0x32f7a62632af28743222537031c55d5731be7bce31a9b0bd3173bf143143cb5b31282d6530bde2be30b6ab3130b6686b30541e1e2fdf35302fc0dd412f9787fa2f95ad722f85fe8b2f817f762f7657ce2f662b492f591bec2f08b3172ea2f5dc2e8e42f42e8326ef2e4046942e39d7432e17abac2dcae0402dca815c2db7793e2db2636c2d3c4e342d00a7da2ce9a92a2cdba7812cd7390a2cbc3fe42c890df02bdc8e432bbf77532bacb35d2b99cd4b2b87e9732b8465a82b5888262b587b072b4d2cc72b4bc9ab2b2983b62aef09382ade698c2adb38702ac9663c2abd1bdb2ab69b222a805eb32a7ed3342a462e112a3d525d2a29e5f02a1f190429cae036
  | 7, 6 => 0x40cf35f2402ae312400511b53fa6d3363f9967fe3f403ae73ebe53973e50f6693e0eeced3d760cb23d623bea3d45f12b3d306db33cf995223cf205523cf006913cb982de3cad29a13c6a55ac3c5a87423c39b9d03c3655593c2203463b565dbe3b30234f3aa530433a908ad13a5f1210398f6e5e398a30233984b9003980b7ae3978f6da396aad59396a86c039529d45393501ae38d2fd43389cf68a385b77b1377a8e9237754f5e3770c0c3373f685036ec685c36e52e6b36aff04836abb90c36357d9a3587812c3521c247347400b23462ab43345d6f84342e1578341521d833f4f59833e0b66433e070d533c58a5033b44716337a28a43344a45a33398d9b
  | 7, 7 => 0x4e9993f24e8184574e37f0e14e3752824e00f5a24da8fda74d8e5c1a4d8211644d6581644c4951c04c38c4014c1f1a0b4c11339d4bc6ac6c4ba6e4254b956f484b22ca624b066daf499016834982d3164982a83a4953fe334932bc864909b45248eba98648514d3748404e5647d5a39147596af546435908462e82c646085f8d45fe114045c28b3d45986093458eed494548d807452d5f5344dc30a944d1bd6e44a07e05447b59c5446036eb44457f4843fc2b5143c02be143b109614377f30d43661eed4361fb4942c406de42890576426a87a04258db854248470f41f5007141f32bf341ee1c4e41ed537f41addff041a0665b418fb1e9415eed054104d076
  | 7, 8 => 0x636b3645634f9a2c6334d06562ccf2c46216ba6e61484d81612871e960f2a5f560f2394360d97dd45fe8db155f8d480d5ef3e35c5e4b06905dc3ae015d7445e05d16dbc25cf9d0bd5c34ea7c5c198dc45c15c3835bd26b6b5b97349d5b6f40065b4925e15b1e5f7f5a6c14895a480aba599ec74b59137f585865257a5856ee3e58498eb757be7bf156b63888564979665631d54a562be28955c75dea55b2f7e7558b05bc5583ed2354f2b97754cce90d548854c7547a2f6d545177b75406d1755372f02153662f995343344a523db50d521072ac51d2300c51554c1e5110276e505e3bfa4ff0d7f44ff062fe4f81ceb84f6c349f4f4ad51b4ee178c04ed25a05
  | 7, 9 => 0x82f0061882998efc8291a5588278ac33820a7c6a80d33860805292bf7e072ddd7d6d98b07ce5eb787bb49f687b6994847ab71d1c7a6edc3778b19f9478273e627647509376225cdf75d3be8a75024dab74e8a49774a11fd07432347e7318b35072ee705e72e5e1a772ba8437727a6a1571e9858a71c8a34470d30cce701b79006fe794926f8ccb306f8befcf6f4847e76f227e2a6e7153246dc9ac696ccc0a3e6bf038816b7718226b20ff196aad1b516a46206869982383692ef90e69120484690ab881680af09d67407b376649f59765f3b51265cedff065a3f96a65672b0c650554cc64fb716664e50bf164a336086445878063fd8bfb63e0daa363aaebd6
  | 7, 10 => 0xfd76d1cef10be0e8f0c94cbfe20e9720e1649b0bddb2e01bdda19263d56f5c7ec79eee2cbde11984bc489b13bb9cba39b7a1f54db5b8cb2ab4c66c05b3f75d59b017a297af01c68cab01d9dba6ca158ba5fdd336a540f0b0a4ca8f18a454e127a31036bea2b9f918a27401dba25650fba1fc4edaa11191f49eea09969ddf76999c77b5d69c45c9039c430ff297fbaf0c95609c5394bb81f891d5b7e490e88817904ce22b8f35dde68ec70d7b8cf6d0d78cb286098bfc11a68bdb01c48a0277a2898895f4898530ae889fb66a87f15e9087efd09987ac97828552664a85286209
  | 8, 0 => 0x2ed9a7d02e8aec302d6b59702c4efd302b4eced02aad2c502a66cb802a44c9302a29476029f3d030293834f02671301025314cc02369055022f5b96021e1e52021c73e40218617d0207384501c8098301bb69fa01ac149201a1834c01989e2b01872a40017e0a0c0171736701701e9d015d2f05015aa3b1013b14de01327f0d012c95250106104e00e7b65500e490f200e34df100e3454100e16fce00dcbcf700c8859a00c272ab00be76cd00b3358d00aa0da100a5eb0a00a4234400a0beb20090786c00860891007ffd3a0071fbf900600568005e8839004a7b8e00470d890046f3ef003dc7cd003363e6002cf9b00028e6e600274461001c5a73001694a8
  | 8, 1 => 0x5a3a6d205994e0505932095058b5bf6058a3d8e056f4351056d1a69056072cb05466fc7053e2f97053e164d053879fc0536237105251eed05230f67051ddc18051ccfc605069cbd0505070104f91e3204f63f8c04efc8e304e8498504e6a8e604e370c804dcbd2404d9263804d82b3504d39f6404c274a204bfb08a04b72d0704ad261f04a1510e04931ac9048e6b16048080dd047aa564047a8c3d0469fc6b04512b5a043a36f904394ab104285a160424c021041afb8f03fc77b603e92da003e71a2803d200c103cc369b03c6d38c03bd6c4403b7b65303a66d30035ef12e03542c3d03521905034fd8c70326d95103228a820311b857030b9f2e0304ebd1
  | 8, 2 => 0x9d0e1b709cc29ea09c4372009b48c0709b19a3509a383c1098bad04098b792c0960538708f7974308f35af208d84d9308cd086608cce1a808cb3f3108b846a80893ab680891d3ec089122110887a7f9087d84110860bcea085dbe650840cc910833f081081b258e08084ff208048f3d07fdcc9407da0a6007d5380107d0575007b7d6e207aed64007968c1507931375078c2302078b43f00773eec6074f616d073e208f073833f2073656e2072f7f9a0728bedf071cab2e06ff2dd206fe7dbd06f7d6d806e53df406dd620906c5219006b7d9d306aaeda7069910f8069506dc068a02260668cb1306508428064e1bc70636298506313f630628a79505b13f60
  | 8, 3 => 0xd0af0220cecdc840cec9d440ce15bee0cbd77520cb70d590cb268330ca057610c93dc330c7658fa0c760da60c5d09e50c5cb3720c58e9c70c51f0e90c4a50ac0c4935a10c3cedc60c37c6a50c196e4e0c1578280c131fe20bf2cb5a0be4c4570be40e860be3a7270be2b01f0bd7a59c0bae1a290ba9c8f20ba65faa0b9e0ede0b96d7c30b875eca0b866ec80b7b57a80b5e2c040b55be6a0b4e3eea0b35a2900b2b6c140afa32cb0ade4ed90ad774c60ad022ad0ab15de10aae70010a7fa3d40a7b81a90a79ceff0a6e173a0a5de0780a5b38270a52872d0a4774bf0a4450ea0a27b2a30a1fa6d60a1b57940a19d1db0a114cba0a00aed509f3898b09f055fa
  | 8, 4 => 0x1040b7c6101a47cf1019c3b41002acf90ff6dffe0fee22490febe2800fe4afc30fd78a7a0fd4456e0fccaf800fc98d190fc3b1df0f8c000c0f8510540f7d3e3f0f6fb1d50f68e3150f5d9a230f4f8a230f4a6ad40f3fa5900f1125f50f0ad3720eee32610ed7f6af0ec3fd810ebf39420ebe30660eaf769a0ea578830ea51d1e0ea4db010e9c67ca0e996db30e94c3770e8a2c390e7ab16f0e5d4c5a0e59054f0e490c8c0e35280f0e2e28580e29d3ed0e1afb9a0dfafd160df4ba580de3c5190dd52f760dc6364b0dc057020db736ce0db099bc0da26cfa0da1d53a0da0a32f0d98fc060d93f6b30d858f770d70b5750d6f23330d3268a60d297a2b0d1dbed6
  | 8, 5 => 0x13db892813d619ef13d3d28b13d1be3e13cd51aa13bb842513b9828713b61b6b13aa7fa1139f6e4b1399eb75137d159a13753dcd136bb81113594d6813571c9c13513c36134f8914134f23a81344c1b61327f4a713172ba7130f7cec1302fdba12ca8a6f12b9358512afea6012afcf6e129ed2ae129b214d127e0843127b8d1b125f84cb125eae7f1240509a122f0f4d12283bed12209f8712133409120d0f3e1203cd3d12034bf4120222c011f9ec9f11f618d911c5c3ad11aa665d11a74fbc119a690e118dadd3117f81a411592d331142352f1134d98b1110dcbf1102b90a10e39c5110e1377e10d0e74110bb77e910a82d0210a1a1561098c9ee107ed012
  | 8, 6 => 0x17f3591717ec9a7617bd26eb17b45a0e17b37a9617aac0af17903a5c176ee7dc176c71e2176a7442175d1aeb1746b404173cfd51172c750b1720c066171085771707845717018fb716db5f6716beb7f2169cbe5716775d8a1674876b1661dc78165abcdf16401d961630d50e1629cc28161f7ffb15f2636a15f204bd15efb7d015e137f715df4cf515d49d3915d10ff215bbcae315af78fc158f78ec1555760b1552f16c154035d5153bf06715385c941519ca3a1511635414d2544d14bec49b14ad19e114a6e77f149fd88e148c43fc148283401462a0c5145ff956145fb46d1450dfd7143fd8ea1425703a1410503314059dc113e2b36513e2976213e0cc0e
  | 8, 7 => 0x1b6e66521b5837d81b53b91e1b23c1681b1fdd0a1b0eab731b0732201afe9a501af16a911aee7c941aea655f1ae68ee11ae0bf181acbaf941ac1f5f11ac0a6871a9779e01a8f536c1a8af6b41a83ce1a1a8056011a7c3e521a6aa29b1a68e0fe1a532d1e1a3f09cb1a283d2d1a1972ce1a07b38819df2e5119d2c26219d2274119d040e319b31d60199ff51919874f1c1974f461195e1e14195d66b0195c3b81194af0fa193520121931cffb192c86ad191da051191c32dc191b1fc819104026190d537419011df918f7cbde18efce8d18d9abf618d94f5018a80b0818958e71186c5e1c186959181858723118539cf4185335d218461c8f183ce7d017f646cb
  | 8, 8 => 0x1efbdddb1eeddad41ee4d0121ee42f771ee3b6ec1ed9f2441ed62bcd1ecd97fe1ec652da1ec603ac1eacefbd1ea42c081e9c7ba21e9a3a7e1e8158691e78df491e62fd7b1e3f93701e3004351e0f69441e0b1fbe1df4b2581dedaf2f1de8d1361dde14ec1db7ffc01db580121d99665d1d923ce61d77f5811d70ff761d6373c81d60b0171d5dd9a51d2cf3d91d2790371d07c3b61d03bba91cf81ba61cd0cccf1ccba3cc1cca14431cc75f081cb620801cb5e8b51caf01861c7dfc941c5eb65b1c4d5a531c476a8b1c431f2e1c40ac411c37f0451c2824661c1691e51bfa5e071bf5b0b71bf2ba631bdd72051bdbce6a1bd662461bb05dac1b9c564c1b7a5e6c
  | 8, 9 => 0x2365547b234d27bf2342d5472337f35b2302751722f79af422ee679722e3ebdb22a71c5222a388752290404e2283ed73227bab03227957f7227950df227764612271ac23226da117225fee82224ee17e224e39fb223513de22224e8c2221f485220ca08e21f010fd21c729e421c37d8a21b1faec2194af73218fe437217822f52157c0af212d0825212a090721284dea21276e822118a27a211645ad210d411c20e76f1520bb0fcb2086e9f0207ec167207280b6204abf4e204396282021eb7b1fe3d3041fd256d21fd0f8631fcb2d161fb764451fb5a97d1f9a4ca61f8f8d0d1f83d1e61f5bbaff1f59b9341f298e651f1de2f31f1da4931f0388d61f03501e
  | 8, 10 => 0x2871cba0287072312858136c285801d82847b24b2830a0d7282dc9c72824a99327cf5e6a27bf85b727b98fbe27ac2d6c279db5db279984d3278efcce2787579b2783a7e0277c5d8227779bb627553f2c27458d052744e97d271ea9af26f7bebc26f0692126e8267a26e19d0326c85f7126bef7aa26bde4b626740128264fe52d264220532641a47a2631522f261807582617efd525eeeecb258d75272584a922256a916b255e9ba0255baff0255acdfd254667362525d628250812ec25077d4b25050bbd24ebbc0224e972052477aa2924582c8424521495244cc72724345c57241c84b42406283b23f9581e23e0f56c23d4635e23c8f7f123b38aa5238a1d59
  | 8, 11 => 0x2dfab8e92df66b9c2de173152dc4ee1f2dc27bdb2dbc729b2d99dce62d89d7ef2d7aa40c2d7a84bb2d58ab9a2d2ec2c12d1978e82cf73f712cf4a41f2cd787392ca95ed72ca6341b2c9301a62c8eb1fa2c6631cb2c24d2f32c06cf112bf840092bdfe4db2bdcb1e72bc59f972bb7946e2b244c1f2b1bc8932b0e0df22affad3b2aff62512ade85122adb030f2adaa06e2aa7af532a9d14172a92cbe42a8fee112a53f5252a21db2a29f3755c29e3487529cf964b29a39c6f299e9753298fe0be297a82c829697d89296719d329644aa429324e152931f168290f418528f36bc828d33cda28cdf5e728c93b4a28a985ec289f0a30288f73522876bb4a2874ea40
  | 8, 12 => 0x3330471e331534613308aad232e7a79e32e628cb32b2fd0b32b0ce5b32a999903291324f3288294f32876de63283b8b43270f6b932557c94321d0c08321af5983205f27831f4d4c931cd2cc231ca339331c0381631b9ebf931a3ec0b316bd38c314d36f33138cb793136e0b930f0d95d30eb7e7f30e688fc30c1874830b602a030ac4ed23088088d307effd7305d900f3049c223302d3f1d30001b992ff2a1812fe7b3912fdce9242fb04bab2fae93b12f96bd7a2f817f762f2ce4cc2f1615dc2f00a8a92efa42272ee480802ec0d7d02eb335402eb0efaf2ea224bb2ea096862e90878c2e8915132e8767582e835d862e7c58322e4918882e418a3d2e1c0d73
  | 8, 13 => 0x394a527a392c4c5d38e877c838c3287638bda5b138bd522338b59803388881673870083e385df51038420dc93833a83637edcefe37be323837bde226379d225b3796403b3781ed2b377ed555376da17e3749c00e373c43c53700099536b8da2f36abf7b236a9fed336a5a1a3368944f0367807bd36666fe93657d75e363a8e1f362c2de9360f9dd6360b6a1d35e1666635d682b235c09243356aef55355528273549b2c4353ad8eb353aaeb83511a5283500545934f6c0e434c8e31934881a82347febe2347b9daa346ac265346791383446f383343d60ba342f9bc1341746953415ef493414d87033a2557d339326b43390d60c338b1879337d9841337996e8
  | 8, 14 => 0x407cadcc407ac341406118d540571a604053505e40515311404f1c0b4039b304401d3ae44007f6443fafec013f7400f13f710af23f6bf1183f0e9b543efa67cc3ea014e83e40b5f03e2fc07c3e0ebd6f3de2b28e3dcc160c3daaba523da1925e3d6c4ec23d429f9a3d38dac53d3849603d1c041f3d02982c3cfb016e3cf1b6e73cecc7523cd859c03cbe5d1c3c8da8ef3c87d0b13c8353973c67770a3c5e4f743c2d39ee3c05bdc93c0186423bf1967f3bdd71503bbb90543ba96f373ba81c163b9ca4763b8832b03b4de8633b47e6193b288ce73b260daa3b073aa93acd18653a98b1d63a19bd8039f4a99a39b0ebc339abc5a239a7cb8f399246443968a07d
  | 8, 15 => 0x46121bf346117476460f7327460904e445f94da845eeea0445e8062945c91b5f45b849d64598fe6e4598dbbe458825a6457d9e624579b3684547ad9545454c15454129cf451c491b44fd62e044fca90544ec09c844a7bd1844a1f91244934a734483e74f4480fe54447f6ae944416be44432a2b04410508a440934a743eaded143d2189d43883612437cc8f8436fc26a42f9672442edcab542e0c79b429d4fbb428905764279bd32425e31c4425a217b42408b50421dfd19421b85c54200de3d41eeec3341c4966341bc4b33416b83fa41156fb9411034dc41063c874102d51040e86da440e3a0b840d45cfb40d05e0640c7e70740bb737440a58f804099ade0
  | 8, 16 => 0x4cd61f6c4c59683d4bf821fd4bc61a9b4bb826534bb40c424b68370a4b44559d4b3e5ee04b3d93f44b38cd064b2c95774af6824f4aed68684ad626ea4ad57ee54ab2c5254aaff7444a92b7334a90d7094a6f63944a3e29d449c5ad054986566349625c1f494cfff9493fdda9493e87e5493a64724928922f4920daaf48fb2c1248eba98648a5ecdd489b101b48812873486f50b5483e998a483c8ad54836c0824832285047e411a447e118b647b99dda47acdf5f47aa8650479d1394478e97c9477fb4b84751ba5d47505e274737a1c347329c4f46e2518646defc3546c84d3646b5d26346ac3611469fd4f0468eb2214682fc08467d24f34653911646474474
  | 8, 17 => 0x586cdc5d5810bd5357fd2bc357bb3e6f57071c3856ff797256ef368756deae6456d465f9567caa26564aa6bb5641bcf155f92a4155ca6f1f557150ab54ca6cfc54c4851654b87b94546d0492545070ed53d182935396ef0c5353029a534ae8af52fab04552f4ce4052d7a9b552d411bc52ae11525288adbf52385370520526955139a7c1512a43105110ebd250ee684f50ea69ea50e9642050e7646950e4280950ac2ba25038fb2a4ffd1e754fe0a1b14fd860234fcbbfcf4fb656414f915e3b4f5b420e4f4bfcf64f31ddbe4ef1a10b4e86f3dc4e8442d54e74b16f4e5c30d54e5b5c594e3c3bb24e2911e94e21d3cf4dd5efd54dd35b3e4d8509b54d46e930
  | 8, 18 => 0x6428028a63edca6b63e0daa363d558a263adfcfc636399ac6334a95e62fd67f962aefa0a62665e80620006a1617dc16d6176d13f616ffe686135d6cc611456b2610d120860e1690c60de9ed760b353776098f2495fe8db155fb3abc95faa0f485fa41af45f57bf115f3ab4355f34a0c25f2f0a2b5f167beb5ef7605b5ec4e5225e90800d5e86c0925dbfd0805d9c54c85d7868525d3a81815cf63f015cf5999a5cf4220f5cc901445ca815a85c99a7b05be7bf725bcadaad5b0f7b6f5acaf7bb5aca1dae5abdc3fc5a98a0355a6b151e5a33e2d959ff2f8a59f4705959f0bc1459e2e0a959d761a159c561af59c131e959af788e598f6dac5969550058701064
  | 8, 19 => 0x6efde4136ecbe70b6e9640da6e295eb96dd793846dd2c3f36daf1daa6d6fba8b6d50c60c6d4cd17c6cbd865c6cb792cc6cb6bc636c43e5f56bdfc9916bbbfd8b6bb218d26b6945db6b62e7bd6b2cd2c36af9ac156aa615616aa2202a6a9c940f6a6641406a5014066a4241e96a4116386a3999a66a1288ae698745fb69867cec696c9cd2694db2fc6945c2eb6900a5a468fe7a1e68e9346f689ca85b68632e7667f7955067c383356744022a670b5815670b06eb67059be166f1fde166a3aafd669fba10663a48f26638b7fe66381ed46614f26f660caa6565f9f29b65f1d3da65ae75b3658c58046581b3bf65093f8264fe0ced64e4a61b64dce4bd6428760d
  | 8, 20 => 0x81c8f638811b962280b06233804537a8800ae4bf7feb9f077f0cf0417e5a9a9c7e29734e7d7fd35c7d7af2fe7d55dda77d1637df7cd133b37be7163e7be41a0c7bc691fc7baffad47b4e07a07b34b1e67add67d179b3824679a826fa7979015b792037257903cd3c7888181d7880f6157842236077d70f00779d12677787a4287755d71d76fb387276c5c50276af798776887418766ac09b75e4b2df756863ab7546e97a752cfb8a751288c8748f851c748d65b87433b9e773c0aa6a7318b350729b6c29726bdaec72411a527222f879720f3fbb71885ba1716e180b713e3c87710cc4ed70c0b9b5705c75b9705717866f8b9cc86f7c5bef6f68d3f06f379d32
  | 8, 21 => 0xa1e20646a16a4df49fccea199f6e110c9ef636339e3da5289db81b2c9d3cc4809cfe4f8a9c93b0129c5e4c229a7600129a24df75987f252a97b521339638cb9c95df5060947f3947936fd01f92e93b1e925f47ca9222e77091c87a9591b653189113a2ba90dec01c90d918c890623ee28fd28c748f0439188eca291f8e57cfb38e112fb38d44168d8ca4821d8c32a5758b2b48f68b1a881f8adaab9b8a5c8ea98a252f07895b141589524669894ef71c893f3c1588a7ac1e88a10f0c8867ef2c88639db687fddcde873abcfc86eafa0c86c69ebc8694181385b6efd885af1b2c85838c2c85096e7584a4eb0983f51b8582c140f78291441882184bad8209e37d
  | 8, 22 => 0xf4062968ecfc9ad4eaff4b8fea706860e706f0f1e485ba91dee5d911d1555164d0c382e7d019f26fcc7fd607caa8a944c931c611c78d45fac52add9dc4fea445c46b744dc42f0bcac39cb30ec1ed07ecc1742ad0bfefdc66be0672c2bd816734bd55dc7ebb88d406baf6b536b9b2fd4ab7435355b68be0bdb6792bfbb425d75cb3f57bc5b3a58536b2f317fab2eae545b2919259b1660003af61ca13adeac070abef7db7ab0c916aaa619d8eaa41c7f7a9dcb0daa7af7ca5a6132c8fa5b78c30a57de133a500ddeea4dddfcfa454e127a43cdf4aa390573ea351b39ca240688a
  | 9, 0 => 0xe3257d80e0fad290e0815b50df7229e0dd52f760d0bb3830cb7f9e60c7bb71d0c425ce80c2409300c1163090c0824a90c0377fc0bfe0a830be3b0380bbf9b690ba7af270ba542880b66869a0b0609310af4115b0ab35a530a944c7d0a7c280e0a79ceff0a39e9750a311e9e0a1fa6d609dadc4209c5af4709ba04ca09b19a35099b0cec09680081090539cd08a4095e085b85c808013f8707c4f17b071ea43a0711a0aa06b05b560630f1ee05d2733205a526050576d5110542e9eb04abe7cb04a8654f044a390703f40f85039fa6b50383e8be0335e21d01dbcf0801c1685501b0f80c019055c001625893011ae94c00e490f200d286c1004d5d9c0028e6e6
  | 9, 1 => 0x227957f721a3d85e214fc1dc20e76f15209e72431f1de2f31e68924f1e1770491e0d69d71de811f31d4925861d2ad1231d0757211cca14431c9acddf1c8a2ea21c1abaa21bfa5e071bf02e491b840dc81b7555841ae7ca621ad4e0f81a8a871e19e9d5f819cec221194ad9ae1915790f18b837621859c37917beeb9217a4d8f817371562170559b116fa6d0e16f31e52168f19c11657bcb215c9f8f41487308f143d7d1d13e03d4013d5d67113753dcd13741cbf1364b39112afea6012859ef0121dabb8120d0f3e120a6cec1203cd3d1201c57111f9607711ccda2b118e5e791112b4a910fb98ac10b71541102361c40f0eb80d0ebf39420e703a800e5596ce
  | 9, 2 => 0x3bef7fd43b8d1b9e3b22e05c3ab903833a7f939238fc484438b5980338a9fcac37ea860536b8da2f36703f89360b2631357e1dd835758c3a35744cfe34f241283464a5e4343d60ba340a2dc33380ffa73261d37b326090e2321af59831e4c1ee31ce1ffe31caa44b31aa4f803157935130f8a76830eda8cc30c34cd82fa4cdee2f269dbf2efa42272ddbe40d2dc2dfc42d5200f02cabd3252b61d0852ab8dcba2a92cbe42a8bda8b2a3916b629c14690299e18fb293e92b528e43b1e28cb332a28c93b4a281f54352812935527ca2fab27792648271d84ab26f7bebc2656a6052603f20d256c840d2485daa42406283b240101dd233b13fa232c4b1422800a9a
  | 9, 3 => 0x5c7870785b351e825ac7d1315ab1743c59bbd97659287c475829b97a5677e956564640c555dc0d5c554859df54f5f618547a381d53d3845653a138d5536d36bc533d68305288adbf511cac5650cb1e2150b08bd550a908e24fb656414f1cdfd54efbd6594e22f6a64c9200844ad21b554ac2b996493fdda948dac755489a60354881287347f1495e47aeab8246b54ddb46ab6fb445af408244a8448844a1f9124407590243ff70dd43fc7b9e43d5596343a0521e431866bf428905764237a27041bedf3841b74a9a4129e34b4127055140c7abbd405751c5402b00353f3c68383e95daab3e56a3be3e25d6b23d99bdd93d8758e13d421e443d08ab7c3c73fa77
  | 9, 4 => 0x939b4d90938080398e7002488e00993f8ca08ee28b313f3789a80555875b116a873abcfc85629b1283f51b85834f9e1181bb00837db75c1f7cf8daf97cece04c7cabf9857c9ce0757be7163e7a6767ee79ef32f6775fe21d7546e97a7530fefd7247a0e3718b954e716e180b709007b37057f1b5702113af6ecbe70b6dc9ac696d7021b16d24b2e96cb8407e6c9c95426c17de8e6bdfc9916b842b116b6945db6b28d7896aa615616a3978db69ccab81698e487f698745fb683a42c9670c27f9669917df6589e6d064fe0ced64d81ee763e43bc363e0daa363c575536325c53d62f7dcfd62e4a8246197dc476169ebdc607c14dc5faa0f485f4afe4f5cf11f0d
  | 9, 5 => 0xe1fb7875c99a45e7c4fea445c3f2166cbaf6b536b91e934cb56d54dab5582d9eb30007c2abdbde47a9d71ec2a7ac2611a669c0eca6132c8fa3371a9aa0ae2d009af246f3980b9786
  | 10, 0 => 0x3d421e44343d60ba31caa44b227957f713753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x200000000072eb006898260041314c10000000000c0000000008001904a1028000000000c00000000040010494205
  | 7, 0 => 0xc05102800c4048824000701440a006340a20400230209028000531082400000000060001805205000000000180118014824000100c414000000000d000146890200094018814000000001a000000000400318209050018d2108100000000000000280220a000000000100000000030000000000000008122090012a05102800000000040000000000000000000d0000000006000d8014814004600c4120020480209
  | 7, 1 => 0x1800060588100000000012005600220a0000a071028000000000c00c019240a000000000b0031820902800020288280005108414000080e20a002300290480000000008000000000a0000000007000000000000000000030000018a20800564802040029040902801905248100005190408000181220500180409020000000001000ca212412002501220a00318849028000000000c00c01224080023402205
  | 7, 2 => 0xca010280041028814000101440a000280620900318489020008521081400641024120000000001000000000500000000018000901c40a0001440209000000000480000000018006400c40a00000000050000a02105001490188280000000002000000000500000000000000e018810000000000e006201620500000000008009810481000c400a414000280520900108429028018d02881000c690040a0000000009
  | 7, 3 => 0x11a0b1020000000003400091aa412000000000d0032a401050018442481400ac80c41400000000020031a40104800c9034824000000001600028162090013020902800000000140001014412000681520a0031820905001490388280000000002000000000000014031048000a0088100042024414000000000c001800b1020000000001c000000000800000000060000000004001182348140084824412000080a204
  | 7, 4 => 0x280109420824000281c412000280220500328489048000000003000ca900414005609120400310289050000000001c004210a41200520c920500000000010000a018810000000001a0010440209001a26a9020000603882800ac004414006014920900300289048018442482400000000020060109209000000000280094008828002082440a0000000002000146890200000000000000000000e0056041204
  | 7, 5 => 0x500002058810000000000e0000006109000000000000000000028000500440a005054020400192031028000000000800ca12240800028022090002c689048000a008828000000001200460952040000403104800020588140086992408000000000700000000018000000001c0020a8040a000000000100300031050000000000c0000000006000580220a000000000480006038824000501a4120036406209
  | 7, 6 => 0x80000000010000102c4080000000000001188090480000000014004602c4120000000006003004690280006048824000000000800354022040000409102800090208100000000004006540a20a003200690280000000008004a8044140000000001000820910200000000028008c2924080001802204001300290500000000018006891a408002148420a00000000050000000003400c00a24140036051205
  | 7, 7 => 0x58000000001c0046082408000000000900000000068019121081000a882440a0000000002000000000080195200810000000000c00000000000000c0110500000000008004c00c408000000000b0031a05102000000000000000000000000000000c002b2051028000a014828002a00a4140000000000000000000680000000000000102c4140000000000000000000180000000004000000000a000140420a
  | 7, 8 => 0x3282090480006014814006c8804080025002205002300a9048018452481000070144120064015204000820310200005010810008400c41200000000010000000002f5109434c1000c690040a002500620a00322421050008d0088243ac21aa614000000000000082091050018c42481400c8908414002604120400004091020000205882800000000040001816204002b2011028000000000c00000000020023402204
  | 7, 9 => 0x2c0310200000000008000000000e002048020400320209028000000000800000000000002806209001b0209028014954481400a001440a0000000001000000000600000000034000702c40a000181220a00014a69028018d200824000900c408000000000600000000018009103882400c402c41400000000040002c03105000c934481000c600a408002500e20a003182090280180134810008c8904120006544204
  | 7, 10 => 0x1084290480000000004000501c412000281220a0000000005800940188140000000002000000000300000000040000000001800a680c40800000000060022a011050008c02882400ac122412006548420500000000018000a05881000a480c414001500220a002b040902800c500881000c400a40a000580e20a000000000080000000010000000000c004604120400000000018000000001c0048814414000280e205
  | 7, 11 => 0x102401048000a058828000000000600008122090002c011020000503882800a482a41400200c8209002300690280040104810004c082408002500e20500004209020000000000c00000000080000000001000040b104800120388140000000012000000000900118011020000000000400a481c414000000000b001b204102800140488140046804412002540a20a00292011028000000000c000300a414000580e209
  | 7, 12 => 0x20000e058824000529240a000000000800000000010000504882800ca81440a0003412209001000710200041028814000702c414002300220900000000030000a058810004c00a41200210022090012a091050008d0288240000000006000000000000000000018000600881400a4a9a41400000000010012a09105000000000200000000008000180e20a002920a90500098104814000000001a0000000004
  | 7, 13 => 0x18000000002400c4082414002048020400000000008000000001800ca00a414002008120a002a20310500144018828000309a408001041620400024021028010905882400ac11a40a000000000100308a4904800000000040000000002000000000000004209020019502882800c802a412002500e20500000000050000000002800c40a24140000000000000000000000012008824000b0144120000000001
  | 7, 14 => 0x308a09020000e00881000000000080065480204000000000500000000000000c8144140000000003000000508480091420824000300440800058062040000000004801842448263ac409a6080032015209002b240104800812008100000000008000000000ae232a0698500000000014000000000800000000000001c011028000e544828000280840a0000000001000000000000000210428004680c4080000000004
  | 7, 15 => 0xd8214810008481c414000580e205001b0209050018442482800c8908412003604120500000000020000000000c000000000000324d1204000240310480094018828000000000a000000000600128469050009420082800000000020000000009000040510200000000024004200c4120010440204000000108281584054c28004c00a414000000000c0000a071048004101082800002102120056051209
  | 7, 16 => 0x1c031020015810481000000000040000000000000140110200080048810006c00a414000394d20500000000010015100881400000000140002812209000000000000006038814000000001a00000000090031a051020019121081400a692a4140000000000000000000000000000008004c082408004609520400000000020008c04882400070244120000000000002300290480188054810000000000c0032416209
  | 7, 17 => 0x1180b104801400288140003004414006009120548b106898200000000004002c02c41400000000010031a401048009404881400010144080000000009002b20310500118524824000a08240a00650052090023020902801942448100003188412000000000a00000000068000a10481400000000120000000000000000000000094028814004682c412002048020400000000048008c02882400409004080000000008
  | 7, 18 => 0x180012038828004681440a00611492090000000002801843548280000000014000280e20900032051050018c1048240000000002000008c1040000000001001881048140000000014000000000600024a01028015101881400000000060000000006000000000200000000018000101c40800000000060000000001000000000040000000012000000000c00000000060009105882800000000080010440204
  | 7, 19 => 0x32a210200190504824000502c4120000084109000000000200184524810004682c408000000000c00000000000000000001800000000180002816209000820310200000000028000200a4080000000001001302090200019310814000000000800000000020031020902000000000140000000002000000a109000000000680000000034000000000a000000000d000b00a905001941048100005004408000380a204
  | 7, 20 => 0x3080a9020001603881000000000080000000000003224210200006008810000000000800260412050030086902001455108100000000018000000000d002302090200098104814000300440a002604120400310289048000000001800a081c4140002812204000000000000000000020002008240a006305120a00000000020000000000000030144140002812205001b20310480000000020000b0244140021484209
  | 7, 21 => 0x1884148240003004408002540220a0000000000000000000040000000000000480e2040000000001800020188240000000012006348020500108429020000000002c000000000600104c5204003008490280000000004006c8144080005812204000b007104800000000180009014412000000a109
  | 8, 0 => 0x500000038410000002c20a0000000004000000000200000018414004090040800000000000000409102000000084100000100208000000000000000030848000000002400001aa20a000008d1040000046885000000384100000000012000181620a00000a688500012058824000000001a0000006109000000108280000100414000010220a0000016104000000108480000028410000002c20800000d5109
  | 8, 1 => 0x50000005841400000142080000084104000040a90500000000004000001c208000000000400000000040000000842800001222080000000005000000708400000514424000300440a0000091104000000208200000000034000000001400644842040032a401050000004442400000000000000000009000004288480000214410000000c20a000000000a00000000020000000000400a880c414000080e204
  | 8, 2 => 0x4008480000008414000011a208000008010a0021a011050018d2108100000004212000008010a0001c0b1050000000003400000000120000000001000000000500000000024000000000a006340220a000000000100000000000008282c408000000000000000000020000020042800ca90840a000000610a001024010200080058814000018a20a000180e2040011a051020014d01881000000000080000016109
  | 8, 3 => 0x200000210428000502c40a00204802050000042082800d50088280042908408006400520a000000888200000028410000021220a0000040105000040910500000008414000001c208000004d1040000040082001410188240000000004000080620900000050820000000001400a682440a005640620a000000108580000104414000010821200000000050000000005000000384140005004414000000000b
  | 8, 4 => 0xa08828000000000c008282c40a00000000010000000002000000584280000000004000000000100000070850000000002400ac80440a0000006104000802090200000000004000018a2120000000005000b2051050000000000800000000140000000003000140b1048001a05482800000042120000000002000002008200149008814000000000a00000851040028209102000000144280000000012004600d205
  | 8, 5 => 0x142090200000000018004c00440a0026006204000000000500000000028004082c40800000c910900000090820000a0488100000004212000080e209000000b082800000184100000000002000004810a00000420848000003841000031084080002802209000040310500000010424000000c212006100d20500000030820000a00882400200044080000000002000000000400000000008000001c21400000d1105
  | 8, 6 => 0x200000058414000000001a003240d20900000208828000a058828000902c40a0000000003000000000400098104810002c014414000000a109000000000680000038410000500c4080052406204000004088480000000024000000420a000080e20a00000070828000000002c000000000a00100412040000000000000000484100000192212000000000100000848848000000002400000902140000000009
  | 8, 7 => 0x6288280000000008000000001a000180e2050000005085000040148100000000014000000610900000000028000000001000001aa20800000851040000407105000812008100000014208000000000500000020820000003842400000000160000006104000000108500000018410000000420a0000000000000000000200000210428000000000c000000000100000000028005902881000000000000002806205
  | 8, 8 => 0x508500149048824000010821200000021090000006882800000000300042004412004250d20400000030850014d0488240000000000006448420a000142a90200000028410000000c208000000000d0000000002800000000240000100212000008010400000050820000000002c000000001000000000050000064885000001044140000000012000000000900100051048000000002400030244120000000000
  | 8, 9 => 0x26884800000184100000290214005254d20a000000000080000000004000000000200000000050000002885000000000100000000002002541220a0000001082800410388100000000012000280e205000240b1050009801482800000082120000000003000820910480000000014000001421000000511090000062885000000184140000000006000009510900000000018000000001000000000080001816204
  | 8, 10 => 0x40082000000000240003108414000000e108000000708500000000000000000c2120000000009000000508280000134410000001421400000000010008009104800850088140000082208000000000500000000068005900881400030244120001812205002020b10280000000014000902c4140000000009000000508280000000028000000000a000014910400000000020000005842800000000100000108105
  | 8, 11 => 0x20005503881000000000020000000002000000000180000100428000301c408000000e104000006008500085210814000028a214000000210a0000000002800000384100000000014000000a10900000000040000604881000c690040a0000016109000000508500000028410000d21a4080000101109000000000000000154414000000c2120021484204000000108500000020410000000420800000c8105
  | 8, 12 => 0x14071050000000001800000000060000002104000802090200000200410004200440a000014d10a00000050820000035442400a080c41400038122050000001084800000000140000000004000004010500014071028000000000c000000000c00000951050000000000000005444280000024214000001210900014011020000000000800000242120000016105000000000080000000028000011a2080000080105
  | 8, 13 => 0x6488280000028414000302441400000d5105000140910280000000028004c80440a000010010a0001401102000000000040000004212000280620a00102051050000000000800000000140002816204001a203105000000184240000212212000010d1090000006884800000000340040900414000001510a0000000005000000000000000082214000008010900108071050000003842400000aa2080000002109
  | 8, 14 => 0x18d20082800052a2412000000d105000000908480000000034000000000000000000050000000002000000284240000014208002604120500000000048000035442800a081c414000280620a000008088280000028410000000001400254062050000000000000001244240000292214000180e2050011a051050000a04882400000000000000002104000000000280000144410004c082408005340620a
  | 8, 15 => 0x4a88200000028410000102a414000008410a00000000040000a01882400000000020000006105000000b082000003204240000000002000100520900000070848000000001800000000140000104104000000000200004018810000000000a00000061050031a051020000000001000000000080000000009000000308280000014424000000000000000c410900000000008000a008810000000000e0000000001
  | 8, 16 => 0x108200000000008000300440a000080e204000000000080000058428004082441400000000060002c0710200000008414000010a208000000000400000a4885000000084240000000014000000000900000000008000002841400000042120000000000000002008480000000014000000000a0000002109000000000080000000028002082440a00000c910a00000a68850000000000400070244140000006109
  | 8, 17 => 0x50850000a0388240086804408000000000d0000c0710500000000024000011a212000000a10a00000090848000000002800001aa2080000000000000000308500000304410000501c4120000000001000000708280000524410000000000800001081090010009105000000144140000014214000000000000000010850000a018814000000c214000000000000008029048000a044810000008020a0000000009
  | 8, 18 => 0x90820000a1548280000000008002440620900000000058014500881400002a2214000000a105000000000500000000028000000000800000121090000000000800000484100000004212002604120400004091020000002842800000142080000115105000000908200000028428000101c40800000000030000000005001952008240000000008000009510400000000050000000000400c0122414000000a108
  | 8, 19 => 0xa20820000000002400000000000000006109000000508280000000014000001421400028022040000c0110200085210824000000000a0000006109000000708500000000024008480440a000000e104000000b0820000031441000000142120000002105000000000480000000014000102c41400000041090000064882000000000040000000002006008d20500000000040000003842800000000120000000004
  | 8, 20 => 0x100000000024000010220a000011510400000420828000000003000000242140000002109000000a8820000010042800002922140000000001000000000680000018428000000000a002440e2090000003082000000104280000000012006200d205000000508480000000000004280c40a000000000100000000050000002842800000000060000000009000000908200000000010000000001a0000000004
  | 8, 21 => 0x100000000000000000c20800000161090000000005000980148240000014212000000a104003224210480000028428000000000000000000000000000005000000584100064824408000000000100000000000000000002c00c69004140000000005000000000680000000004000000000800000000050000000002800550488280026804412000001210500000000000000001842800000822140000000005
  | 8, 22 => 0x20014d434824000002a2120000006104000000000180000038428000000000800000c51040000000002000c5048828000500c408000000e10a00000000048000000000000000000040000000002000000108500000028424000010221200000000000003003102800000184240000000008002148420900000000048000a1448280000000012000001210a000040710200000324428000000c2120000000001
  | 8, 23 => 0x1082800004144240000280208000180220900000050850000000000000c680440a0000085104000000908500000028410000000000e000000000400000000008000000000000001aa214000000000400000000068018d144810000301c40800000000090001403102000000000180000000008000000000a000000000500000404424000c0144120000002109000240b10480000000024000000000a000000000a
  | 8, 24 => 0x1a20b1050000000001400000822140000000005000000000080000000004000008220a00000801050000003082000000184240000000014000180e204000000000480000000024000000c208000000000b000000000500000514410000000421400000000040000000004800000000040000000002000000410a0000020084800020348280000080208000004910900000608848000000002c00000000000000041104
  | 8, 25 => 0x407102800000384240000000000000014910a0000000005000000000240000000014000000000600000000058000000001000a2824408000000000400000000040000002841000000242080000002109000000000000085210810000000000000000d5104000002408500141038828000028a20a003440620400000000040000001442800000000000002816204000140b10500000000000000002c2080000148104
  | 8, 26 => 0x5082000005244100000000002002140a20a000000000480000000004000500c40800000041050000000005000000000000000000014002440a20a0012203102800000000180000000000000000d10500000010848000034442800000142120021484204000140b10480000000010000010020800000801040000042884800812008240000014208000180e20500000a488480000008410000001c2100000000001
  | 8, 27 => 0x8000000001000000042120000012109000000000200002048810000001420a000381620a00000000000000004841400000000120000000009000000000080000504424000001a2120000000003000000000400098104810002a81c40a00000000090000040884800003104240003004412000000210a0001c0b102000000084140000000014000000000a00000000050000000002400000822080000000001
  | 8, 28 => 0x42082000000000340000000012000001210a0000000000000000000280000000006000000a10a000004088200000000014000000c214000000a104000002a8848000000000000000aa208000000000c00000000018000010042800000000140000000009000004688480006038810004c80c408004241620900000000038000000000c004c082408000004110900000428850000010441000000000120031406209
  | 8, 29 => 0x140b1020000040041000002a221200364022040010209102800000384100000100212000000d10a000000908480190014810000001420a000000610a0000000004800005204100003024412006348020500000000008000a01082800050044080000000003001024010500000018428000000421200000121090010a42102000000000040000000014000000000c00000400820000000000c00002102120000000001
  | 8, 30 => 0x82084801912108280000000012000000e10800130209020001203882400050a24080000000005000000000500000000008000000000a000000a10a000004688280000008414000002c2120000000001000000000200000028428000000c214000000610a0000000003000000584140000000000000010510400000000068000e0488140000000002000000210a00000010828000042441000050244120000000000
  | 8, 31 => 0x30820000000000c000010220a000080e20900000000010000002842800000142080000115105000000a8850000000000c00ac80c408000000000000000a88820000005841400001a22120000000008000000308580000000028000010820a000000e104000000708200000400410000000c212000000a109000000688500000000010000002c208000000000b000000508200000234410000000001a000080e204
  | 8, 32 => 0x108280000018424000000000a000000e104000000000000000000024000010021400000021090000000006000000084280000000014000000a104000aa01104800000084240000000006000080e20a0000009085000000000040001024408006348020a0000000003800021048280000000006000000d10a0000000002800000000040000014214000000000c00000090828000051042400000000080000000004
  | 8, 33 => 0x480194014814000000000600038162040000007084800000000040000000002000181220400000000050000054442800000042140000041104000000508480000000024000000001a00000d51090000000002000001544280000000000000000000100000a2884800d814481400000000020000000001000004088200000000004000000c214006440a20a000000000480000304410000901c4140000084105
  | 8, 34 => 0x40082800000000100000000012000000000a0000001082800000000240000000008006348420400000620848000014442800000000000000806209000004a885000002144140000004208000000a1050000000002800005104280000000014000000210400182091020000a04882800c012a41200000000090010207102000000000240000000004000014410400000090848015824481000000000020000000000
  | 8, 35 => 0x1082000000000140000000000000080d205000000000080000008424000010a208000000210a000000000080000200424000028a208000000000300000400848000000000400000242140065484205000000000000000154414000028221400000c11040000001085000000000000000014208000000000a0009a011028000002842800000000120000081104000000000200000028424000029a20a0000000009
  | 8, 36 => 0x508580000000028000000c21400000c81050032a40104800000000040000000014000000000100000090820000000002400000000080000000009000000000680000018410000000001a000000000a0000000000000000184240000024208000000610a0028a031048019501881400052a24140001816209000000000500006048810000018a214000014910a002120710200059008824000300a4140000000003
  | 8, 37 => 0x4888500000100410000000000800000c510500000090820000000000c000102c4140000101109000000000200000000024000000000000000161090031a42102000004244240000108212000004110400300489020000052042800000a22120000006104001b203105000000284100000108214000000210900000820820000004841400001002120000085104000008688280191210814000000c20a0000011109
  | 8, 38 => 0x31a4010280000048424000001a20a0000000005000004088200000000004000002c208000000e104000000000000000008410000000421200000d51090002c07104800840388100001024414006540a20900000000028000000002400c6908408000008110a0000001082000000000340042804412000000000400000000000000000000c006280c40a000001110400000000048000003841000000000000000002105
  | 8, 39 => 0x28000000000000000021090000002085000000000200000000012000280620500000000000000000001800000242140000000009000000000180000320428000000420800000000000000c01104800000284240000000000000000000300108051050000000001000000000020000000000000000308500000048410006080c40a002001620400000010850000a048814000001420a0000006109
  | 8, 40 => 0x508500000000004000002421200000061050000000002000d5048828000000001000000000010000000002800003244140000000002000000210900000000000000002842400ac122412000000a1090000002082000003444100000000000000000210a0000000002000001044240000004208000014410a00000208828000002841000001002140000000000000000000080000000004000000c2080000000000
  | 8, 41 => 0x2038810000000c21200000c81040000020084800160388240000182208000000210b0000000004800000000180000000002006548020900000010828000000000400000000120000000003000000108580018018828000001c21200000061090000000000000000084100000014212000181220a00000010828004003881000000000140021406209000000000580000018424000501c414000000000b
  | 8, 42 => 0x20000000002400000000020000000000000000288480000048410000501c4080000000000000148690200000000014000000001600000000050000009082000002004100000014208000280e2040000000006800005204140000014212000000000300000a00820000a05482800420244080000000001000000908480000000010000028820800000061040010a0910280004014824000301c4120000000000
  | 8, 43 => 0x3000000000040001024408000180220400000090828000050041000001a22140000000001000008688500000000008000020a212000001210a0000005085000000000180020024408000001610a000000000180000000018000002c2120000000000000004208480000000000004281c4080000000001000000b084800000184240000000000000000000c00000428850000000001400000000060000000001
  | 8, 44 => 0x5085000003144100000014208000000000c0008020904800000584100000014214000081220900000000058000000000c0000000000000000a109000000000480000000024000100c4120000000004000000000000000000000002881c4120021484209000004208480000144414000002421200000021050000009082000000384140000000014000000a10900004071028000000000400000000020002806209
  | 8, 45 => 0x1c002008240800000161090000005085800000484100000000000000000a10400000000008000000000000000000000000095104000008a8828000000000000000000100000006105000140110480000000024000000000000001001090000000000800004244240000000008000000610a
  | 9, 0 => 0xa88848000000002800000000140000011104000002a88200000008414000000000a0000000004000000108200000000004000000000a000010d105000004288200000000008000000000800000000040000028884800000144240000000008000000000a0000048885000000000140000000012000004d109000000000280000000010000010820a0000012104000000000200000214424000001a2140000002109
  | 9, 1 => 0x888200000344428000000001400000000040000000002800002004240000000002000009510a00000030848000000002400000000140000000004000000000400000058414000010220a0000011104000000508480000144424000000001600000000090000040882000000000280000000012000000000900000000048000000001400000a220a00000121040000000002000000284140000000014000000000a
  | 9, 2 => 0x88820000000842400000000140000085109000000708480000000034000000000a000014d10900000000048000000001400000000120000000005000000b08480000210428000000c21200000000040000068884800000000240000008212000000a105000006a88280000000024000002a212000000000a00000000020000000001000000000140000000004000000000480000000014000000c208000000000b
  | 9, 3 => 0x480000000004000001a20a000000000a000000688500000000028000009a20a0000095105000004688500000234410000021a208000000510900000000048000000841400000000080000000004000000000080000008424000000000a000014d109000004688200000204424000000000c000000000500000200820000000002400000000080000015105000000000200000234410000002420a000008d105
  | 9, 4 => 0x400820000000001400000802120000000005000000000400000204410000000000a00000000010000000002000004344100000102208000001210a000000000480000034424000000000800000911050000000004800000000240000000004000008010a000000508480000204410000000000a0000002104000000b0850000054442400000a2212000000a10a000000a8848000000841000001002120000000009
  | 9, 5 => 0x280000544424000000000a0000000005000000000480000104424000001420a000000d109000004888480000008428000002c20a00000000050000042882800000000200000000008000000000a000006a88480000000010000000000a000001610900000000068000003842400000042120000000009000000108200000000010000002a212000000000400000000048000024442400000aa2080000115105
  | 9, 6 => 0x708480000018424000021a208000010d104000000000480000000024000000000000000061090000000002000000000140000008212000005510a0000000005800000000000000000014000000a10a00000000048000020041400000000160000000009000004008200000144424000000001400000000090000000005800002344140000000000000000a109000000000200000000010000021a20a000014d105
  | 9, 7 => 0x8a8820000002841000001082120000000004000000308480000454410000011a2120000051109000004288200000000028000021a208000009510900000000020000021441000000000120000000004000004888280000028424000000000a000009110900000000048000021041000000042080000005109000000888200000034428000011a20a0000085109000000000080000018428000009a20a000000410a
  | 9, 8 => 0x708500000034410000008220800000911090000000006800000084100000100208000000a109000000508480000000010000002a20a0000000009000000000400000028414000002a214000000e105000000a88500000000010000000001200000000010000002885000000000100000000006000014d1050000000003800000584280000080208000001110a000000000500000008424000010a2080000080104
  | 9, 9 => 0x5000000000100000082208000000000a000000000500000000010000012a212000000000a000000508480000000024000000c208000004010400000088850000003441000001a2212000000a1040000002884800000184140000000012000000d104000004888280000000010000000000a0000055109000000000380000010424000000420800000000040000006882800000084280000000014000000000a
  | 9, 10 => 0x8410400000030828000000001c0000014208000014d104000000000480000000014000000000600000d5104000004008500000000028000000c208000001210a000000000200000154414000000c2080000016104
  | 10, 0 => 0x100000000008000000000400000000048000000001400000000080000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 6 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 7 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 8 => checkCutEntry dom_103 roots_103 7 s ws hint
  | 9 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 10 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 11 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 12 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 13 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 45 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 45 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 639 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 639 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1046 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 1040 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1046 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))) (range_split (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))) (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960)) (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 208 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_208 : ∀ i, 208 ≤ i → i < 224 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_224 : ∀ i, 224 ≤ i → i < 240 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_240 : ∀ i, 240 ≤ i → i < 256 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_256 : ∀ i, 256 ≤ i → i < 272 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_272 : ∀ i, 272 ≤ i → i < 285 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 272 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 285 → Z 9 i = true := (range_split (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48)) (range_split (range_split z9_64 z9_80) (range_split z9_96 (range_split z9_112 z9_128)))) (range_split (range_split (range_split z9_144 z9_160) (range_split z9_176 z9_192)) (range_split (range_split z9_208 z9_224) (range_split z9_240 (range_split z9_256 z9_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (22685491128079707269796655474575097727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97202__k12_aux

theorem PEqualNP.Outside.V_meta_97202__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685491128079707269796655474575097727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685491128079707269796655474575097727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97202__k12_aux.upper, PEqualNP.Outside.V_meta_97202__k12_aux.lower⟩
