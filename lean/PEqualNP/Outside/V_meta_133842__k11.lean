import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133842__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xafafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xefefa0a0efefa0a0efefa0a0efefa0a0efefa0a0efefa0a0efefa0a0efefa0a0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa000a00aaa0aaa00a000a00aaa0aaa00a000a00aaa0aaa00a000a00aaa0aaa0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0000afafa0a00f0f0000afafa0a00f0f0000afafa0a00f0f0000afafa0a0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xeeffaa00eeffaa00eeffaa00eeffaa00eeffaa00eeffaa00eeffaa00eeffaa00
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeeefaaa0eeefaaa0eeefaaa0eeefaaa0eeefaaa0eeefaaa0eeefaaa0eeefaaa0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x2000200aaa0aaa002000200aaa0aaa002000200aaa0aaa002000200aaa0aaa0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x4f4f0000efefa0a04f4f0000efefa0a04f4f0000efefa0a04f4f0000efefa0a0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x66ff2200eeffaa0066ff2200eeffaa0066ff2200eeffaa0066ff2200eeffaa00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0f0a00aaafaaa00a0f0a00aaafaaa00a0f0a00aaafaaa00a0f0a00aaafaaa0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x464f0200eeefaaa0464f0200eeefaaa0464f0200eeefaaa0464f0200eeefaaa0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (4, 5), (20, 16), (20, 21)]
def r1sG : List Nat := [0, 1, 1, 4, 20, 20]
def r2sG : List Nat := [16, 5, 17, 5, 16, 21]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22076468498448]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35aae
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 20, 22)] (by decide +kernel) (by decide +kernel) low_21

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_25

namespace S_45
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (4, 5), (37, 5), (8, 9), (12, 13), (45, 13), (33, 41), (40, 41), (45, 41)]
def r1sG : List Nat := [1, 1, 4, 37, 8, 12, 45, 33, 40, 45]
def r2sG : List Nat := [5, 9, 5, 5, 9, 13, 13, 41, 41, 41]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [49672052081925]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf23709b2cb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe03f21b7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (4, 5), (37, 5), (20, 16), (20, 21), (53, 21), (32, 48), (33, 49), (52, 48), (53, 49)]
def r1sG : List Nat := [0, 1, 1, 4, 37, 20, 20, 53, 32, 33, 52, 53]
def r2sG : List Nat := [16, 5, 17, 5, 5, 16, 21, 21, 48, 49, 48, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x824956c3
  | 4, 0 => 0xd6ebbf249f0353f577ec0a5763aac0025723f541
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000ce0002000200020cc00cc0000000330030003300308800880088008b3003300110011cc000000cc00030003000300030
  | 0, 1 => 0xc000c000c000d1001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x5139451084503745106454034
  | 5, 0, 0 => 0x51034
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31f890f90cf8a96ff9ce0cf8
  | 0, 1 => 0x307569
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1a0daf00fffadef21fe50da
  | 0, 1 => 0xf25521
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc05d790b531db19e4b506e330617c059003f90fb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

def isoMv_27 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 20, 22)] (by decide +kernel) (by decide +kernel) low_29

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 41, 43)] (by decide +kernel) (by decide +kernel) low_45

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (2, 18), (3, 7), (3, 19), (4, 5), (37, 5), (6, 7), (6, 22), (39, 7), (20, 16), (20, 21), (20, 22), (53, 21), (55, 23), (32, 48), (33, 49), (34, 50), (35, 51), (38, 54), (52, 48), (53, 49), (55, 51), (52, 54), (55, 54)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 3, 4, 37, 6, 6, 39, 20, 20, 20, 53, 55, 32, 33, 34, 35, 38, 52, 53, 55, 52, 55]
def r2sG : List Nat := [16, 5, 17, 18, 7, 19, 5, 5, 7, 22, 7, 16, 21, 22, 21, 23, 48, 49, 50, 51, 54, 48, 49, 51, 54, 54]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [60710286528528]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 55
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x56ec008c
  | 4, 0 => 0xfdba7a33892f7c9c803035a3
  | 5, 0 => 0xfbafedf1f7468303e79bfcbce7878000e2d6b22edf4fab6dd608a0a5d18f9ef8d1756b53c9741f9abfb70f65b32919d2b2b6305cb273b1b3b19ce71bb11e0d4eaa8483f1aa83fa32a542467ea52812d9a0dd3c669db5e8a98e6426ae8e5b9c1a8e4168758d8b89ce8995389586d073208436b7c781e9e0d17e36a1b87be4219c79ebcb4579d197a07168902f6d1db9bc6d0386176cf22bba69788b91682c7c1f674ff7545c3790925a81e5cb4c040eaf45607c323a7a85e12ffdf6431db2c35616ea88c30e2d2d670c0af4050bee6b3e09e256f409c8234f045e3732
  | 6, 0 => 0xfc6186b5fab4a6aef7570b67ef93752cede69525bef1a8369661eed3963660d18c58126467d0cec254055a6827b801ee236d2b7b2352f7d61249c6e810d1578a0ed4e76f0893e0840322b61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000fff000000ff0000cf00cf00cf00cff000f000f000f0aa00aa00aa00aaff00ff00000000cf000000cf0000a000a000a000a0
  | 0, 1 => 0xaa00aa00a000a000000000ff00ffaf00af00af00afff00ff000f000fee00ee00ee00ee0000ff000000ffcc00cc00cc00cc00000000aa00aa
  | 0, 2 => 0xee00ee0000000055005500550055ff00ff00550055aa00aa00000000cc00ff00cc00ffff00a000ff00a0f000f00000000011001100110011
  | 0, 3 => 0xf000a000f000a000000000f000f05f005f005f005fa000a000000000ff00aa00ff00aaaa000000aa0000fa00fa00fa00faec00ec00ec00ec
  | 0, 4 => 0xff00ff00f000f0e000e000e000e0aa00a000aa00a0ff00f000ff00f0f0000000f0000050005000500050ee000000ee0000ee00cc00ee00cc
  | 0, 5 => 0xff00ff00aa00aaff00ff00ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x810c7408614040840434
  | 5, 0, 0 => 0x1842d70d4610951655461090d4610950050861130d42484240518444b0d421850c75086103414218424f51842c3394218424d53062431d4218b0c750842c329461090c85
  | 5, 0, 1 => 0x1890d41d4424350a50867c90d421893475184243794218425d5184240714610958e509b10969421895875084256294610900e50862401d4210900a508664901421846035
  | 5, 0, 2 => 0x1912431d444490ca50844c329429232435086118015518425650861050d4218426250861210d42184803518444959462431ce51090ca39422431ca5184449014c1842435
  | 5, 0, 3 => 0x248424351842c35142184983508610995421842d650868c901421842c05
  | 6, 0, 0 => 0x861090c060a418424360861090c7608664424360021842c35a02184243600611124350061090ce50021890c750021090ca50861090ca60061090d450861090da608612324369c2184243609b1842436
  | 6, 0, 1 => 0x218425650861090d66a4218424360021842405
  | 7, 0, 0 => 0x21842435
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c00ffe0f800a7e1cfff0ffc0b2b12dbffc480a020002c0c480
  | 0, 1 => 0xb2b1200003b7fb3f12ffffc4bfb7b1ef81f07ffa721ce0000036
  | 0, 2 => 0xb7b1201353b49fffff26cac480a7e1fffe0fc80fc31201213841
  | 0, 3 => 0xf83f200003b404fcedfec0c480fabf2dac0c000febffdadcc7b8
  | 0, 4 => 0xfffff02d0c780b031203f0ffc0f83e001303b40b030002dcc738
  | 0, 5 => 0xfff12dbfffc80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3bc20b7fffa2dffebcf710f7d232b57dbff0000ffea8b400d5d2
  | 0, 1 => 0x32b574800ffff3bf77ffff082df7bdff80005d2e729ce000d5f6
  | 0, 2 => 0xf780003352a09ffca824ca0000e729febffffffc400000210801
  | 0, 3 => 0xc43df4800f7d2ffca8b4000000ffffffccad024f6bdfdb9cf7fa
  | 0, 4 => 0xfffdf4b10f7d232b57dbffffffc43c803102200f7bc8b3def73c
  | 0, 5 => 0xfff57dbfffa2d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 42
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x27009508
  | 5, 0 => 0xf6b07824d550e9e6c57dab24bfb4eddebcdbea23a9f6f27ea88901daa5e2e6eb93b1f77a93679564908e91a98f1cbef18f028b4c8c43bb368c29879187d284297c80eb0079a7e7456eff0b5a6e9c7485688ac3ec68111a2b6538167063f25c0d5f214d135b852baf5b4308a2586a04e7573a553c572021974eae918e4578ba8f449e814b3e5066413839529035c85379302eb07625046dbf23609eed2052d8bc111a234f03c802e5
  | 6, 0 => 0xf150752ed9b010acd8f9f269d1cd36f1bf98b147ba2e0454a5e2e6eba3f876e682092a6e6e21827555bbd1f444608fe23ed527902932dee32659db2811927a610eb976a6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc41000003840000061000002840000c0100000084000040100000000000000001002144034402200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x98787a66333552294487226222524321
  | 5, 1 => 0x325aa34339
  | 6, 0 => 0x33333233232323333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 55 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 55 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 16), (1, 9), (1, 17), (2, 18), (3, 11), (3, 19), (8, 9), (10, 11), (10, 26), (43, 11), (24, 16), (24, 25), (24, 26), (59, 27), (32, 48), (33, 41), (33, 49), (34, 50), (35, 51), (40, 41), (43, 41), (42, 58), (56, 48), (59, 51), (56, 57), (56, 58), (59, 57), (59, 58)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 3, 8, 10, 10, 43, 24, 24, 24, 59, 32, 33, 33, 34, 35, 40, 43, 42, 56, 59, 56, 56, 59, 59]
def r2sG : List Nat := [16, 9, 17, 18, 11, 19, 9, 11, 26, 11, 16, 25, 26, 27, 48, 41, 49, 50, 51, 41, 41, 58, 48, 51, 57, 58, 57, 58]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [65125580017680]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 3
  | 4 => 69
  | 5 => 691
  | 6 => 470
  | 7 => 36
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd89c11243d92ece701a2b8d3
  | 4, 0 => 0xe6ced575e504b41cdf73c3e5de3af989dda77b0bdda556f1d7c05570d70e5d06d692d576d3eb05e4d14d34e0d137934acfd29e5ccfacdeb6cde7029cc75e850dc7225ff6c054b530bf047de3bd499829b91d0b0fb85f676cb4a0d35cb0943cc1aaf5819baa3914b2a62d1ef5a0bc4ba09b35092c82a1822281326d037d2ca52175c897806e6b5eb36cec8df36bca5b88662d1b4666081f1164ba3ec764a28ace608b67a75e97d67650caef384f7d0eee4f260ec1486ade334685e6a038aa65c43683c90833bb6f47318248a82a52a2c32a38ce7e28279029282552ec2724f89426c35099251e70222373db4a21cb123b19338d8310bbadf603c5d4ed026cd420
  | 4, 1 => 0xff20e87af7beedf3f4b0f3bef4055c7eed735de8
  | 5, 0 => 0x1dd41be31c2b91e01bfb56be1b616a0d1a8e1e561a8a33d419e8600218e6201f181c8c75175753111725a0f316e7a7f516612edd1644efd815c7fb3815af54da155ea5101466b55f14554aac1421c68213fc5e7211d1e74011af6874119e1d410f90aae30f63a6900f62a9e20ec377250ec24c770e2ff8a70dcc620c0d5704520d53accb0c87fa700bfe03850a598b970a46b3ea0a3568b70970e87a0921c38608edb31d08aab4230756f21106ada57b067edab106799a120658de2f06579a7d062c0eff05b3c864053ff4f804bfd0df04ac3d3b042c5261042a2e4703f3e90603cba63e03af9b2e0361a61e02f577390190d498011cc0a80083c7500050006a
  | 5, 1 => 0x35c9f92d353afde234b85e5534a1b4ce34a0e8ae344e5289343a6dd0338667e6335efe3832f551bc32a654523271650f31a80ded30d817cc30cc84982f9417fb2f91c9742f64dc0f2f4793972f09a2152ef0e0822ed5a54f2dd58eab2db3ff012ce36e242cafcf8f2ca21d002bba153d2ba68ca32b9e5eb62af5df5d2acf5fca2a4aac432a3a5d152a275a4a29de22a229dbc663295e69502927b34f28f1ab7627882bf827175ea526931c8126869030267fbabc25fd776425a9dd1e253c66e62366ab402348de1922f935082292bad321dd735f21d9a55120b46bf92078eecd1fd607a41fc687291fbe7a191f2623591f1f829d1ed770c41ebcd54d1e43c549
  | 5, 2 => 0x4bfabfc04b70138b4ac21f504ab779ef4a7a9e0549dda64349cd2bb549b9836348b114b5484fe991483e1ad747d4600c478c245147490c794737eb3546d2c5db4586913d45107b9544c40fa4444cd191438f231843307b0e426726bc4231dd7e42209dfd421f50a941bd2c3d41812873414bf13a40fa42334098937f402e935f4014f86d3ee610023eca834f3e943c673e7cd04d3e3deec43e10334d3db7d4b93dabdf683d8b02703d8a7e9e3d61c83a3d2dbb403ca3a3563c55f3473c06fef13a5e064639ce784a392fdef538fe73d038d26b2b38c5ded5386da55b3858689d37f0234337df038d37cbabe237917ad3372a7c5d367dcb9836592b5735f56ada
  | 5, 3 => 0x610fc96b60c3122b60a8933c608b67a760784b956047d42a6018f0c65ffc89cf5f93a7405f3fff1a5f26cc2d5ed288e25e4b96d75e1c458f5d9084245d81593a5d372f3b5d08a05e5c10f2625b794efd5b441bff5ae0e7585add44795a5b57505a58c7b25953990a59485b1d58f87f2157a28dd356eb0cc356ab24cf563f5fbc5618a4b055f8426955c1b3dc55ab2e78556e89b05557dc075407b328533450c6531963d252c1772452aa374d518fca97512237ed511efd44510a6f8f50e405f250d77a1950caef3850c12a9d50bda5d450a8cb80508e2ecf500516034fbfa50d4f4e51d14f260ec14da9cfea4d6c57d74d4827ef4cfb0ec14ca6f86a4c9a5972
  | 5, 4 => 0x7a576bdf7990b9f67970909778f35bcf7869e4ba777cc404774fc68e774d8818774b5d987732ef6b76dab941769c87e37639c5527601e64475c4503775205e6474f5078873fdeaaa730d0031730a829272b8b3547210065371854b96715fb287715d64c86ff4e0ec6f2cf4196eecf4856ee96c316eca8d4e6e74fb2e6e5a87dc6e4e80516dcc8fa06d87d6b86d126ae86c283c9c6c2770c66b3e2fe96a1c970c699167cb6960402868eb110f68a4bde068876cac683a1d5e67fe672b67c8ca1b670c46a466a8b3a465e0397465cf652365cb5ea865bcc7ec6564486d652725e7641c84cb64049ee363508bcf62da09ca6276ca5f623e14e26216d57f62095427
  | 5, 5 => 0x953928c19522cd0194ff4999934d20879330c4ca92949db791c6524c9179596a91752b1991715b76912d4e979113e5439054c1e39026c6e08f84a6628f6be70c8f6531548eaa296d8deba1668d16bbcd8cb1f29c8cacbbad8c7fb9f48b77cf218b457fc98b3fa4ad8a65208b89ec7efc8990b98389349d4388352f618823e42e87103efd86dc2e9486d1556886cd2725863dd6ea84e5d0f28469857383f6043583c36a88839fb31c8373639f8330e103819e16a580fb9e5b80cea04d80b2971f805c10597fa29d8e7f7fb8ca7f1eb0e17edcbc357e9f380b7d4546287d2545147cb1d5ec7c36fe927bf4df697bc9885a7b360c1d7b23153f7af9f7c57addfdc5
  | 5, 6 => 0xaf799cfcaef7d0daaef4f2adaec7bfd4aec69343aec42151ae877c75ae6d86ddae672b5dae282f59ad34ee19ad2f37f5ac5c30ccabf23783aba36134ab032fffa9ff8188a8e45ad4a7e5b582a6f5d577a6ee784fa668c7f6a63442e0a576a76fa563f6b9a558b22ba4a916e5a468d19ca439c5eea3985895a26effaea21a7630a1baec9aa15526b7a0d18c24a0bea30da0a979b0a026c5629fe19c989f12f4079e9636349e93d0d89e9267a89e3d16699dcc49169da0603b9d3b7aa19cb261d59af848c39a1c448c9a02ed629947a544993cedd798efb2e298dddfa39806e53597b2bbe897aa31ba9745cd2c968af215963f751f962f0f6595a7145e95612011
  | 5, 7 => 0xc5249b6ec50df11dc4e9d50ec49a81f5c412cb7dc4034cd6c3e5d254c3880513c30bc148c2b16a26c28dc01ec2606500c24164b4c232fe10c16eb390c13b3effc10ebb6bc0dc07d8c06e91a0bfddce8dbfb7ce64bf65ff26bf387297be974312be54cc54be0373e4bdc88b9cbcd48b79bca7c497bc91d58cbc6f8acfbbe696b3bbe54403baf32e9bbadb6f9fb9b641fbb8d5886eb8c1ccaab7eb7bbbb7dd73d4b75dbc9ab73768a7b71e5a6cb6c9e2deb6b45a4cb6925690b65da737b5271f1cb520c5b6b50b8a3fb48f7014b3b99276b326dbf2b29e13d6b292bd3ab1591820b0e84acdb0e3cd33b0c9d09db0c56063b0723cd8b0577c58afce638caf9b47fa
  | 5, 8 => 0xda993657da0867e2d9d60100d9a41d9ed97fc8e3d97f4f16d8fc914cd8c10883d8bb4028d88f1b14d874fe15d831238dd7dce10dd7d5ce10d7d33865d7920dedd7626b12d7191417d6d19c9dd64883d1d6149285d5f85369d4e27b33d4d13000d4072027d3c7f28ed3c0077ed357df56d33081cdd2d3d01bd2cf2a5dd2169a8cd15eb9ecd145a3cbd020af71d01ddb6acfbb5473cf7e460ecf620141cef8eb06ceabddfbce3e48b7ce3b10a8cdaa4233cd212967cd16b6b2ccb1f64bcbf18a25cbef2acccbdfaa51cbc8bb1aca319b63c9e5e495c99da8dac95f21bec844bc62c81479e6c7df5b70c7a7fedac7790d20c74122f6c6d5942dc62fadb8c5eeb8e5
  | 5, 9 => 0xef8c025aef703c26ef499e36ef3590d0ef353495ef2fc12eee7e157fee39c125ee1eef0fee027289ede35c63edcc4aededa7374ced96bddeed4fb472ec088fa5eb910e92ea5ff299e97dba26e9445000e8a74f16e80b1283e7d61d06e7b49adfe738aa70e6d98c86e62e0954e5cff3aee5aa58bde5895539e55c07f1e52950f8e4fd4ad9e4fac21be4285a08e356a503e3214df4e266222de22a754fe20e8e02e204f095e1813b6be138982fe11396d5e097edd6e06545d6e00283bddf3becefdf38baa1df313b5adf1a24e7de282128de211ad8ddc4d3f4ddc13115dd2e7a91dc31f234dc1932dedb7dff37db6b8db4db651d93db2c4abcdb25aab2db0a03aa
  | 5, 10 => 0xff4d73eefefdf5f9fec35a75fdf21ea0fd93345cfd911905fd7108affc84bba5fc32ec67fc2832fffb64177ffa257a09fa0df30bf9873b4cf9614b17f94df060f945d06af8eb547ef8cc793cf8c01b92f840a0b2f7d20c36f6e1d746f6d09d17f630f00ff5a275aff5289ee0f4ca37ddf4b868fcf4b36369f46bd9f2f4596a8af4393a02f3c89c15f39bc421f396d01ff3713710f33f8349f26baa6af223f341f1a259def0fd1e05f0dd32ccf0cd06ddf0867fb7f084f952f06004daf0415244f02695f6f0118495eff65784
  | 6, 0 => 0x2783d7b82683c86d25991dde251b493a2476f5f6240767322313ceb722b211b6214ab40320a80f5e2092ca611f67255c1f65d2121f5bfea11ec0079b1e4484171ceee1c51c69f4651c311d641c2b91e01c2883c71bc5544f1bad76361a8e1e561a6da0de1a4d736b19c45e5419b81680175753111742376015ba0beb1598ad3115862d3b14ecd21f134e83c4128d66fb125ffa721090bc16104786800fb6f6d10f63a6900f0260ba0e5af45c0e310d2b0e2ff8a70d6ebd470bbb60490a625f7c093102920921c386090c821006e7db2b06b4a15706a72c5f044cb8d60447e24703b10fe603876782031cca1b02ba013b029e0a34021a083001e47fac008d3f38
  | 6, 1 => 0x485e7ca747e10776476a14ab46fc9e734602f55d45d96f5144c40fa443e5a6ea43cbfcf342b2839b42ab7d4b42ab3da942a2a40c3fb75e4c3f6af7753f6479383eca834f3ea163cb3e7591563e70bac73dffed743de9876c3d6f1eff3d45a29b3cfbeaba3ce606333c342c303bb707133aeb8cb53aa69dd83a9ef4f83983e33f397b49a2396d0f6e396aece338c9eb16385ec8e5380242eb378eeb7936af15f834c550773483af6e344e528934167658339a291c330cd1c632f551bc32e1ee1c31a80ded308138b13060454f2fab22d72f4793972eb3dbda2d2ec19c2ce36e242cc19fda2c72e1272c4877812c18e5692bab737f2b7939922adb6a2a29dfe903
  | 6, 2 => 0x5f99a3845f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5e63dae35e6198e25e119dbf5dd032dd5d0e41fb5d06a59a5cf4d2525cb73f135bafac8c5b7c3a935b25c0045a4eb0955a1c0919596c7aae592b2ba859092ccc58f87f2158f63c6558f1d003583032895777458f56fd873c56eb0cc356a9bb9f55c1b3dc55576950545ec2f5541ee3ac53f08e0653de03915366037951be7225519c681a518fca97511efd4450fd74fb508e2ecf501b7105500516034faa48a44ee98b7b4db527d74d507cb84d0b67864ca2224f4c9a59724c2eb4744bc13e3c4bbcd9454b7aca9c4a25c1144a002b7b49dda64349ce25c8495a244b494e4b3548d48d6a
  | 6, 3 => 0x8114018c806d0a77805168947f60166a7d6da2187d3bef657cdff2217cb1d5ec7c9d7c067c4cd73c7c3005ce7bb003667b0a16d1795292f678c23477778f46e57768dd487753fbaf774fc68e7713062576ae9709766ca3b6752bb6267504d45e74bf188e7493c4e07407ca1a73f2fc8a7361c2ea734caeea730a829272b8b35471f4eae17010d4096ecbae436e74fb2e6dc3019c6dbcc28b6daaec266d3819ad6d380ad06c283c9c6b7825c16b3e2fe96b26dd0e6a1c970c69e39a5d696d0a13691564c268cd907768b6b4d468420393670c46a466acd64465de997d6471f464641c84cb640fd9c663760aff6216d57f61acb03861422f3f5ffd09795fa23d21
  | 6, 4 => 0xa3f04d9fa3985895a3954a7ca30732c0a2c94220a2bbd5e8a24e5fb0a162d51ba15526b7a0f1d8d5a01711039fcbeed69f150c9a9dae82859d149ed09c1bdd4699c1bf93987c99cd96e8f65a968af44e961dd6119545ce88949eeb84942a331093cd76c593b22b159374a8b292cc13e3925c6e2e92590b099257979f9136f73e912c7f739113e543907948c58f8041d08f6be70c8eebea598e3616e78e21680c8da572488d6399e48c1e741e8be91fc38b8e71108a8ad0ab8a001e73895ee12088fba1b5888e2b7d8850daf3883e11d288352f618823e42e880788e88747e9818715e09a87103efd85c4d67085576038853ece6c82d598f581729c49812576f3
  | 6, 5 => 0xd4072027d3d117a3d2dbdfc6d2502e8fd19287c9d0fd7416d0c36bd4d0b1d339cf7e460ece1d5439ce10085dcdeaa29bcd463606ca1aedeaca0f6ac1c9e93b37c9193029c84a408cc7a7fedac5dd817cc5700b44c5564e21c3c051f7c20bbbadc1a9de74c0e81057c0d9d623c0b515ecbffd4df6bf8fd7bebf67a6ecbefbb22ebc5f363ebbf07623bbe5f767bb78fa15b99e7f7ab71e5a6cb6b45a4cb6520438b62466a4b5f0be62b5238496b49b8851b3e83135b381f3c6b32afe92b23cce00b1857134b0e3cd33b0a92a8db0895a51ac8e07caac2d6267ab742de7a967b509a8e45ad4a828d88ca74ce4c7a60b8ae6a5a38837a576a76fa5240f61a3ff4a9c
  | 6, 6 => 0xf845e756f7ceb243f6e1d746f6194ea3f61500dbf42f1989f33df63bf18240daf1506112f123dd7ef0dd32ccf0dc2aa3eff65784eec460d1ee82f3c0ee6432c6ecb908c5ec490353ebb17d13eb76522feac8395de8c92918e8943925e80b1283e7d2a1e4e7066a39e63fe7e1e5ece2a2e59d0667e53cf992e519d867e4fac21be3bde09ae3671ea8e1f31a5ae17805f1e13f0746e06545d6e021f484df9b2bafde970eb3de2e8696ddc13115dd36efa1dd329d31dd2e7a91dc502ae6dc3b20a1db5d54bbda90f8f0d929f383d8fc914cd8cbbff0d88f1b14d88a1a6bd736d694d6e04b7ad6dc53aed5fe7452d57ca830d579ca03d50c53cbd4ec02b3d49358f3
  | 6, 7 => 0xff8168a2ff7f26a1ff13f26afeea19d2fe8d4fd5fdd96a6bfdd207b7fd82032dfd61eb87fd5673f3fc9147a8fc4496c0fc34942dfba20aa8fb02aea3fac9d792fab971d8fa89b57cfa4cc9e4fa4b37e8fa257a09f9248aae
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62b23cce00a967b5099d544d89987c99cd9545ce889374a8b29113e5438c1e741e89a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de5bafac8c56eb0cc34638bc0343cbfcf33d562263104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000c0f0c0f0c0f0c0fc0f0c0f00000000f0f0f0f00000000c0f08000c0f0800c0f00000c0f0000c0c0c0c00000000a000a000a000a00
  | 0, 1 => 0xf000f000f000f00d0d0d0d05050505404040404040404c0c0c0c04040404a0a0a0a0a0a0a0a00f000f000f000fa0a0a0a00000000f0f0f0f000f000f
  | 0, 2 => 0xf0f00000f0f00a0f0a0f000f000f5050505050505050000f0f00000f0fc0c0c0c0c0c0c0ca0a05050a0a0505f0f0f0f03000300300030003000300
  | 0, 3 => 0xf000f0005000500a0a0a0a05050505f0f0a000f0f0a00f0f000000000f0fc0c0c0c04040000f000f0003000300303030303030303c0f0c0f000f000f
  | 0, 4 => 0xa000a000000000030303030b0b0b0ba050a050a050a05c030c030c030c03c0c0c0c04000400c000c000c000c0050f050f050f050f5050a0a05050a0a
  | 0, 5 => 0x302030203020302f0f0f0f0303030350a050a050a050af000f00000f000f90909090909090900000000f0f0f0f30003000f000f0050005000f000f00
  | 0, 6 => 0xc0c0c0c040c040cc0c03030c0c0303f000f0000000000c000c0004000400f0f03000f0f0300c040c0404040404500050005000500c0f0c0c0c0f0c0c
  | 0, 7 => 0xf0f0f000f0f0f00f0000000f000000c0c0c000c0c0c00e0e0e0e0e0e0e0ec000c0000000000c000c0c0c000c0cc0d0c0d0c0d0c0df00000f0f00000f
  | 0, 8 => 0xa0a0a0af0f0c0c00000000a0a0f0f0a0a0f0f0000a0a00000a0aa0a0a0a0a000a00f0f0f0f000a000af050f050f050f05c0c0c0c0c0f0c0f
  | 0, 9 => 0xf0f0f0f05050505f0f0a0a0f0f0a0aa0a00000a0a0000f0f0f0f00000505c0c0c0c0c000c00c080c080c080c080000000000f000fa0a0f0f00000000
  | 0, 10 => 0xf0f08000f0f0800a080a080a080a08f0f0f0f0c0c0c0ce0e0e0e00000000f0c0f0c0f0c0f0ca0f0a0f0a0f0a0f00000000f000f00003000300030003
  | 0, 11 => 0xf040f040f040f04f0c0c0c0f0c0c0cc0c00000c0c0000c0c0f0f0c0c0f0f0000c0c00000c0ca0f0a0f00000000f0a0f000f0a0f00f0c00000f0c0000
  | 0, 12 => 0x30303030f0f0f0ff0a0f0a0f000f00c0c0c0c0c0c0000f0f0f0f0a0a0a0af000a000f000a0000000000c0c0c0cf0f0f0f000c000cf0f0f0f050f050f
  | 0, 13 => 0xf0f000000000000000050f0000050f000000f0000000f808080800000000f0f0a0a00000000a0a0a000a0a0a0030f030f030f030ff0a0f0a0f0a0f0a
  | 0, 14 => 0xf000f0f0f0f0fa0f0a0a0a0f0a0aa000f0f0a000f0ff000e000f000e00e0c0e0c00000000f0f0f0000000000f0a0f0a00000000f0f0f0f0f0f0000
  | 0, 15 => 0xf0f0c0c0f0f0c0cf000f0f0f000f0f00000000f0f0c0c303000003030000c0c08080c0c0808f000f0f00000000f0c0f0c00000000f0a00000f0a0000
  | 1, 0 => 0x101010101010101f0f0f0f0000000fa0a0a0a000a000aa0f0a0f0a0a0a0af0f0f0f0e0e0e0ec0008000c0008000000f0000000f00f0c0f000f0c0f00
  | 1, 1 => 0x50f0000050f0000f0f0f0f05050000f0a0a0a0f0a0a0af0f0f0f00050005a0000000a000000c0c0f0f00000000303020203030202f000f000f000000
  | 1, 2 => 0xf0f0f0f0a000a0000f000a000f000af0c0f0c0f000f00a0a0a0a0a080a08303030303030000f0f0f0f0f000f0050505000505050050505050f0f0f0f
  | 1, 3 => 0xa0a0a0000000000505050500000000f0f0a0000000000000030300000303c0c0c0c000c000ca080a080a000a00c0e0c0e0c0e0c0ef0f0a000f0f0000
  | 1, 4 => 0xa0a0a0a0a0f0a0f30303030300030000f050f000f050fa0a0a080a0a0a08f0f0f0f000f000000500050005000500000000e0e0e0e504050405040504
  | 1, 5 => 0xf0f000f0f0f000f00f0000000f0000000050500000505f0f0f0f05000500808080808080808a080a000a080a00f0f05050f0f0505505000005050000
  | 1, 6 => 0xc000c000c000cc0c0c0c0e0e0e0e00f000f0000000000000000f0f0a0ac0c08000c0c08005050505050f050ff0f0f0f02020202f0f0f0f01010101
  | 1, 7 => 0xa080a0800000000000000005050505d0d0d0d00000000f0f0f0f04040404505050505000500507050705070507f000f000a000a00f0f0f0f03030000
  | 1, 8 => 0xe0a0e0a0e0a0e0af050f0505050505c0c0d0d0c0c0d0de000e000e000e0000a000a000a000ae0c0e0c0e0c0e0c00f0f0f000f0f0f303030003030300
  | 1, 9 => 0xf000c000f000c00f000f050f000f05a0a0a0a02020202a0b0a0b0a0b0a0ba0a0a000a000a0080008000000000000000000a000a00f0f0f0f00030003
  | 1, 10 => 0x505050f0505050fa000a0a0a000a0af0f0f0f00000f0f0000f0f00000000a0a0a0f0a0a0a0f00000000f0a0f0a00000000f0f0f00c0c0c0f0c0c0c0f
  | 1, 11 => 0xe0e0c0c0e0e0c0c5050f0f05050f0ff0f0f0f00000303e0e00000e0e0000c0f0c0f0c0c0c0cf050f0500000000a0e0a0e0a0e0a0ea0a0a0a0a0a0a00
  | 1, 12 => 0xf000f000f000a00800080008000800c0c0c0c0c0c0f0f00000000f0c0f0c000000000000f0ff0e0f0e0f0e0f0ed0d0d0d0d0d0d0df000a0000000000
  | 1, 13 => 0xf0f0000f0f0f0c0f0f0f0c20202020a0a0a0af080f080f080f08c040c040c040c0400a000a0a0a0a0ae0e0a0a0e0e0a0a50f050f0f0f0f0f
  | 1, 14 => 0xf0f0f0f0f0f0f00f0f0f0f0a0a0000f0f0c000f0f0c00f0f0f0f0f0f0c0cf0f0a0a0f0f0000f0f00000f000000f0f0f0f0f0a0f0af0f0f000f0f0000
  | 1, 15 => 0xf0a0f0a0a0a0a0aa0a08080a0a0808f0f0c0c0f0f0000f0f0f000f000f00a0a0a0a0a0a0000f0f0f0f0f0c0f0c202020202020202f0f08080f0f0808
  | 2, 0 => 0xf0f0f0f0f000000f0f0f0f0f0f0a0af0f00000a0a0000f0f0a0a0a0a0a0af0f0f0a0f0f0f0ae0e0e0e0a0a0a0af0f0e0e0f0f0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x501000c080300180802003
  | 4, 0, 0 => 0x2018001440e03c260b40383c361540386800194038602600407808020b40204c161740384c2c0040200020144078302a1440203c261240881c001040383c1c0d403830160a403818120040401c0c004
  | 4, 0, 1 => 0x201c0c2140201c480b40383c4615403860440b402008260040201c421040387c2621407830161440201c0c0040203c262040201c001040387c260040383c18154020740c0040383c261e40207400104
  | 4, 0, 2 => 0x201c002f403818002a41701c001040201c262d4038b0260b40201c1e2b4038180a00403800202a4038180027401004160a40384c002940384c00284038004e1040383c2a26402808160a40201c26254
  | 4, 0, 3 => 0x38d40c004020e0260b40383c6e0040201804004038180200403868260040203c6c0b4038d4001040383c180040383c68154020cc00104038302a0a40383c641540383c1831403804001040201c60004
  | 4, 0, 4 => 0x7814040b40201c720040383c6e21403824001040383c46314
  | 5, 0, 0 => 0x383c440b23a81c1e0e0982d41e130a85054a0407818040b52303c260b0a281c1e060082d40e0f0d04c16a040784c8a4450201c1e430ca9080e130582940e0f0006454a0403904263150201c1e4005a8107e3e1e82d40e0f1e0ec16a04078e816145
  | 5, 0, 1 => 0x383c6a0605a81ca61300801410070994814a070784c2a5150982c120a0a293c0e130a829408071102ca0a0403818160a50404c160a0a293c0e0f098c549c0f098249aa4c0383c260b50201c1e4b0aa8101e4a0585140e350982c92a0f0992016145
  | 5, 0, 2 => 0x384ca45a0528100e590980149e070782c32a0403960260050215c1e130028b80e0f0006541e220582428a4f0383c441552781c1e130028100e0f0995940e0f0982442a040104c160a52a83c020b0a281c26010582940e0f2a04c2aa0709948120a5
  | 5, 0, 3 => 0x3001c1e1305a8100e0f0a8654080f2582c28a040397c261550201c440b05281c1e0b0484140e0f0989c2aa040394c440050201cbc1300281c6a130582940e0f009742aa070784c862a50201c260018a8fc7c13058254080f2e02cb6a07298d426005
  | 5, 0, 4 => 0x384c002705283ca8130585140e68098004ea0f098042a1450384c166705281ccc130480140e0f0080032a040383cca1550784c161428a9901e13048514081d3184c00a04038f4160a50383c26003129840e130582949e070783016a040383c720b5
  | 5, 0, 5 => 0x383c0c0b04a9c0de13058294080f0982cdca041f04c166d50383c6a000ca81c260b360294d6070784c00a080383c0c0b50204c2a0a0a28101e133505140807078302aa041f04c001450201c1e0034a8101e1318851408070006414a04039a000195
  | 5, 0, 6 => 0x201ce81305a83c260b1385140e0f0985454a07079cc260050203c44150a29c80e0f099a940e710784c00a0707888761550203c26000a28440e0f0586541e012e82c28a0f1a84c2a1450383c263b0028100e13108c540e3c0082c14a070788800275
  | 5, 0, 7 => 0x3d03c260b0a281cf20f09855408070794832a720383c260050201cf01300281c260b0482940e0f0980486a041f8f8261550383c26003ba8200e130582940e530982400a040384c001050203c16190a28100e133b02940e0f098302aa040784c16755
  | 5, 0, 8 => 0x401c1e2205a810fe0f2e855408070990c14a040e83c266a5021f826000a281c2600050a94081d1f04c00a073404c002a50383c260b3ea8100e6309801408070785420a0707804167c50201c1e7b0aa81c1e1f0985549c6b0784c9aa040799416145
  | 5, 0, 9 => 0x204ca40a0a281c260b428294081d0784c00a040384d080a54181c1e0105a8100e634102d4087e0982d02a2e0383c261550201c16000828100e800980140e0b0c82854a07078d4264350383c261523a8100e630586540e132d02c14a070783016155
  | 5, 0, 10 => 0x4601c1e1305a8109c630993541e130585054a040e83c268b5020741e0b0ca83c443b0585141e8a0982c28a0403818260050203c26210a28100e0f05a25408074404c00a0707804168750e83c260b13aa180e0f0982d408070788886a0707888002a5
  | 5, 0, 11 => 0x1701c1619052a480e3509801408071f04cd4a790784c161450201c1e1348a81c1e130594540e0f0980120a4f0384c160a50784c12150a28440e0f058414080f0982d1ea070784ca42a50201c1e060aaa380e0f09855408074684c00a070782400195
  | 5, 0, 12 => 0x383c340b0ca80008070004107e721f04c16a0707860260b50201c1e134a28100e3e09801408070784c62a073184c162a50201c1e0b49a8000e0f0605500e0f0985816a0403818160050203c16100a281c1e010a8354080f3d82c28a070784c02155
  | 5, 0, 13 => 0x384c02000528100e591102d40e0f1a84c2aa073404c020052781c1e1304aa5c0e0f0989d4081d0784c42a2e0784c161450201c260b4b281cb2350982d41e13058508ea040384c2a0a52781c1e2205a8100e0f099a9408070300014a074a84c02005
  | 5, 0, 14 => 0x38180a0b0528101e0605851408070795832a0407974169c50384d360b05281c1e1300a6940e010586414a041f98c260b50383c264304a8100e0f4c82d40e1305828c4a040383c441550201cc67b05a8100e0f0980143a0f0982c54a044c03c26005
  | 5, 0, 15 => 0x5181c1e1305a8100e130028940807059a414a000201c0c0040383c260b50a81c1e130a99d4080707818a4a040383c26a050383c266a4fa81c6a130002949e070784d3ca07340d4260050ea741e1305a93c1e130a85140807078f42aa070780444005
  | 5, 1, 0 => 0x204c160a0a281c1e3511001408070982d4aa07098ec160a50201c7c1310a9800e0f09801408530980028a070784c02525021381e1326a81c6a0b0c8294d6070982c14a04039f8260050201c44000528100e0f09a9141e130082c28a04039a044005
  | 5, 1, 1 => 0x383c6a132928100e0f09aa940e13059dc14a073184c020b50201c1e1310a83cb8010585141e350982c28a040384ca40a5022a41e1354281c1e3c0085540e060582854a703783c261550201c1e1353a8100e0f05a9940e710982c14a070784cd8155
  | 5, 1, 2 => 0x5801c1e1305a8741e130082d4080f1e82c28a041f8f8260b50383c26090aa8101e13001b94080707888a4a080383c26155022bc260b5728100e300582940e0f0995854a040784c9aad55601c1e130aa9c80e13058294080f1102c28a04038f1560a5
  | 5, 1, 3 => 0x3888160a1528101e000c851408073188816a040e84c160a50201c1e4a0028101e133a801408070782c20a0f098004e14502074a6130028100e0f09ac9562070784c16a460383c26005038d4c61305a81c1e1f0982d41e130599c28a073c83c26565
  | 5, 1, 4 => 0x20741e2205a8200e0b0c829410070982d6aa040380032105078f0020b0a28100e660980141e13059b028a1d078d4260b50383c260b23a81c26090002940e0f0a86454a073404c120050383c260b5a28103a0f5982d4c0070784c42a080384c000a5
  | 5, 1, 5 => 0x201c1e0605a8201e1305851408060102c14a8e0383c260b503818020b0528100e0f55a1d40e0f5c84c12a070982d200a50201c0c2205a81c1e2204801570070784c16a040381816b752101c1e1305a81c16090c8294080707ad816a550383c02005
  | 5, 1, 6 => 0x38d40c0b0528000e0f0602d008070792c00a040784c861450203c041305a83c26000a0a940e0f09804aca040e83c001950383c265204a8100e0f09aed45c070785432a080383c265250201c1e135d28741e130009d41e130582428a4f0383c26155
  | 5, 1, 7 => 0x383ca8130028100e0f05b0140e0f099597ea070784ca45a50398c260b04a81c1e1304af940e0f09800a2a040394c441550201c265605283c16190a0a940e0f5e84c2aa040384c160a55e01c1e130aa8101e130023d408330784c16a040394c26005
  | 5, 1, 8 => 0x38f8260013a8741e130582540e0f6380416a07078042a19503b181e130aa8100e0f6282d4080707888aca0707b10020b50383c261531281c022205829408070302d86a070782c325150383d840105a81c1e5c0082d40e0f1a84caca040384c00c15
  | 5, 1, 9 => 0x3581c1e130aa81c1e130009d40e351102c14a070784c16c954c03c260013a8200e350982d45c0f0586428a040383c2a6956401c1e1305a8741e13000a940e0f0097400a0403854320a50201c1e6a0ca93c1e1305851408071f00032a040383c62195
  | 5, 1, 10 => 0x784c02000a281c1e3c0082d408070799400a0429888161450383c260b66a81ce20f0985543a9d0784c00a040784c2a1450203c262147a8100e0f09b31408072984c42a040383c26cb50383c263b0aa8100e0f0006540e0f1a85432a070784c00ca5
  | 5, 1, 11 => 0x39a0e2130028100ecf09801408130002828a0403b38260b50201c1e133b283c020b0c851408680980028aac0383c260b50201c2652002a5c0e0f098254e4070784c2aa0f0982c2862503818160905281c1e130a9dd524071a84c86a0803818160a5
  | 5, 1, 12 => 0x383c443b00281c1e1305b454080f059a428a040586414145078d426000a281c1e1304959408072502c14a0709854142a50383c266a1528200e0f0982d4084e0793432a460384c160a50201cc6130aa81c7c13000a940e0f098c454a040383da00b5
  | 5, 1, 13 => 0x3883c260b0a28107e3e098014aa070082c14a0f098ec161450201c1e210ca81c1e220a8a941e350586428a041f84c16c15020741e130aa9ac1e1305851408070784c86a0403948320a50383c260015281c1e13138854080f1100028a041f8f8266a5
  | 5, 1, 14 => 0x1f83c025d05a8103a13000294081d3404c00a070784c16d25020fc7c0b0ca81c1e090a865408070780020a040383cf60054e81c1e130028101e132905140e220582414a070784c16855039e41e1300281c1e3c0599d410071102c14a1d0784c02005
  | 5, 1, 15 => 0x1701c1e130028741e35098014084e0784cd4a070784c004750383c780b362a480e350985549c0f0993454ab10383c16195020741eb30029c81e1305851408070784da6a070784d201550203c78ab0a29ac0e630982d41e13059dc28a043f83cba005
  | 5, 2, 0 => 0x384c160a28a9900e13048294084e079ec9aa040784dac1450384ca40a1528100e060a82940e0f058648ea040e83c440050201c960b0528100e130014149e070784c16ad50784c16d450383c260b14284c160a0a0a940e0f0704c2aa043184c16145
  | 5, 2, 1 => 0x201ca6222b28100e6309935570070782c32a0f09824001450384c2c0b0528100e0f0985540e540982c14a040383c0c0050384c021505283c440b0a0a940e0f09804d4a071f04c020050383c260118a8100e0f09b5d40e0f0982c52a070784c422a5
  | 5, 2, 2 => 0x383c6a1335281c1e0b080a940e351f04c00a07078d4263150383c02220aa8100e136c82941e0b0486428a4f0383c2a1950383c26010028100e9509801408070784db0a0707888165150201c266a0528fc7c13058a940e180982c14a040384c620a5
  | 5, 2, 3 => 0x201c1e223528100e3e1100140e53098004ea040383d84ab5490d4260b0a28100e0f110c5408070980014a076303c260b503804ba0b0528100e6809801408076d82c14a040e83c264d50784c16900a28103a630982d40e350985414a076d03c26155
  | 5, 2, 4 => 0x2781c1e0c0aa8100e0f1e9a9408060582828a0707b08020050383db80105a8100e0f09a69408070586414a07078d426005020cc1e0b0ca8100e530006540e130589c14a040383d88ab50201d320b0528100e0f5980140e0f0301416a04038882a0a5
  | 5, 2, 5 => 0x201c1e3d0028101e1305851426010582828a0707b7c020b55181c260b0528109c0f09b79408070314814a0403994160a50e83c2609002b740e0f0982d49c0f098049aa041f83cf60b50383d6c0b1528100e0f11001422070784c16a07078d444155
  | 5, 2, 6 => 0x7804440b0a29381e35099354de0f0982dc6a070784c022150383c260064a8100e0f09949408077104c00a070784c006750384c025205281c1e06058a94084e0993414a040383dc20d50398dc01305a8b80e0f058414080f0995828a070284c160a5
  | 5, 2, 7 => 0x383c260b722ab00e0f098c540e221d82c14a070784c006c50394c26001529180e0f0985540e0f5b02c8ea040384c420a50201c1e4b21a81c1e001386540807078c016a04039a0262150201c1e0b17a8109c0f1113546a130582828a040384c00ae5
  | 5, 2, 8 => 0x201c44520528200e130a82940e0f0982462a07078d4262150203c2a190a281c1ec71d82d40807079282aa070982c142a50383c7801002810440b050514081d1f04c16a071a84ca40a50201c1ee505a8fc7c130082d4e06f0784c00a040398c260b5
  | 5, 2, 9 => 0x201cf60b0528100e132930d408330782c20a040e83c260b5039e4260b0528100ee70982d408070788842a07299e4260050384c121505283c6a22058514080707b09cca0707804161050383c26093528100e0f09b5940e3e0982400a070782d9a195
  | 5, 2, 10 => 0x201dd81300281c1e3505841410070782c32a040383dd6155020fc7c2205a81c1e220485540e0f0982dd4a043f974160a50383c26090028100e682500140e0f7480416a040382c200a51f8d47c1305a9540e0f0085540e0f09801d0a080383c26005
  | 5, 2, 11 => 0xb80e130582940e0f0982ddaa070982c14475
  | 6, 0, 0 => 0x3f81c1e13058a98000403818160a50201c1e0b0a8658084e0383c440b60201c1e130a8a9808ee0383c260b60201c1e13002ad808070784c001562701c1e350982d80092038d4260b50201c1e132e8018080f0982c288160201ca60f058658083f0383c7a0b60001c1e1305a4140807078f8440b6
  | 6, 0, 1 => 0x320100e130582980e0f0982c54ef60203c260b0c851808070784c16ae6022a40e0f0982d8c8070784c020b6380100e0f0982d808070982c14c36000100e0f09959400040383c260b50201dc40f0982d808070784c2aa860001c26010582940807078f0260b60201c260b04829810040384c160a6
  | 6, 0, 2 => 0x320100e0f1102d808077903c260b60203c260b0a0a9800040383c2a1950383c260b0a8a99e2040383c260b60394cf20f0982d8000403888160a57801c1e350982d80e0f1f04c160960203c260b000518c807078d4260b60001c6a130582947e070784c160960394c1e13058a98000707804440b5
  | 6, 0, 3 => 0x201c1e13000518fe070784c020b6020fc1e132e82d808070784c9a0060201dd80f0982d808070784c02156023d40e0f0982d924040383c960b60201c1e130594589c070784c160960201cd00f2502d9e8040383c260b62a8100e1305829808070784c00e660001c1e351102d5e6070784c16096
  | 6, 0, 4 => 0x101e0b0c851400040383c940b50201c820f0982d8fe07078d4260b60001c1e130a8a9400460383c260b50201c1e3509855800040784c001450201c1e1305a059ee040383c260b60201c1e0b0c8519ec040383c260b6020741e13058018087f0384c160a60201c1e13059b5808070782c9a196
  | 6, 0, 5 => 0x383c260105855808073783c26156020740e0f09801800550383c020b5490100e0f05865808072984c160a60201c1e3e098558c8070784c160960201c1e1305be58083f0383c261560001c260b04829408f80383c260b6490100e0f0980180e530784c020b6000200e13058294087f0383c440b6
  | 6, 0, 6 => 0x103a0f09801408072f03c260b60201c260b55829808070982c2a0a60201c1e13059a98084e0383c261560201c7c13058018080709974160a60383c260b268a9808070784c163160394c1e350982d8000707888160950201cb20f0982d808072c03c260b60201c1e13110558080f0980416146
  | 6, 0, 7 => 0x39981e13058258080707b7c260b60201c1e1300029808073403c26006000100e0f2582d4080707888161560003c260b0a0a95f4040383c260b60201c1e13058018080707b08260060201c1edc0982d8080f1a84c161460383c6a130585592e040383c260060201ca60f1102d80e0f0982c282a6
  | 6, 0, 8 => 0x201c1e1305aa18000707950260b50203c7c13058518fe070784c160960001c1e1300855408070782c320a60201cd00f0586580e0f1e150260b64901c1e13058a9808070784c12156020fc1e1305851800070784c16515001900e0f098254080f0982c284460201c1e1305a2d808070784c16fb6
  | 6, 0, 9 => 0x201c1e3c09801808fc0383c260b60201c1e130591d8c8040383c261560201c1e130aa798084e0784c161461f9c80e0f0982d808070784c16e36000100e130a829400040383c266a5021381e130593580004038f8260050203c262205851800040383c26315271ac0e0f0982d8086f0784c16146
  | 6, 0, 10 => 0x201c1e1305b79808073c03c260b60383c26010593580807078f0161960001c1e130589d40e530784c160960201c1e1305885800040383c441550201c1e1305841808af0384c160a6380100e0f09801808fd0383c260b60201c265205829800040383c260050001c1e012e82d40007078d426155
  | 6, 0, 11 => 0x383c260b0485589e040383c26156021f81e130585180e0f0982c142a60201c260b2682980e680784c162a6021380e0f09935808070798c260b6021380e630982d8080707ba4260b62a8100e0f098558080f09914161460201c1e1305bf98e0040383c161960383c260105851800040383c16195
  | 6, 0, 12 => 0x201c1e2205851924070784c020b60201c1e060982d8080707a20260b600010260b050514080707888164d60383c6a130585180eff078d4260b6000109c0f09935408074003c260b60383c6a13059358000f09804161450201c260b050518e0040383cca0b6000100e0f3282d4080f0982c12146
  | 6, 0, 13 => 0x4901c1e350982d8e0070784c162a60001c1e13058a9400040788816145490100e1305829808074683c260b6020fc0e3e0982d8000707888760b50383c7813058a9800040383c262150201c1f010982d8000f1a84c16145024000e0f0982d800040384ca40a5021fc0e0f098558c8040784c16146
  | 6, 0, 14 => 0x3a541e130082d809030383c260b6000100e0f0584140807078f8260b6000100e0f3d82d408072983c26156490100e0f1102d89e070784c161560001cf20f0982d409020383c260b6020fc0e0f0982d8087f0383cba0b60201c1e13059118aa040784c16146000107e3e0982d400070784c12155
  | 6, 0, 15 => 0x383c260b1514580e0f0982c124d60201c1e3c0082d8087f0784c16146021380e0f0982d8002e0383c260b50201c1e1355855800070784c164750383c260105829808072984c16006039a01e130082d808070784cba156023cc0e0f0982d800043f83cba0b50201c1e130009d8080707818160a6
  | 6, 1, 0 => 0x201c1e2205829808073403c440b6040100e0f0982d808070784c16ad60003c260b048514004f0383c261550201c1ec71102d808070784c16a260201c1e132282d800040383c0c0b50383c6a130582980e68078d4260b60201c1e130006580e0f0982c121460201c1e0b0cbe5808073404c160a6
  | 6, 1, 1 => 0x203c265d05851800040384c160a50201c1e0b00065808071e04c160a6000100e5309801524070784c160960383c260b0009d808070784c002a60201c1e1305b0d8e0070784c020b60001c1e130082d408530784c161460201c1e1305a7180e0f1e04c020b60201e080f0982d808073f03c260b6
  | 6, 1, 2 => 0x380100e0f1102d800040383c440b50201c1e3c1102d8e007078d4260b6828100e0f0982d80007078d4260b50201c260b052b9808f00383c260b6490100e0f0990d80e0f1a8f0260b6320100e0f0982d8080707b84261560203c260b558518e0040384c160a60203c260b0a851808070784c008b6
  | 6, 1, 3 => 0x203c260b0a351800040383c001950383c260b000a9906040383c260b63801cde0f0982d80e0f0982c120a6039a01e1305825810070784c160a60001c1e130009d408070784c002160201c1e130a851800070784c16675278100e0f0982d808070784c9a156000100e0f1e82d408070784c167c6
  | 6, 1, 4 => 0x201c1e130a835800080383c260b50383c7813058259aa040784c16146023d40e0f1102d924040383c261560201c1e13008018087f0383c260b60001c1e3c0082d400703783c260b50001c1e13059b1408070784c168760201c1e0b0c841800040784c2a1450201ccc0f0982d808070784c16436
  | 6, 1, 5 => 0x201c1e13058558083f0383c260060201c1e1305b05800070782c322a5830100e0f0982d800040383c264350001c1e13000a9408072983c26566020fc0e0f099a9808072983c260b60201c1e1305bbd80807078d4260060383c260b1511d8e0070784c160960203c260b26851800070784c16095
  | 6, 1, 6 => 0x3f9180e0f0982d808070982c142a60013c0e0f0982d408070982c000a60201cd013058018084e0383c260060201c1e3e05865808070784c44006490101e130585180e0f09804160060201cde0f098018083f0383c161960201c1e130a829808073403c261560201c260b0c82980807078f826006
  | 6, 1, 7 => 0x1c1e130080147e070784c162a6022a40e0f098558080707b84260b60201c1e1304801800040394c440b5380100e0f098558080f2e04c16146000100e0f09855408070982c14b560201c1eb90982d80807078f0261560201c1e22058018084e0383c161960383c6a13058018002e0383c16195
  | 6, 1, 8 => 0x320100e0f098019aa040383c260b60201c1e3c05aad800040384c000a50001c1e010586540004039a0260050201c1e1329029800070784c16625022bc0e0f0982d80e0f1f04c162a6039a0e20f0982d8080707b3c260b60203c260b05051808680784c161460201c1e132902d9fa070784c020b6
  | 6, 1, 9 => 0x1c1e131d82d4080f1e04c161460001c1e35058654083f078f8260b6001ac0e0f0982d400040383c44005320100e0f05865808070784c16146000100e0f059a5408077f83c260b6000100e0b0c82949c070784c162a60201c1e130593580007078d4260050203c260b0a16d808070784c16be6
  | 6, 1, 10 => 0x1c80e0f0982d400040383c78ab5490100e0f0982d800070784c167750201c0c1305829808070782c327c60383e02130082d800040383c26525020fc9c0f0982d80e0f0982c12006380101e1305851800073883c260b50201c2601058298aa040383c26006021380e0f3d82d800040784c16145
  | 6, 1, 11 => 0x1c1e22058a952e040383c260b6000103a0f0982d4083f0384c160a6021fc0e0f0586580e0f1f04c020b63201c1e13058a98081d0383c260b6021fc0e0f0980187e070784c020b60001c260b050a9408072083c26156000100e630982d408071a84c160a60201c1e1305925808070784c16506
  | 6, 1, 12 => 0x201c1e130a8658083f0383c440b60201c1e130a8c580e0f1a8f8260b60201c1ec40982d808070784c165660201c262205829808070982c14b760201cde13058298080707b08260b60201c1e5c0982d89c070784c020b60201d2a0f0982d87e07078d4260b60001c1e1304801408071f04c160a6
  | 6, 1, 13 => 0x201c1e13058298084e0384c160a60201cd00f0982d800070782c121950201c1ec70982d808072983c26006
  | 7, 0, 0 => 0x21380e0f0982d808070784c440b60201cde0f0982d80807078f8260b6020fc0e0f0982d800070784c162a50201c1e350982d808070784c020b6000100e0f05865400040383c260050201c1e13058a9808070784c160060201c1e13058658e0040383c260b6000100e0f0982d40807078f0260b6
  | 7, 0, 1 => 0x201c1e1305851808070784c164d6000100e0f09855408070784c16ab60201c1e1305855808070784cba0b60201ca60f0982d800070784c16095021fc0e0f0982d8aa040383c260b6000100e0f1102d40007078d4260b5320100e0f0982d800040384c160a50001c1e130082d408070784c16096
  | 7, 0, 2 => 0x201c1e1305829808073403c260b6490100e0f0982d800040784c16145
  | 8, 0, 0 => 0x40383c260b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc03c00cb7e3bfcb7e200fffe200c902200c802000cb62200c902200
  | 0, 1 => 0xff83fc0ffe7fc90220188cb62388c95a236007c03fc95a200fffe23f
  | 0, 2 => 0x3803c0c97e23f36a5dc903fc3ffcb623b8caa61c9ffffe403481c40
  | 0, 3 => 0xff83fc0c95bfc9fd03e00fc021ffcb62200ff83e40349dc47cb7e23f
  | 0, 4 => 0xc902200349dc77c926209cb1e387cb62380cb0238036fddff3559e36
  | 0, 5 => 0x3499c46ffffe4736d9df6ff8223ffdc7e710001dff3481dc03681dc0
  | 0, 6 => 0xcb623b8c89e047ff82200cb02380fc83c40cb223883681dc0cb623b8
  | 0, 7 => 0xff83fc0fc03c00cb02380cb7a3becb02200cb623b8cb663b9fc7fc3f
  | 0, 8 => 0x36ff62200cbfe3ff0158236c95a200fffe236ffa7fc9cb623bf
  | 0, 9 => 0xfffffc9fd5be36c802000fffe3c9cb62380cb423b0000003fcbfe200
  | 0, 10 => 0xfd03e00c942230fffe3b8cb7a200ffe3ff8c97e23f0001dc0001c007
  | 0, 11 => 0xffa3fc8ff63fb8c802000cbfe3ff03603b8c97e200ff83fc0fc03c00
  | 0, 12 => 0x349ddffffdbfc0cb62200fffe236fd03e0000001b8fffe238fffffff
  | 0, 13 => 0xfc0200002fc1ff007c03fc942200fd5a200c90220034fdc7fffdbff6
  | 0, 14 => 0x7ddffc95a236cbfe3ffff03f80cb62200ff82200ffda200ffffe00
  | 0, 15 => 0xff63fb8fffffff0001db83401c00c942230fffe200ffe2200fc03c00
  | 1, 0 => 0x3485c41fffe23fc95a236c97e236fffe3bec90220003803c0ff83fc0
  | 1, 1 => 0x3401c00ffffe00fd5be36fffe209c802000cbfe2003419c06ff83e00
  | 1, 2 => 0xfffe2000058036ffe3fc0c95a230349dc00fffffc03681dc036a5dff
  | 1, 3 => 0xc90220036a4000fd02200009c047cb62238c942200cb7a3befd03e00
  | 1, 4 => 0xc95a23f349dc4002fc1ffc942230fffe200002400900001be36a1dc8
  | 1, 5 => 0xfc7fc3f000000002a41c9fffffc0c942230c902200fea7dc93401c00
  | 1, 6 => 0x60038cb623be007c0000001c36c90220036a5dfffffe206ffffe41
  | 1, 7 => 0xc9422000001dc9ffe6200fffe38836a5dc036bddcfff82200ffffe00
  | 1, 8 => 0xcb5a3b6ffa7fc9cbe63f9cb023800058036cb623b803fc3ff3481c40
  | 1, 9 => 0xff03f80ffa7fc9c95a206c95e237c902200c9022000000000fffe207
  | 1, 10 => 0x36fddffc95a236fffe3ff03fc200c97e23f0001df60001dc0cb7e3bf
  | 1, 11 => 0xcb623b837fdffffffe247c802000cb7e3b8ffa6200c97a23ec95a200
  | 1, 12 => 0xff83e00c902200cb623ff0001df800001fffffbffeffe7ff9fd02200
  | 1, 13 => 0x1c00ffe3ff80018036ffc3ff0cb223880058036c95a23636fddff
  | 1, 14 => 0xfffffc0fffe200ff03f80fffffb8fd5be00fc03c00ffffff6ff83e00
  | 1, 15 => 0xffda236c942230ff63e00ff83fc0c95a200ffffff80018006fd43e30
  | 2, 0 => 0xffffe00ffffe36fc02000fd5a236ffdbff6cb7a236ff7bfbe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe77d2dae777bdae74000fffc000ae777bdae7752daa60000518aad2
  | 0, 1 => 0xf38bbd2ae65509a221108aa6110859daaf60c7442d59d8000fffc42d
  | 0, 2 => 0xdfc6ff5dfc42da62550901882d2aa633b85852824fffc8425188842
  | 0, 3 => 0xf38910059d9509ffffffffe742d2aa61108f388842559cc47ae7442d
  | 0, 4 => 0x5188000559eef755aeedba617795aa61100a203390ae7552da7ad7db
  | 0, 5 => 0x5198846fffcc47aa51124f38842d0c466b10003fff518bbd2a203bd2
  | 0, 6 => 0xaa61128abeb16af388000a201100ffffd6fa221108a201100ae777bd
  | 0, 7 => 0xffffffff203900aa633b8fbfbbfea200000a203390ae677b9f203900
  | 0, 8 => 0x2af6fe7400059daaf601882d259daad2fffc024f7affdbaa637bd
  | 0, 9 => 0xfffd509fffffff5852824fffc000aa63390aa433b0000042d59d8000
  | 0, 10 => 0xfe77fbd59caaf2ffff3b8fbf8000fbebbfa5dfeeff0003bd20414405
  | 0, 11 => 0xf3abbdafa63bb8aa63128abeb3fa00002905dfc000fbdbbf6fa63928
  | 0, 12 => 0x559fffffbdbbd2aa63128fffeaf6f38bbd200033b8fffc028fffd52d
  | 0, 13 => 0xfe74000000000000000000840000fffc00059daaf65dfcc6ffbdbbf6
  | 0, 14 => 0xc77fff5dfeeff518aad2f38bbd2fbe8000fffc000fbd8000ffffd2d
  | 0, 15 => 0xfe77fbdf38bbd20003fbd5414c05aa633b8f388000fbe8000fa53924
  | 1, 0 => 0x404401fffc00059d80245dfeaf6ffffbfea20339001882d2fbebbfa
  | 1, 1 => 0xae7552dfffd509fbdbbf6fffc4095002800abe8000559cc47f38b900
  | 1, 2 => 0xfffead20c7442dfbebbd259daaf2559cc05ffffbd2a625509a627fff
  | 1, 3 => 0x59d8000a624000fffc0000188042aa6002859caad2aa733bcffffd2d
  | 1, 4 => 0x59daeff559c8420c7442d59daaf6fffc42d04244090003bfea221108
  | 1, 5 => 0xfe77d2d0c7442d0000000fffd10008422b059caaf2fe77d2da625509
  | 1, 6 => 0x860028aa63bfe0c740000003fffaa633b8a62552dfffc846fffc401
  | 1, 7 => 0x59c80000001509ae64000fffd108a625100a63550df38aad2fffcc05
  | 1, 8 => 0xfbdbbf6f7ad509aa633b8f38bbd20850024fbebbfa0dfc6ff559cc47
  | 1, 9 => 0xf203b90f38bbd259d88465ddeef759daad200000000002ad2fffc405
  | 1, 10 => 0xa625509518aad2fffc2d2018800059daaf60003bf60003fffaa633b8
  | 1, 11 => 0xfa73bbca7ad7dbfffc042fa7392cae773b8f7ac00059faafe59daaf6
  | 1, 12 => 0xf38bbd20002290aa633fa0003bfa00002d2fbfbbfeae677b9f388000
  | 1, 13 => 0x3d2dfffffff519aaf6fbcbbf2a2233980852af6fbfbbfeae77fff
  | 1, 14 => 0xffffffffffe824fe77fbdfffffbdffffd2dfe77900ffffbf6ffffd2d
  | 1, 15 => 0xfbdaaf65852ab4fe77d2dffffbd259da824ffffbfa5198846fe77fbd
  | 2, 0 => 0xffff900ffffffffe76824fffeaf6ffffffffbfaaf6fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 263 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 263 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 263 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 263 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 275
  | 6 => 152
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7beabffc2259cceac70a89f978b17dc8eaa296d7106635427d4bbc51f36e3fb136f20900f56b908
  | 5, 0 => 0x3a87fc253a5f78bd3966549739209e7238239e0136ba2bea34ea6a5b329a2e7431a3119f30c71dda30c6c19f308138b1306b2c6c305f391c2eb3dbda2dec53182dad78c52d4e6cda2c0b851c2bb312fa2a971f512a579f09294627e9276613ed2762237c255e5978243bb88023e4226623bf837523580c9e21d1a2d71f3f20551f23f1c91ec0079b1e03d84a1d770ab61c8d003c1a30b23419e9044f1717e8fc1716289916e1b99e1598ad3115597f98146b1ad512eb68dd1222b453102463ec0fb50d6c0f0260ba0d3ea61a0a7860c2087c2e6107d4af09076bba990758491e06b628780652afca050c707a04b661f30401544503876782033776bf01e47fac
  | 5, 1 => 0x734b89fc728c712171d82c4871d455bc716c746f70c6162970509f446f8be0966f671bb56ecbae436d3819ad6c6ec55b6c34ad646ab940596a573657696516b76617372d64da7c816317cc6f60b10fa7609ac6655ffd09795fd197cc5dc6fc995d49f7fa5d15bada5cdbcc015bb322175bafac8c5a31ca275a20126e59b7eb29596c7aae58c0cda7581013b5576146125740e1e456a9bb9f55a5bc8750de62f35034b3544e91cb7e4e19877a4d507cb84d30fda14c7765ce4c170be74c1250dc4b6093304aaf85e349ce25c848eb3d9548cc6f404602f55d44f886f0404f0c16401b80c43f83abaa3e605c3c3cf5235b3cebe3cb3bb7b05a3bb707133b4174e7
  | 5, 2 => 0xb3528e93b23cce00b1d1c18bb102a875b0e04d00b0153d82ae49281bad9d4c15abb69ba7ab4b065ba8782d9da828d88ca775189da74ce4c7a619c680a5cc42e6a5b8f3f6a47e36e0a07b4c54a03e04029fcbeed69eedcefd9d149ed099fdc88a9975d77499040e16987c99cd97baed4096b8df2d967b719a9545ce88949e03c3948803ac93439eb3927592fc90695792904a863a8f8370998f5122198d01a0958c7f296d8c1e741e8b5eb8bf8493876081d2e59e81d17bf98120a5f67f1c8f7a7daeae6a7d3bef657be5c4357b6127ac7acb46db795292f679133a8a76ae9709766c204b764a20d5763341d875e6713374f08b4274bf188e7437e15c7402f219
  | 5, 3 => 0xf2feaca4f27ec519f0fdd276f01e9ab2efa30365ef58979beda7df63ecb908c5ec793aa8ec490353eb76522fe93d62a3e85a1ca9e778ff23e720f60ce6407747e611a783e5ece2a2e3bde09ae3ac033ae2e6b3c1e1f31a5ae1cc03b7e13f0746e0ff092fe0e72a39dfbbd3cede970eb3dd6795e1dd191cdddc7071c9da5ccee4d9329776d91be07fd8cbbff0d736d694d6cab5cbd677e492d6146af8d3bba5f7d3485edbd0fd7416d0b16943cc46632bca59123dca1bd3b5c9e93b37c8d85f2dc4cd2934c31f08c1c16c6460c0ccab5abfc65702be5631d8bdbf71e0bcf9f9d0bbcb2a9cbb78fa15ba446ebeba1d66ffb94f8790b82e14edb6c4a67fb677141c
  | 5, 4 => 0xff9600c4ff2e20f5feea19d2fe3951a1fda519d2fd4cf349fcf204d7fcddec59f93f235bf923814bf876dbacf845e756f6efbdbcf66ea65af4d6245ef4a8dc1cf452b6d3f3fa3099f3caaa6d
  | 6, 0 => 0x54ae90da54a8fd25523241d64fc16e244ede8f844c2c264e4c0bcfb049b7bd9d4926cdbd4638bc0345de45e044ae572544a5276d444636414370c8e142a77a9b41a37f5041778be0416e5c28408ebacf3d5622633c55fb053980203138503176384701be34996d1430d9886e305ed37a2e201c4a2e16c95f2da41d8f2b11d46e2ab47629293946c127a96b3426ce869c24bd8a78249d61082397bb5722e0944b21f45fcd213b33881d5d7cea1c2d5a561c2b97601afd6b9b1a7060ed170178b315502880132414d312edf1a31227ae881036f8d60fed498e0fd568ce0e6d31dd0d0755ad0911589f07e169e406c5ef240657c9850620e99a026b632d00667d72
  | 6, 1 => 0xd6572792d413f5b4d39940c0cfb2f516cdf7ec3ecdef792acc7c29d1cb4886e5c97e0056c75c9e4cc6d05b76c59e75ecc4261685c3999031c354cf67c2e35fefc03d848abd59f062bc640ccdbb341e12bb2aee5aba7235c7b960281ab8ac1506b71cf63cb6285ee9b42eaf3cb2a3e9edb038cdb0af39fffdaea3e454ab8fb10eaa1a58f5a62f7472a4a5e337a15648f79d544d899d44e6819d1f6fec93621e3d92e607d5903d756d8feb42498f97c61e89a9dbc08902944a86ef544e7f95e64c7ebb14a77eb9f2877c8bfab27a230fa47990861f78f12a1a7738fc9675b96b536cb2dc48638b81de60ed8bab5f9e7a135e6e8b585d6d0d235af908cd58550ce0
  | 6, 2 => 0xff3497e8fd1d9b12fbd605ebf73f2308f62d155bf60d3d7ef4550ffaf1474e22f1098be0efa8af33ef6113a7ed05baf1ea01995be9ceeface9732949e7ec2142e3a77b58e0908fa9dceac13fdaf47542d9ec5d2dd9518d6cd8ba77a3d7735298
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x30c67055
  | 5, 1 => 0x1206e10b
  | 5, 2 => 0xf01ea805
  | 5, 3 => 0x88582b67
  | 5, 4 => 0x924a00c4
  | 5, 5 => 0x54340c83
  | 5, 6 => 0x2c1121
  | 5, 7 => 0x2522e140
  | 5, 8 => 0x2600c
  | 6, 0 => 0x48c90c94
  | 6, 1 => 0x6c220b3
  | 6, 2 => 0x53d66c4
  | 6, 3 => 0x6b0b4980
  | 6, 4 => 0xa62696
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 69 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 69 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 691 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 688 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 691 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336))))) (range_split (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416))) (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512)))) (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))) (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 470 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 470 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 36 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 9), (1, 17), (4, 5), (37, 5), (8, 9), (12, 13), (45, 13), (20, 16), (24, 16), (20, 21), (53, 21), (24, 25), (28, 29), (61, 29), (32, 48), (33, 41), (33, 49), (40, 41), (45, 41), (52, 48), (56, 48), (53, 49), (56, 57), (61, 57)]
def r1sG : List Nat := [0, 1, 1, 1, 4, 37, 8, 12, 45, 20, 24, 20, 53, 24, 28, 61, 32, 33, 33, 40, 45, 52, 56, 53, 56, 61]
def r2sG : List Nat := [16, 5, 9, 17, 5, 5, 9, 13, 13, 16, 16, 21, 21, 25, 29, 29, 48, 41, 49, 41, 41, 48, 48, 49, 57, 57]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [67333226762256]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 20
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb73a48e7
  | 4, 0 => 0xd66a933fcd4405e3c1a2506544ede605419f67ec055fdd5a
  | 5, 0 => 0xf71871dff6b9c127f68c5e80f3dfe92ef12dd4c8e0d29abdccf06f32c313f8929d5df0fd8cfcb37b8b84ec7a89ae356288ab148161c1332d52f7ffa04d6eaad04c076f6a1e7960b51be960571552d359
  | 6, 0 => 0xe3c1d732e335c3d3e054aec2d46c9046cd7c0010c50133acb9bca21da323d1d6788d0285782e51cd755479d4390efd911944d73e0b22c608
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000d111111111111111ccccccc0ccccccc3030303000000000888888888888888b333000033330000ccc0ccc0ccc0ccc3131313111111111
  | 0, 1 => 0xc0c0c0c0c0c0c0f333303033333030cccccccc444444473333333000000000000cccc0000ccce220222022202220cc00cc00cc00cc03030303030303030
  | 0, 2 => 0xc8c8c8c8c8c8c8cb333333333330000cccc8888cccc888b33333332222222200000c0c00000c0c00000002222222200000000ccccccce222222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x906b41048a4124084110674104864284834
  | 5, 0, 0 => 0x625039aa5041ad44940e4a0104834689281ab04819d5281ae2ac1050654a0705ab04933d58e4a0cac2850351250432b0281ad5a24a0cac1050a5
  | 5, 0, 1 => 0x625065a89283455891bd6a24a2065
  | 6, 0, 0 => 0x304941940c1246f56093740d80c7250350092820d58e125036b304940d9824a0666031281ad4024a0715009281c1595125036a304940d80c105035
  | 7, 0, 0 => 0xc125035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c003d696ed1fe3ffc2b09120a5a44bbe0fe00fe3ffc3f9fff1
  | 0, 1 => 0x53c913ff0ffb0fffffc7ff912007c07fe909120d639702b0dbb0
  | 0, 2 => 0xadb6efbffff20fdbfcbbff912e03c013c00000e001bb7e969120
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3941824610601ffffffc000000e7be7fbe5fe09c6be7d8610601
  | 0, 1 => 0xffc9937e5ffbbffc1807ff000006807db1af9f6c6b871000d9b2
  | 0, 2 => 0xe7be7fbfffe09ffffffffff9fe068011000f9fe003ffff9e0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
  | 4 => 4
  | 5 => 53
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc4da13af334399911e6409010395bf58
  | 5, 0 => 0xfb48fe7ff6d67d42f67fc2d0f62dadc8f5f3af71f353d5cfee30414ee7647a3be48aa242e039ebaecf421b2daf7648c1aeea3562a7824ca0a35c90aaa02101d59930719f8e9fc9138aec3d6b89222203881265727fba9cf97cb9b0517aaf7efb7a58ee76758e191573685e406a00ee96653667d859e07bb9526bec41506ca3404b7b5c0b46ad70e0449fb9714441741443e2c35c41fba8d241b065994108eb633daba10f3cb2287e3426683c2be0778328cc107f285a208626fbef9725a9ce351e1aaffd1b40d8041063d6490dfdc6d60182928b
  | 6, 0 => 0xe8865fd0dda09adcd3b21256cc9e836fc7ac3e4dc57e2f84c2be4c71c2a4578bb479dde1938a29818cff9f0a77f453766921a5eb6888f6dc66c80b75653667d8433ec29136487f0130ead9672f8f293226460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210185101c4101061010a1010e101c01010000100002000000000385100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x33938324133322763352323243133021
  | 5, 1 => 0x72b38323392b8a3a91635
  | 6, 0 => 0x4143424243441414134442
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 9), (1, 17), (2, 18), (3, 7), (3, 11), (3, 19), (4, 5), (37, 5), (6, 7), (6, 22), (39, 7), (8, 9), (10, 11), (10, 26), (43, 11), (12, 13), (45, 13), (14, 15), (14, 30), (47, 15), (20, 16), (24, 16), (20, 21), (20, 22), (53, 21), (55, 23), (24, 25), (24, 26), (59, 27), (28, 29), (28, 30), (61, 29), (63, 31), (32, 48), (33, 41), (33, 49), (34, 50), (35, 51), (38, 54), (40, 41), (43, 41), (45, 41), (42, 58), (46, 62), (52, 48), (56, 48), (53, 49), (55, 51), (59, 51), (52, 54), (55, 54), (56, 57), (56, 58), (59, 57), (61, 57), (59, 58), (60, 62), (63, 62)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 3, 3, 3, 4, 37, 6, 6, 39, 8, 10, 10, 43, 12, 45, 14, 14, 47, 20, 24, 20, 20, 53, 55, 24, 24, 59, 28, 28, 61, 63, 32, 33, 33, 34, 35, 38, 40, 43, 45, 42, 46, 52, 56, 53, 55, 59, 52, 55, 56, 56, 59, 61, 59, 60, 63]
def r2sG : List Nat := [16, 5, 9, 17, 18, 7, 11, 19, 5, 5, 7, 22, 7, 9, 11, 26, 11, 13, 13, 15, 30, 15, 16, 16, 21, 22, 21, 23, 25, 26, 27, 29, 30, 29, 31, 48, 41, 49, 50, 51, 54, 41, 41, 41, 58, 62, 48, 48, 49, 51, 51, 54, 54, 57, 58, 57, 57, 58, 62, 62]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540873506832]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 30
  | 6 => 510
  | 7 => 1181
  | 8 => 352
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf940cc9df6874ecaf5db76e3ee83ca36ed4c2f79e776916be067d8c0dcfafcf7d8c5b1e6d43585aec457eadfc41394ddb7bad9f39f6eafe099bd0b2a8f4176b68aeb9f8686a7013885fb29517ea37ca46a0153b26403262860cbe1f04da25460465d2b984415d340264306421bc771ce1b0b51f407a070a5
  | 6, 0 => 0x21dc168d212acd6b20d921aa2014b8841f44bb301eff7a931edeee741eb5bb061e9014ad1de43cc61c23e8ea1bb9f6c01aeac3831a2d360d19ba1388186a9a2a18685c9418667dc9185e1bcc185ae16017e5a7ad17ba9f93170ec7ac16e8856016c1fce9168c90191654c0e9164d846f1629bf1e15a1ac881515303f1492d873143c44bc139390f912b7be211278fa62115cb7dc10d6ef020fb71aff0f789f180f256f9e0efd143c0ed48efb0ed212710e49ffdb0e2146200dc2092b0d9a77b40be2fe130b7901ba08a714d30847a798082ee076080f7ee107f6e5f606f786ca06071a8104d08f6603cd78fb037f88500104b42a00b7d23400598859000c4dd6
  | 6, 1 => 0x4606896445b84e38456d4dbb456247554548708545187c3643a8eab843a6ad2242410deb4083c51140410a5a3fd129013fb9c1a73f7a954a3f25fd303f082ffe3e7056e13ca6448b3b6c5d693b3a508c3aa4143c3a6f5c9539b9eed63950c99d39452d34393a4abb3879e99c383ef5c937c8003637214ea1369609b0351c8c793445ac7833671c9632eafe2c32dec1333209c3cc31c5695e315ed9dd314fc4ae312d43a02f0bc9892e8ce0e52e3d23e22d4cfe6b2b86667e2b83a60f2b4fd7bb2b2cbe0a2ab3b9702a80e6232a410c03299160a7291f44a828f21774276130b025f551be25be109d24aad6c3249b79c92329397622dfb51e22d816ba224886be
  | 6, 2 => 0x65f4e90665bc40d065492409653b8d3264daa815642ed02e64201dfd61db8c15605add076008638f5f3c4d2a5f3c4a0f5f114b5f5f08e9625eb48a415e9075435e8938c95e4de1e55dab634b5d9c6faa5cd723815c9d2a6b5c8e153c5a85c65459628bb7575739bf5745e0fb5738c89657151ed656b21c84566f00fa56609b14560e102d56010aee55db3c8355b4fa37557f5c9154f4cd7154761e8b547043fa541d3785534657844f51e2694e838fd64e5b285d4e2e18c34e22d51a4dc83d8e4d7af3f24d76fd334d5e36114d4bf5194ca413f14ca2c98e4ca01d324b6c53aa494fc696494f7db347af81c047989971479893a046894df5463f6c29461f5086
  | 6, 3 => 0x88dac03888a39e31880cdd5b8735fd5a871f3f94867bf697856b869a855684ac84a9eae5844379378417151781e51e2281e24cc1814528db8003b4907ff33fb47f5d02fb7f4767cd7f2cd48f7e5dc07f7e1f22cc7dcaccc77d523e387c1aa37b7bc75a0f7ab6d2f37995af1c79122a85786c892b77fa924477efbb2077a096e076348aac74d433ae748dce4173bf5a697368726472ef6dca72e87a687199b4777193359e70e75db770bde77a701c39856f9ce50a6dce3ec56d6d1a8b6c1e99236b2365d66a25b4d76a0153b269d4070c69aea76f698fb10a68938c7167d59b01679425e866e11a3466cbc90766bf861a666677fc6620040a6617a20d661467a1
  | 6, 4 => 0xa4e0dc78a482ecc4a46ba2c5a447572ca440a0faa4350491a3d21575a369c0f9a338e2d2a2bb6c17a193564f9f3db9399efdaaf79ea6c2f29e91e1529e55a0369e3c3eec9e2dbe589df0ae919d5cea1a9d1fa7849d13f6189ce8f44d9cdd57e49cb770629c12144c9bb159909ba5bd279b5a8a139ada798f9acffaf399bd0b2a992c16af973a34a5970591ed9645c25296053d6d95ec31ab95c8393595521fb29481380492a96043921f6ac2920a1995909947df8f4176b68e0d070e8de52e378d8aaf428d6c805e8d63c9d88d5fad778d377eff8d298b578c1a99ab8bf1f09a8b937bba8b6ec1c48abd3d158a4f9bed89c78957898c3273890c933988f3d6cd
  | 6, 5 => 0xc82b613cc7f6f96fc607d091c60655a9c4acc54ec34e7867c19cda02c00bf33ebf641216bf601b57bdd5bfc6bdaeda5cbdaabdfbbbf6cbbabb63e047ba6a27ffba64caafba170c41b9cee9f8b99d485ab98347cab91a75eeb8c66859b8582f78b8086eaab71cb7f8b6c7071bb66d692fb4fc36abb4bb2c37b410853db40c339ab2f46569b2a00218b2692c8bb214a811b19833ceb0cc215aae8f62afae4cf411ae146348adb639beadb0c883ad2e8621ad165c6facf5d050ac9ab39cac3f7c6eac1ef04faba30cfaab42051eab39e7c1a84417e9a79a5a4ba705aa9da65e8d11a63fc380a5e717a5a5a4c6f1a593eb99a577db5ba5363430a4ff673ca4e416e4
  | 6, 6 => 0xe28725d6e20eaf4ee20557a9e1f00fbfe1ce3c1de1b045d5e15758dce03a8739e0232c1fde1921e1dd8220e8dd68c445dd0bf548dcb89568dc9c8da1dc91e444daae7260da085788d9a0bc24d8b4e72bd854acfdd809222ed7e6c4fcd5c6639cd5ace93ed5382ea4d4cdfd48d4b107b4d41e9489d3f5ea3dd3f250b1d3cf3014d391183dd3826877d37e4266d372bca2d3443281d3225edfd2ffdc7fd2f6bc70d18e0737d12fc961d1256833d0e3177fd07256edd057efc7d044f370d0370009cf54d149cf1f3b3bceb7aaf1ce57ec36cd9382a8cd917726cd231589cd16893cccba9725cc1b0ff5cb1fda0bc9eee1f1c9c0c485c955416bc92eff1fc89bfb7b
  | 6, 7 => 0xffaa177aff949e93ff803777ff7b3ceffefe3f93fb1e1ca2faf5b15dfa210620f9f5fb7ff94acfaef93ef8d1f8fb8b5ff8cfc7b4f846e9b4f7a692e6f7560a7bf69dc5fff5e29066f59588a4f5851674f4998b8ef47d59d8f3ce47f6f3c12a05f3776a78f2fe6acff2839d4ef26f60eef236ffd9f1ecd2b4f1601fd8eff26df1ef9a55f2ef1b8df0ece0d81fecdcd9a3ecb73138ec350038ebe74499ebc24527eb83ac5beaeb6526ea43bbc7ea10b464e989b504e9141054e8ed2aeae8e90e89e81d4c10e80808dae7796d93e73aa9d4e603a49ee5a8788de5519088e4dd538be4dd1a35e3cbdc13e3a5b8cee3963e6de30baf4de2bf5e6c
  | 7, 0 => 0xdc576640d52fdb80d4e55230d4b6ee40d16ec7b0d152e4a0cfdf2310ccafe550c66ed320c521a4a0c1de1fe0c1b94cd0bd79f820bb355150b66943c0b077d2e0ab1ebd10aa0e59a0a6f545e0a668a080a51d1c70a5133e10a2632930a200d4a09c8d28f09baeccb09980d660993718c097f4255097a53e0096b9a3408c04d1d08a714d30814753608028ac807cb81340756b2e1074a9e19073325e007040e3606d1977a065b88aa0620bd3c05ecc2ee05d7f35005583487050cdc2204fa6d9d04d7a42704bf18d304715e16040897420402805803afd0810361e5ad02db817802c7e1c60265ec620245bf8302210919021a30de01dd076b0104b42a00bcc889
  | 7, 1 => 0x1a812e9f1a76b50e1a0a201f19dee4d419dd7b8f19d6702619b9c86819763e0f197293191964185d195e483818f4e10a18917f9418667dc9185e1bcc185ae16017e5a7ad17e17fa417d900ce178f9dc8170095b515c5698315b76b33156233bb15613a261537fcd215303b8814a31b91138bc72e138481d813643d0d12b7be21128b7dba126785641255565b123727b51229b727122391de11f8956b11a97e741182c6e9117ddf401177b9f71100bba210d6ef0210c79138108dfb001082e40b0fcf05c80fb19ba80fa403fd0f8f22d10f5e8c8c0f27162b0f232de10f0a2ca10edabba70ed48efb0eabbbcd0e5a0b6a0e49ffdb0e2944270df69f850de05025
  | 7, 2 => 0x27c003a927872db92773e4862730f4cd26e2372a26c7434a26b85e48269d048525a4c1fc2597e26925836aef25613c152505a2cd24fce11724d793082485e17f24719a2f240a406323e95a4623b0b50722f2b39022e4e37422afc1f5228611c72284b333223ec96b221f408b221bd38f21f5914321dc168d21d8db4c21c06e8b216300162161cccc213b82992135283c212acd6b2126b51520e5768320cb0c8a20b14afe2014b8841ff483da1fbbaa661f904b671f2940421e9a33da1e2935d41de93ccb1dd645d51d7fe65b1d64beba1d1a31a91cb8e6d31c54452b1c166f5f1c0377111b8f4bc21b5236211b30be7f1af5031e1ae373db1ad576b71ac426e2
  | 7, 3 => 0x34b3dda7348ee9a334779434346f1f54344d90dc340e40b1340c055d3403b3df33fb4bbf33b3dc6c3385f826337098c03357dbf833536a97334f73d833102a5c32f5b1f632c4c0d932b01489328aacd0325d097f31f3ad7631c94508314fc4ae30ec4ec2308f3f3f308a8d7e3044b910303247ff301c9a442fedd83d2f98e1292f89bd162f8670182f729edd2eee210f2ee0625e2ededa662e80ed852e241e482e19d2062e0d38922d9059d12d0065ab2cfd4cb22c548dc42c48fa9b2c002f4b2bf7c72b2bd49bf52b6d142c2b139b752aca669f2abf74ef2a71985b2a4db51f2a410c032a3c902129ebfa5729ebd86a297400f828ddc1772841347c282ec36b
  | 7, 4 => 0x43e12dec43546aa642e48510423d3c4e41b76904417604ab40fdf0b8409f8ab4405380cd3fd129013fbcee743f96f1e83f67eff73ee60e733e9af0b63e4848ff3e41b0093e209aba3dd5f1363d9991003d2434913d1e57a03cfa499c3cb7623b3c8a93293c5cd0913c0b8a543be696503bd23dc43bd1ee373b3a508c3b27d3a13aefec363a53729339f7320a39f5ae2a39e2597d397c9292395f96ae394b5a2338f9f1d038df448338879a07380acf453799ffed37745536376907f137410a95371fff313709d18b36fc90e836f1a5a336817d763645cdbc362303d4361a875c3592eb57355a85df354c0f9d3532e67c3526544435017f8434d3ac5d34c38519
  | 7, 5 => 0x50ebe3bd50af841c508168075073a025503e3f225008758d4ffb3acc4fc4d3114fc4320d4fafeabd4f968dac4f5c9da64f5a6fd74f09552f4ef8dc934e83672f4e7a72fa4e3b44e64defa2b84d121f5c4cc3be474ca43fac4ca150a44c35789e4bf87aaf4bef9b8c4b5abdb94b5a26174b5012d74b3362094aee95694acd49174a6005a64a4d8f334a3c31bd4a058ddf49ee7a4949a0cb714988577f49693c0a4967866248eaf00048a98b8848a0c9da4887d501486b9cc54819470e4804f0f947f73761479899714762397846f8474e46c1b2c846a5aa934697f60b469151e1463352ca45d2253d45b5059c450fbe9044e9c2044454933643f8662a43e9f3ef
  | 7, 6 => 0x601407685fdd15045fa2262d5f8be16a5f3c4a0f5f1837695ed1d7c75e88f3ec5e656a0e5e2b0c335e1f89135d03b9ec5cb2738c5c90af7e5c8e9f345c8e153c5c6f0df45bdb091e5bb9c0fe5b96d7675b212d615a96d7c95a79a54a5a742b7f5a656b815a5f46385a1eb2ec59cb464e59a2dd635997d10e594b892058fc930758f9f4ac58c718515896b7bc580aba2257e6abf057d412c6578258d05752e779574c84345745e0fb5710d06856cabbf056c28bb956b21c845679d04355e358625593c310557f5c915539a68b54983620545cd279545424d35446565454306802542a337e52fe543752f219fd52bc8da3524b30b65246421651ccfdab50fc0177
  | 7, 7 => 0x70cd5ae470ac39d1704b1802701c39856fd024f66fc2e2136f987e2f6f6efb416f508a4a6f2bae836e0cd92a6de554006dce963a6dc5812b6d2479296cb455396c3062ac6be1a7606ba70ca76afb3f026ad542766ac0678d6aab1d2a6a61a2966a1cb47d699d81266980009769548d246930df5d68e5b1bd6868a6b767e49519679b211f6773c1ad671091ff664bccff662141df65e0a09965dc2b3565af630c6555e6036544838864f83f6464ba2fd864943412648f1a2b63e85c2b639a5bfb632405df6311e73162ee841462e9c1c96245d4796241b5f762266e7c61db2acb61d151f761bfce046161546260c8f9b36098d66d605add0760399b3d602bde88
  | 7, 8 => 0x7debd82b7de629e77dd33d867db6efa27d752d6f7d6f894a7d6e9ad67d15484b7cfc430d7cc955887c7e1f537c3700197c355bb07c2e85b57c26f8bd7c1ebfe47bc4a8507bac4d1a7a9eb29b7a51208379f2dab479f15f8f79c81d3078db4aa878d8d13c78b9448078b54dc1789e7b0c786dfc597862d68978250791780e15a177c666a7771a8ec076a836f7765f42f575cc0e2b7571a8db7559b662753c1a057527fdbd751d2dd8747c25d67440dbf173e7dc1673b59d93739c80e8736c3eab73609e997334bc7273241c6272d87a34729b2e0771faf0d171ece1b871e21fda71c45d7b71afb55271686d2e715da11471541dde7124adf0711c009271045df2
  | 7, 9 => 0x8a7a9a9d8a4f9bed8a19179f8a1656d289dd480289cec5d189c7895789c7447a8928487388ada85088a97277888b0dc68856635b882c96a28820d241880cdd5b87f2185f87aa5ea78778745f874a584a869ca762868c39b5865f7def8617afb185c3ded685c0c0e685b1d8b38574e55285721f6a855f328084f3169584f2d5e084c647838453efba83b377ea838cae8a83079e2782c9e5be82c16af282b0af5c828b485b8284318982771924825513cd8232e664819b4b08819ab9cc8189d0358167be348147aab08121406980c6784c8084d4d27ff007497f5d02fb7f4abd9a7f4a638f7f348d087f2e03877eeda02d7eed37017ee133647e9f37be7e9e811e
  | 7, 10 => 0x976c8913974a5a3996d72ef996c0b12c9677bd2a965c9589964ecda7963193be962b571295feb81b95cc8b0495b0bda295a2f5c095723097955a7cc0954c91e4954a07bc94e8795694726a869400e2b093a98caf935cf7b59340ec7093241b2a930fd33992eed31492dc81ee92ce46f5920a199591f26bdb911ef1279084abc1900c104f9007e3a18ff880668f69047f8f4ddcde8f2f8aec8ef1cae28ed3aa658ed0210c8ead3fb68ea204f78e6302838e5910f58e4b49138e49b0f18e42f68a8e3d634f8e3270a98db72a9c8da5d4788d81b37d8d7869e68ccc91ff8be58ad68bbf8e4a8bb2b8e58b90331e8b6a2f168b34a47b8ae45b378addff2e8a7a9db8
  | 7, 11 => 0xa56961e6a54b1580a51841d6a4f18a74a4d8dec5a46c69efa445b28da3b74bbea33be304a2dee76ea28a69a4a2785d63a241a4fda1b636a0a172db3aa13bd84ba0eca533a0809e73a07e6740a06bbb55a04daaf9a03a73ba9fe80ba59fcd5d299fbed9729fa3366c9f8e9bd39f75beff9efdaaf79ed42a8b9ea6c2f29e99c5e79e7b41be9e503ff39e3064849e2dbe589dcf69d79d4e037f9d3df8079d14bd429cb402869c926e6c9c8ac0209c4026039bea9eb89bdd22859b9c0f759b5a8a139b2dce579adb35989ace43989a56ee569a030f4099b2b20c995d02aa991a12f198fd6fd798f5fe4c9897bb25984429e79836ef2697ebe33e97d1d21e97d1cea7
  | 7, 12 => 0xb6837379b645a547b5e1844eb5ca4c10b5af91d3b5aa4304b554a760b4ae3bd5b47bed3ab442d94eb4122ae2b369edcbb35f22cfb34c3be7b34b2de9b2a00218b29c2d66b1a60c98b156003fb1514e89b0cb711fb0458977b00c731fb0049811af957413af8ad50eaf81c9c5af78aea8af2bc6ccaedbeef0ae45eeb5ae448bcfae40f7faaddc392fadcfb474adcd7a96adbb0c5bad7136f2ad54d30bad209d4fad0bd023accfe86cac0816faabd61055ab6a6e98ab42051eaab8de38aa9b5389aa890e28aa452991a99951aaa9818b2da84a90f6a82101fba78974f5a7752a14a765494ba75d1072a7352dc1a721479da6bc5e71a697208ba672bf8ba5c927e6
  | 7, 13 => 0xc69e7be3c677004bc631c44cc5f87b2fc5d82793c5b0e1c9c5a7e8ddc50d9204c4a909ccc47ed87dc3c143e6c35a978dc34759aac3413aeac33655bdc1fd94bec19cda02c18412e0c157bd32c1438dfbc10c93d2c10adb92c0df4715c0c5fa01c0abe54bc09fd083bf8fc338bf7262babf1f539ebead66f1be9f0fa5be9b4843be4929dbbe04ba19bd9d51f4bd63b217bd3930fbbd2dda18bd1728f0bcd4bababbe6e79bbbdea910bbc2fc4fbbb4f983ba6ddb7aba606b29ba3e134fba3a7919ba1aaad3ba11faf3b9a8cac8b954389eb8f8b8d4b8da6036b8b4c543b88ec8b7b87a7005b86683b3b802dc33b72f4b60b72bfc32b6e903efb6e2d1dcb6c85317
  | 7, 14 => 0xd4138bfad3cbe778d3c51035d3826877d3598fafd33b83f8d328d463d300a3e0d2f50777d2b65212d2a7bf81d26b7512d1e84d7ad19abbccd17225bbd1256833d0f3126dd0a665b9d03db7cad0172f53d008a737cfed907acfa9f353cf7ef188cf73c5f6cf0b2d9ece846d20ce6a62a9cdfbffc3cdebb28ecdc18071cdaa44eccd5027dccd3b7bfbcd3ae17acd2585cccd197cd1ccbf29a0cc26775ccbaa415bcb5012d4cb265c33ca2c216cca011952c9f3d846c96eb512c955416bc93615f1c92eff1fc900de10c8e2cba9c89b3aa8c85f9c7bc85246a6c836f3c2c82744dbc775e74ec77496fac76ab8eac72fa268c72eeda1c722c4afc701f6d2c6ca0f67
  | 7, 15 => 0xe2435519e221226ae1d7e8aee1b9431ae1abb9bde0e89392e0d36f7fe0b7f111e0addcd6e0a57a9edfa83d6ddf739b43df4a8428df138139de9849e3de8c5845de8a8201de4dbcd2dd6aec7fdd4c907edd2fa325dd076004dca985b1dc9bdeaedc79afd4dc56894adc05d2a1dc054a56dbc5bda8db6dff49db3dab48db31ed0cdad3c4a1daabc717da803c01da61dd2cda1a3f7ed9fa4268d94804e8d91eb794d8df48fdd8ac13ecd854acfdd83420ded823951fd80f767ed7b7ad4dd7899138d73f0427d734ab98d7076ef5d6e2b88bd69eb6ddd6827ea1d5fd10dbd5cae496d5b41e40d5443201d5220327d510f6f0d4f171c4d47d3279d475a5e5d4144138
  | 7, 16 => 0xee091011edde2550ed53f630ed2d3eceed105b43eceb1d3becd30ed8ecc5cb2aec99ef6dec87d0bfec64835cec489e51ec1d97a3ec19f343ec0546f3ebee1786ebdbf8d8eba52384eb1a9bc8eadc87a5eaa78c21ea4e9f6fea181b8be9f1eafae9b18b64e97f9331e94bd022e935373ae8bab8e2e8adb9a5e8764198e86cf0ede7deeac6e7bd6f55e7b52c4fe76c92fde7566ab9e71705cde6ba44dde6b6f618e6a230d5e66b2de6e5752c6ce5260c39e50d3a86e50cd6afe4db98e8e4c24696e4966ad9e4844c2be458c67ce4370962e414a759e3b83e5ce398d376e3963e6de3518b52e2ca9982e29557f5e287ab1be283c095e27b5cc0e278fb6ee25821fc
  | 7, 17 => 0xf9963cc4f955b00df93a5051f9008fb6f8ec2452f8cfc7b4f88e786af7c43d1bf7813a1af7717167f764c7eaf75b3d8ef6f4507cf6d56233f6af65a7f66671a5f635a2a4f60f6f16f60c94a5f5d4c644f560bcbef5471d38f545a6acf4d2a7daf4d0f0ecf4b303e2f42dbcb6f4211c37f41c0488f3de0afdf3a8a818f3a1c7bcf39639ddf37da64df3754450f37209e4f36d449cf2fcd031f2a6c64cf280ddebf21939acf20fcb3bf1fe0360f1e257c1f1cfaefdf136cbbdf1338859f1167821f100029ef0d81ed1f0be3d76f0ba83bff0933babf05897d3f012658fef95be8def7db586ef57b8faeec3e4faeea09446ee461ac9ee2ae944ee28865dee201e3d
  | 7, 18 => 0xffff0634ffd54ae7ff949e93ff2757a7ff0d80a2ff0a3806fe69f639fe6724f1fe35c021fdc2280efdbe1e52fd9f70e9fd90ee05fd682a30fd676c26fd42905ffc170a47fbe92245fbc1bc8dfb964055fb50f6a5fb2be108fb2abd33fb26bad0fab0dfb1fa9321d7fa6aefcffa0187f4f9f5fb7f
  | 8, 0 => 0x2880e0ed26dddbc72595651924c639ab248349f223937e8522f2b39022b3913a204508b51dbf2e791c8d2d2f1c3bd1d81b9b06e31b96e8611a3039c4196939d218ed5c08189246be186b8f5c179ba5681773f9151723715416c885cc1658ec56161ad83315303b8814f312d4147387c81439cce413ec0a3313b478a2131d3b5412d88d1711f546a61106cdc7108a262d106602d20f52f7e70ed48efb0eb2ba8a0d4c5b2b0cda57470cd4669f0c11c00d0af1fed60ae68dfb0a5133e109efeca509d69a7109c8d28f0970372308cb2a3507a3890606940e5505c078cc05a02dba0544cdf604be9b5d02f5fddb02c7e1c601dd076b01c0cf2f01737d8800f26ece
  | 8, 1 => 0x5e4e7aea5c5597f65bcd8fcd5a910ab55a44828159bf3e1355fdc57d55e7a0d655da718053fc1e2653fb90b353e9ff7852b23514526f455b51a2f1b55111b38450d632f750c1bb7d509f8ca35015e3964cfebf194c6505a348be36e948a30f4847f73761479295b946cd9c504621c46945c57163455fb1d04514c0b44433319843ee7c4343cfd0224323f83b417604ab409f8ab43fe16c1f3f1911403eca17bc3d88f5423d7b1e3a3d41059b3cc117773c5cd0913c153f903c05e1c63bcc4b8e3aefec363a9cdd1a3889bf72375c328c36fa74a835a8333934d1c21a34bd92e331c32ec3315f0dca2ffd69612f1583e82c8995d12aa950482900b4f728a5bcb4
  | 8, 2 => 0x8969c355895dd9a188c8f86088c3fb85881c49d68646d6de85cf5b4385a3bc0f859d96c68513d73f84fccbd183490ab082843189824f20f681f06d12816c4ed8810644fc8077f719801c3ae380067e947f2d59fd7ed5e67c7c3a52057b7c8fb07a98c0657a076bf27985c09778e4f5a276b73a47768e6365752fd48174e1c74f7414985b73e927a171e3fb2171cfa26f70227bd66f36b6b86f1f7e7a6ea16f056d7b8cdc6cb455396bf5ec266be3cd786afb3f026ad542766a20792e6a0e5a806986998d690b8184679b211f67360e8c6724e6de6722ad0067108e5267103ec56438425e63e020e460f5b642608a602b603fd0126013f4556001d5a75ebd6c47
  | 8, 3 => 0xb141b29ab0b06ff8b0316723b0049811af8e44b8ae08364cad7136f2acd99b96aa6baa8ba8dc75baa8aceb64a77db8c7a77550a7a6ea9da8a5ef21d7a5dd0329a54e664ba54349f0a5312b42a3bebdf8a3ac4ce7a304b735a258df4ea184c90da156df12a10a5eb9a0bdc985a07a6a939ee8568d9deb9d439ddb52d89dd97e959cee05e09ca6bdbc9bea8a5f9bce994c9b0e75849b0132a19a8d182a99661cd898fd6fd797a2ad88979476b89790a9e096608734964fc4fc95feb81b959b5dd2955b050b94dbd1b49492ddb2917f8e9790dec3a29094369190761323903af60b8f0950aa8e3118c78d8425078d452c7b8d29a2818c5ba5cf8c0b847c8a7a9a9d
  | 8, 4 => 0xeace13c6e9877a69e95ac8b5e9430aa7e8dba282e8a202a5e892c0b4e6527f1ce5685c65e5563db7e3963e6de3412cc1e27df1c3e1c02f6ee183f5d5db4ac3addab6ff36da067d68d80e38fad71460e3d5f72ec6d4034cd6d3f12e28d35f5289d304bc80d2c7c583d2b37aa2d118e234cddc3d11cdc8ba32cbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c92fe007c87c4895c77e7691c66c1ee5c6579413c3827a75c3753fb4c3101f35c2d474bfc2157f87c1ad5ec7c169a7a0c08ae272c088584ac026c9e4bfd6d0e9bfb0bb14bf75efa6bead66f1be620e8cbd880469bc41653bba11faf3b9a45e1db7acf0edb6b375dab51da5ecb34b2de9
  | 8, 5 => 0xfffdfc59ffb3f673ff0a3806feceb7ccfe3ef46efe09dc14fdf4a2a0fda9c5a0fb1f7172fab21684f9d0f0ddf9a8b337f98cef47f8ec2452f87f3071f879cc89f8350b36f6b22f67f6b00b97f63e7977f5b49804f4da989ff3c7c4c5f1dccc71f0ef3257f029aa86eecba126ee18b783ec4ae460eb7d2b56eb6b0ca8eb406b8f
  | 9, 0 => 0xf61649e1f56a71faee12c54deab44034c43bc065bc1d1430ba47a138b749d50ab40748eeb03b1c5fa42346305d017f514e31041e46d957713ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ffffffaaaa000000005555aaaa5555aaaaff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc55555555555555550000ffffffff0000
  | 0, 1 => 0xaaaa55550000ffffffffffff00000000ff00aa00ff00aa00aaaa5555aaaa5555ffff0000ffff0000aaaaaaaa55555555ffff00000000ffffaaaaaaaaaaaaaaaa
  | 0, 2 => 0xcccccccccccc00003333333333333333ffffffff00005555aaaaaaaa0000000000000000fffffffff0f0f5f5f0f0f5f555555555aaaaaaaa0000ffff0000ffff
  | 0, 3 => 0xaaaaaa00aaaaaa000000000055555555ffffffff55555555cccccc00cccccc00ff00ff55ff00ff55cccc8888cccc8888ccccddddccccddddccccccccccccffff
  | 0, 4 => 0xff00aa00ff00aa3333330033333300cc44cc44cc44cc44ccccccccccccccff3333333333332222cccccccceeeeeeee00000000aaaaaaaaffffaaaaffffaaaa
  | 0, 5 => 0xffffffff55554444f0f0f0f0fafaf0f0aaaa0000aaaa00000000555500005555ffffffffffff0000ffff000000000000ffffffff55550000ffaaffaa55005500
  | 0, 6 => 0x333333331111111155555555ffffffffcccccccc444444443333222233332222ffaaffaa00000000ff00ff00ffaaff003333333333330000ffffffff55555500
  | 0, 7 => 0xffffffffffffaaaaaaaaaaaaaaaa0000555555550000000000000000eeeeeeee3311331133113311ffffffff0000ffff0000ffff00000000cccccccceeeecccc
  | 0, 8 => 0xaaaaffff00000000ccccddddccccffffffff5555555555553333222233330000eeeeeeeeeeeeeeee88888888aaaaaaaaccccccffccccccffffffffff11111111
  | 0, 9 => 0xeeeeeeee00000000cc44cc00cc44cc0000000000ffffaaaaffffeeee00000000ffff5555ffff5555aaaaffffaaaaffff000000000000ffff5555555544444444
  | 0, 10 => 0xffffffff005500555555ffff5555ffff11111111ffffffffffff0000ffffaaaa00000000ffff0000ffffffff0011001100ff00ee00ff00eeff00ff00ff00ff55
  | 0, 11 => 0xffffeeeeccccccddccccccdd00000000ffaaffaaaaaaffff00005555ffeeffee00000000cccccccccccc4444cccc8888cccc0000f0f0f0f5f0f0f0f5
  | 0, 12 => 0xff00ff11ff00ff11ff00ff00ff00aa00fff0fff5fff0fff5ffffffaa00000000cccccceecccccceeaaffaaff00550055555500005555000000000000ffeeffee
  | 0, 13 => 0xff00ee00ff00ee0000005555ffffffff555555ff555555ff00000000aaaaffffcccccccccc44cc443333333333333300aaaaaaaaffffffff0000555555555555
  | 0, 14 => 0xcccccccccceeccee0000aaaa0000aaaaaaaaaaaaffffaaaaaaaaffffaaaaaaaa00ff00ff00ff00aa00550055ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00
  | 0, 15 => 0xaaaa00000000ffffaaaaaaaaaaaa000055550000ffffffff0000aaaa000055550000ffffffffffff0000ffffffffffffaaaaffff0000aaaa000000000000
  | 1, 0 => 0xffffffffffff5555ffff0000555500005555555555550000cccccccc4444000055005500ffaaffaa3333332233333322ffffff00ffffff00aaaaffff0000ffff
  | 1, 1 => 0xffffffff000000550000ffffffffffffcccccc44cccccc44ffffaaaa5555000055550000ffffaaaacccccccccccceeeef0f0f0f0f0f0f5f5ccccccccffffffff
  | 1, 2 => 0xbbbbbbbb111111115555555555005500ccccccccccccdddd44444444eeeeeeeeffffffff00001111cccccccccccccc00f0f0f1f1f0f0f1f1eeee0000eeee0000
  | 1, 3 => 0xaaaa0000555555005555550000000000ffffffaacccccccccccc8888000000ff000000ffeeeeeeee44444444aaaaaaaa88888888cccccc88cccccc88
  | 1, 4 => 0xffaaffaaffaaffaaffccffccffccffcc0055005500550055ffffffffffffccccffffffaaaaaaaaaaddddddddddddddddffffffffccccccccffffffffdddddddd
  | 1, 5 => 0xffffffffffaa0000ff55ff00ff55ff00ff00ff00ffaaffaaddddccccddddccccffffccccffffcccccccceeeecccceeeeff00ff00ffffffffffffffffff55ff55
  | 1, 6 => 0xffffffffaaaa0000ffaaffaaffaa0000aaaa0000aaaaaaaaffffffffeeeeeeeeffffffffff00ff00ffffeeeeffffeeeeffffff00aaaaaa00ffaa0000ffaa0000
  | 1, 7 => 0xccccffff00000000ffffeeeeffff0000ffddffddffddffddffffffffffccffccffffffffffeeffeeffffffaaffffffaa0000000033333333ffffffffffffff00
  | 1, 8 => 0xaaaaaaaa0000aaaaff00ffffff00ffffffffffffffffffaaffffffaaffffff00000000002222222200000000000000ffffff0055ffff0055ff55ff55ff55ff55
  | 1, 9 => 0xff00ff00ffffff00ffaaff00ffaaff00ffffcccc000000001111111111111111ffffffffffaaffaaaa00aa00aaaaaaaaccccffffccccccccffeeffeeffeeffee
  | 1, 10 => 0x8888aaaa8888aaaaffff5555ffff0000000000005555ffffffff555500000000ffff0000cccc0000ffffffccffffffccff00ffaaff00ffaaffffff0000000000
  | 1, 11 => 0x555555555555ffff0000000000003333ffaaffaaff00ff00aaaa0000ffff00000000333300003333ffffffaaffff0000ffffeeeeffffccccff11ff11ff11ff11
  | 1, 12 => 0xaa000000aa0000003300000033aaaaaaaaaaaaaa00ff55ff5500000000aaaaaaaaaaaa88880000000000005555ccccccccdddddddddddddddd00000000
  | 1, 13 => 0xffffff00ff00ff00ffffff55ffffff550000000000ff00ffffaaff88ffaaff880000ffff0000ff00aaaa8888aaaa8888aaaaaaaaaaaaffffccccffffccccffff
  | 1, 14 => 0x11111111eeeeeeeecccccccceeeecccceeeeccccffffffffaaaa88880000222200002222ffffeeeeaaaaaaaaff00ffffff00ff00ffffffffffaaff00
  | 1, 15 => 0xffffaaaaffff8888005500ff005500ff555500000000000000000000ffffff00ff55ff55ff00ff00aaaaaaffaaaaaaffeeeeeecceeeeeecc55550000ffff0000
  | 2, 0 => 0xffeeffccffeeffccffffffffaaaaaa00ffeeff00ffeeff000000aaaaaaaaaaaa0000111100001111aa00aaaaaa00aaaaffffffffeeee00000000005500000055
  | 2, 1 => 0xaaaaaa88aaaaaa88eeeeeeeeeeeeccccffffffffffffffccffaaffaaffaaff00ffffaaaaffaaaaaa0000ffff0000aaaa0000ffaa0000ffaaccddccddccddccdd
  | 2, 2 => 0xffffddddffffdddddddd0000dddd0000ffffffff0000aaaa00000000ffffcccc0000ffff0000ccccff000000ffff00000000eeee0000eeeeffffeeeeeeeeeeee
  | 2, 3 => 0xaaaaccccccccffffccccffffaaaaffffaa005555444455554444ffffffff000000ffffff1111ffff1111ddddddddcccccccc0000000000550055
  | 2, 4 => 0xffff0000ff000000ff00ffff00000000ffffffaaffaaffaaff550000ff550000ffffff00ffaaff00ffffffffeeeeccccff00ff00ff00ffffffffcccccccccccc
  | 2, 5 => 0xcccc0000ffff000000110011001100110000000000aa00aaffff0000ffff5555eeeeeeeeeeee0000ffffaaaaeeeeaaaaff00ff00ff55ff55ffffffeeffffffee
  | 2, 6 => 0xeeeeee00eeeeee00ffffffffffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x5810060205282408030102140c040180818a0e018080a0750200c041402a81006020284d41c040180818a090200c0401507010240206281006020884140803010201ea0e0680c040c50580c040a03a82406020401d40c04018080aa040180802005
  | 5, 0, 1 => 0x1c1b0180818a0e01808180750200c041406281006020604d41c040186818a0b0200c141650200c040a08282408030405941c040186418a0e0680c0405504810061804282408030b82141c04018302ca150200c040c5
  | 6, 0, 0 => 0x1482c06020081d816280200c040160702c06020409d81c040186802106070100608130418400401808281f60e82c0803128218000b0200c041150702c08031202181c0b0200c102360e82c0803110058080301050202160581006080b08584004018083e1360581006140b07983a0b0200c38086
  | 6, 0, 1 => 0x706c0602008418163201808102160702c0803040c58600b0200c040861782c08030100580803010500210610010062d0b04d816041700810136070102402168b1806080b01c201360e82c08030102181a0301020201360581006220404d8562a01808020760a82c08030c82181c0d0186810106
  | 6, 0, 2 => 0xe82c08030b80581c0b0680c040160e82c08030105181c04018085a2c60581006140085981c20018b42c0761001006141685980803040d82c1060e8100635040418160401820681360182028160384181c0b01888100760680c04080a0418160401888101461981006020084181603010040e216
  | 6, 0, 3 => 0x702c0803208218800b0200c040861f8a80803010f983a0b0200c043d6058100622040f181c0401864101060301006080b04181c0b0200c103b60702c06081a01d816040182028346058cc0803008598740401808023960581006380404d8080311020202160302c36030102181c0b0200c02376
  | 6, 0, 4 => 0x702c06180401d85403010200e4960581006180405183a0401808021060302c06020409d83a0b0200c044860581006022380580602238200e1060200c38080804d81c0b0200c8c0862282c08030105181c200200c040c60581006180404d8160401820284460581006432104d82a0b0200c34086
  | 6, 0, 5 => 0x70800812010b581c0b01808105160702ca00301021800040180810005058100602050798080327808021060e82c06350081d83a0b0200c021660702c08032700583a0b0200c4408605810061a0413582a0b0d80c040860200c38080a0418980401808101060a82c06020401d81c4b0200c044a6
  | 6, 0, 6 => 0xe82c08032d0058160401964280160702c0858010218ae0b0200c040861001808030115981c0b06848040860581006020095580c0b0680c04016030100602168b18a8040180810536100181a03010b58a40b0200c040860580c0408039358520b018081007605810061a0408581c0b0204804016
  | 6, 0, 7 => 0x581006081304d8080301020203c60581006020417d81c0b0200cbc08610010061a1684d81c0401808100c60702c0803040dd83a0b0200c2e0860200c0408081758160401808b80862d81006020404181603010200e2160581006021b07981c1b01808101060580c0414038798122a0200c04086
  | 6, 0, 8 => 0x3202c0803010058160401868280160581006080a09981c20018685a076320800803010b581c0b0200cc608610010061a0a0b58160401808c40860581006080b17581604018d4022160200c10160808581c4b0200c046160581006020418181c0b0d80c1016607010063500841816040186802136
  | 6, 0, 9 => 0x581006020a1a18562a0200c103161000c04141681d80602040d80e1060e8100602040418080311020201360702cce030102180c0401868101060702ccc030100581c203300c042d60700c04081384184003010b40e136058c806020404d81c0b32848040860702c061a0081d82a04018085a2c6
  | 6, 0, 10 => 0x702c0803110058160401808026c60300c04080384183a0b0200cd60160581006190404d83a0b018d4100760e82c08030405981c0b0200c106a6070100608188418160401888d22160581006021b0058080300858201360701006020f8b1816030105002076100100602168d981c0b018202c276
  | 6, 0, 11 => 0x70800803168d18e20b0200c040a6070801a031685983a0b0200c047060702c06190401d816040186410146071bc0602040418080301020206e60702c08120102181603110200e2160700c02160384180c0b0200c040160703406020084183a040180828106070800803011b5808030a0042c106
  | 6, 0, 12 => 0x200c04740a04181604018886c21600038080301031408030c020201360e82c08032d021808030b820201360702c0602041cd8800401808101060702c36030c82183a0b0200c340160702c0803008d183a04018087a1060200c04083904181c0b0680c021660e82c08030a05981c04018b42c2c6
  | 6, 0, 13 => 0x7010061c008418160401808100a60581006350408582a0b0200c040160702c08030c0058540401808024960a8800803010b581604018083e2160700c2e0803841808030b820281060581006023a88583a0b01808020760200c04470084183a0b0200c7a1660708008030e07d81c0b0680c10346
  | 6, 0, 14 => 0x1482c080301005808030112828766100100602169358160401808141460701006250084180803011a4202160586c06020404d81c0b0d80c34086070102402008418e204018502c1060702c08033b82182a0b0680c040860581006021f08583a04018042c1060200c044a3b04d816032780802076
  | 6, 0, 15 => 0xe82c0803358218524b0200c046160581006020088584004018085a216070100619168b1806020401c20216158100602040018160d01808104d60586c0602040518f40401808025360581006350084d8ae0401808101063c81006023c00580c0b02048040860581006020093581c03011280e766
  | 6, 1, 0 => 0x580c1016038858fc0401808281060581006081b8858160d01808102160200c04083c1f581603010204e1360702c06350081d81c0b01868102760580c0408038f181604018d428016101f008030105181c0d01808101060702c0803110218160401808106c6058100602009ed8ae0b0200c10166
  | 6, 1, 1 => 0x702c08032d0058160401820621360702c08030411181c0b0200c022660180802070804d81c810200c340160a82c08120102181c4b0200cc21660580c04080a09d83a0b0200c046960e82c08030d02181c0b0200c103460200c043608085800090200c040851981006080b0418080301200107f6
  | 6, 1, 2 => 0x1001006022b04d8540401808104960200c043600841806020a0040e1061001808030107d81603008580e1360583406020084d80803010b4581360702c0803042098400d018085a1360702c1a030d00581c04018685a2c60e82c06020401d81c200680c342d60580c44080384d8000b0200c040a5
  | 6, 1, 3 => 0x700c042d038b18160401870102160580c28010b01d83a0b0200c048560583406020a00580803010505a2c60702c0803420058400d01808282d60e81006080b0418160401888103660581006020420d81c0b01820620760a82c08030102181c0b0200c300860581006080a0c581c0b0200c86426
  | 6, 1, 4 => 0x100180803168598080301020aa1060581006020413580c0d01808101060581006220088581c1b018085a2c6070102402040418160401904101360708006022b01d80c04018080210643a180803010058400401808285660e82c0803010d987e060200c042d60581006360085983a0b0180828076
  | 6, 1, 5 => 0x302c0803040d18160401808281e60702c1a030c82181c0b0200d140860581006460405181c0b0200cb20160200cb2080a04181c0b02224040860702c0812040598160401904101462002c06020401d8160401a20103c60702c08030c80580c0b0200c021660e82c06021e81d81c200200c322d6
  | 6, 1, 6 => 0x15a180803010058e204018086c106070100617008418980b0200c040163880c0414038418560401808028e6260800803010b581c0b0200cd60160200c34080804d81c0b0200d1a0160e80c0401038418562a0200c2e0164602c08030100581c200200c040560581006020422d816040187002136
  | 6, 1, 7 => 0x581006081b84d91e0b0200c040861481006020084181c660180810106070100602060b58160401894280160702c08030d00581c030d0200e10632010060204041808030d020281060e82c06010b01d83a0b0200c023760e82c1a030100581604018940213605810061c0a00582a040180802106
  | 6, 1, 8 => 0x158a808030085981c0b02048320860200c0401080858165b0200c04016100cc0803010b581c0b0d80c040160e82c08030107d8520b0200c02166070803603010b58960401808c21360702c08034900581c200200c3e1660702c0891010218400401808282d60200c04081b0418400401a4004146
  | 6, 1, 9 => 0x58100602042518160401888102161d00c0408038e589604018082861615010061804125812040180810496150100617041258e20b0200c041161f9f00803010519260b0200c040860301006020404190e860200c04086070100622040418160401808025d60702c0803010318080301020206c6
  | 6, 1, 10 => 0x3c8a80803010058402a0200c043e60e82c08031a85181c0401820681060702c08030c82181c0d018202c1060e82c08030125981604018042c2160200c04084712581c0401808100560e82c08030e0058160417008102160712c06023081d83a0b0200c043e60702c08034a8218160401808023c6
  | 6, 1, 11 => 0x302c08030d0058160401808101160e80c0408038418562a0200c3008615824080301021840060200c342d60e82c08031a8f59180b0200c040860581006380408583a0b0200c049960702c08034c00581c0b01808022760581006220a08583a0b0200c4a0160581006024b82181c20018085a276
  | 6, 1, 12 => 0xe82c0803040dd83a0b0680c040860581006170408581c090200c040860702c0803008c58600b0200c04016150100602041f582a040180810106070100618040418160409008101361482c08034200581603010d8020760702c08120d02183a0b0200c040160581006220084d83a200200c042d6
  | 6, 1, 13 => 0x7080de03010b58160401808026e60702c36120102184004018085a6e60702c24020401d83a4b0200c046160a82c0803040598160409008101461501006080b12580c0b01808020760e81006350084184006018085a07610010064f010b58160401a68040160193c04080384183a0b018202c076
  | 6, 1, 14 => 0x581006170084d8747a0200c040860702c0803208058160401808109d60702c08034e005816090200c040860701006022b0b1816040180802726070801a030115981c0401864021060702c0803008ed81c0401868109b60702c08030102981c0d018085a2c60702cde03010058080301020204d6
  | 6, 1, 15 => 0x702c06170081d81c0b0200c6a0160708008030d07d81c0401808182c60581006170a0058a80401808109f60200c04083d8418000e0200c040550200c0408080858080301050201e60302c08030c82181604018202c4d60702c36030102183a0b0200c049e6
  | 7, 0, 0 => 0x728c16040180810e810581006020a005c162a0200c040824b838160401808104d70581006430102042e0b0200d44020084dc520e058100602043838160401808029e71583808030102020e71059f0080301051d421d058100602043a801c0b0200c040870702c0803011d410e0e05810060204079c000b0200c101610b1c408030102020137
  | 7, 0, 1 => 0x381603010204ec710200c04080a041c1c03010200e103b39c41604018202c1370200c04080a040ece0e0200d540204041d520401808101009baa03a0b0200c040875381006020404026e0e3d010060204041c1ca60200c0401083800f22a0200c040861582c08030102042e1d0200c040800841c1c040180810a5083a9016040180810137
  | 7, 0, 2 => 0x702d5c040180810e0e05810061c04005c1c0b568100602043838160401ab0040170581006020418426e710702c080301005c167c0200c040809baac080301020201370702c0803010207ce0e0200d100204041c1c790200c040816b838160401808027670001006020084026c71070800803010b5cf40b0200c040810b9c41c03010200e107
  | 7, 0, 3 => 0x1816040186810cb405810064f01021cae0b538100602043acc16040180802137072c808030102020e0e5882c080301021d480e0580c040803b82c080344008102170e82c0803040042cea405810060204051c1c0b58010060200b8381604018202ca575783816040180810e0e0580d44020081dc1c0b0200c04140f382c08035100828017
  | 7, 0, 4 => 0x388381603040580eeb70702c080301005ce20e05834060204383840a70200c042d75c03816040180802e0e0200c046904041ce20b0200c10140b38001603010206c0765b8384004018085ae000e82c08030102181c0b5b010060204383816040180810b570002c08031102026ca70200c04080a041c160401808102d10b82d4e04018202c137
  | 7, 0, 5 => 0x702c08031282002ea719810060204041c1c0b01808106103b82c0803011a4102170702cf803010200ee0e5580c040803841c3a4b05810060204382c080301020286170003806020081c20c0b3e010060204051d5604018081014083839740b0200c041f70001006020a00420c0e05aa4080301005c000b0200c021609b03808030102020b97
  | 7, 0, 6 => 0x2c08030a0042ccbb0702c080301021c1c200200d20020438001c200680c042d6000181603010200ec7a0581006020414dc08030102028103fb838400b0200c380871582c08030100426e0b5381006080a059c1c79058100602043acc160401808280170581006430100426e7905810065904051cf20b0200c04083c38001c0b0200c10316
  | 7, 0, 7 => 0x3f02c08030102026e0e0200c0401080b1c1c03010200e1009b83816bd0200c040874082c08030e02026e200302c080301005c000e1001006022b302d4e330200c101675e03808030102020e8110018080301021c080301020281009b9e816040180802137000381603008580ec000702c1a03010058001d0581006020a30001c04018085a2c6
  | 7, 0, 8 => 0x702c08030102184e0e6082c080301021c1604018085a0109b8ac1c0b01808020770580c04080384c42e2b0581006020a005c160401a20040109b83816a76000c040870200c04084704026e0e0580c86020081dc1c0401afc0408083800160401808106e60708016040900810e0b0200c86020a005d7c0b0200c9e020438384004018085a137
  | 7, 0, 9 => 0x4387416040180802e0e01808101403841d8a0e058100602043a04160401870101470010016040180810c0b0200c04143c005ce2810581006020a38fc1c7c0200c040870730008030100420e000e82c0803010f580c0b0200c0408163800160401808107260731016040180810e200302c1a0301021c1c0b0200c040861b875020b0200c04017
  | 7, 0, 10 => 0xe82c08035100802e0b0200c040810a7dc1c0b0200c044a1638381604018202c9b70702c08030105002e000581006170404d81c4b0200c040830b83816040180810c77071f81603010200ee3f0702c08034e021c1c20630100602043838400401808282d7070100602040d820e000702c0803208218fc0b0200c04080a382c0803011a402137
  | 7, 0, 11 => 0x702d8004018042ce0b0180810070804dc1cba05810060200b83816330200c040170702d0c040180802e710702c08030e021c1c0401b24040808383974200200c042d71002c08032180828e0e05810060200a39c1c0b018085a0103b83816c80200c04017058100602040d842e0b0200c04082b04dc160401808282d00b83816040190d44017
  | 7, 0, 12 => 0x1002c08030d02026eb80702c08030e021c740401808101009b87416040180810617659c416040180828e0e0200c0401080e5c160301020020709b838400401808109b70007408030100420c000581006170405181c060200c040808382c080301021941370580c04080384ca6e1d0702c08031a821c400b0200c042d09ba8408030102020137
  | 7, 0, 13 => 0x3816040187002ca10200c04080a041c160401808103608382c0803510081013707204080301004c2e0b01808101403841c1ccd05810060200b9e4160401808103670702c0803010213ceb30e82c080301005cf20b01808101403b838160301020ac077001c408030105020c0b0200c04080a159c1c0b0200c440810b82c08030102198137
  | 7, 0, 14 => 0x734808030102020e3a0200c04080a041c1cd10200c0408083b2c16040180810137058100602040d802e0b0200c040809925c160301020280103b8003a0b0200c02166508384004018085ae0e6802c080301005c16cf0200c040809b838400b018085a0775083806020401c20e3f0702c0803010f9c1cce0200c0408083880160401808282d7
  | 7, 0, 15 => 0x200c044a0404026e0b0200c04360084dc2a0b0200c040816382d4c0401808102170e82c08032180802e0e6a02c080301005c00710581006140b3038160301021980770708016030d0200ee0e05810060200921c000e0200c34080830e81c03010200e1070581006020405198e641002c080301021c400b0200c34080a383816d30200c04017
  | 7, 1, 0 => 0x2c0803011a442c7105810064301051c1c0b6701006080b3838160351008100775403816040180802e0b0200d440204051c561d05810060200b9e40c0b0200c040872602c08032180810e0e6b02c080301005d680e05810060200b8801603010200e1370702c08031100810e3a0702c080301005c1c0b0200c04086ab83854040180802107
  | 7, 1, 1 => 0x5b83816040180810e0605810060204005c1c0b01808100724b838400b3300c040876582c08030102028e20030100602040b5c002b1500c040803b02c080301020284970702c08030085820e2b3882c080301051c1c810200c101608383816d80200c040871583808030b82020e000702c08031280580c0b0200c040808383816040180810d77
  | 7, 1, 2 => 0xe82c0803010b402ecb058cc080301021c1c810200c044a04383840ce0200c040876d02c66040180810e20058100602040d9c1c0b0200d44086638380602250200e1071002c0602040500ee1d0702c080301005c080301128101408382c0803010506c0170702c5404018042ce0b0200c864f01005c0057058100602043039b20b0200c04087
  | 7, 1, 3 => 0x702c08032780802e0b0200c04086e04dc16040180810a509b83816040180802db75913016040180810e0e2582c080301005ce20b0200c041416b8ac16040180810137000cc08030102020c000580c04080388587e0e05810060200b838400401808021071583816040186810e3f070800803010b5c1c0b0200c2e081f383816040180894017
  | 7, 1, 4 => 0x1582c08030102028e000712c0803011858000b1981006080b300074040180810396001f816040180828c0e1002c080300859ce20b01808100709b83816dd0200c04017072044004018202ce040180900080a041c1c040180810101638fc1c0b0680c04087070801a030102020edd0200c04080a041c16a60200c040109b839740b0200c38087
  | 7, 1, 5 => 0x58cc08032180810e0b2d810064301021c160401808101452b838160401860040870002c0803010d842c0e0200c04080f841c1c0b0200dc00200b838a80b0200c040870ea0416040180810e2b0702c080349021c1c4505810060200b83816040180810df7070100602040403ceb30701006080b041c1c0b0200c04086f382c08034800810137
  | 7, 1, 6 => 0x58cc0803010214ae0e05810061704005ce20b01808101403b8ac540401808103e70702c08030405858e0e1002c0803040d1d0e1d0581006020438ac16330200c0408707080160d018202ce0e60010060204041ce20e0599806020438e81604018081049705a9808030105002e1d0580c04080081dd640b0200c040809b99016a70200c04087
  | 7, 1, 7 => 0x4082c08032780810e0e0581006080f859c560e0200c10160838380803010207c10707010060200840ece0e0580d20020401dd560b01808100709b82c080321808103c70702c080321a8810e1d0581006a201021c1c0b0200c10160f382c080348008101470002c06020081c26c0e0581006e101021c1c04018085a0130b9c416040180810367
  | 7, 1, 8 => 0x15b4016040180810e000e8100602040419480e05810060200b82d4e0401808103670702c080301020bae0b198100602040b5c16040193c04086638001604018088e08605ab408030102042e0e05b00080304059c1cb20580c040803b8380803010202021705b1808030102026eb205810060204051c1c0b0200c04087139c41c040180802107
  | 7, 1, 9 => 0x702c080301021cee0e05810060204399c160401808104209b9c41c0b0200c021675582c0803010206ce0e058100602040f1c1c0b0200c103e0b3aac16030102028077070800803010203ee000581006021b00581ca70200c040108383816040180810e570702dc8040180802e000580c04140081d8e20605810060204383816040180810e37
  | 7, 1, 10 => 0x720416040190410e0e3c810060204041c1c0b0200c04e904382c080374008101370581006020084c3ce0e0200c04084c841c160401808109b09b8a4160401808100170702cf8040180802e0e55810060200841c1c810200c040830b8381604018202c21705b1808030102028e151002c080301021d661d058100602043838400b0200c2e087
  | 7, 1, 11 => 0x7010060204041daeab0302c080301021c1c0b76010060204387416040190c040870001816040180802c4005810060204331c16040180810134fb82d80040180802137000800c04018085ac0e0200c0408083adc1c0b5381006010b380008032780810106158a808030102002e0b0200c04087504dc0c0b5381006020438003a0b0200c10166
  | 7, 1, 12 => 0x581006020400442e0b15010060204085c160401ba004080a3838f20b0200c101670701006020084026e0e77810060204041c160401808105310bae8c80b0200c040870581006020405136ea80702c080301021c561d05810060204382c540401808103e70735816040180810e000702c0812010218160401808101010b839dc0b0200c04017
  | 7, 1, 13 => 0xe83816040180810e2b100a8080301021c1c0b0200c440809b8384004018205a167073c408030102020e0b6001006020a005c400b0200c040826bbc01c0b0200c040870581006020084c42e2b0702c0803040c5c000b0200c04082ab07416a60200c040170702c0602043a80ee000302c1a03010218160401808101475383816037400810077
  | 7, 1, 14 => 0x3c82c54040180810ef40702c080301021c1c0b0200c040879b8fc1c0b0200c040870708008030102020e0e3f02c080301005c1cf20581006020439c41c0b0200c2e0870720416040187002e0e0200c041400841c3a0b0200c040816b8381604018042c1370701006020431c20e2b05810064f01021c1c0b0200c868804380016040196410146
  | 7, 1, 15 => 0x6902c08030102026e0e05810061400859c16040193d20020438003a0b01808020760702c0803011c002e0b0200c04010804dc1c0b0200c04087bbae01c0b0200c2e0874081006020404026e0401bd804080a041c1cbe058100602043880160401808102170702c08030c82058e0b6701006020404dc160401bd4040809b838960b0200c04087
  | 7, 2, 0 => 0x15838160401a7010eb205810064f01021c000e05810061700b000e20b0180828076058a808030100426e0e0581006027d021c560e3e010060204390016040190c040870702c08037c80810e0b0200c04010994dc1c0b0200dec0200b80016040186810136070100602008f420e1d0702c080301051c16040180810147c382c080327808102d7
  | 7, 2, 1 => 0x702c06020081c20e0b0200c041400841d0204018081014083a041604018202c1373c82c08030105002e2b0581006170404dd02790200c04080a3838160401808ac0170702c06f5010200ee0b67010060204051c160401bd404080a383816fb0200c040170711416040180810e0e0581006023a021d7406058100602043800e20b0200c04366
  | 7, 2, 2 => 0x720440040186810e3a07010060200841c1c0b1500c040103b839640b3780c04087058a808030105002e400702c080301021c16040180810137e38741c0b0200c043d7159c454040180810e003202c0803010218000b0200c34080a3010060204040264975083808030100420e0e0581006011e859da40b0200c04080a383902200200c042d7
  | 7, 2, 3 => 0x701006020435c20eb8158a8080301021c1c2005834060216ba04160401820281671583816030b8200ee0e05810060204401c400b0200c040109b839fe0b0200c040874088008030102026e2b05810061704051c1c0b0200c04087f3838400b0200c34017000384004018083ec0e05810060200bf5d401d05810060200ba1c1c0b0200c04017
  | 7, 2, 4 => 0x702c08030102206eb807010060204041c16040180810143eb8fc1c0b3300c040870702c08030102204e1d05810063504005c002905810060200b07416c00200c040173882c08030102042eb30200c04080804de020e0581006020438ac54a70200c040870702d8c030102136e0b0200c440204085ce20b0200c04140f38381604018085a2c7
  | 7, 2, 5 => 0x1002c08030105002e8110010060204051c1c0b0200c320204382c080301020581370e83808030100420ecb0702c080301005c400b0680c040809b839520401808101070702c080304058ece00058100602040d980004018202c1009b038160401868102c70702c08030100492e00158a808030100596e0e0200c0408083838400b0680c34087
  | 7, 2, 6 => 0x598384004018085ae0e3c82c08032c821c160401808101f09b8ac080301020201370581006023a82026eb30200c04080a041c16040180810130f3874160401808022173883808030105020e0b54810060204085c1c0b0200c04690f381006430102020137070801603010040ee0b53810060204085c1c0401808940108383816040180811047
  | 7, 2, 7 => 0x1816040180810c00070340602040418400b0680c04080a38741c0b0200c0216707010060204040fee000200c10140b0418000e05810062204302d8004018081013707080080301020eceab05810060204085d6e0e0581006080b382c080301020264d75c0381604018202ce0e05c14080301021c1c4b0200c040108380016040180802216
  | 7, 2, 8 => 0x200d10020404026e0e100100643010b5c16040180810140f383817070200c040878303816040180810e0e0190c040803841c08032180810140838fc0c0b0200c040871001808030102020e0e102c0080301021c1c0b018081007163839dc0b0200c04087000384004018b42cc0b0200c04080a0b1cf40401808101009b8001c03040580e106
  | 7, 2, 9 => 0x2b82c0803010214ae2b070800803010b5c3a0b5301006020438100602040b4201371583806020401c20e0e2582c080300859c16ad0200c040809b9c416040180802137058100602040503ee0e05810070801021c56040180810140838381603010200e1e71582c08030405826e0b0200c04081f04dc1c0b0d80c0408163838160401904109b7
  | 7, 2, 10 => 0x5aa408030100426e0b5381006020084dc1c7a05810060200b95c1c0b0200c040870200c04690404026e1d058a8080301005ce20b0200c0414083950160401808102170200c04080a1e020e0e1002c08030c821c16040180810b509b8800c0b0200c101670003816040182068c713c82c080301051c16c00200c04080a387416040180802107
  | 7, 2, 11 => 0x700c04081681c20e0e64010060204041ce20e0580c040103b8100602040505a1070581006081685826e2b0702c06080b01dc1c0b01808103e03b8ac1c0b0680c040873882c08030105002e0e3f02c080301021c1c2025810060200b8ac16040182028167058100602040f828e790200c04080a0b5c1c0b0200c040884b838160401808f0017
  | 7, 2, 12 => 0x72c816040180802e000200c04470404181d0b05810060204383964200200c042d70702c08030102214e790581006020404dc1cba0200c0408083838660401808101070702c0803010b402ec60200c04080804dc1c0b01808100710b838160401a40040175582c08030100426e0b0200c04080a085c1c810200d2002043838160401a2004017
  | 7, 2, 13 => 0x702c0608168580ee0e058340602040b5c3a2005810060200b800540401808104960581006080a0b42ce0e3d010060204125c1c0b0200c046900b8800803010205a1370702c08030d02002e0e0200c04081e841c1c0b86010060204382d4e0401808280170712c08030102058e0e10010061a040b5c520b0200c040130b8003a0b0180810076
  | 7, 2, 14 => 0x3888016040180828e0e5902c1a0301021c16a719810060200b839740b0200c101676301006020405020e0e5582c06020081dc1c0b53300060200b8fc1c0b0200c2e0871d03808030102072e2b058a806020401dd560b0200c041400b930400b0200c040870005416040180810c0e05b00060204295c000e05810061804303816040180802b97
  | 7, 2, 15 => 0x702c08030102194e0e058100602041a1c1c2001808102d03b8381603010200e537000741604018d402c200200c04080a0b5c160401808101429b838080304058203978683816040180810e000580c9e020401d81c0b63010060200b839a00401808101070200dd0020404026e0e3c82c06020401dc000e0200c3808083038080301004c2107
  | 7, 3, 0 => 0xe82d80040180810e0e01ba0040803841c080374008101408382c660401808100170702c0803009842ce0e0580c04010384dd780e05810060200b82c080301050021375007416040180810e870702c080301021d680e0200c0408083874160401808101e75082c08030102042e0b19810060204041c1c0b0200c040887b838160401c3804087
  | 7, 3, 1 => 0x744016040180810e0e2582c080301185c08030102028360838380803040042c1070200c864f0102020e0e05810060204125c560e05810061c043800f20401808107860736816040180810e0e05810060275005c1c0b678100602043838160401ba0040176202c08030102028e000581006020413581c0b0200c04014db800520b0200c04086
  | 7, 3, 2 => 0x581006020404e28e3f07010060204041c3a0b0200c040810b838080301020211370581006220404c42e0b0244806020404dc1c0b0200c043600b880160401808101473887416040180802e0e05810060204445c007a0200c040829b03816030105002077058100602008f426e0e05810060200a15c3a0e0200c04080838fc562a0200c04087
  | 7, 3, 3 => 0x581006020a0047aea10581006020084dd4c0401808101009b8380803278081010705810064301020aae1d05a9c080301005c3a0e0581006080b3838160401c58040178a83816040180810e20058cc080301021c1c0b0d8100602043838400b0d80c040870712c08030102020e644082c080301021c000b0200c040810b000160401808281e6
  | 7, 3, 4 => 0x72c808034800810e710581006020404dc160401888040809b82c080301020ec1370eaac16040180802e710702c08030d021c7e0e0581006080b38384004018202c1070737408030102020e7105a9c080301051c1c0605810060200b8381603010047a077070800c04018085ae7e0302c080301021c1d1705810060200b83902200200c041f7
  | 7, 3, 5 => 0x508381603010040ee0e05b38080301005d420b0200c041400b838160401bd4040175301006020405020e0e103380803010b5d020b0200c04081b3800160401808282160701006022b00420e0b5801006020404dc3a0b0200c04080839c5560b0200c041470712c1604018202ce0e0200c047404041c98ab05810060204383974b00200c04087
  | 7, 3, 6 => 0x3816040186802c000702c08030409981c0b0180810073b380006020401c201360734816040180802e0e1012c080301021c3a0b0200c040109b8001c200200c342d605810060204050ece0e0581006aa01021c1c810200c0401083adc160401808101375c02c08030102026e1d05810060204005c1c2053010060216b874162a0200c04087
  | 7, 3, 7 => 0x72041604018042ceb805810060204051c16040193c040800b92c160401808021370701006a20100420e2b0702c08030b805ce20b198100602043a040c0b0200c04087100181604018085ae0e05810060204461d482b150100602043838400b0200d3008705810064f0102020e0e1002c06020409dc16b00200c04080a38004004018085a136
  | 7, 3, 8 => 0x100602040d820c0e05810071901005c3a0e0580c040103b8000602040500e1061001816040186810e000580c10160384d83a0b0200c041400b800160d01808101365b8381603010200ee0b19ac0080301021d700e058100692043838080301022041070702c08030e02136ea407010060204041db20b0200c04080a3adc16040180810147
  | 7, 3, 9 => 0x2582c08030105002e0e40880080301005c1c0b0200c82020438ac1603010200e1378d83816040180810e0e8d02c080301021c3a0b43010060200b82cb6a70200c040870580c86020401c26e0e05a99800301021c000b0200c041400b0001c20018085a0763883808030405820e1d1002c080301021c00200200c041416b03808030405820767
  | 7, 3, 10 => 0x1002c08032780810e0e8e82c080301021c000b0200c10360b30003a0b0200c6a0860729c08030405820e1d058100602008f5c000b01820281603b000160d01808101465983808030100420eab058cc080301021c1c040180894083b380016330200c040160712c1603010040ee540581006020404dc1c0b0200c04018e382d4e0401808105d7
  | 7, 3, 11 => 0x5c34016040180810e0e058100602008b1c1c0b0200c04088fb800160401888102160720408030102058e0b0200c8602040d9c1c0b60010062500b838400b0680c04017070800803010b458e000701006010b0418160321808101403b82dba0401808280171583816660180810e200302c06020401dc160401c78040809b8000c040180810106
  | 7, 3, 12 => 0x200c04080804c42eba0581006020404dd421d05810060200ba801c0b0200c040170702c0803010043ceb30702c080300859c1cba05810061a043880160401808106e70701006430100420e0b01808102d0384dc16c80200c040809b8ac160401808103670702e42040180810e2b0580c04080a01dc1d2005810060200b83816040180810427
  | 7, 3, 13 => 0x3887416040180810e0e05810063504005c080301020203909b8ac1c2a0200c040170702c0803010210ae0e101f0080301021c567e150100602043838160d01808102c70581006020404cbaf220702c080301021c000e0581006190430000c0b0200c101661483816040180802e0e1002cde0301021c1c0b0200c041f00b8ac1c040180802107
  | 7, 3, 14 => 0x702c0803010f802e0b0200c101609885c1d23058100602043ad0e20b0200c04147058100602040b46ce2b0302c080301021c1c7e0200c040808382c0602040505a07705b2008030102028e0b0200c0408098f1c1c810200c3808083838080301020210975407416040180802e0e1002c08034e021c1c04018202c1009b81816040190c04087
  | 7, 3, 15 => 0x702c08030b82092e0e8b82c080301021c08030102028101cb838080301020e0107000ac54040185c10c1d05a9c080301021c1c0b0200c040110b82d90330200c040870701006020404214e0b6416c080301021c1c04018085a0108383816ae0200c040170002c08030e02026c0b0200c04013084dc560e0581006010b3ae816040180810147
  | 7, 4, 0 => 0x200c04080084026e2a0200c04080804dc002b0200c0408473075560b0200c040870702c08030100472e0e3f02c080304059c080301020201329b8003a0b0200c040160701006f60102020eba058cc080301021c1c04018202816083838160401860104970700c04080384072e0e05810060200a59c1c200581006020fb9c416040193c04087
  | 7, 4, 1 => 0x1582c54040180802e3f3882c080301051cf2040180810140838ad022a0200c040875901816040180810e0e0580c04013081dc3a4b05810060200b8381604018b4021670002c08030e02028c0b0200c041400985c1c0b0200c040836b818160401808102d70003808030b82020cb40581006020404dc004c0581006020430e816040180810137
  | 7, 4, 2 => 0x1501006020405020e0b0200c10010b04dc000b0200c9e0200b03817270200c040170581006080b04ca6e0e93010060204041c1d25058100602043838f20b0200c040170720440040187010e0e409e4080301021c1c200581006021f38398c0401808021070581006080b04026e0e0581006024c805c1c0b92010060200b82d4e040193c04087
  | 7, 4, 3 => 0x581006022502026e8105810060204085c1c200200c042d00b838160401808025375a0381603010200ee0b0200c86880404dce20e05810069c0438e81c0b01808100770700c04080081c20e0e1500c040803841d680b0200c04080a3838960b0200c042d70e82c08030102026e3a05810060204051c1c0b68810060204381006020405002107
  | 7, 4, 4 => 0x702e52040180810e0e05a9d800301005c1c0b018202c070838ac540401808104970702c1a030102020e0e7782c080301005c160401820281608383a500b0200c040871f82c08030102026e200200c04080804dcf20b0200c10140b383816bd0200c040171f83816040186810e0e05810060200bb5c1c040180810cc08383840040186810107
  | 7, 4, 5 => 0x580c864f010200ee0e05834060204005c3a0b0200c04080a38380803010205a2c700038080301128ecc0b0200c101400859c1c200680c040816b838080374008021070702c08039580810e0e9502c080301021c16040180810db09b839740b0200d3008705a9c080301020e4e4b0581006020404dc560e05810061804383808035100810107
  | 7, 4, 6 => 0x701006020404222e0e058100602044b5c1c0b01808940803b838160409008102c70581006022502028e0e058100602041f5c1c0b0200c04087e383a580b0200c0408707080080301020acecb07010060204041c1c0b0200c38080fb8741c0b01808100770701006020404092e710702c08030107dc1c0b01820021603b83808030111c10107
  | 7, 4, 7 => 0x2cb6040180810c0b0200c04080a36dc1c4b0580c040803b838160401808112e70708016040180802e000702c3603010218960b0200c04080a38541c0b0200c040871f8381603010200ee0e25810060200985c3a0b4301006020438384003010200e107070a808030102092e3f05810060204051c40040180810140838801604018202c137
  | 7, 4, 8 => 0x5b2008032780810e810581006020084dc160401bd8041400b839020b0200c102670702c08039880810ecb0702c080304059c000b0200c04082eb4c01c0b0200c040870e82c0803010207ae0e0581006080b125e2a0e0200c04080839c41c0b0200c043e7000ac5404018202cc0b0200c052f0404dc1c0b0180810076db80008030102020216
  | 7, 4, 9 => 0x10060204040ec1370e82c080301004c2e000702c08031a805816040180900080a3800160401808103c60702c08030102058e0e1002c06080b01dc1c0b60010062504382c0803010206cf875982c08030102042e200581006080a059c3a0e05810063500b8ac54040190c04087
  | 8, 0, 0 => 0xac1c0b0200c1016700038160401808103e70702d4eb00200c0408807080160401808101483883816a70200c0408815acc1c0b0200c040880702c080301020023d8000ac1c2a0200c040870003816c00200c040875983816040190c0408800038160401808101f7000ac1c04018081010700038160401808101e7002cc1c0b0200c1016707080160401808101380003808032180810107
  | 8, 0, 1 => 0x3883816040180810138000381604018205a167072ac16a70200c0408807204160401808109b80003816a70200c040170003816040180810397000003a0b0200c0408659838160401808102d8072e8400b0200c0408850838160401808100181583816040190c04088000381604018081021738839560b0200c04088000380803010205a107001c41c0b0200c040175083816040180810108
  | 8, 0, 2 => 0x702d4e04018081013800038400401808102d7000381604018081053750838400b0200c040880e83816040180810018072c816040190c0408815838160401808102d80000016040193c040860003817270200c0408700038f20b0200c040870702c080321808102d8000398c0401808101070702c080321a4004088000381604018081099700039560b0200c04017000ac162a0200c04087
  | 8, 0, 3 => 0x2c08037b0081014707349020b0200c040881f838400b0200c04088072e816a70200c040880702d4e330200c04088072ac1604018081014800038160401808280170702d90a70200c040880702d4e04018081014800038080374008101070712c16040180810018072ac16040180810138000381604018080213700039de0b0200c0408738838160401808101480003816040180810ed7
  | 8, 0, 4 => 0x2dc1c0b0200c04087002e01c0b0200c04087002cc160401808101370003816b00200c040871f9c41c0b0200c040880702c0803010200261800038160401808107670000008030102020136002841c0b0200c04017000394c04018081010700204160401808101475083816a70200c040885a1c41c0b0200c0408800038160401808023d7509c41c0b0200c040880020416040180810137
  | 8, 0, 5 => 0x702d9c0401808102d8000001c0b018202c076000001604018202816600038960b0200c04017000ac16040180810137002cc16040180810147001c41c0b0200c041470002c0803218081013707204160401808101f8000001c200200c042d61583816a60200c04088000001c03010200e106000741c0b0200c0401700000080301020281060003816a90200c04087000001604018202c136
  | 8, 0, 6 => 0x38160401808108e7000381603010205a0770003816c80200c040870002c080301020282d70002c0803011a4101370002c080301020287870002c0803010205a137000ac1c0b0180810077000ac160401808101470002c0803440081013700038160321808100770002c08032180810147071f8162a0200c040880702d4c0401808102d8000800c0b0200c04087001e816040180810137
  | 8, 0, 7 => 0x3816d30200c0408715838160401808103e800039a00b0200c0408700038160401808026170702c08035100810018000399a0b0200c04087000380803010202039700038160401808103d752039560b0200c0408807204160401808100185a2841c0b0200c0408807204162a0200c0408800039740b0200c040870003816330200c0408738838167c0200c040880720416040180810108
  | 8, 0, 8 => 0x38160401808940871583816040180810108000741c0b0200c040870702c080321808101080002c08030102028367000381604018200216700038162a0200c101670002c08032193c04087000381604018202c10759838160401808100185983816040180810108002d01c0b0200c04087000e81c0b0200c040870003808030102002107000385404018081010707204400b0200c04088
  | 8, 0, 9 => 0x702c0803010205a018522841c0b0200c0408800038400b0200c101670003816dd0200c0408738839020b0200c040880002d4c0401808101370003816040193c0408759838400b0200c040880003816040180810db700038960b0200c04087158381604018081001815838162a0200c04088000fc1c0b0200c0408700038400401808101070702c080321808100180702c54040190c04088
  | 8, 0, 10 => 0x72c8400b0200c04088002901c0b0200c040876583816a70200c04088599c41c0b0200c0408800038160401a880401707080160401808102d8001c41c0401808101070003808030102020767000001603010200e136659c41c0b0200c0408807205560b0200c0408800039020b0200c0401715838400b0200c040880002d4c0401808101475c039020b0200c040880708016040190c04088
  | 8, 0, 11 => 0x59839560b0200c040880003816a70200c10167002cc1c0b0200c040170720416040180810148159c41c0b0200c040883883816040190c04088000381604018081061700038167c0200c0408700039560401808101075c2cc1c0b0200c04088000001c040180802106001c41c0b0200c101670000016040180810366000394e04018081010700000160301020280760720416040180810138
  | 8, 0, 12 => 0x39020b0200c380870003808030102028107000381604018202c13715839560b0200c04088000ac1c0b0200c040170002c080301020262170702d4e040180810a5838838160401808102d80003816040190c040171583816a70200c040880003808030102020137072e9020b0200c040885c0ac1c0b0200c040880702d4e040190c04088000001c0b0200c02166000000c0b0200c04086
  | 8, 0, 13 => 0x2c0803010202653700038160401bd8040870003816040182028167072c9560b0200c0408800038160401808107070002c080301020201370702d4c0401808100181583816040180810138000381604018085a0170702d4c04018081010850839020b0200c040880702c0803218081013807205a00b0200c040880702d4e0401808102d800038fc0b0200c040875b838160401808102d8
  | 8, 0, 14 => 0x708016a60200c040880002c080301020280170002c5404018081014700038400b0200c042d7002841c040180810107000381603010200e1070002c080301020281070702c0803010205a1380702d90040190c04088001e416040180810147158381604018081014800038160401808105670702c080321808101480002c08030102002137070800c0b0200c040880002c54040180810137
  | 8, 0, 15 => 0x5a03816040190c0408800038400b01808100770003808030112810107000801604018081014715a841c0b0200c040880032c1c0b0200c04087000381604018081049700000562a0200c0408600038160401a88040870702c080301020282d800080160401808101370003816040180810cc700038400b0200c34087000e81c040180810107000381603010200207700038162a0180810077
  | 8, 1, 0 => 0x38160401808107870002d520401808101370002d4e0401808101370702c08032193c0408800038f40b0200c040870003816a60200c0401700074160401808100170003816040180810a571f8ac1c0b0200c040880702c08030102020398001c41604018081013707080160401808102c850838160401808102d83883816a60200c040880702d800401808100180000016040180810216
  | 8, 1, 1 => 0x1c0b0180802076002ac1604018081014700000160401808280160003816040180810b970702c5404018081001800038160401808d20870002d4e04018081014700039640b0200c040870702c0803010200210800038160401a4004087002ac1604018081013700038160401a20040870000016040180802136001c41c0b018081007707349560b0200c04088001c416040180810147
  | 8, 1, 2 => 0x38160301020280770003816c00200c040170003816040180810ea700038160401ba00408700038160401808109b7070801604018081001807080162a0200c04088000381603010200e137520ac1c0b0200c04088002f01c0b0200c040870002c08030102028137070801604018081010838838160401808101e80003816c60200c040870002d4e330200c0408700039560b0180810077
  | 8, 1, 3 => 0x3902040180810107002841c0b01808100770702c080301020262180003816ce0200c04087002841604018081014700038160401bd4040870702d4e04018081010800000e20b0200c04146388381604018081001838838162a0200c04088000003a0b0200c04016000380c0b0200c0408738838160401808101080702c0803010202076800284160401808101370003816040180810367
  | 8, 1, 4 => 0x702c08032180810cc80702c0803010200213815839020b0200c040880708016a70200c040880702c080301020265380720416040190c040880702c0803010202013800039020b0200c10167000ac1c0b0200c2e08738838400b0200c04088072ac1604018081001800038162a0200c0401700039a40b0200c040870702d4e0401808100180702c54a70200c040880003816040180802107
  | 8, 1, 5 => 0x15838160401808104980003a400b0200c0408700038160401808102c707204160401808102d800038400b0680c040870702c08030102028018000001c04018202c1060002dba0401808101470702c08030102028108002cc1c040180810107071e4160401808101480000016330200c04086072ac400b0200c0408800038400b0200c0401765acc1c0b0200c040880003902200200c04087
  | 9, 0, 0 => 0x702c08032180810e000702c0803040599660e0581006020438001c0401808101060720416040180810ea10702c080301021c1c0b0200c04080a383816040180810137072ac16040180810e000702c08030100581c0b5381006020439c41c0b0200c040870708016040180810e0e05810060204005c1c0b15010060204383816040180810107
  | 9, 0, 1 => 0xe0580c040803b000160401808101460002c08030102026c0e05a98080301021c1c0b0200c040816b8ac1c0b0200c04087
  | 10, 0, 0 => 0x1c0b0200c04086
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1b41f80f401ffffffccb64c251200468ccb1b3e512eefe4be07f0bfe000d1b69078f7e1f00a9635c44839dcf0468f349b3daed110003ff9b3e51200
  | 0, 1 => 0xb97334e4c1aedffffffffe4c251200fe48c07f0a50000b97334e4c1aed11fffc007ffc00000b970cb7ffffff11fffc0064c1aedffb970cb64c2512ee
  | 0, 2 => 0xa9635c448211000569ca3bb7c6230fffffffe4c3fff11b970cb64c2512000000001b3daedffd1b7b4f8f7eff11468f348000000ee0003ff8003fffff
  | 0, 3 => 0xb970c064c2500000000001b3daed11fffffffffffff11a9634044839c000fe4bf4ff0bfed11a960484482110e0a9637cc483bfdf1a9635c4483bfdff
  | 0, 4 => 0x1b40b00f4012ee569ca03b7c62000a8435444039cc10a9635c44839ddff569ca3bb7c4020ea9635c44839dcfe0000000000000eefffccb7ffe512ee
  | 0, 5 => 0xffffffffffdde10d1b69078f7e1f00b9700064c0000000003348001aed11fffffffffe51200fffc0064c000000fffffffffe51200ff7beb7fcbff200
  | 0, 6 => 0x569ca3bb7c62301468f349b3daedffa9635c44839dc10569c833b7c4020eff7beb64c251200fe4be07f0bfe000569ca3bb7c40200ffffffffffff200
  | 0, 7 => 0xfffffffffe512eeb970cb64c251200468f3480000000000000000018ccfe568ca0bb3c62101ffffffe4c3fffff0003ff800251200a9635c44839dcf0
  | 0, 8 => 0xb973ffe4c251200a9637cc483bfdffffff34fffdaed11569c833b7c40200b973df64c3ddefea960484482110eea9635fc4839dffffffffffffe73301
  | 0, 9 => 0xb973df64c251200a8434044039c0000000001b3c000eeffffdf64c251200ffff34fffdaed11b973ffe4c3fffff0000000001aedff468f3480018cc10
  | 0, 10 => 0xffffffe4f651f11468fff9b3ffffff468c209b3daedfffffc007ffc000ee0000001b3c00000ffffffe4f65130101b41f00f401efefe4be07f0bfed11
  | 0, 11 => 0x1b3d8ccfea9635cc4839ddf10000001b09ae0eeb973ffe4c3fff11ff7bff64c251200a9635c44839dc10a96048448211000d1b694f8f7e1f11
  | 0, 12 => 0xfe4be0ff0bfe101fe4be07f0a50000fffff4fffffff11ffffeb64c251200a9635f44839defeb9f4dfe4f651f11468c001b3c000000000001b09aecfe
  | 0, 13 => 0xfe4bc07f0bdc0000003349b3daedff468f3f9b3daffff0000000001aedffa9635c44839dc10569ca3bb7c62200b970cb7ffffffff0003349b3daed11
  | 0, 14 => 0xa9635c44839dcfe0000cb0002512eeb970cb7ffe512eeb973ffe4c2512ee01b41f80f4012ee0084149b3daedffffffffe4c2512eeb970cb64c251200
  | 0, 15 => 0xcb000251200fffccb64c2512ee0003348001aedfffffc0064c000000468c001b3daedfffffc007ffdaedfffffccb7ffe51200b9700064c000000
  | 1, 0 => 0xfffffffffffff11fffc007ffc00000468f349b3c00000a9635c448211000460b201b09ae0ee569ca33b7c6220effffe07ffffe000b973ffe4c3fffff
  | 1, 1 => 0xffffffe4c251f110003ff9b3ffffffa9635444839cc10fffccb7ffe51200468c001b3c000eea9635c44839dcfed1b69078f7eff11a9635c5fbfbfdff
  | 1, 2 => 0xfffcebfffe73301468f349b09ae000a9635c4483bfdf100031400018ccfeffffffe4c273301a9635c44839d000d1b6b0f8f7e3f01b9700064c000000
  | 1, 3 => 0x468f201b3dae0000000001b3dae0eea9635c4482110e000001f800001fffb973df64c3dde10b970cb64c2512e0a9634844839d0e0
  | 1, 4 => 0xff7beb7fcbff2eeff6bfc7f8bffcf0008414803400d11ffffffffffddef0ffffeb64c2512eeefef7cdfbfbfdf1ffffffe4c3ddef0ffffffffffffff1
  | 1, 5 => 0xffffffffca51200fecfe07f3ffe000fe4be07f0bfe0eeefef5c5fbf9dcf0ffff5c7fff9dcf0a963df4483ddefefe4be07f3ffedfffffffffffffff11
  | 1, 6 => 0xffffffe4c251200ff7beb7fca51200b9700064c0000eeffffffe4c3ddefeffffffffcbff200ffffdf7fffddefeffffe064c250000ff78007fc800000
  | 1, 7 => 0xa963ffc48251200ffffdf7ffe51200ffeffcffbfffdf1ffffffffcbffef0ffffffffcbffefeffffeb7fffff2ee0000001b3c2210fffffffffffff200
  | 1, 8 => 0xb970cb64c2512eefe4bffff0bfffffffffffffffff2eeffffeb7fffff20000000000000000e000000000000dfffffc14fffc00d11fecff4ff3ffed11
  | 1, 9 => 0xfe4be07f3ffe000ff7be07fcbfe000ffff5c64c211000468c209b3c22101ffffffffcbff2eeb840c06402500eea963ffc483ddef0ff7bff7fcbffefe
  | 1, 10 => 0xa960cb4482512eeffff34fffc000000000001b3daedffffff34e4c000000fffc0064c000000fffffc7fffffcf0fe4beb7f0bff2eeffffe064c250000
  | 1, 11 => 0x468f349b3daedff00000000002210fff7beb7fcbff200b970007ffc000000000a380006230fffffeb7ffe51200ffffdf7fffddef0fecfe0ff3ffe101
  | 1, 12 => 0xb0000012ee00000380000030fb970cb64c251200fecff4e40250000b970cb64c2512e00000000001aed11a9635c5fbfbfdf1efef7cc48211000
  | 1, 13 => 0xffffe07fcbfe000fffff4fffffed11000000003400dffff7be87fcbff0e00003ff8003ff200b9704864c2110e0b970cb64c3fffffa963ffc483fffff
  | 1, 14 => 0x1b3c22101b973df64c3ddef0b9735c64c39dcf0ffffffe4c2512e000008300004020effffdf64c2512eefe4bffff0bff200ffffffffcbff200
  | 1, 15 => 0xfffccb7ffe512e000841f803401fff468c000000000000000001b3dae000fecff4ff0bfe000b970dfe4c251fffb973dc64c3ddcf0468c001b3c00000
  | 2, 0 => 0xff7bfc7fcbffcf0ffffffe4c251200ff7be07fcbfe0000000cb0002512ee000020800022101b840cb6402512eeffffffe4c251200000014800000d11
  | 2, 1 => 0xb970c864c2510e0b973df64c3ddef0ffffffffffffef0ff7beb7fcbff200fffccb7fca512ee0003ff8002512ee0003eb0003ff2eea9e75cc4b79ddf1
  | 2, 2 => 0xffff7cffffbfdf1efec005fbc00000ffffffe4c2512ee0000001b3d8ccf00003ff8003ddef0fe48007f3c000000003df0003ddefeffffdf64c3ddefe
  | 2, 3 => 0xeea9635c5fbf9dcf0fffccb7ffe51200468f141b3d8cc10ffffffe4c251ffffffc20fffc22101efef7cc4839dcf0000000003400d11
  | 2, 4 => 0xfffc007fc800000fe4bffe40251200ffffeb7fcbff2eefecc007f3c00000ffffe07fcbfe000ffffffe4c3ddef0fe4be07f0bfedffffff5c64c39dcf0
  | 2, 5 => 0xa960005fbc000000084008034001010000000000000eefffc007ffdaed11b973df64c251200fffccb64c2512eefe4be07f3ffed11ffffff7fffffefe
  | 2, 6 => 0xb973c064c3dc000ffffffffffddefe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc1e80fc01fbbffffff800000000e58ff5922ffff77fe03e17f03fe044c1821078f3e1f22e5e31c56a39dcf0e58f14922d088110000e17ffd08899
  | 0, 1 => 0x1a700a0002f7766ffffff800000000fe03e17f03fe0441a700a6dd000088ffff1efffd088991a70eb122d08811ffff1e8002f77661a70eb6dd2f77ee
  | 0, 2 => 0xe5e31c56a1088901a1ce3a95c6230fffffff8000000001a70eb0000000000000007ffffffffc1821078f3e1f22e58f14edd2f77ee0000e10002f7766
  | 0, 3 => 0x1a70eb6dd2f60cc000000122d08811ffffff922d08811e5e31c56a39c8d0fe03e17f03fe044e5e31c56a39dcf0e5e31c56a39dcf0e5e31c56a3ffff6
  | 0, 4 => 0x1fc1e80fc01fbb1a1ce3a95c6200de5831456239c850e5e31c56a39dff21a1ce3a95c6230fe5e31c7ff3ffffe0000006dd2f77eefffffffffffffff
  | 0, 5 => 0xffffff922d08811c182107df3e1faa1a700a6dd000088000000000000000fffffffffd08899ffff1e800000000ffffff922d08811fe73eb120108000
  | 0, 6 => 0x1a1ce3800c00001e58f14fffffffffe5e31c1221088101a1ce3a95c6230ffe73eb000000000fe03e17fd3fe0cc1a1ce3a95c00009ffffff922d08811
  | 0, 7 => 0xfffffffffffffff1a70eb6dd000088e58f148000000000000007ff3ffffe1a0ce1a90c62005ffffff8002f77660000e1000000000e5e31c7ff39dcf8
  | 0, 8 => 0x1a70eb000000000e5e31c56a3ffff6ffff1e922d088111a1ce3a95c00009fff3ff7ff3ffffe0060086dd2f77eee5e31c56a39dff2ffffff800c00001
  | 0, 9 => 0xfff3ff000000000e5831456239c8500000007ffffffffffffff800000000ffff1efffd088991a70eb6dd2f77ee0000000002f7766e58f14922108810
  | 0, 10 => 0xffffff802c00811e58ff5922ffff77000c00fffffffffffff1efffffffff0000007ffd08899ffffff800c0000101fc1e80fc01fbbfe03e17f03fe044
  | 0, 11 => 0x7ffffffffe5e31c56a39dcf00000007fd3ff7ee1a70eb000000000fff3ff000000000e5e31c56a108890e5e31c56a108890c1821078f3e1f22
  | 0, 12 => 0xfe03e17f03fe044fe03e17f03fe044ff83f17ff3fff66ffffff800000000e5e31c56a39dff21bfcff802c00811e58f14922d088110000007ff3ffffe
  | 0, 13 => 0xfe03e17f03fe0440000007ffffffffe58f14922d09f330000006dd2f77eee5e31c56239c8501a1ce3a95c6200d1a70eb7ffffffff000000122d08811
  | 0, 14 => 0xe5e31c56f39dffa0000e10002f77661a70eb7ffffffff1a70eb6dd2f77ee01fc1e80fc01fbb018c14fffffffffffffffedd2f77ee1a70eb6d02f6044
  | 0, 15 => 0xe1000000000ffffffedd2f77ee0000000002f7766ffff1eedd000088e58f14fffffffffffff1effffffffffffffffffd088991a700a000000000
  | 1, 0 => 0xfffffffffd08899ffff1e922d08811e58f14922d08811e5e31c122108810e403007fd3ff7ee1a1ce3a95c6230ffffffffffffe8dd1a70eb0002f7766
  | 1, 1 => 0xffffff8000000000000e17ffffffffe5e31c56a39c8d0ffffff922d08811e58f14fffffffffe5e31c56a3ffff6c1821078f3e1f22e5e31c7ffffffff
  | 1, 2 => 0x1a7ceb800c00001e58f14920108000e5e31c56a39dcf0e583147ff3ffffeffffff800000000e5e31c56a39c8d0c1821078f3e1f22fff31e7ff108898
  | 1, 3 => 0x6dd000088e58f14922d088110000007ffffffffe5e31c56a39dcf0000000000001722fff3ff1221088101a70eb4482954e0e5e31c56a39dcf0
  | 1, 4 => 0xfe73eb7fd3ff7eeffe3fd7fa3ffcf4018c14802c00811ffffffffff9dcf9ffffffedd2f77eee5ef1cd6af9dcf1ffffffd6a39dcf0ffffffd6af9dcf1
  | 1, 5 => 0xffffffffd108088ff8ff5ff2ffe855fe03e17fd3ff7eee5ef1cd6af9dcf1ffff1effff9dcf9e5e3fd56a3ffff6fe03e17ffffffffffffffff2ffe855
  | 1, 6 => 0xffffffedd000088fe73eb7fd1080881a700a6dd2f77eefffffffff3ffffeffffffff03fe044fffffffffffffffffffffedd2f60ccfe730a7fd108088
  | 1, 7 => 0xe5e3fd000000000fffffffffd08899ffeffdffafffcf5ffffffffa3ffcf4fffffffff3ffffefffffffffffffff000000295c6230ffffffffffffe8dd
  | 1, 8 => 0x1a70eb0002f7766fe03e17f03ff766ffffffffffffffffffffffffffe8dd00000029506230e000000000001722ffff1efffd08899ff8ff5ff2ffe855
  | 1, 9 => 0xfe03e17ffffe8ddfe73eb7fd3fe0ccffff1e800000000000c00800c00001ffffffffd3ff7ee1a00e16dd2f77eee5e3fd56a39dcf0fff3ff7ff3ffffe
  | 1, 10 => 0x60e94482f77e6ffff1efffd08899000000122ffff77ffff1e800000000ffff1ed6a108890ffffffffffffcfdfe03e17f03ff766ffffff800000000
  | 1, 11 => 0xe58f14922ffff77000000000062306fe73eb7f03fe0441a700a7ffd088990000e1000062306fffffffffd08899ffffffffff9dcf9fe0fe1ff0ffe045
  | 1, 12 => 0x17220000000000003021a70eb6dd2f60ccff8ff58000000001a70eb6dd2954e8000000000000000e5e31c56af9dcf1e5ef1c800000000
  | 1, 13 => 0xffffffff03fe044fffffffffffe8dd00000000fc01fbbfe73eb7fd3ff4ec0000e10002f60441a700a6dd2954e81a70eb6dd2f77eee5e3fd56a3ffff6
  | 1, 14 => 0xc00001fff3ff56a39dcf0fff31e7ff39dcf8ffffffedd2954e80000e1000062306ffffffedd2f77eefe03e17f03fe044ffffffffd3fe0cc
  | 1, 15 => 0xffffffffff9dcf9018c14802c01f33e58f148000000000000007ffffe8ddff8ff5ff03fe0441a70eb6dd2f77eefff3ff7ff3ffcfce58f14fffd08899
  | 2, 0 => 0xfff3ff7ff3ffcfcffffffedd2f60ccfff3ff7ff3fe8dc0000e16dd2f77ee0000000000000001a00e16d02f7766fffffffff108898000000000000000
  | 2, 1 => 0x1a70eb6dd2f74ecfff3ff7ff39dcf8ffffffffffffcfdfe73eb7fd3fe0ccffffffffd3ff7ee0000e10002f77660000e10002f7766e5ef1cd6af9dcf1
  | 2, 2 => 0xffff1effff9dcf9e5ef1cd6ad08891ffffff8002f77660000007fff9dcf90000e1000295460fe03007ffd088990000e10002f7766fffffffff3ffffe
  | 2, 3 => 0x2f7766e5e31c7fff9dcf9fffffffffffe8dde58f14922d08811ffffff800001722ffff1efffd08899e5ef1cd6a39dcf0000000002c00811
  | 2, 4 => 0xffff1eff0108000fe03e1000000000ffffffffd3ff7eeff8f14ff2d08811ffffffffd3fe0ccfffffffff39dcf8fe03e17f03ff766ffff1ed6a39dcf0
  | 2, 5 => 0xe5e31c7ffd08899000c00800c0000100000000d0017aaffff1efffd08899fff3ff7ff108898fffffffff3ffffefe03e17f2ffe855fffffffffffffff
  | 2, 6 => 0xfff3ff7ff3fe8dcfffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 306 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 306 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 306 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 306 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
  | 5 => 24
  | 6 => 949
  | 7 => 2985
  | 8 => 737
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa210620f9ebae8cecb62ab5e23a9641d4ab8b88bf64bc4bbcfa733da07d603d9d88f909937d81e285d7e0be809847747d6be1e771a1bea067b0df5a64cb3df659f0a65554b10d0b4d1a25ab47da8c6132dec133105dadcf06f786ca04674300
  | 6, 0 => 0x13e23a6c13bf198c1324e9aa13203108110c69a7101b6ac30ffbfffe0feca8e60fcdda450fb606520f83169b0f0a2ca10eccb7400ecb92400e9fc0db0dfd4eab0d891f440d587b960d15d59f0c1d13100c00f28e0b35ab440aeb74480a8e40fb0a45238d0a34a7db09b22c2009a7e2cd0950fac8092be4db08d7f62e08bb56c808780bdb084f6f8d0790ab3106d0364d06a5dad8069db9e5064b4e8c06444d740604c1e905ecc2ee05cf0d50059921a30598a42c05856d6e053f3f98053b48d904c1c42b03ddfe9703d201c10330b35302ed76e002a663da027ae950024022630206798801ea019001ddc60e012467c100deecc10070e1f70059d69b0019bcda
  | 6, 1 => 0x23104ede22e4e37422c3483722b53f7e2291b5cd227e223e2163823420f51a8220d3d9322044b2091ff2102c1fd528dc1fbf3ceb1fbd7fc51fbbaa661f9ac06e1f32b6a61f159e9d1f11a7de1e6218d31e5d01b71df565bf1db129d01daadea11d4a39ee1d3877c91d2540f71c660f9a1c4e60f61c281eaa1b6e17d71b30be7f1b249d431ad12a751a2c019b1a24a56119e1a79f19b9c868192ae4a318e357811823fdfb17e9672d17cad52517b9fb31178f9dc8170095b516ab8c8d16a36f17167d670d16597d231658ec5615ec3cf415e0cb1c155c002a154f04f215458b5f14f6b44914daf7b014c27d3214bd723b14b028431495f98d147d326b13f811b9
  | 6, 2 => 0x34a67d4034a4d94834702ab833ff794133d936f5338dc01b3385f8263365e48a3345727e32fc7e7c32d17cb132951f293267de993243a3b3321a7e7c32124cbd31d383083190fe98310b21ea30abf60a309cacbc307745fb3024775d30236ef02fb703142f3c50b42eb2dd152e7ad15e2df8d6522d4ed0932ca7cc942c4711d82c2e4ab62c0575312bedc5d12b7031d72b65b85e2b5f35532b5925ee2b4dcc882b2d40692ad2ef212ac521222a748b522a3c902129aabd4a28e08ba628943401284cc72f27c09a00277ef290272cd58926d81846267b880225fa3fed25b7e23025af719d24f6bc8624e6e3e22478984024705666241e87be2417a42e2336d755
  | 6, 3 => 0x42fee4d342de58b442ad9c6541f29eb141be250641999a02417ae7e74126cadd405380cd4019483e3fda6fd23f5ec6bf3f2057543e5f9c3b3e51fe3b3e2ca04d3e13bb533d7b1e3a3d6bedd43d6089e83d5352743d08f82f3cc117773c33ecc23c153f903c07c4dd3bd4d8583bcfa0093bcc4b8e3bc7d7653ae7efa03ac167293abd91373a9af2043a542b293a29295e39fd831239d7878039a7776639a69867399b506039149a7f38de71d438d42209386673b23860a14c38065a1137f4596937d4b87337baaeb5379a7acf3751e60737471223371b46d136b75248369f127c368f5df835b5d08d3552552734dc8d3234d6594234cc864034bd92e334ab5128
  | 6, 4 => 0x5483357b5430680253fdd3b553bd218c53a6492f53451e9e5335f5b3532e86e0532cafce532180925306af2e52cdc40e52c9cd4f52951b29528dbe1e5216040d5206a02d519e5f3b519bc5ef514c68ab50e4481950c31e474fb7725c4f85d0be4f6b3f0c4f02fe524ec31ab64e8f5fe04e4076434e3b60b84e0a0df84d8c41624d2dbb9b4d04a56a4cef1b0a4cd38c4b4cc706e34c8f5c4f4c55f1934b7220a24b5d6f774b2b0a7d4ac5524f49f4bbfe49ee7a4949c80e9649a55cdb495ab5d2494162dc486a82db48634aaa481b4fe5474fc30546c1b2c84666642746175dfc45acf8bd455a051444bec70d4415a2c243cfd02243aebfc643a4ce574323f83b
  | 6, 5 => 0x64ba1bf664a033556440749a641d25ff64182a7d64016ced63d00e8d63871a8b6379ff8a635e23ba6307a40662ce657462b2a5c4628562b16259975f61d813c061cdae8661b2246b61431f6660be95ef60a1bfe5608ce86c5f8761385ec960905e656a0e5e177c725dff2b7d5ddfd9db5d97b4845d5353965d03b9ec5cf2a95d5cc3b2e25cb15bad5c98b1175c86ba0f5c7861e05c6b942e5bdae2285b5cbbb25af05dc15ac80da45a8d08025a05abb259ecc7d659a7880658e5e27958cca23b589001c5588796605839187057638a855697767c56882d2e5649db3e562c5c9355fba6e955e3f0b255c4d39e55a88e455594f79c555092715531f46654c40c2c
  | 6, 6 => 0x736c3eab73514ca973282bed730dd80f72b4c9f1724d3c61717dbcb7716194007134537070dec1947096fac470887b89705d736f7020915d6fb19b886f53f3506f2dc9df6f072f596ee453ac6e839ef86e4d8bd16e31b4d56e29de0a6d7530a76d4c043b6cb2e7f36c5e16d66bd07f406baeec006b85ca486b573b576b5400eb6adec7386a9d174d6a3ed6696a2612216a03e81869f1035b69b7b878699d5ae36995718c69904ec96930cedc6909d11868ea44c068906d006886e423685c4b7a6859eedb68522fff682674af67f9341f6786dc56677ea6c867734ea96722541e668963656640782b6629568f65b0ddac65adac416549d529653d59ad64f83f64
  | 6, 7 => 0x83a51d7883902f22833bb76a8310b59f830853a28305193682e0d99d82ce3d77828fdf83828fc0cf828431898282dca18239d59e82384dca81f06d1281aacd8b80dbe5aa80854553807044f4805659047ff66c3d7f5b88137eb1071a7e907afb7e1d99067d8e09817d61f5f77d3a2b8e7d35afac7d0b9e897cf38efe7cb729807c355bb07c2cfebf7bb259787b8126d87b3832d67ae0a11d7a98c0657a6c593b7a388db179b46477797ec6d178f437b178b9448078b54dc178b1fbae78a45b307876ec7e786fae3a7866e60d782415f17781c25077783e0a76fc967876d70ce875de02ff75db4ba57544ff2974e8885874d5361874297a2b7423ecf673bbf064
  | 6, 8 => 0x9864b0f09850d62d97a8008a97a78488965d1dac95805ebf9569ff3e94f2593994eb43d994e6c7f794b1cd8f949a94a7947b390993bb99a0934ca0589283fee39272be06922dd02d91db2e50914d4cbe91421d8290f9298090672e7e9000e36c8f346e288e3370178d8f1b4a8d42e7fa8caed9398c864e638c0b847c8bd505418b37f3058affee818ac5b1c68abef05a8a7a9a9d8a6d74c18a65e23c8a191ebc8a18015f89f5a01189f2988a89ea70d588bcbace88a53e328888c9e78825b57d881c3b6d87dcf20087460dd787191cef870524e886ee1b24867f17b1864c6fd1861c37dc85daf65584fccbd184d9857284d73be58464003e8448e43983b2de71
  | 6, 9 => 0xa729878da6c7661ca66baf7aa65948dca63adfd7a6069ca6a5e48862a564b6c5a563ffd6a5564fb6a4d8dec5a49448e9a46b4488a450fcbda449e919a409ce84a3ce4931a365519ba31a2569a2d45417a2d2c5e8a21e8d0ca20ef395a1f7c6eba1e9ee43a1ca3707a0c02c2ea045d3e7a0050d549fbc5d9d9f51878a9f2c21d19ee51bae9ed2a53b9eb63d339e7b9a469e626cf09e302ffc9e115a719e08aa719dee93559dc857899d9609859d8eef8d9d04a42f9ce799d49c8f176a9c769c849c1f3fe19bf9fc849bc6cc179b3f01c79b13464d9adb35989a91b8fc9a5b59039a4b717c9a3f3cf79a33f4ec99f166d999bad25399a3c81d98d8d5e498c09a86
  | 6, 10 => 0xb6f07cb4b6c28b39b6ad1252b652dd0bb6187b80b5ed3c51b59a9ed4b530e918b498b21fb44ae3c7b42da63ab421d081b410f772b39d4d71b3965d01b34b2de9b2b1c5a5b2634b90b248a06cb242d147b235699ab20c714eb1f15d59b1a27f24b16bea9eb15e8999b059c991b04a7997b03ee8f2affcd977af8734c7af6ade8caf5565a5af3ad27baf1ccb93af16d433af036ef0aee36e06aece7fb0ae6945c9ae6211a5adc35c27adb0f589ad73aa6ead59d44aad209d4fad1d3b4aacd99b96acadfc63ac41a57eab99d814ab8daff3aafdb8a3aabd402daab769bfaa9b5389aa7b60d7aa3f0086a98398f3a95d735aa94f7398a8cb6c5ca8787c1ca7b6b997
  | 6, 11 => 0xcad7f953cab7d73dca3dedf4ca2c216cc9e681e5c9b6a5e3c90fa1e4c7c04ba4c7adf1c2c7384d12c730334fc672cac1c66735e2c6655e36c61d3bedc5fd5e6bc57d8d85c4c78514c48b5772c46a673dc456c09fc4374b3ac3fa504ec3d1aa84c3a5fa49c33d7585c2d474bfc2a4d4e0c25f8a35c1f018d1c19b6e3ac18d189cc18412e0c15c545ac1397415c125c4ecc0b26a5bc0920075c066feaac05fca4bc0299467c0162285bf67e34cbf4cb8c4bf1d0617bef01876beda9fd8bec2d7e6bebd2cbbbeb73b7dbdebf7e5bd5cefd2bcd4bababcb54673bc0fb82ebb95a876bb2a8100baddb4a4ba432106ba04a7adb810369fb7f15eefb758ea39b7564fb0
  | 6, 12 => 0xddce5438dd82b20add7a17a8dd750eefdd73ba28dcc7e55cdcc0a8e2dcab40e7dc0f3045dc0a71e8dc07d8eadbc63c43db19ed00db05fce6dac6715bdac55430d9f9fb5ad9e25243d96fb1f8d9038684d83420ded7b10f7bd78a3df7d6747561d60939edd5f5ba4dd57d5114d5757576d57038afd4ede4e9d4b78398d4946a93d3e83490d3db7257d3bd32c5d347ade0d2ccfe47d28eccefd2562286d1c5a1a2d1934c55d1793065d161a9ead03db7cad0172f53d000bef7cfcdb9dacfa2773acf7ef188cf395201cf2e7b3bcf106603ce6a62a9ce3b2f74ce1dc8c9ce12a4a5cde62272cd87a9aacd550b18cd150e54cd04820cccd97be5cbb2640bcbae6d4c
  | 6, 13 => 0xf0986daff06d6be4ef974555ef7727a5ee8cc8f5ee5f85e2ee5577acedd45523ed9ddac3ed2e695fed2150faecdb2a90ecb5d572ec4582deeb1a9bc8eaf2c6c0eacff63bea2c2a3fea073ad1e9d43f2ce9805258e8fd41dfe8a3e9dee894bbd9e7d9f5f2e7cd09dde74469afe7351c48e707d935e6df9386e6527f1ce64c55b1e5a31b3de5817194e50d3a86e5033920e4db98e8e4ae5858e458c67ce3fad28ee3968006e3637c56e35f8597e323f28de31de8f0e31d7194e2d4f104e27199ade25b0886e228a5abe214ce0de1fd7feee1d78511e18befc9e151a807e12b8cdfe11d910ae0b6631adfa7788fdeddbc76de2dc406de167681de0d5dd5ddffa301
  | 6, 14 => 0xfff239c3ffe602bdff240698ff0d80a2fe3b24a9fe19f9bbfdf4a2a0fde39c2cfd947314fd55e373fd3b5006fcf4bdbcfcc34916fcb4516bfc1db866fc042047fc02cecffb964055fae858c0fada2390fa861961f9a8b337f97145d3f90229eef85db49af854d9caf7d1fe50f6aae868f69881caf5ec7cddf5dedc51f58e3b9cf56a71faf5453e0df524d58ef524d273f4fe54a8f4f9d3c3f4bea8a3f478fda7f471c12df46bfac5f46a9031f2f0027ef2b71531f2637c39f23f7728f1f6ca82f19fe27df17e3a7cf1750596f146211ff126dde3
  | 7, 0 => 0x634e9640630021d0613f48205e72f7305d9b31a05d62b2705c6c8a205b8ad5a05b2eac505ab6a7705a82a2b0584bedf0573298d056af0ba0567fa510560aa7205555b1f0544cdf605406a460533590b04d417550494925f046f3483043d33b903f28e3f03e863b503ddb4b703d42f3f03ad58cf03a822f403a7a7ad0371beab035dd96e0335143e0331cac6032a86ae03145e7d02fdb79c02f5fddb02e65fec02d3625402aba4e80285f2df0263fddc0229321f01fde65c01e806dd01dfe0b301be086c01b60d1501b3c5c50183aeef017d5a38015f40100143b54c01387c5e0118105d010155d700d64fc300a8eff10095b9cd006a567d0025265100053ce1
  | 7, 1 => 0xbfacb4f0bd00f4f0bb4968f0bab8a350ba8a9e60b9e8c080b24a2690b2284d00b0d46330ae4e73e0a9cd3050a8ec6ec0a6420920a61674a0a5db90d0a5222730a3643350a2d480b0a17f4570a0f27a80a01adfb09ff5a9a09e350fe09d41c9d09ca1cde09bde8e109915552098a34cd09691cef08cb9ce108c0717608a59c0c089aa0f80895d5190883b66b087d4564086df8bb08485be908359101082b9e3d0812e9d207f8a01807ece02907e435f007b7fb5607b67af807a0920907983db6078c515207850d320750f5920749dc2007493bb1073f35800735b00806e0c14b06dd0edc06b09f6f06a947f106a471e5069e04390694c2350672c3e806444d74
  | 7, 2 => 0x110fc78210f945ef10f31c5810c9a57610c3b4c610b47c75109959ad10873aff107f4f4a106e2b611056c74b104dd56b1045aef010391595101cf3100fed81c60fdb63180fcc143d0fb89c5c0fa701a80fa21c940f9f8c4e0f8d3dae0f7d0cdf0f747f2a0f713d840f52f7e70f44efe30f4449ac0f39231c0ef2837c0ee9a55c0ed51c0e0e68f5ce0e68bc0a0e61175a0e5684bd0e4468b30e41de8b0e3d05400e1170b10dfa82c30dde4b6f0db9ad4e0daeef0b0d6a41550d2f75e70d0b1a7e0d0317240cbf98d00cbb9b490c98ae110c95bf850c9328990c7d955a0c76b2fc0c7515ce0c5be1980c4feadd0c4d96010c3025590c2d1daa0c1f09b30c11c00d
  | 7, 3 => 0x15cd944a15cc3d4a15b8d2ee159b56a6159b4cde1599514b15930133158342ca15522f70154ef3781515e26114c1c47914b7c4bd149a4ea1147387c8146907d91462c72b145be6f11425a5261405c61e13ec0a3313b4922613ac2e7a138eec7e138401fd1383ce79138177d51357233a1345c7c513436006133bd655131fe96f131b18441300569312f5bc5712e4a74a12dd98a112ca668112b6212112a9da9f126f0f311264f2e012492a311231c29f122fef111227f09d1221b459121f887d11f47fb211e2234011b565ba11a6867c119a20571194d57e118defe2115b2e1711595aa81157991f1149f222113fcc38113c00b611319c93112ec5f5112b6c90
  | 7, 4 => 0x1ae2adb71adb9ef91aaecfe71a7cb64b1a77961c1a3f93451a181d6d1a0397ba19f1274919ed676819d6e25419d3606619bfab7f196c97d4196926bf1968ee0f19689e5719653e7019570811194d07b419324a89191c8807190748be18f4153718da7e6718b26e22188672a2187627b3186b8f5c184e84e31840553e183e4131182077a4181b6ec817f4260017e0543f17bee38a17bc20f017a485a017919cb6178afd721783d36c17803e9d17749fbd176707ad1747ce401710490916f738fb16c4ecbb16b5a5a316b0e23816a0d74d169bf659168319a41682538b167ebc1d167b9a00166e5f3f1658ec561635ced616202697161ad83316093ec015e3d4b9
  | 7, 5 => 0x208cb32420814bc4206d00e3205608c22051b98a204cfb9c202b40b22016bee32011cf642008213a1ff8840e1fd17d591fcef5c61fce16b31fc1b3651facd7a31fa9b9161fa3ca1c1f9f06651f90ec081f865e5b1f8166861f7674491f72fc451ec8714f1eb906901eb5d7591e85d81f1e82e74f1e6e6ef41e56cbc31e1c99681e1b2e8b1e0c97d61df5c4f81df565bf1dda00381dc7c5df1dc60bec1dbf2e791da5f1851da3b7e81d7550671d3526381d2540f71d1011b41cd136001cbc6c011cb356241ca711891ca1fc5c1c92106b1c1695531b9b06e31b96e8611b8240731b77905d1b7568201b5aa7ce1b23c71b1b0cee2b1afbbe891af0de741ae77739
  | 7, 6 => 0x27a4a8492794709c276e21f72737a5c42726a273270999bf26ef37a826e898b526d06c10264b5eef26144d3625c7bf3b25c0e50e25ae787025ac9a2d257d279f256a2da72525ce5d24cde72424c4815c24bff09524bc32c924a4de9024946f0f245dbecd244f7a0a242a74e02422aaa3241418ae2405f5cc23efb98523b38e3c23a12dde2343ced92308cf9f22f2103122eebb1f22cf3d0a22b12ef022b0f35f22804cc52267088322488b2122272e9b21e938f621e1002321d6d25821883b5721701c6821677a51214d3e8521451415212e8f01212934402118d8ca2112506520fb4f1320edd6ff20d3d93220c4448120c1d9bd20b6d82820b45b6820a37ff7
  | 7, 7 => 0x2c9c3fd02c724fad2c60eef42c13df762bfc8b3d2bf8c3742bf8bc112bc312f32bb7e6892b77caf02b5e9cb32b411ce62b351a482b3290202b2a190d2b18b8892b0c54332b08aee72b0758852aff1c0f2afbe5a92ae9294e2ae868082ae3339f2ada82fe2ad2ef212ad101ba2ac5b9242ac377a92aafe6892aa950482a71ab6e2a660cc12a607c4c2a5f79ad2a5af2ea2a20277c2a0d806e29ecb9ad29beb530297cc0d429579ec7293c0fd5292d555f292cb8d4290c4662290449ee28f2496d28f04e5128e07b2128d0b9a828c3c87b28b7dffc289b7f93289b697328992b9b2898a3ce2880e0ed28708577285eafc82846f408284583ac27e45fd127dd881c
  | 7, 8 => 0x31b7265a316e3c873157e380315708a1314ce6a13146060b311656bb3107d3ae30fab30230f9ec0330f1220030d6f4ba30c97941309c69a130986860308ead5a307c57413071a999306461c7302a880b3023b7ec2ff39f242ff00c9c2fd90f922fcef3112fcb51632fb65c752fb4080e2fada2282fa0d4092f9ebac62f775b232f4cd03b2f3d7c162f33f4072f2664432f19d9812ee11b4d2ea07b222e8f2f9e2e43e3382e2cb24b2e1f778a2e1add622e19b6e22e11824d2dfd8d012df7aa6c2dd5e4112dba570b2db8ca292d9502332d7eac952d4becc22d1928f62d0b08af2cff9cf32cfda1512ce31b062cc6b4a22cbfb75d2cbb319d2ca651be2ca5acfa
  | 7, 9 => 0x375224b5374b4bd137460a90374100aa37223166371be0213715fedf369528c336936f68368f5df83666efa4365b88e6363a4c4c3622fc1e35db239335d968a535d7765e35ccf2f835c4726635aeb39835ac22d835a4da96358f846f35895b043585d37535823129357724373569440b3564cd08353ffe89353dab28352d90be350939373502d30834f20efe34d6594234d1c21a34d0c55034cfa5e034c730bd34824e4b347d15603465f32b346473883462b55c343baa9e3434cfff33c0d8fd33b89ba1338b1457337026a633513a603344a17a333fecef3326806b331102a832c69f3432c2068732ac8e8132a1551e329dd2933298c993324aead13228ae67
  | 7, 10 => 0x3d6b71c53d5db2783d4d12c53d35d18c3d32d0403d249fa53d1f58a03d1bc8603ceaa2313cc208833ca51e343ca233863c9e943e3c97ab363c7eb0e93c7bdb083c771e663c6977bf3c5fea2a3c54033b3c3c2a323c08061b3c05e1c63bfbc27a3bd4c20d3ba453603b9b22303b62a3043b22fa393b1437703b0bddbf3b02a7df3aca73853ac456db3ac40a993ac378663aaf31163a9deb413a9cdd1a3a8e31643a724be13a46f6ad3a4153e53a2e61823a1fbb533a046aa139bb472c39b2b87239ad638a39956045397b55ce39639f4c394b9ea73946c7173923edbb3893beba388ed174387cf5323872f208384956683811164c3805db10376a4f69375c328c
  | 7, 11 => 0x43bdd24743a70ae543a4a4f943a00a7f43536f27435368dd434d0023433fa33f43327a6c43174d544310269142fd434042f9159c42e8b0b942b870d042a9b9ef429786a64258c7cf4222f01b41eec1fc41e0677f41be98b94197cdb1417ae7e74173da3e4171117d41588a444111d70e410ec54a40ffb32940d524be40b7d67f40b04b7940a1669c4090bf7440677ecd400633023fcfecc43fc6f07c3faa646c3f9fabee3f68c2f93f6527fd3f4403eb3f36e8fe3f25e83c3ef2c9303eadf8b13e66eb7f3e51fe3b3e41d5433e4085f23e398b1a3e2a98cc3e256bce3e098a5f3df6acf93de6cc3b3dccbcab3dc8296e3dc733513da22b0c3d927cff3d71fd59
  | 7, 12 => 0x4a4cbebc4a1b18154a07ce474a04c69849cc1a8349b6faac499b5245498aeb90496f5b49495faea74909972048ef7a5e48ae4b26488041ea4860e5784860daab485e935b4851f9d2483a13a94833548e47ef597b47dc3ca447c2ddf347b9f592479295b9478a6e5d47869c2c47730c86473bc88d473a6d9246da15bd46d9577146cfadf846b17d45468e95ab466217a9465ec409463a0f17462f5cf34625c7c74621c4694605a55e45f4fb8345bd00e645a498084591ff1b4561370c4559b20f45256a4c451733524516de6e4514c0b4450d58f644d5ebfc44b0b53e448b584244333198442c5ec64421a80f441fad5c43ff470e43e851e243d387b543cb05f9
  | 7, 13 => 0x4e4076434e393e2c4e31041e4e2ff7f04e2e2ce84e2926384e10be834deb64974dd1aac44dc49b684dae62e54dab360f4daa25224d7df7ce4d7c1ea04d6d7cb44d5b6d054d5415874d1a63024d194e6b4d10dd8a4d0e53624d054ea84cfebf194cefaf374cd1a6274cc68be54cba213e4cacc4fc4ca53e9f4ca1d2c24ca0b7c64c8b8f134c87034d4c6e8b1b4c6505a34c3ce0ae4c36b62c4c2e2dab4bfbeabe4be543dd4bb6a0f34b9c124d4b8ade454b8302974b72ec144b6d7f204b634be14b59e9114b50da444b4ef6a84b4480574b3060ba4b2460544afcfe734ae809a44ae58e0c4ac781234a9c663a4a97a0934a974fec4a7fa04d4a50c2494a4cd7ba
  | 7, 14 => 0x5385da5853857156537f76e65359b3fb534c3a7b533d603a5337e083532862f0530f7a3a530dd69552ceeebc52bf5a8352b2351452ad15fe52996d67528cf08452859c2a5271f78f5270ec6c526f455b525ccee85227159e522087b852084b2c5205fd8a5203579151e1ba9751cea8ce51a46b69515f7af4515c73455155653250fcb6f250f4e59f50edc22b50d632f750d022c950c1a5e050b9f53e50a2e52b509f8ca3508bf315506f73195047705c5040d64c5037a9b250350d145013ea855011dd4950039fe04fe884164fbcef414f961a4d4f74e8544f2308104f1775264f0945814eea42664ed591294ebdb7684eabf50f4ea2fe414e5a8cf94e42b01a
  | 7, 15 => 0x583ded8158224c15581d1f79580cf40058039e4a57db40a857c4634857c41e7d5789f01b574a3c075743c5bf57323b6f57213a145718f8f7570cca1556f73cc156f51c3656f3747f56ed834756a3343e569ced415697767c5675d74f566f21d35660f22e565e118d563813515618d38c5601c83755fdc57d55fc2fa755f8209255ef1d6655eaa36555e7a0d655e2aca655d9162255ca845455c1015155b239a65593c9de5587a49d5582580355784b9c557784d655686b30553eb09b5529dc495522f610550243ad54d626f654b9eeba548cc5b55478803b54617bf954566bc65431b23f542a9fec5426b2c6540471a953ed427d53eb8e5953e26351539fb7ea
  | 7, 16 => 0x5d7f3b025d4fcd3f5d4a536c5d1815015d0c7e285d017f515ceb768b5ccfb9fc5cc5a5c95cc1f21a5cb8336e5c965d485c8c99095c8704475c7c04cf5c46243c5c4617e25c2c90b25c1704e55be7e2d45bd9c77f5bd02ce85bcd8fcd5b996a2d5b791fcb5b6d297d5b4c7f215b26af105aef23a75aedd26d5aca5d735ab8a9c85a9fbe915a9cf1fb5a910ab55a757c235a64b4d15a63a30b5a55be6c5a4eb54a5a4191ed5a3cffa55a24f22f5a06035559f11a1459e37c0159db1ce459d2e09259c9a43c59c808ea59bf3e1359b0e45a59adaf26599d706c597ec24b5943b16558fc5c9c58c2ef5958bd7e3858a0143c58994d4558871ddb5874c9ef5842b2e6
  | 7, 17 => 0x62b2a5c4628562b1627e5bbd627d29de62796e4d624c177262415fa362387e78623567bb622d0e096210567561eea8e661cdae8661c7627361a590746178d6cc616dfee3615f64c061597ca76127374e60d6c19560cfe67b60a3fb55608a602b6088d7de605c2bfe603fd012601d50b96013f4556006ceba5ffed7895ff8b2ac5ff7d54a5ff33d3e5fef18d95fdec53c5fcd3a315fae7b465faaa4325f83829a5f6459b65f4dc09b5f4c913f5f3975ba5f32ed555f165cf25f0fe0325f0adf985f084a655ef22cfa5ee0352e5ebaaa545eb355125ea1e8b45e6d15f35e4e7aea5e214a9c5dfc82eb5df298bb5dee6b6b5de391b65ddfad865da62f275d995c53
  | 7, 18 => 0x679a9a756793ee46677b653867767087676ca7536767de4a675684366742a7d36739e711672e59816724e6de6722c0136722ad0067103ec5670627f3670425a966f41fba66e529be66c18c7966bc066366b45c4f66ad982d668c7880668c08886678e4496673126166704cbc66531f0b6625159d66165adf65f1537665ed81a465d9faca65819eda6575a416656cb210655c4e5a655258d664ef0a7e64ee663164b7656c6457a1db6452eb0d64499c766438425e6435b11a6412729763e43a6763d45e7463d1e19963b72ebb639dc48f63965c28639387b86376351f63668026635f225d633cbe4b632a33a46324045f6306cec262d8cb5d62bc2e5c62b4f35b
  | 7, 19 => 0x6c4d15d86c24c4ee6c2278c76c0ecbaf6bcf10026bb6c94b6bb33d436bab9a0f6ba8875c6b9ca6a46b9b9cb66b8b66496b78b4ba6b6b65bc6b64aee76b5844706b3017626ad963c86ac5e7666ac4e77d6abaf32d6aa9d6126aa680f36a981a826a876f156a5e2e496a4947f26a41b0736a38ec4f6a161b4269cae70769b46fdc69904ec9698f8f77698d14686986998d697e6e45697d941d697c5b60697828dc6977216c69520be169506ea2691f0f206913f7be68e92c4468e6746468e057d568d0837968c3f13e68bee2ec68badc8d68a3fc9b689eda7668832f496853fd76684c91f468295b136821e50d67f8c41b67e36ec267e0848b67d0bec567c3a345
  | 7, 20 => 0x71cfa26f71c5b78b7162bd45715adeae70f3945670e8ab9670e73c2470e3dc6970cbec1270be612170b84e047084376f70767187707653cd704a6590703804827012893a70025fa86fef05cc6fc727d96fc2e55f6fb2fb396f93c2616f6d0f5f6f67bb426f3ca2316f2eb18f6f1f7e7a6f1b4ff26eec8df16edf7c9c6edb83966ecf3bf56eb6d5ab6e9604b16e94266e6e9007ec6e83e6036e7696f56e73d1506e6656486e2ca2d66e1a826b6e0c2cba6e09f0ed6dff1bfb6df1abd96de2735a6dcabf0e6dc7f9696dbdca856da3d86c6da035b16d72199c6d71deff6cfba4ef6cf10f6b6cee2f236cd1684b6cc879026c894d266c873f416c6b07056c62595d
  | 7, 21 => 0x77af7d4477540ede77496a09771e700576fe0e0e76e3013076d0c1e376bbf7e376a6eed276883f0f76865e3c76819728766a83c47669dadc763a672e763729497623de9a761777c4760b27767603a2dd75f5621175f001ec75ebd31b75e8794b75c905bf75c58e5675be02f57590c5d1757b5f077579e84875619d9a7537454074fb6bb774e4177e74cc570674c6a80d749470847480d24774730a6574653a04743129e87412504373f750a373d1733373c4e75773b11193739f2b39739d6ef2738b1b167375849d7366785c735b371573536d5d734d34767348088d7333c13d7328641772ba3b1172a6417172a389a77293407a724e750b71ebea7c71d3a028
  | 7, 22 => 0x7ede64a67ed849657e9642097e761cb27e6b005c7e62c7897e5eb0787e4c27237e37c5be7e2ed4767e151cff7e0700227debcb257dc7732a7daf3cfa7da26fd37d4a419d7d2dc3587cf70da37ca027e27c9f7e7c7c85f1297c3f68397bd6da417bab75987b9edc3f7b9c82b77b8055d47b7c8fb07b7a00787b75fa407b5f89e47b594b057b3657e27b3164647b103aa87b08be407acca4a27a5716df7a372d2179fd2fbd79fc07f679ef6f1079ded46579d53504797ec6d1797b37ee796200be796125a8795752d27943972978ebe05e78d0df7878ba69f2789de8b6789d0a5678823c8a7881ab04784058437806e96477f91bf477dbe41c77ce007a77c708b5
  | 7, 23 => 0x85940efa857f377785437c808521cc8f85199a228515b8cd84ffc7a184cdc56e84c8f40284bc4e4e84b1beab84a52c1984582d55843a120c84366cf7841371a883facee083dd9dd68394a9d48392ebcb8369a809833e3f82833c7e948315c732830322458302b3d682f688ec82ce889f82686d6e824705c4823fe56f823c15fd8236f38f82320d4c8200dc4781a2966481957b35816d22cc8168cc8a814c09da8119fa02810ac0a18103242c80e5759f80e3c6c680de33ee80c510098077f719805199b480438d0b8032d812803070bd7ffd68267fda735e7fd996ed7f8e9d3a7f7cb5047f5b88137f2d59fd7f2ae24b7f21f4997f1dbf9e7f18940b7eef988d
  | 7, 24 => 0x8bbc70aa8ba664528b8e19a48b82defd8b792e568b5cebb78b55b5f88b3b80918b37c86b8b37033a8b2d69678b226ac38b04dcb88aec56818ac3852f8ac154b68abc62618aa94f158a5552178a2fc0b88a22a43e89dea0d689d7460b89c21aea89bf6807899d86de8998ffc9898c341e89772619896dabdf894e9e1a89463607891c294589148cd388ed27e288ddb23a88d6051288c3bb4f888fa7518869664f8844fe928838fbc38833f551882cd8b4881a721687d4a50f87cae1a587b6b26e87881d6a878389bf87693cd58738119c87276c6e870c485c86c32c0786453eb9864345b386412037862eae4f861a8582861a5c81860c2be685cf5b4385a3bc0f
  | 7, 25 => 0x915ee210915e5498912fa404911fadd991109a5190bfb44290a4b5609094369190743dc59073d5f2906c0573900d98038fe691558fb464b68fa4fb548fa1464a8f95f2698f8f0fa98f7bf8f38f6f7fe28f55f01c8f295bc48f0e5f1b8f088a868eff01518ee6b5b58ed6728c8ed1d8468ecc8e8d8ec56b198ec351418eaf7f208eaa8e168e902fad8e46ca478e4637628e29d7d78e1bc87c8e0cb6028de90bc18dc02d048d9ceb668d9af2608d95fca58d8425078d7aed198d0a84aa8ce4dcad8cd297818ccad26d8cbb13f68cb5433f8c9fdcc18c8d50fe8c89107e8c839dfd8c3afb688c39f18b8c13567c8c120b358c096b588bf682a68bd6858c8bc200e8
  | 7, 26 => 0x958c346b9575de8b956462af9556175c9553881e95522fc3954d6df6954c1bfa952591739517d9b194e19c7794b701b2949a1183949410e39492ddb294872291947cc7b29475b1e3946f2436946f1f6a9466b5f3945c2a61945c20c6941fa722941f7fc4941f45fe9418d2ec9413414f93db4aaa93d56e6b93c41c019398aa3f935a14d493593a8c934ff48a934f2dc493384e8a933784ad932e3239932b18c39323bdfe92fb6e8992da8baa92bb609592ad62a592646ea3923d794b923924e7923619c0922628d2921230cb920b51979200fbc291f0135a91ecb7d991d7069f91d39d7891cac90e91c3374791c152a491b813ea91b5b16291aa7544917a50eb
  | 7, 27 => 0x9ab8455a9aa7a1379aa6da719a9d4eb79a8bf7aa9a8bb5449a759f419a67f3379a5e5fd59a557ea49a4707359a43ff869a1e8be49a1dcd2a9a1dc3629a05b94e99c997e499bc1b5099ba47d099a4bb029990d194998dc66d9972845b996dd3cc995421089944d26b9937be1a991ae3f4990fc097990e95b299016ebb98c6cc9598b61d5698a20661986e80b7980de03f980dc99297fd6b5a97e859e297d96b0b97d4ee8097c9d3fe97b2375997aa230d97941ecf9781008d977cddc1972c51239724c77e9709d55196fce5c696d0132196ac7d51967edfc8964c72dd96305e1096243b3a961d17c69619386495ff77d895d6492b95c7433b95c62ad995c3b198
  | 7, 28 => 0x9f8844ec9f7f2c7f9f7bf9f09f67cab99f5e252e9f56ae149f487e6f9f31eb719f2debc79f0c24059ed626a69e9987a39e8fb9389e7211cb9e7167139e6f30de9e60f45a9e5912e49e4ff7719e33d4ec9df4f9a79debb0569deb9d439dd249f19dcf7e389daa7bcd9da41f8a9d78660b9d3f16bb9d185a189cee05e09cebfdea9ce83a339ce503cd9cd5fbe69caed7489ca6bdbc9ca1e3d89c72a3fe9c6d66999c44bee19c3461a49c14133a9c13384c9c0945a09c0635639bf696969be2b91f9bd8f2ff9bd4a9df9bc6cc179bb756749ba8ca2e9b65def89b52b2589b2d1b189b2a611f9b1514779b0e75849b0132a19af3a5179af056ec9ad1805c9ac3c88d
  | 7, 29 => 0xa3f6f2dea3ecffaaa3db5ae4a3cf5282a3bd8ff3a3a86329a3a3d1d9a3a12717a39c6b8ea398ac2ea35de210a333f748a32d150fa30f0321a304b735a2b50c6da2a0d34ba28fc8d4a26fa34ca26b8c33a2664e8ca258df4ea22151bea21667e8a2066a62a1f4fb64a1f4e361a1e53f60a1c22db6a1bcf586a1b60c82a19ac5dda18ed7a9a17579d7a1607947a14a8c27a1146739a10a5eb9a104f34fa101dc92a0f982e0a0e18795a0cfbfc5a0b0d0eba0a58af5a09c7f18a093d74aa091e7eea07a6a93a072054ba06a0ba9a05bb1f0a0591b68a0573ceca04acc1ea028cb9ca01e7942a0195ee59ff9b30e9ff7dea49ff515579fc62d649fc06a3d9fab95ca
  | 7, 30 => 0xa8f6e508a8ed4db6a8e68456a8e0c061a8d0e661a8cc5a0fa8a83ea4a89c906ba87f486ea86f31f2a862bd1da859893fa8255610a81ce379a7eb83f7a7df1306a7db6d6fa7c13258a7bcea0ea7ba6418a79c234da778c454a7764cf0a7710b92a76cd643a76b4f4da76199bca73369e3a72b3a68a71f544ba715035ca7070867a6ea9da8a6bf7766a6b0199ca6964205a6768364a6375980a61de4fea5f66f26a5f1ecc4a5ef34eaa5ef21d7a5d302cca5cc6a95a5ab549fa59a240ca58b8199a57de989a57dc04fa56864e6a5669223a54ca654a54714f0a5435d03a54349f0a53f8738a5272ae5a4f94880a4d4300ea4b7b929a49b4e8ba4900469a4234630
  | 7, 31 => 0xaf331a1caedd696eaecf8e82aec6af58ae7a07f8ae49084eae43e66cae08364cadf95653adf473f8add89541adce3011adbb5be8ad8a2a40ad5c62cbad4fb26fad3be70cad2af85cad09eef0acfdeca1acf6fa26acf4fbe3acebc603acb85d9eacb391a9acac968aac9733e5ac8550d0ac7da328ac637f17ac302bf3ac203c81ac08d977ac08012babf9e0bdab9bd696ab94a992ab7f6013ab65e7feab5fb83fab49c28aab17e77baaf7e2b6aaf36980aab955c8aa8ba3f5aa6baa8baa6547cdaa61b361aa4f8b80a9d49067a9c34916a9c2e99ca9b19c58a9925c3da98ae791a987160ea9801ee4a9744f92a96f6c7fa9536d8da931235fa927f774a917ebcd
  | 7, 32 => 0xb4603763b448d8a7b4265a72b41f3c63b408f737b40748eeb3fa7eaeb3e3cae7b3d6fdccb3c24a54b3aebd22b3837fb6b36c0fb2b3686ebfb34d471eb341a868b338ef9db3129c5ab30d13e0b2faf532b2ed23ebb2aa8f41b2a16f37b299699db28cc84eb275c1e6b274a0a9b2466a4cb23ccd8fb22e5d43b2069b61b1edf978b1e9f931b1e34f28b1b80fbab177d426b176d427b165918ab1479a75b1200722b0ec7e09b0e3b6cab0e12fb9b0cd4dcbb0cbfc3fb0c810ccb0bd8805b09a7092b086c2b3b075b182b05b9922b044ba39b03e1077b03b1c5fb0316723affbd78daff43d18afedb434afdef203afbef88aafb5dacfafa392a4af949ca3af7e5c2d
  | 7, 33 => 0xb9a82248b985498cb97a58bbb96f2564b96455b7b9631774b950f8c6b941a5deb93a9098b9260ff3b9244151b9238bb6b91f90c3b8fa157bb8ce80d4b881a6f5b877b3cfb82ebfcdb8110090b80431b8b7da88b1b7d3b0e4b7a8f6efb79ae05fb791368db749d50ab7401fceb73c8f19b73161e9b70f3d79b70e3c8bb6e02c80b6cf96beb6c4937ab6b24b4fb6af85aab678acd2b66db2f5b63e8ff7b6187b80b5df9bc7b5dd57e7b5c668b8b5ba85f3b5a97b27b59aa07cb5902909b58c339ab58b1f69b581834bb57ac8adb5737f40b558942eb54a1540b533f09fb52bb7ccb525c7a4b5216170b506dc05b4de6d1fb4c9c506b492032db4660b32b464b532
  | 7, 34 => 0xbe9147e6be6189abbdfcbc5bbdf45e8dbde508e2bdce6201bdcd0c10bdbed188bdb59ca2bda2ea98bd7d1a02bd5c6ceabd569d44bd55ac4fbd197d31bd16353ebcf98975bcf03cf9bce8c5d2bcdb163abcd904bbbc8cd216bc8b9d4cbc885194bc878051bc836479bc7fb918bc7466b5bc4e049dbc3b9256bc1d1430bbecc5edbbbb2494bb9f5d81bb9554cdbb806acdbb6bf353bb5318c6bb49c479bb3f33fabb35131dbb151e4fbb0e1738bb067030bae2b179badf96d8bac01b6cba9c640eba9440aaba5539c2ba5115b5ba506113ba47a138ba35e8acba1e0669ba1bcc8bba09adddba095e50b9f8020cb9f6f76eb9dd9279b9d56a55b9cec865b9ca7d3a
  | 7, 35 => 0xc447e9a6c43bc065c4246595c3f04a81c3e22da4c39b87c4c3827a75c35a0575c344729ac3101f35c2f087e7c2bf3383c2a56e5cc23da4f7c22fd643c22b236ac2189e05c1ea7837c1cbd369c1b1df49c1a1f633c186b0a2c16eae9ec14d8895c12a8239c124aa0ac11499b9c10593c9c0e82d6ac0c3705dc0b58cbbc0ab273dc0aa5d7fc0a7fd53c091d8acc08bbe84c08ae272c08a7c9fc088584ac074ac67c062bd7dc0324461c0178e5dbfc580dcbfb3622ebfb0bb14bfad74c4bf8928b0bf866c7abf851e63bf6dea7dbf653cc4bf2b5d91bf1361a9bef99761bef59e9abeef2f27beeea0dbbee9f73abedc5df5bed1f422becb0aa5bea58f36be937088
  | 7, 36 => 0xcabc859bcaac0d7dca809efaca6a6ab8ca4c8fcfca243338ca17292dc9fd1b09c9f8ee7ac9d34933c9c45eccc9c03996c98782f0c9795635c976101fc966dd57c92b194cc928a34fc8f8b2c0c8e5c16bc8d75f67c8c9026fc8b2c17ac88bdcdec87d6749c87c4895c8439af0c81b12f1c8144c74c8122111c8084020c7e004f7c7b9162ac7b58e37c79e44c6c77e7691c76f3b0ac75da8f3c722d832c71fc81ac708d5a6c6efaa1ec6da6003c6d9a3e1c686c8f2c677c7a3c673f56fc66c1ee5c64c00a3c61fa59ec5a1bf72c53b428bc532c1fdc50fba8ac4f17c22c4e571b1c4dd1aacc4c8c1fac4c8bfc2c492aefdc4828b8bc46d232dc46975e9c45b15b3
  | 7, 37 => 0xd130e37ad11c0b79d11415f4d10ff778d0d31777d0b92cb0d07fa50ed06fa9abd000bef7cfffa44ecffd51e2cfd785f5cfd29977cf7ec82acf337190cf0c9d9dcee27a34ce8368cace7c6083ce75af3bce6b659dce43ae61ce317d5acdd100f8cdc8ba32cd6d5593cd66b897cd4d4423cd43454dcd4016e2cd359d45cd20b155cd18a10acd083060ccfb2baecce6e03ecce0ba88ccd85111ccc52a17ccbd92f6cc86101fcc7a28d9cc67d89bcc676737cc5e9a47cc4e89a5cc42fc48cc32d0cfcc32a41fcc2a050dcbde152dcbda3838cbbcb7cecbb2c260cb9f0c58cb4bff35cb3a78bdcb349801cb000b6dcaea07e8cadcbb49cac74dd0cac05273cabe2c2b
  | 7, 38 => 0xd558a97bd5484081d5340983d51d6919d5081364d4f194c2d4f0f799d4e7b833d4e60e6fd4dfb9a3d4be6544d4a7688bd4a3bcb0d466f399d45a651bd43b08a9d430d163d4191a0dd41890d1d40d77bfd40806fed3fcff7dd3eac63ed3d3e2c2d3bf8548d3a8e0f7d39eec29d388e184d37116a4d35f5289d35d4250d3571d07d3491c82d342b7c3d338bdb8d336892ed2e4209ed2d954e0d2d4b27bd2d200f6d2c00a2fd2b6b026d28e4c17d281ea23d271ba71d24558f5d242f8e3d23889ebd2267988d21d77dcd2143248d205b6aad1f4f67fd1e29601d1d4b423d1cf1eb4d1cce4d6d1c7e360d1bac628d1ba769bd17fd6a4d17bdfe5d1793065d16ca0be
  | 7, 39 => 0xdae3d806dad4760ddacbece6dabcacbbda868036da6a175ada50817dda4f6143da067d68d9e0ee8ed9c9b650d9c9671ed9c3afa4d9b44a16d99d2432d984ba31d982c8fbd97ec532d96bf2c9d95b6233d94644ced93d87e6d91c549ed8f56457d8ed43cdd8eb00bbd8d69c0bd8c87aced8bf10e2d8b7b395d89cdb9ad896b651d8889027d867a425d82ac424d825c4b2d80e38fad80abb2ad7f5eb5cd7db0a89d7d25a00d7ad4458d7806269d75e8d0fd72f32a2d71e836ad719f753d7154d41d71460e3d6f1bbdfd6d828a2d6a4d1c7d669bb3cd64732f5d6422a3bd631ba0ed61a4d78d5fe0fffd5d51448d5a576d8d59b5b0ed5897524d57f7a4cd57d5114
  | 7, 40 => 0xe0953493e08a5211e07f22d5e07d4492e0783363e0500651e04c5b18e010dfbae00d90b2dffcb866dffb16f0dfec8c63dfb96348df99d6a4df7eb290df6ad04adf38302cdf382235df0bc77bdf04a407def54073deecb9e5dee4c313de997db4de50ece8de4beef0de49688cde41b497ddff65f2ddf1f4bcdd9fe76fdd82a33bdd73ba28dd5c2e0fdd2f8863dd2cc0f5dd2b9c24dd2587bbdd193586dced4dafdcc2d6ebdcb05628dcae8f9bdc990143dc8e32f7dc79da45dc56f92cdc46d9ccdc20ac21dc15be7adc14de50dc0b8b92dc0a71e8dbff3966dbebde8cdbc217ebdba270bddb94eee6db61cf48db5fb3abdb4ac3addaf698d6daf1b18fdae88803
  | 7, 41 => 0xe6f18351e6e489dbe6d3c175e6d34826e6cd35a2e68fcee2e6711f6ae645392be6341ff9e626c786e5fd94e7e5b41e25e5996144e54f234de542f83be541dd61e53126b1e507ba77e4aea01ae4ae5858e48f5f95e42ad462e41a242ee3d7e32de3d77857e39e8679e38f2d78e38d9811e38d561ce37b7f5ae3764d97e3412cc1e31177c2e30df211e2dcb27ae2d32023e2d1c9bae2d0f16ee2c0314fe2ba2073e2b7708de2b50a36e2a82170e2a3a791e2785dd5e27552aee26d9beee24c8d19e2405f3ae2145968e2027035e200ad7de1f74cd8e1de2ce3e1c1c407e1938d46e173acfee14d27b3e1469ddee1410c7ae1389b3be12ddecce112bdb2e0e0bbd7
  | 7, 42 => 0xeb9304d6eb8f5511eb711ad1eb676dd0eb4ba032eb406b8feb2fc48eeb222eefeb0a72d0eb09237fead8cca8ead47602eacca4d1eab44034ea9e13d3ea9c66b5ea8d7843ea8b3a97ea8706daea843f78ea6a2fdcea698b8eea6043fdea5d0618ea51b237ea40e8c9ea33ef28ea297667ea289e1bea012874e9eb6b25e9e08265e9d791d3e9d0ea74e9cf9874e9c3c2e1e9a4ea40e9840b59e964c3aee9430aa7e940a7a9e93d90ece93b0ce9e9060583e8f7d7a6e8e13f4fe8d96715e8cf8ba4e8c7fbc5e8a202a5e892569fe854581de8542496e8538ae5e7f3217ae7d4f13fe7a7b2fee78ddb80e78bfd3de7751ba4e75621b1e73ba6c9e72b167be7253829
  | 7, 43 => 0xf153a027f1411580f1382f12f1195156f0f73096f0e4d49bf0e4bccef0d31038f0d29e20f0a4ef4bf0953d99f0799319f04df3e5f047ce9cf0273851efe7256befaeb364efa703a7ef9fdd47ef5ebb5def3e65bdef335fc1ef2e9b0fef2c4c96ef19bf5fef16e17cef015542eee3a9eaee985603ee9377c5ee91d2c2ee894606ee82c328ee343295ee33f0d4ee2af4d3ee12c54dee07950fee04b134edfa522cedf34286ed8d83bded7b3b92ed41d782ed3de999ed35b18eed2e695fed26731fed19e3bfecfead04ecf958ccecf6989eec9aa4e8ec83f7cfec7cce0aec4ae460ec20b13cec15bfe8ec01a134ebf68f62ebbb66bdeb9e1ad9eb9e1840eb9651bf
  | 7, 44 => 0xf65218f3f61f6178f61649e1f5dbf51af5c7d184f57ec026f56a71faf551fed9f5373f08f524d273f517e2e5f517993ef50e11a5f4fa1d32f4e5306af4d2e83ff4c9d0acf4a423e9f4a1f9dcf48e01d5f48d5e3bf488d54ef4782ca3f469dc77f460b5d7f44e454bf43f2e9ef42bd9dcf42435d0f4081177f4037e44f3e6b4a2f3aae1f6f3a1f4fef396896af3785de9f3738a1ef3733036f36d6c95f36b879ff367d1f7f31eb901f3031826f302aca4f2eab183f2d7cacef2c6f385f2c10465f276b0dbf24e026ef224517ef21bf636f21b1b9ef20ac88ff205c88bf1e2e744f1dbec25f1d1c126f1ce1097f1b84c83f195bf85f1784439f165d328f153f5cf
  | 7, 45 => 0xfc054af5fc02cecffbeba59dfbbcb1d0fba60aeffba57992fb9c1d90fb8d1e6afb88fb78fb62f4eefb3e6e67fb2e4632fb138c2ffb10d8c8faf9a1abfabf7ea4fa76d852fa6e7032fa5d4e62fa56b6befa546e3bfa2bdd19fa25ad8bf9f2d9eef9e3bd33f9b38880f9a8b337f9a363a4f983ac7ef9554771f9552142f91c22e6f90e8f31f90dde8cf8ffd0fff8dbc959f874971ff870fe03f85feedbf85b0967f83c697bf82e5cddf82a4acdf82530ccf821a1bdf81aa65df816a19ff8037aa5f7f54a0af7c8bf38f7a84e94f768559bf75095bbf74a131cf720e0b3f6fb34a4f6e1cd84f6b7dd83f6b5bc52f6a56c72f68e4a3df6886c10f67ab570f65e2a99
  | 7, 46 => 0xffd2bb21ffc4e429ffb3f673ff86098aff794e6aff7887b0ff640b3dff4fa7ceff4da10aff4a5af6ff46578cff3d1588ff27bc33ff123350ff0402b5fee6a5c8fedd3cb7fed227d0fea4321afe82066dfe7e7e7afe770e46fe559d87fe52e151fe24198cfdeaed64fde47742fdb3f8dffda9c5a0fd9d02e8fd64ca16fd3ce5b2fd08a37afd03f230fcfb7006fccdb787fcbd4b15fcb0afc1fc7614e9fc59b45ffc2978a8
  | 8, 0 => 0x167506e1159b56a6155b070714c25be7147ef837147be17a14445611141f8fdd140ddc32133606d912b53745128177ed126f593f126ac74e11c9fc59117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d10af5719108a8de80feca8e60f970d4b0f1c517e0f1633bb0edcd7070ecd7e060eccb7400de1f81f0db6ae630db3a33c0d40c0c30d359d660d2e3d660cc838990c041eab0b203b970b15b6280a9f6c030a4a18090a42f495098a3f7e093db6800907828d0801277907852a5a075d3abb07540f080700687906d33f740626d8910499b2c10426a54103e5727603a5f4b303343bea020fff7e019bcd0d0132a60a011dc737009cec3f002f4827
  | 8, 1 => 0x2cf45da32cbbaac62c9d909e2c33b3742b7a0cc62b384c952a9cb8fe2a5066c52a339e2929ac83962990644b292c0d97280c081527a4a97827928aca26c74c062563fe192547379b24f1d90e24ba3ed6241a19e72358f6eb2238b79e2205790021f40ce021d460ea21b4474221a9023c2136416c20bd10b42085ba6f201138cd1eb180c41d42c60e1d3ebfa81d0c61251c91f0b51c7f660e1c1160c61bd38e271b6588df1b54b30e1b36540e1ae554351ad3e37a1a52295d1a51558f19edd2a919b15e6819959b0d19728323196926bf194eea6e194d07b41917953718b98c20180f157b17c2485d17c028151742223f1734dff01703b38d169f5cd9167ebc1d
  | 8, 2 => 0x43a4cbbe438a0115434d744142de074341cd32dd41a234a6414c6349412582f0410be4d840b9cff8409e34a4408d4406400015073ff1a89f3fd89f2f3fd242ec3fc0243e3f643da43f521ef63e22f7d83dad5fbf3d9cd9ed3d32d0403ce7d84a3c79d3023bbd9fd83b9517d93b8c25f93b6b92a33a4a87f9392a1219387f886f386dc6753860df7e380b1a5e37fc88ca37a1d1e4376a4f6936aa157735db2393352b3a5934bca48e33e83ed833c0c90033ac494933833edf3354954533513a6032db8bcc32c96d1e327c9e7a3265f7993263f9b830b17a1b30a9414830797d6f3069bd2d2ff1212a2f21b87a2ee5f83b2ea7d59d2d7c3bfb2d6782ad2d2b64b7
  | 8, 3 => 0x563a36375619d07f560409b2555e780a5516b86d5514da2a54bb11625400b90d53ebb6ee53d9433553ad13b65325690852e2f8d752d41b945264f30152377d0751bfab7251529dc45123e01950ba5f8b50a840dd4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34def43ed4dcff4e94d476b1d4d2e4be94cae6cf64c8d80f44c8364a34c50a0f34c02950f4be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc54a0c99e049e5240849dfd61949c137dd4937a4af490e14d748e4421348639185482cc71147e5621747aec13b4749554c46d95771463a0f174541e848452bb7f644aae862440fed9243fdcee443cc419643cb072843a4ce57
  | 8, 4 => 0x6d42739e6d16df326ce0bd3b6cd46e566c96dad26c62464a6c50279c6bf2d3266bee9c076bd02c766b3d020a6a75398c6a314b076999900369904ec96977dba8690b0d3968f8c50e6874221a685bd80f67a3692b679e3ab86716b473664b1a33664a2e4d6640f86d6608c4136601c8f4655e0be1655be55d64f1090064ede01564d6e24c64bb1a68644d152063e033f763ce023662a89ff7621b7fc5620d6f8d619f6a4561318505611f665760c081b760965ffb6091d258604bbc7e60364b426014a9d05e4f53365e471a635c6c86d75bf8a09c5b8a9b545b7badac5b1760205ac80da45ab5abb159428c4e58bcfd2358652e3d57c46348567057c4563d6c9d
  | 8, 5 => 0x83b31a7d836cb1a6836a9b7e8319913682fc963681a2fbbd814773118128f3f38124f5e780d29a397fbb0c1d7f82a65d7f1e4fa97e2a903d7dd7bdf57db0481d7d57e2b57b4367897ac3e1087ac297f57ab727867a7938dc7a5bb7ea7a5ac6337a51c30479ff8fe979fc07f678d7caf178ba6f2e779b444e773a3b4c7723946b76e1ad9c76cf8eee76abcfae7673e45e7663a7c676518918764401fc76374ac775a337077584e273749a204b742c1b03740279ad73f742fa739f2b3973793d2472f58c2c7278be20724ff73c71cce63971801e44712a2db970821968706ffaba705b213270519bba700149d46fef2b266ee55b736e04382c6d97aec66d6ed5cb
  | 8, 6 => 0x97de4ccf97b3be83977c745d97181da996f519d9966e67f0960bbbd995f9626495cb9afe95b97c5095a70165958aec45956af0e495546bd09542aab194ea2150948431fc9452b81d93080b4c92e1305c92bd4609928a057692427637923c767591ffdd0791ebe8bb91505196914b1dc690970119902d5b0c8faa1b9f8f95124e8f66a91b8f0252678ed4acb68ea1b5b78e9d72eb8dbf9f568cac4f718ca877188c27a7848b9a7c8c8b3625d88b1d15ca8ac1d3288a713de38899f1fd8888a3fa87a84624877f470c8726336286bb2776868acfaf861b4d85861a5c8185db428985b3ccb185823cea857f3777852f6aa28507f4ca84135e958402ce3784013fe7
  | 8, 7 => 0xaba98afbab858806ab7128a0ab2b8525aaea7c7eaabb0592a99d0106a9536d8da92e1f67a91c00b9a906a98fa8fc3611a8f48ae1a888922ba86c13e6a7de7870a7787976a6bea662a64e8b36a643b4c5a61c3eeda5c5513da57263d1a558841ea549f6c7a52b97c7a4c9dd97a4c92733a451de4ea3dc3944a3d3d878a37ea8d1a12a23a9a08ce91fa05927dda039bc45a022680c9f9b20929f36c9de9e86591b9e626cf09df24a1a9de491ff9d717a869d3b975e9cf9c3bc9c6b500d9c4dfd449c31e4e49c26fc249c0a3ca09bed4a379bca85189b4c7f429a7af97c99d4553f99d276fc999e3acc991cda3d98e639c898c8770b98a7fe43989ed4679839f57d
  | 8, 8 => 0xc76b3ee8c6457565c638f60bc613a061c5ca4838c5af49adc58557c3c5825014c5742e9cc5547d17c52d073fc492f2f4c33bcbb0c242cba7c18ac36bc09467eac016ba9bbfeb7902bebd2cbbbe769f18be2c3e52bdb79b24bd95ab3dbd541193bd4946fdbd15572dbcc844cbbb553d6fbab4727aba7a062eba2b822db9fc0058b981579cb93140c9b9046fc8b8db3bf4b8b93da7b806c79fb800f691b7f96484b7794bf6b750509fb5611d4db535655eb41a71fab3ef6d88b3c7f7b0b399a266b35ff266b25ec8e9b1f1f8aeb1838f47b158ad0fb14a7c74b0bd8805affa9edcafe37ca7af7aafbbae6ff2a8ae5dd3faadb8d1c0ad70b361ad1f9a1cac584a90
  | 8, 9 => 0xdbe0235adb7c6105db747efcdb2c04c2dae1e332dabcacbbda70651bda025fd3d9e2caf7d963f390d916e5cfd7cf11d9d7c3a15ed7a6873cd6a4388cd69e5019d676da41d6494dafd6363344d58f793dd3f99519d3ba0645d358ca24d277431ed271ba71d23eabb7d1c37e0ed175aa0ed111535ad0c9d227d0bc3a17d0ab1f49d0657b73cff609b7cf7791e2cf54f589ceca0d03ceb7c1d8ce904c00ce16f6e3cdef810bcda49f1acd79adfbcb694c08cb5da1a9cb41d630ca965058ca94fea2ca93785dca8c625dca86cefdca5896e9ca1e5d15c9ad816cc98e47ffc972257ac9123a57c90dcec6c8e27018c88323f1c82a4e78c7fd48dcc7abb727c77d5d96
  | 8, 10 => 0xf198da04f179c596f0715766f071128bef2e9b0feee28738eeb98278ee9a4055ee82c328ed6973f8ed070007ece124ddece046c1ecdb2a90eccf062fecc677f9ec9f0221ec663512ec01c0ebebf3dd49ebeba476ebe13684eb8687baeb5bd121eb5881baeac36ef1eaac3b0beaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9b88a37e8f3ed30e78c552be76e1fb8e72b167be6c3db03e68136c5e5856fa9e50d18f3e4ee680be45de151e4386609e3cc9162e3a3bb46e337d007e286305de2182b15e1f09bdde1edd638e0b0bd65e042b81de03fa7b4dfcb65f5deae0fc1de2570bcddf5fcc6ddce86eeddb2f137ddae2572dd44ebefdcf66048dc06615a
  | 8, 11 => 0xff89d50dff257e59ff123350fee73185fe87aae0fdf7bd66fd76da79fd1304b1fc4e4806fc453af5fbcfa734fbadfa39fb8cf931fb3c38d9fb25dc2ffabb6945f8efc2edf8437cc5f8037aa5f7a272fef71c65bbf6a010b9f4ed8e48f4c886ecf4b6683ef46969daf4643038f452118af36e4cfcf29bf981f28c5bebf2084b3af1de1c4a
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871debc896e54b158ad0fa0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff744efaef6448b58423d084ce717a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x328808246000046402028c00008002c809800011830402300002300a81c600000011430481c00000000000480118304c0300000000100c40e00000c140081c000000c091038000000000008001aa6a0246000000100038818000021a86103800004000e2070030864982600000000000001800a0a88649800018830500300001aa6a200601d943016435000000000000000f610d0590c400ec2020b200800000000000000fb06082c6020000000000000020000000000009d930016305000000000000002f650005901400
  | 1 => 0x2326a00460000304c0048c0000c0a1a86180000003240e206003086080460000650c9018c0000000000000380184304c030000000a001c40e000011500881c0000000000000010005012300003088a80460000000c1300818000012a01103001181040a300000000702440c00610c9038c00008a290609800000040006207000000b20040c0046416304c00002c82c8698000000304c4207002180b21a60000000c130081c00000280910380000434022060000064a0040c0000014048818000010280103001415110d300
  | 2 => 0x40301c600000080a038c00008c182071800011835441300000348000c600000000003841c0060a80649800001a4000a3000023040804600003040a048c000000014091030000030006207003086081460000464c1018c00008c292609800018430500300002306a9026000000002028818000020001103001804540230000182801806000006900038c0000000aa07103800000080e2070031a8081c60000610c1048c0000c418260180000000080e206000000102440c0046041038c0000ca18209180000000280e206
  | 3 => 0x6218240e00304c0028c00006c882801800010c5110d300000006082440c004000a038c000003014091800018830412300001820100c60000610c9048c00006098003180001883040e300000006082440e00000d100882000a4a286098000000450c1206000006201c40e0036441048c00000100c051800000a0381230000328608146000030402038c00002c82c609800011830406300000000000421000460c1028c00006082c80180000c14000a300000008001440c0016414048c0000002028010380188454c1300
  | 4 => 0x31a80a0060000000d401881c0086a18031800000e050123000021a860146000046095104c00000002c649030000035500206000000b20040e00620c1008c00000022840903000150500e30000308869826000040006038c00000020001103800003040e207000000000420e00300d4008c00008c0820118000006038123000000060a0040c0040006028c000000202801030018432500300003286080c600006110d038c0000c41820318000000008122070021a0b218600000011500881800caa0001180000d91040a300
  | 5 => 0x3084a8046000046416404c00008a28860980001193040a300000008018040e00464c1400c00006c90203180001883544130000004070246000030414048c00006aa18801800000043500206003086aa006000026416304c00006c82807180000003001220700232608246000036481038c00006aa282098000000510c12070022aa21826000001814048c000005028091800010d3050c300000000301c40e000000e04881c000019209103000004350c206003282082460000000000084180000228029038019420412300
  | 6 => 0x30a60980600000010d038818000012a60103000004310d20600308868246000016416324c00008c82c2098000000311002070022a8a0046000006914204c00006080405180000c140002300000000b1824000006914304c0000a428860980000c1058c0300000006202440e000011410481c006002c60980001000080630000200010146000030402048c0000c218207180000c9510c1300000006020040c000000032441800ca21a031800000030406207000006aa0040e0040002038c00000100c091800000202812300
  | 7 => 0xa418240c0030514204c00006aa2840980000060280e300000300b20060000604d5400c00006c90280180000d535002300002304080c6000045514038c0000c0a1880180000d920412300002304081c6000052544304c00000000c0110380119058813000020260a006000046145304c00000a82809180000c145402300003088a9826000040500018c000080a00051800011900806300000006080440c0051548304c0000c2192011800000030402207002028001c60000604c5008c00008c804071800018443500300
  | 8 => 0x31260980600003040a038c000060a0007180000c101812300000008a00440c006550c400c00006081c091800000205012300000000801c410004350c008c0000a0a806498000145450c1300002020b200600006110d008c0000c428a6098000000310c0207001828a08260000000c400881c000021a091030001a45041300000008a00440e00454c1008c0000002880110380184524c1300003086a9026000045548304c0000ca804091800000030002207003028680460000464c1300c00006080c071800000032402206
  | 9 => 0x60814400000001640480000002028010000000300022000000086a184000000105304800000000080883800000000a106000000a81c40000000c1400800000000060083800004540e206000000020020c0000055038800000000080083800000010d107000008a0824000000002038800000022862900000004548120000000a0a184000000000038418000002c8690000000510c9200000006081c40c0045514304c00006c8820718000000304c920600182030146000030500018c00000c9a8011800018132402300
  | 10 => 0x301c400000010d0388000000000868830000040412200000000b18040000000000484180000000860838000002812200000008a80440000000020488000000218091000000000806200000008a10240000000d40488000000000848830000015500200000000008220e000010c03881800000040510000000450c1200000008000c400000000001841c0000028091000000040002200000000018a20e00000004044180000280849000000032406200000000702440000000d510480000001aa801000000035412207
  | 11 => 0x608244000000095048800000021a031000000020412200000008480440c00000d5048800000010a01100000000584120000000a218240000001150388000000200051000000005881200000008a982400000010c03881c000000060083000003040e200000000a81c40c000010c0288000000218011000000043100200000008a01c4000000006048800000002c8010000000304c0200000008281c400000000a038800000020007100000005110d200000004a81c400000008103880000000000908380000324c1200
  | 12 => 0x6001c4000000041048800000020a071038000043412207000002081c40e000000031041c00002280110000000425002000000080024400000001504881c000022a429000000031500200000000b20a400000001504880000001a80110000000205002000000084824400000000030441c0000218031038000030406200000008a01c40e0000006028800000018a0710000000350412000000062824400000011530080000000aa091000000015402200000000018220c00001010288000000228601000000020406200
  | 13 => 0x6001c40c00000c502880000001a880103800000500e20000000828244000000085400800000022a64900000004040e207000002aa0040e0000000028420000010201100000003500220600000a41824000000114324800000010a09100000002540220000000a620240000000c540081c00000820510000000500c5200000004a81c40c00000c900880000001800310000000105002000000086a0040e0000041008800000002c6490000000254c0200000006081440c00000c504881c000000082883800005050d200
  | 14 => 0x8620040e0000109018800000008207100000005150c20000000a0192400000010d028800000021a80100000004040e200000000a81c40e0000095400800000000040883000004300e200000008602440e000014c414800000021207100000004300a206000008620040c00000c1008800000021a0910000000504c9200000008a01c40c000010c048818000020a051000000032500200000008081c40c00000d5214800000000086083000003240e2000000064824400000010540080000000aa601000000040406207
  | 15 => 0x8082440e00000000384200000292861000000035100200000006498240c0000016424800000021201100000003508120000000a62124000000100300800000020a80103800001050020700000a020a40000000c500880000001800510000000514c1200000008698240000000c00488000000182209000000041412207000004081c40c000004104881c000010a07100000004001220700000a021a40000001010088000000212609000000035402200000008080c40000000003044200000028071038000043006200
  | 16 => 0x8280440e000004100881c0000000028838000035481200000006a02440e00000951048000000200091030000043002207000004082440c000014d404800000021a011000000005412206000008a81c40e00000d440081800001aa011030000043002206000006090a4000000016430800000002807103000004040a206000008481c40c0000105008800000012a801030000040412206000006001440c00001003008180000282629000000030012206000000018021000000c500881c00001aa091030000043402207
  | 17 => 0x21820000000004044000000000848800000000100100000000001c20000000003244000000102011030000035012206000008680c40e00000c003881c000012a09103000003140e2070000062982400000010d03881c00001824090000000404c1200000002a80440e000010d028818000022a62900000005110d207000008080440c00001094008180000292609000000030002206000008482440c000010100881c00000aa0910380000058c52000000060a1840000000d500881c000022a209000000035002207
  | 18 => 0x20a20000000003004000000000608800000000012100000000018a20000000000084000000000428800000000081100000000021a2000000000104400000000003080000000000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc0a0000a00809008050200902004010070100501c060140400c0200400
  | 6, 0 => 0x942408c22084010801f078010181d0701b068190600905c160541404c12044100400f0380d0300b
  | 6, 1 => 0xe4380d8060dc040d8350d0030cc09038260c8310c02f0382e094090b4060b02b0242a0a42809c26
  | 6, 2 => 0x184904c03004030104811c0602c46114091100e0484310841064400183f0f8310f43c0483b0e810
  | 6, 3 => 0xcc06168041645815c560384d05c551505300406148511404f1381f13422074191300e12c4a00401
  | 6, 4 => 0xe86d1b0380c46b1a8691a03319c66018061940e1902b0d063038621846017c5e088010e45d1705b
  | 6, 5 => 0x1f47c10c4b1280e0107b1e8791e0701dc76088040047500c741cc72010711c022010061bc6e0f83b
  | 6, 6 => 0x22c842280c0048901009220570684d21c702181617085210831208202414204012007f1301a1b07e
  | 6, 7 => 0x1a468110910189023c040400e0688200c09238622343e0045f098041b0191e8090cc5d2304d16c33
  | 6, 8 => 0x254192709b0889a1f01926498120760049025c09258450046325401250260642a24c361e42f1e092
  | 6, 9 => 0x10c1b2a86f018a92a08905ca72981a064a50cca428c4106888288252185c01083284a02049f2789d
  | 6, 10 => 0x64b80244e2dc0e13436244762400308cb62d4062d0222ccb22c4b0098012bcae234392b4ac208ab
  | 6, 11 => 0x649c268040c836308c12c8400c8c02fc5a208892f846188bd0440620801060942f0bb110ba048b9
  | 6, 12 => 0x330820cccb0880628c06114353285001814124c90f8221c03b320040103831ca0318c5310c327401
  | 6, 13 => 0x46b360d73580401009354092d4d41f82f12c3634c26208780d41934806344d00c8cf2a8ce204cd
  | 6, 14 => 0x985e018c2304061b025378582f86200406004dd050bd0184017412004dc36c0c20897368b736406
  | 6, 15 => 0x39c1e1b496204cd3983233006004e5114061e866390432084338c391a468374e2314e138031018df
  | 6, 16 => 0x3b822208d7348bf358ed1c0843b0a63ac9e138480944d038193a809324e9338d22dc06004d03a001
  | 6, 17 => 0x1cc2c018e30d8100b401384e001006018f43ccf20241229c91040150d8913c4f036c063bcda304d9
  | 6, 18 => 0x254953a80636cc9010013f00101826010fb0b073260e83e8ac3e4033e0f706482394f63d48b01809
  | 6, 19 => 0x6d0433c2f40ca43c003408060cc4d045010889b0580120900018bf24409010ed3fc093f8163f4b2
  | 6, 20 => 0x1909420321ac0e07907124d804861050012082701897111063cc120d8032a505298040244d38409
  | 6, 21 => 0x18190183023d0b0050a3ec01050bd208821849c0ac03064f8070f70ecf63d418050c329c423a019
  | 6, 22 => 0x50cb184060981902444384d02d0060040906c960e4cd114663ed0f438351d0b3208c04350c05006
  | 6, 23 => 0x30001024c20711406036108e83ac0620913448840380e0040e1188b42511025102dc090cd050e4d2
  | 6, 24 => 0xb00105809004b30fc4324435098060cca21c10c0242d1640e244591540e06915244140681013c50
  | 6, 25 => 0x448e93387e46892188041e80e1187946518078250bcc90e49801897018090ac3641463231171b116
  | 6, 26 => 0xc0e010870052100d200384f1411f2291e2b11d0391c0644046c2604839210090688f1d51300c70
  | 6, 27 => 0x18c091c9250181022c1b0cd05230463911613524011230fc8b488493900406426180062985907461
  | 6, 28 => 0x3cc891e03501033438442087549c34024fc468061d004248620b819069184982f0a8290244e00c27
  | 6, 29 => 0x922403088412f48c0643f0c4060184821c09018a209414018a6
  | 7, 0 => 0x4e9394e1374c5364d5340e4064cc09139324c52a4c0440392f1352e0f12d00d2c4a92b4a92910128
  | 7, 1 => 0x5203951c014c41051945511435094123c8f169404cc8f4fc36019360253e2913d29003094194f13b
  | 7, 2 => 0x556554015500150c35120032095300c040e552544035414d53d4e00d4d5312a00c095214b52949
  | 7, 3 => 0x395d505355701956c0156806210040895915411560034c439211575253b4cc0655c350d53b038c6
  | 7, 4 => 0x169685640159c04019570396104409598062895c595504f4395903958d4a589615813d57d5e03949
  | 7, 5 => 0x53d5a15a0952f5356e520395b4a25256650d485b1470bd53575585943953d335ac0e5a83501969
  | 7, 6 => 0x4c53d0117b011330e57a5e5330ac03005785a5772440318d570d5765d574245734c1725c5705696f
  | 7, 7 => 0x558c60e40e0045a00c0e4c48f610444cd2e58c014f53360d314cc036088f605805f97f5f8985f57c
  | 7, 8 => 0x599290e40462c400e55a5a53b0256529d8a049755a8090058952c0e50d43621874cc06619596154a
  | 7, 9 => 0x4c5374d835640705312e60c4363d8e54556558064d542554a24e0a60513d5a12c4cc325498d63171
  | 7, 10 => 0x58439655495945a6513223c890e4395215764c7b4e08f1688f5855656404585924fd914eca256882
  | 7, 11 => 0x63d51019810e4840552e54d570e41a558030419623d5355c090394c024396280454d660915e5854b
  | 7, 12 => 0x67d376785a56531674840d59c4cd9b6699a4a9995342f46c4d660060655400c090394858c0165c03
  | 7, 13 => 0x245310503552004005310b00e535716553165d7d051a44a83968d5c6892f57d535fda122da057c2b
  | 7, 14 => 0x55da80257a5e5324c5a7699574eda1065740180e69435038355d40e57d3362550064b00d80966169
  | 7, 15 => 0xd5495693d6b95a16803168040d9436057e0d57a6b5676b08f10dab0512a6640e5f1aa0d9a966561
  | 7, 16 => 0x115a005b46cc035a0015a58861c610100e065b20bd8557435558030e5b16c00e0d58e609af0d53d
  | 7, 17 => 0x25436ddb65a05a50844018950514c0240925d2a004360e40e4cd5a039b5018ce2ed71524044a93c
  | 7, 18 => 0x6157a18d486f00455d6164dbb65d386e9314a80e4cdb628839599b964848528036e1710656500590
  | 7, 19 => 0x51330393801143051330c95754d71531be560405c5614a9bd4c8044f8390ad4d6514c0e48455c12
  | 7, 20 => 0x23c0e038a2208394c139018350055705cc6700915283555d8e4f5bf00c010696a58c390199255135
  | 7, 21 => 0x22597004a25d5310052a4f52f23c0e29091005c34ed755512f69039585bb7097c7055a57c5a19d56
  | 7, 22 => 0x559a555c0e288c600d2c0e406649c65583961d5a065560e4034b96a7155853001534037100103995
  | 7, 23 => 0x71ca25408f708144f5610040e0880450d496b0010e52a529394ed325688f0253123d6d0d92f05161
  | 7, 24 => 0x538520350100e004824cd335a4a7004905d435039bc7294c005446c00e00414169317256472061
  | 7, 25 => 0x5f1685a9cd731834e0394ccc600d33518064cc4472d49620010100300c3561539011354a14d4a943
  | 7, 26 => 0x393b73c0130c096ec8f739684a8014cd6028819064044bd2a5280e0d48f6458300c064c5605940e
  | 7, 27 => 0x55c0e65ca653c045614c5dd335c5d14cd59739c54a8037400302561018010103c664a25856854cc4
  | 7, 28 => 0x4f5d857c030e49575dd6754356381454c82599bc705307500102571039d35fc014c4484a9d256952
  | 7, 29 => 0x708040e4067048f289630e4a26cc35639dc10d7676d5642d31004a500dda00cd34a8396414b76439
  | 7, 30 => 0x76d2e665531855a5780615410039c44a97505403754094f9de57d87100017254200d31691dd01814
  | 7, 31 => 0x6c1354cc0178d5623c040e419629e24c5e14fde07195a099530d97000ddf4d819004350d96b5a558
  | 7, 32 => 0xd44e6454d039e57905a6b40103803135574dc0452003714030243508d510056d050044ec394b931
  | 7, 33 => 0xad757980e0199318d7d00de70d42c065446f84473546769e64c594565645e0a72894357c1177543
  | 7, 34 => 0x110090d94d0055a0395450da100409520030e5494d40602435004197a5c5339a5530035a59f631e8
  | 7, 35 => 0x385a5945a7bd6b7558c5a8045940355d6a4cdee2882557401010097b5467b12e00deb4b8397a957
  | 7, 36 => 0x530191c15774403289a91695754dda57df14cd680100e5c1d9738a25a1f06d412599604a9615993d
  | 7, 37 => 0x51d8500c1958d667d055525d25a4195512f4cd544cdf34b965639f223c0600d6a61c030113b23c82
  | 7, 38 => 0xd56152c030d5837c5717e12f0654b7ddb30e5bb7d8615c55a0395f019d64d5415a0010e5f502401
  | 7, 39 => 0xd8320d42f55c8f5a45a60ddd0d5684a93554946288356305a7dc0e01968005dc25c14629f9628d3
  | 7, 40 => 0xd6523d567f559629be568147f0010640e0e57652d940383576d5e4cce74bca200df07ed3e779fa
  | 7, 41 => 0x4c5ac7f88f520844c5c97e5384c9ff051614edc24cc036c00900c3503835505717f9330052910c01
  | 7, 42 => 0x79a020c8015c57d79c0380440004ce038554a8350d404048824bc03699570d4398005a018ff50d4a
  | 7, 43 => 0x60c5a562040e44e00d496100180d31039384cc4d6448954c5a0193d520034d54b4cd9f0253806539
  | 7, 44 => 0x4f4394cdb518d3157c035ac5a599d622557038350518e5956151e03411570043524435018614c426
  | 7, 45 => 0x4ec097ce065294a7c80e0e605110030193b0e5995e44d560a26a4a628961019c30ad2e6f150208a2
  | 7, 46 => 0x4a8ac005d58200953c0319ca74bd50024397dd5d4ed312895a00d4128953288396103981d634a801
  | 7, 47 => 0xd48f098353740463a0b03a0a569487a609019fa00410054701cd305a152018397212a5940e75004
  | 7, 48 => 0x569462255a4a80e4c5323393b4e19a4a8a46f1434cc0e0385a5193d52556065fd4c55d5348f64403
  | 7, 49 => 0x5e1c50198f4d53550c0e5ad570e5832882c024164e4a57e1310040183a0d0194c8313352c9578153
  | 7, 50 => 0x5245a52822018395618655548065b950c8f2912a018016a938638014d55a828195cc064cc090bdbc
  | 7, 51 => 0x5041423d3883d6900d495a13337803004030048255c5a4d53755dd5595315f8390d4a25716a5f953
  | 7, 52 => 0x116670d5a4b9770495023d5f6612f5956a03855298094f53108c03018a20388f6780150c390d801
  | 7, 53 => 0x4d4395d610665c57915a0116c0040e298325a9380d4037917f185710514700c030e5684cc0100dcd
  | 7, 54 => 0x5319e0194c6c9660680e84977644250e4034cd7a514394a9824cc0e5592e4f54b0052d8452e60d6e
  | 7, 55 => 0x19c84cc096d5855a18a56a035521501843006140114b84d4c18c1003803224155d9a85955f5fd6a
  | 7, 56 => 0x1682f551c44cc044fe0a6c4015680e7a56125c01024034d9ee055dd4e0010e4014c543099d900d69
  | 7, 57 => 0x4096f1437f2187385a0d58a58082011570d4480e5d55355685d615580310d73522165505a5488f
  | 7, 58 => 0x5fc4d67d6b865414fd581680e4a8036b42c5613300c19010034d9770180652c096a192089334c570
  | 7, 59 => 0x5281a55e0e51035004066ea1a4c58f6c1f659801564090380e40165138357e0090e5845880e4cd5a
  | 7, 60 => 0xd655f8355a94d4cd2f291615344e8761c6194805c3954cd3085b9025485604d00e1b7c9b3025c3
  | 7, 61 => 0x5ad694d999600357cd615a5a9569755a1595d58e569884c4394c5c55680900d66288845192f57557
  | 7, 62 => 0x29dc5004105680e4b92f734a24b8827f5982885a024a20e53d00d2a4fc95018066780157d2816863
  | 7, 63 => 0x4cd7a53db26295f519390100e2454b011917e88f00d6971803005b650d2d1692a5d615024227f1e4
  | 7, 64 => 0x154394f1ad0bd52749436d94c5a02b6a21f0e4046154c79c398794300d494c4a24e14c5992e0d443
  | 7, 65 => 0xe4394a80e005fa5a8096214a4c22151dee7685a5da204b9d40e42c765430640e55163615a155131
  | 7, 66 => 0x58a551f2598034a88f0e5490380e524064a8030380e5d0044ad5d585615a54c064064cd7500c22
  | 7, 67 => 0x5a97a101410054d5b8630e4011c166828a20494c5956a63930038a6648350116a0100e57dfc55c0e
  | 7, 68 => 0x4a9614ce0e7c532869314a93b004010d4827d8c655c0100d4a679325a5547812f00d5a5a02b23d3d
  | 7, 69 => 0x20803889731697056401288014be1c4a80954c010395a0d9704cc044c59264d314dd711100e4a443
  | 7, 70 => 0x1696b665e400e255fa240e58a555ce88c017901952d5619d70041570655705168010c600c0e289c5
  | 7, 71 => 0x4cdee4fc4e4d4015c48f1355a6443589c0e6c52e4bc0e1c13d19d494b8890515a0392e4be2623c06
  | 7, 72 => 0x528a7585315b2284c1380e41400e1a0c9b263183044014c5915596187001631d60e54c0bcce4b543
  | 7, 73 => 0x569d40380625c064d62a28a2950d526e92a4e58323cd3748255a45a02561550015d56e5513800c01
  | 7, 74 => 0x5a171024a27048f120251000358531598034cc01038486a81254d6502409006214c576254393192e
  | 7, 75 => 0x561650e5565a8090e4a228931319434cd507600157d30639bc6c10d575d8169c5585314e0324a953
  | 7, 76 => 0x53b05c395cd474ec264e22c63968585570688f610354cc390196b8ad69551667812f004060d55f
  | 7, 77 => 0x5620100354c09288390d5e34c40125404019334dc09024015595d010174c4e4558048b5580112a
  | 7, 78 => 0x5d54852e245c4034b96654c0e4ede459439288034a8014a87001a2e78c0e4de24561732d1825c169
  | 7, 79 => 0xc145195a70c0100c036c1b14bde8019490ac090e401530a25259e5a41457c09629910d4396bd89
  | 7, 80 => 0x5300925d756694f4a9b02880120835631d660084124444d54d039d18c1f95352e6ad48005488bd00
  | 7, 81 => 0x6a08f169435640103839018970d40357d7c5a489639ee799544c5be49d690e54d4c4015b549168c6
  | 7, 82 => 0xd5de59431298061555d525d10115413848025570d61969a314b9c8004700e61c0d5ad6e811531d5
  | 7, 83 => 0x641d8885588d1f600409169bc0d435006335600377537529ce8c8a4716155a0916a9415240e00401
  | 7, 84 => 0x6112f209de5841703935739560e5544ada60515606571542354a159069650054a5a94c8b5f15a803
  | 7, 85 => 0x1826530396392e54e2d338015c4197f9b151422005618d95a564034cca255dc555c10019b352c15
  | 7, 86 => 0x52e390117550d457594378d585580353d7f5a638018355895a5d579518c65a95a76d3c4cd2a8dc03
  | 7, 87 => 0x1354d0b1615a00e5594d55549521916bd89521520392e540d3611e962822038124c94b0e5b30252a
  | 7, 88 => 0x24010654b56df94cc09569716d93301814560954cc3980d2a65c97005314cd577392f150044a933
  | 7, 89 => 0x2406561d54d54d595652894c0e55b00d385d54855c040453d4d9fe57dc555d330194f6298050403
  | 7, 90 => 0x8a4040108f5613103a1c521435b0a20bca223d661699731848025ab6cd584cd6855167594010380e
  | 7, 91 => 0x5dca24cd615fc09005d68540e5255a094034cd335e177024355906710d355d9a64c4195080e28803
  | 7, 92 => 0x25565a9576294a5a556065c4584a605d315d5670117e289d652d845fc36569c95208f4e5dc75403
  | 7, 93 => 0x13b185c5594122645a01839
  | 8, 0 => 0x16a428ec0301935545a18f63e906408fe3e039610192a8f63b0380e0e5308f23b53c394ce3a00c0e
  | 8, 1 => 0xc0e9154a92648906429215d90ca2716479183903a458f63e90a45518354aa4490d318e80e90538
  | 8, 2 => 0x8f5830664903a409023c8f17100e3b92a479200e9193003a46004a290e4890c3553e4292a447563b
  | 8, 3 => 0x39338ed4f0056191a4391a458f1338f2468fe435683990a3b0e40e9200e9055a4d63c92a408ea3c
  | 8, 4 => 0x3a4b0380e928a2909610e5d531a3a9055a9243923d590e649038390e64b8f45a0124a518144e244
  | 8, 5 => 0x8f64801004038069163b920c6928394a95a8ee468fe468fc0e9158e4c63b8ee3c0d40e038068ea43
  | 8, 6 => 0x4ce418f15d90d618ee489264903a429100e9223d0e63c0e439915339200e8ed5a922468fd518f839
  | 8, 7 => 0x380e0d6450e6480d5710524a8ee3e4c5838f03901a4090ca27164690a464e6490e52a5c64790246
  | 8, 8 => 0x90a4691809026410e6449108f5664023c095863e8f05a16a3c8fa3e60e440383592a4851c8f02439
  | 8, 9 => 0x9223b51a480e6468fd8e9201492e484c2470d63b902460394f4c64191644050350e40e52a474c647
  | 8, 10 => 0x23d59039a191a3f03839289478f23c00c5a4aa3b756404d63c92003289c57140391a3f038144a814
  | 8, 11 => 0x8ec3992e4892d8e01a3b9263c9163a3195a56a484e58391a4900c0e564359143916a3c0d63a0e649
  | 8, 12 => 0x8f5519256191242039468fa3b4aa409063c5463e92e3d0d5470383923d389013323d338f24600e3f
  | 8, 13 => 0x9124a90d5d0e40e0393191a3f90a4728a3d03a468f00e4e63b7563e906448ee47026468e80e03a43
  | 8, 14 => 0x8f2490063e0e64a5c6420395a0e6483180151d5d8f1610d64723e4606439920040e6450e4099100e
  | 8, 15 => 0x4c63b03a3c92c0e91d2a289c591a468fe454cc0e064359112a8ec0190a474cc016863c5843992131
  | 8, 16 => 0x63a498fe3c0e6444e63a92e479295d039839264b03a3a8fa48900390e64b0d40491a3f0380454414
  | 8, 17 => 0x56403066450d40e90643289468f85a9223d9200e038010e63b915310e5710180e0e647919a103a4b
  | 8, 18 => 0x4ce47684198e80e91ca2918c60e5d5026448f8398f23a926438e85a902485195a8f2420e41992c8f
  | 8, 19 => 0x920393180e8ed5a8f63d4aa4b0e64b0d6498ed5a9223e8ed3091d4f91a4a5858e052404e23c52a44
  | 8, 20 => 0xe40e4a81456a438f4090e6420d40e039398f24390e410d6429085a8f63d039338f2414d64192839
  | 8, 21 => 0x392a4c2484e24a010394ce3b51e460500e8fc0e92c8f0e4390e4047563f546480524a28a4a8ec0e
  | 8, 22 => 0x60d4a0e5350043903a484c43903971318038ea458ec5a9263a0056191a3f0e4a27155d03a3a92e3b
  | 8, 23 => 0x249
  | 9, 0 => 0x35038350d4350e435038350d439038350d4350e4350d40e0d40e0d439
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 7 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 8 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 9 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 510 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 496 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 510 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496)))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1181 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1168 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1181 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576)))))) (range_split (range_split (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720)))) (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))))) (range_split (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008)))) (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168)))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 352 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (5066270308847037088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_133842__k11_aux

theorem PEqualNP.Outside.V_meta_133842__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5066270308847037088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5066270308847037088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133842__k11_aux.upper, PEqualNP.Outside.V_meta_133842__k11_aux.lower⟩
