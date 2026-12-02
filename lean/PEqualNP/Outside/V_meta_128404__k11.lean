import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128404__k11_aux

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

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0x55aaff0055aaff0055aaff0055aaff0055aaff0055aaff0055aaff0055aaff00
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x55eeffcc55eeffcc55eeffcc55eeffcc55eeffcc55eeffcc55eeffcc55eeffcc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xcccceeeecccc0000cccceeeecccc0000cccceeeecccc0000cccceeeecccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5050f0f0aaaa00005050f0f0aaaa00005050f0f0aaaa00005050f0f0aaaa0000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3030fcfccccccccc3030fcfccccccccc3030fcfccccccccc3030fcfccccccccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x5500ff0055aaff005500ff0055aaff005500ff0055aaff005500ff0055aaff00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3300ffccffccffcc3300ffccffccffcc3300ffccffccffcc3300ffccffccffcc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1010fcfceeeecccc1010fcfceeeecccc1010fcfceeeecccc1010fcfceeeecccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1100ffcc55eeffcc1100ffcc55eeffcc1100ffcc55eeffcc1100ffcc55eeffcc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5550fff055aaff005550fff055aaff005550fff055aaff005550fff055aaff00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3330fffcffccffcc3330fffcffccffcc3330fffcffccffcc3330fffcffccffcc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1110fffc55eeffcc1110fffc55eeffcc1110fffc55eeffcc1110fffc55eeffcc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (1, 17), (25, 9), (16, 17), (16, 24), (25, 17), (25, 24)]
def r1sG : List Nat := [0, 1, 1, 25, 16, 16, 25, 25]
def r2sG : List Nat := [8, 9, 17, 9, 17, 24, 17, 24]
def mpG : Nat := 0xff
def pool6G : List Nat := [27595584833544]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa594776886d4074b1873211f
  | 3, 0 => 0xe0be1cc3c1fdaca6a5947768a148864574d57474
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0e0202028080000030003c000c01010303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb268882
  | 3, 0, 0 => 0x18c3d1182c8ca6633
  | 4, 0, 0 => 0x18c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf807cec837c837
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf40b5e5454abab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_25

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (16, 17), (16, 18), (49, 17), (50, 18), (51, 19), (32, 34), (33, 35), (50, 34), (51, 35)]
def r1sG : List Nat := [0, 1, 1, 16, 16, 49, 50, 51, 32, 33, 50, 51]
def r2sG : List Nat := [2, 3, 17, 17, 18, 17, 18, 19, 34, 35, 34, 35]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0cf8cc0aa6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf000fcfd3aae
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 17), (4, 36), (5, 21), (5, 37), (16, 17), (49, 17), (20, 21), (20, 52), (53, 21), (32, 36), (33, 37), (53, 37), (48, 52), (53, 52)]
def r1sG : List Nat := [1, 4, 5, 5, 16, 49, 20, 20, 53, 32, 33, 53, 48, 53]
def r2sG : List Nat := [17, 36, 21, 37, 17, 17, 21, 52, 21, 36, 37, 37, 52, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502639849745]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xad06cf35
  | 3, 0 => 0xab31cc878bb0e3216f35352707e2d59b0325b63500159230
  | 4, 0 => 0xd6ebbf2477ec0a57531db19e4e6092384b6d74314b506e3307e2d59b
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000d1003300110033cc00cc000000030003000000000c000c000c000c00000000330033c800c0000000022000000220000
  | 0, 1 => 0xcc000000cf30000003300008800880088008b2003000320030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x580350735363530354033023
  | 4, 0, 0 => 0x5a974539b45a3945a49453904a392405303
  | 5, 0, 0 => 0x5a394
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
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
  | 0, 0 => 0x58c56dffc82900a7380dfa482920
  | 0, 1 => 0x183f9f0b4b69ee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc7e8afa2be8aff38175fa28175
  | 0, 1 => 0x382b1f535f7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (4, 36), (16, 18), (50, 18), (20, 22), (20, 52), (54, 22), (32, 34), (32, 36), (50, 34), (54, 38), (48, 52), (54, 52)]
def r1sG : List Nat := [0, 4, 4, 16, 50, 20, 20, 54, 32, 32, 50, 54, 48, 54]
def r2sG : List Nat := [2, 6, 36, 18, 18, 22, 52, 22, 34, 36, 34, 38, 52, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf804d4092326961a
  | 4, 0 => 0xf5222b96d62c8f9bd19745bb956f51b886e9c2f87bb06986359d7af40ee9ea8c05db203b
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000140014001400142200000022000055000000000000a000a00000000154000001540002a002a0000000044004400440044
  | 0, 1 => 0x50005000500050000aa000000ab50015001500150880088008800880000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x43032103
  | 4, 0, 0 => 0x720c474604760b472a047260472304726942608476054
  | 5, 0, 0 => 0x72604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe428e6b243c90a203cf8b242c90
  | 0, 1 => 0x17190c1ecf64dbc06f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd13ae602e3040e9130f8fd10dbb
  | 0, 1 => 0x5193c1ffffc9100bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_25

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (16, 18), (16, 24), (50, 18), (58, 26), (32, 34), (32, 40), (50, 34), (58, 42), (48, 56), (58, 56)]
def r1sG : List Nat := [0, 0, 16, 16, 50, 58, 32, 32, 50, 58, 48, 58]
def r2sG : List Nat := [2, 8, 18, 24, 18, 26, 34, 40, 34, 42, 56, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [64021755724290]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x209909ff
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050500000000a0a00000a0a000141400000000000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3cf30a20b30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c3cc00eaa375
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (4, 6), (4, 36), (5, 7), (5, 21), (5, 37), (16, 17), (16, 18), (49, 17), (50, 18), (51, 19), (20, 21), (20, 22), (20, 52), (53, 21), (54, 22), (55, 23), (32, 34), (32, 36), (33, 35), (33, 37), (50, 34), (51, 35), (53, 37), (54, 38), (55, 39), (48, 52), (53, 52), (54, 52)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 5, 5, 5, 16, 16, 49, 50, 51, 20, 20, 20, 53, 54, 55, 32, 32, 33, 33, 50, 51, 53, 54, 55, 48, 53, 54]
def r2sG : List Nat := [2, 3, 17, 6, 36, 7, 21, 37, 17, 18, 17, 18, 19, 21, 22, 52, 21, 22, 23, 34, 36, 35, 37, 34, 35, 37, 38, 39, 52, 52, 52]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 13
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xffcdf494f55bb479a542467ea52812d9a0dd3c6691a8222190e982198c8478017df8d9916ff792895f214d1314381136111a234f
  | 6, 0 => 0xbef1a836ba2e045467d0cec255bbd1f427b801ee236d2b7b2352f7d61249c6e80f1467160322b61c
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000000000ff00ff00000000aa00ff00aa00ffff00f000000000ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xff00ff00f000f00f000f000f000f00000000ff00fff000f0000000000000ff000000fff000f000ff00ff0f000f00000000ff00ff00ff0000
  | 0, 2 => 0xff00f000ff00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x35040d519d81028c2073544102daa6081cb5308255a8d810354cc0816a61a820530c204aa0e20814c3104aa4188205
  | 6, 0, 0 => 0x340620818c3388206418620818c31040d600c410354061840e50184102d4c31040b60186c0815e6188206
  | 7, 0, 0 => 0x6188205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0e3801fffc70015be8a7fff871c00ff0ffe01b81f83e26c30c002b6514e6
  | 0, 1 => 0xfffff9f047e07c1c00071ffee07000000f001ffb81f8ffc8fc0e007fffff00
  | 0, 2 => 0x7f87fff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0010001ffe202407fe9afffe508090e00ffe89f95f83e06d72d158b6535e6
  | 0, 1 => 0xffffc1f006a07c1c003bfb7fe5080901ff00177f95ffffc0d400007fffffd4
  | 0, 2 => 0x7e57fffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 28
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7103c5f2
  | 5, 0 => 0xe7878000e0ad8e9cdc488484bfb70f65ba19396fa5e2e6eb9ceb4dcc936795649256e2798f1cbef18f028b4c8e0c0c068df1d8617e36a1b87ac3fa8c79ebcb4579d197a079b347a1659306e0571f52dd567cb6dc3e50664135d615cd277a71f0232f9b7d231567d80ed6d7180087c73d
  | 6, 0 => 0xfc6186b5fab4a6aef7570b67f150752eede69525d8f9f269d1cd36f1bf98b147a5e2e6eba5a556eda3f876e69661eed3963660d182092a6e6e2182755ed8739944608fe23ed527902932dee32659db2811927a611081c7760ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10003840000061000002840000c41000000000000c81000003840400061010002840400c41010000000b20c4200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x75312715b43a9b2a988471654321
  | 6, 0 => 0x777c7ccc7c71717cc7ccc7717
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (1, 17), (25, 9), (27, 11), (16, 17), (16, 18), (16, 24), (25, 17), (49, 17), (50, 18), (27, 19), (51, 19), (25, 24), (27, 26), (58, 26), (32, 34), (32, 40), (33, 35), (33, 41), (50, 34), (51, 35), (57, 41), (58, 42), (59, 43), (48, 56), (57, 56), (58, 56)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 25, 27, 16, 16, 16, 25, 49, 50, 27, 51, 25, 27, 58, 32, 32, 33, 33, 50, 51, 57, 58, 59, 48, 57, 58]
def r2sG : List Nat := [2, 8, 3, 9, 17, 9, 11, 17, 18, 24, 17, 17, 18, 19, 19, 24, 26, 26, 34, 40, 35, 41, 34, 35, 41, 42, 43, 56, 56, 56]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 176
  | 6 => 189
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc363cbc2
  | 4, 0 => 0xe6ce2432e504b41cac9fc5b0939e47b288c77552888e20f87d2ca5216c896750617cb47b600ea0d149ff6e822373db4a067c9c6f
  | 5, 0 => 0x60c3122b5fc7fb5f5b2dd11a58e27ecc58cbca025459ced9518fca9750c12a9d4fdb9a334fd137024b8ae7b84a7a9e05485b92eb462b7d4e461e16cb4493abc440fa42333e10334d3d721ea33c32f3003858689d37f8630f36cc990836592b57338667e631ed10e031ebfe9b2ed5a54f2cda33ff2cb6ac0a2b49df1829de22a227882bf827175ea526135beb25c99863253c66e6230ab1c322396a892155808b1d823f471c4674f31a6da95f187107f612f75a34117139680d52fb880b4314f60a4483960886f90b06ada57b067c9c6f061686e205bb7c08058c3e32053ff4f804e4ed2a03f3e9060323eb300318d71802af0d6b02a2f3ce011d060300c9f22f
  | 5, 1 => 0xc3e5d254c39fd084c2b16a26c28e538dc28dc01ec09d8530bfb7ce64bf107d5cbf05c31dbcda9d9dbb489635ba6b98d8b73768a7b5271f1cb50b8a3fb41c2b08b3b99276b3aed837b1591820b0e84acdb0c9d09db0b4b983af2d6904ae877c75adf1cfd5ad818379ad34ee19ac31cdc2aba51d5ba7532b6fa576a76fa1baec9a9f43449c9e3d16699e325c2a9dcc49169b6b90979a34f06a999b26b2999831e59670261e94a1c3788ff3bfc08e567ae085356fb9809290e37b360c1d78ecaf4478b206f5784490bd7731055c74f507887263318a702d51cb6eecf4856eca8d4e6dc4c34d6d0ef0556c8b8b0c6b10d6b4670c46a4644edc4163508bcf60d437a7
  | 5, 2 => 0xfdcbe967fbbcf5a6fac360dbf9fe3df3f98e0244f8bc4d3ff72573c6f69e406bf65a05e4f355f347f3071210f23ed654f23739f3f223f341f0ce94c4f0acceecf043a478ef1bc31ced38686de84c1628e7d61d06e6e23c3ce62e0954e4733777e4118637e3a0b8e4e2e5bc30e1813b6bdf9364abdf6b2ff2de0521c3da0b9986d91c4c91d74860e8d6440ce0d33081cdd2d3d01bd22c7f13cff69f54ce6497ecce08550ccaad909aca1c9840c99b626fc7ede9f9c6d5942dc64a0e62c603df28
  | 6, 0 => 0x5366037951be7225519c681a518fca97511efd44501afa8a4faa48a44ee0f1de4db527d74d0b67864c2eb4744bc13e3c4a002b7b495a244b480b13b747e107764789dde64677704444c40fa442ab7d4b3f6479383ea163cb3e70bac73de9876c3cfef8d33cfbeaba3aeb8cb53aa69dd8380242eb378eeb793483af6e31a80ded2f4793972c72e1272c4877812c18e5692b7939922adb6a2a29dfe903293053bd2395a0e32061a4831c69f4651c3ad8fc1c2b91e01c2883c71bc5544f19c45e54192361bb15862d3b13d1fcd7128d66fb0fef5db80fb6f6d10e5af45c0e310d2b0d6831b00a8b09b90994c1c5090c821006a72c5f068985ba0323eb3002ba013b
  | 6, 1 => 0x97400aa9961dd611949eeb8492590b099257979f920324429195ae0a9113e543907948c58f8041d08f5fb4df8be91fc38b8e71108ab701508a001e73895ee120883e11d28832ff0d8747e9818715e09a82d368a1812576f37f60166a7d6da2187c4cd73c777c7dbb766ca3b67513ef3d74c3f4f97493c4e07407ca1a730a82927263318a721ce74f702d51cb7025b56a6fb458d16e9b4a636dc3019c6dbcc28b6daaec266b26dd0e6acdbb5f69e39a5d696d0a13670c46a4663a919f641c84cb620001ae61acb03860d437a75f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5d38c3005d0e41fb5bf39d3a5b25c0045862526c555769505557166153f08e06
  | 6, 2 => 0xff7f26a1ff13f26afd61eb87fac9d792fab971d8f7ceb243f6194ea3f196d2c7f18240daf0dd32ccf051ad01eebe098eee82f3c0ee6432c6e63fe7e1e4fac21be3671ea8e0d0b4e9e0633eb1df9b2bafddc13115ddb676d6dd36efa1dc3b20a1db5d54bbda90f8f0d91c4c91d88f1b14d6dc53aed64db893d579ca03d50c53cbd3d117a3d3bcb625d2b6a518d0c36bd4d0b1d339cf7e460ecdeaa29bcd00c95aca1aedeac64a0e62c62d9bbfc3c051f7c1a9de74c0ea77f6c0b515ecbffd4df6bf8fd7beb99e7f7ab62466a4b32afe92b0895a51af93e06eac2d6267a60b8ae6a576a76fa3954a7ca01711039a34f06a98b6b74b
  | 7, 0 => 0xff8168a2ff13f26af051ad01ebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc5f363eb5f0be62a967b509a1841c5a9374a8b29113e5437d6da218771306257407ca1a6ecbae435bafac8c43cbfcf3104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a05050a0a0505f0f000000000000f000f000f000f00c0c0c0c0c0c0c0c5050f0f05050f0ff0f0f0f0a000a00f0c0f0c0f0c0f0ce0e00000e0e0000
  | 0, 1 => 0xa050a050a050a05e0e0c0c0e0e0c0cf0f00000a0a0000a0a0a0a0a000a00f0f0a0a00000000a0a00000a0a000000f000f000f000ff0f0f0f00000000
  | 0, 2 => 0xf0f0c0c0f0f0c0ca000a000a000a00f00000f0f00000fa0a0a0a0a0a0a0ae0c0e0c0e0c0e0c101030301010303e0e0e0e0e0e0e0ef0f00000f0f0000
  | 0, 3 => 0x50505050505050500000000f0f0f0f0000a0a00000a0af0f0f0f00000f0ff0f00000f000000a0a0f0f0a0a0f0f0000f0f00000f0f103010301030103
  | 0, 4 => 0xf0c00000f0c0000505040405050404303030303030303f0f0f0f00000505505050505050000f0f01010f0f0101f0f0f000f0f0f00f0000000f000000
  | 0, 5 => 0xf0f0f0000000000e0e0c0c000000000000e0e00000e0e000000f0000000fa0a0a000a0a0a00f0a0f0a0f0a0f0a1010f0f01010f0ff0f00000f0f0505
  | 0, 6 => 0xa0a08080a0a0808f0f0f0f0000000ff000f0f0f000f0f0000f0000000f00c0c0f0c0c0c0f0c505000005050000f0f0a0a0f0f0a0aa0a0a0a0a0a0000
  | 0, 7 => 0xf0f00000f0a0000f0f0f0f01010101000050500000505f0f0f0f00000f0000500050005000500000000f0f0000505050005050500a0a0a0a0a0a0f0f
  | 0, 8 => 0xf0f0f0f0a0a0a0af0f0f0f00000a0a0000000050f050ff0f0a000a000a00a0a0b0b0a0a0b0bf0f0f0f0a0a0000f0f0f0f0f000f0000000000f0f0a0a
  | 0, 9 => 0xf0e0f0e0f0e0f0ef0f0f0f00000303a0a0f0a0a0a0f0af0e00000f0e00000000f0f05050f0fa0a0a0f0a0a0a0f00000000f0f0f00f0a0f000f0a0f00
  | 0, 10 => 0xf0f0f0f0f0f0f00f0f0f0f0f0a0f0a00f0000000f000000a000a000a000af0f0f0c0f0f0f0c0000f0f00000a0af0a00000f0a0000f0f00000a000000
  | 0, 11 => 0xf0f0f0f0f0f0a0a000030300000303f0f0f0a0f0f0f0af0a0a0a0f0a0a0af0f0e0e0f0f0e0ef0f0f0f0f0f0000000000000000f0ff0c0c0c0f0c0c0c
  | 0, 12 => 0x500050005000500f0f0a000f0f0a000000000000f000f003000300030003000000005050505c0c0f0f0c0c0f0ff0f0f0f0f000000101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x1004016410542144103429340c145124044009140c101894104020f4041400440c3850941a1420c416105094101420740c142034
  | 5, 0, 0 => 0x1820a12820280087d52100a10a2800c142034104028446a21105085150864010a285087cc9e5201820a12a2028434754e100a10a288361420a50c1421a32a20805286148060a101a882e140145
  | 5, 0, 1 => 0x1010f8932a20284566542841464f29c0a51299510415164aa2028428a544280a10a2884e1420a5101470a32a20804342544100a50928820142265101452532a20684282544010a00a2860a10a1d5
  | 5, 0, 2 => 0x6c4028428a21a8428d144056650ca880a38a19520a82163ca182843e65440508c8cab1161420a510850043ea088052211440508c0caaf201422b5201472e14a403050869440508516a884010a2c5
  | 5, 0, 3 => 0x104021676a4021412e94e042824ca82200421450c1420a32a210a008294410087c4aa15e80214510342843ea70805289548051cb8a28820142395101050932a2080508e1440508dcca880a101995
  | 5, 0, 4 => 0xc1420a12a195050829443f0a10a2be20142145104020a12a20284346544050829eaaf2010a095101421a14a0880528955e050850ca900ca821651010a0932a702843465459008504a8820142325
  | 5, 0, 5 => 0x101470028a2081f4a254805087dd28820155a55884028428a20805086944100a121a9c0a10f99584208051cb04685085144050010b29c201421a5384021412a2028e00294805085202900a4ca1e5
  | 5, 0, 6 => 0x105128932a1421432e948043e24f2900a1159e510c428a4ab1c4100a4d63050850ca885410b19520142148aa20805649557900a10fa8820048965201829328a4028e14794405087cca8b201421f5
  | 5, 0, 7 => 0x621420a3ca70805087d57850850ca8b201420a5104028494a402846479442140512a8820292895201420a74a2029a4a6544100a0d2a9c0a105195161421432a210a008ad480508524a86901420a5
  | 5, 0, 8 => 0x381421432a206850859444c0a10a2882011589542802143ca4020a127942843464f2900a1019e55e4028414a20284292d440008504a8820385095002c28414810a09327944050828ca900a38a1e5
  | 5, 0, 9 => 0xc1500414a20293286550860a1052882038a09510427842ca208053495443108284a9c201420a5201821f12a4030508ad441008c84ace20142145101424d32a003051c29041008c04a900c1470a5
  | 5, 0, 10 => 0x8e208051ca2080514494405085292900a10d1e50c10a0932a403051c51430428284ab10c1420a5041421432a4030508c943510a10a28808684995104023712a2029f4a6548500a10a28820101895
  | 6, 0, 0 => 0x20805265163882010a0968e20685085184100a10a55662403050851841008504d461042785085184100a10fb268420805082984172014237620182a0085184100a50fa56114c805085190900c1421460070805085144050850cb46
  | 6, 0, 1 => 0x402843e796b882014214610402944a65a10820142146105c804282584100a10a2c61040294149584100a3820a6004030428254002201421451040d8508518410901420a600208053e9548050850f9e6ac20805085184050850b196
  | 6, 0, 2 => 0x208051c294405220021460014214327944100a002146201421432798410b014214610402143e258431201421f6002080514954805085051e61042405085184104e1421461040084282584100a8021f61084805087d80080a512995
  | 6, 0, 3 => 0x10c4284286590af201421461040284296580082010f895002080508ad40100a1051e5622c805085188060a10a1f6104028428c984054010a19610402944a2584105414a2561084284286584050850c9d60020280085144100a382146
  | 6, 0, 4 => 0x40305087d441008504996002080508c944350a10a1962014214127984100850509620a828428798431201420a6b42080508c184050868a196002080508c14410a214214610402a0082984100a44216610848050829a388201421f6
  | 6, 0, 5 => 0x20804142548060a10a1960020284346540082014237520182842829800820142035822080428258410b814214610848200851845b20142146104028434658417201421f68e20284286580080850499500208051c514008621420a5
  | 6, 0, 6 => 0x104028428f580000c1420a4104028428ed84100a10d1460040305082944105410a096105c28428658431201421461040084285980060a10a1951040085087d80060a10a0a58e208050829845d2014214610848050851800842802145
  | 6, 0, 7 => 0x10400850829af882014214610402141355ad082010a09610142143e6588060a10a0962019505085180082010a09510402942c9584102210a0960020685085144010a10a196104028429798417201420a61040685085184106a142146
  | 6, 0, 8 => 0x1040284146584212014a25610402843e258410541421f6c22080508518421201422b6101421414658e080a10a19610400a00851a088201421f61040284298180080a10f99520142142c7984100a10f9960020805086960c720142146
  | 6, 0, 9 => 0x2018284285984050850499610a8284286590900a10a1e638402842865841002148946b420805087d8405c410a1960020805087d44100a4421f68220805082984312014a2560020284146544172014894610402a02895a0880a10a196
  | 6, 0, 10 => 0x10402842991ad080a10a1960020284286544052210a196104028414258410541420a610402842865800820512895004028428e958900a10a1e61040284298da3882014216638208050851801c0a10a195002082a085948054010a1e6
  | 6, 0, 11 => 0x4312010a0961041505085184100a10fe761040293085184100b8821460420805085184212010a096b4208050829846620142146004021412794008201420a51040291082984100a10a656
  | 7, 0, 0 => 0x20805087d44100a10a1f610400850851841720142146004030508516388201421460020804282544312014214610402a008518421201421460040284287940082014a25510402842859ad08201421460020805085144100a442146
  | 7, 0, 1 => 0x4100a10a096104150508518008201420a58220805085180080a10a1951040284286584100a10a0a6
  | 8, 0, 0 => 0x820142145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5637b18ffc25800dc0e91826c37040a9f84e7fffffc60df0fd1837c3fc60
  | 0, 1 => 0x7536df8f7c3fc60ff0ff1815b1ec60ffc96001581ec6023f16e7fffe5800
  | 0, 2 => 0xff0fff81501a460dcfe91fd5b1ec7cdf0fd18083c039fdfcff1f3fc3ffe0
  | 0, 3 => 0xa9384e0c001a7ff00c00073ffe581fff0ff1815bdec7f00f0007c83c0b9f
  | 0, 4 => 0xdf0fd182a42138064f23effffe5803a9384e03fcfffe3ff0fff83703a460
  | 0, 5 => 0xff0960037c2580000c0007003c001f5607b1837b3ec7c20f00e7ffc3ffe3
  | 0, 6 => 0x5607b183ffe581fdcfe91fc00000009b0dc102a421380ffcffff15b1ec60
  | 0, 7 => 0xff0ff183ffe5b830030000fffe580021304e0c001a7e0a9084e015b1ec7f
  | 0, 8 => 0xfffff1f3ffe581c00000e7ffc3fc6056f7b1ffffffc60fffff180001a7fc
  | 0, 9 => 0xdfcff1f3ffe581f56c7b1f37c3fc6000f00e7d5bdec7f00069f83783ec60
  | 0, 10 => 0xffffff83ffffc7c23016e000b0481cff0fff8003c001cde0fb183fc3fc60
  | 0, 11 => 0xfffffff003c001fffcffff37b3ec7cffcffff3fffffe00000007f7c3f460
  | 0, 12 => 0x88080003fc3ffe000000e7c83c0b9f00000e0e6ff705ffffff18080c0383
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x931b24f8000000fcae09a86d77145fffe4dbfffc0068ffffcdbc0037d90
  | 0, 1 => 0x159045a46d77dd5e001b2405b00068f6c000000006c900351f657ffc0000
  | 0, 2 => 0xfb5fff545200068e35e08145b06cfc1fddc5b7928822a1fddf7f7803ff90
  | 0, 3 => 0xe93e4c0c003ffff16c001b3ffc006fe00e08007fc6cff1ff001bf8088e92
  | 0, 4 => 0xe00fcc03a479301e4a23aebffc0003e93e4c0380bff92fcafffeb8038200
  | 0, 5 => 0xfca000006d400001fd001b40d400051481b3e3fbbeefefff209bf803ff93
  | 0, 6 => 0x1241b353ffc0005fffe09bc728006a1ffdc5bf8039300f6cffff05b06c90
  | 0, 7 => 0xe00fba43ffc82020930000fffc006a01104404003ff90e82e4c085b06cff
  | 0, 8 => 0xfff1b3f3ffc006c000ffe5fd20006816e1b3fbffc6c90fffe09a8003fffc
  | 0, 9 => 0xffffffffffc002a1ee1b3fb803ff901ffe4dbc5f46cfd000fffebf2beefa
  | 0, 10 => 0xffffffebfffeefe0001f6400906c94fffffffc7fc006ce00fba438000000
  | 0, 11 => 0xfffffff0128002afeeffffbdb3eefcffdffff7fffff90000001bfed7f345
  | 0, 12 => 0xe82e080bd23fff80001f6540000c90000e4c0c7ff716ffffe08038088202
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 104 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 104 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 104 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 104 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 27
  | 5 => 225
  | 6 => 236
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9b6f594df6b2ff2d77d7777c7cab67ebef7770bbb2f8fe4b1ca55ada05be59c941e23679254000e8c38b1348832ff0d821a734a81070db075e673cf5db4cd5456f1cf685329e8414b86ddf64637875b3ce5f2822e51782a2c552d8e1f261ade1b994d0e149b35cb0a448396
  | 5, 0 => 0x40599b893f03ef933d8a7e9e3cfef8d33ce5f2823a0b656339ce784a3966549737865c163594ab20358fd4913464bc6534640a8a329a222531a80ded2f4793972f215cb52e9fc8ff2dec53182c2f71302c298d462a63c2a82a3a5d1529c6e2b2295a5ffe286a9e5026bb4d8226b676f32551b65023f4854e2395a0e32348de192304ddb82298535c21e1707f21b7092e2061a483202c9e271fc687291e03d84a1d263fb51c2b91e01b4956ba19e903a1192361bb17cbe56316b2f52315c7fb381466b55f12986489100328210f0260ba0dcc620c0ca547050970e87a091be09c088bcf9a0658de2f04ac3d3b0330bcc602f5773902a7710a01b0f0ca01ac4e4e
  | 5, 1 => 0x9cc8465c9b7d85019b34e64494b85f899473db8292949db79179596a91715b769113e543903217068fd7308a8f5fb4df8ceb9c20897824d389275a398832ff0d869f5b9a86592fb584e5d0f282d368a181d2e59e7bf4df69777c7dbb766c204b730a829272724afc715d64c870af01267042ecb57025b56a6fb176fd6ecbae436e9b4a636e5a87dc6c45a7336abd31d2699167cb68a4bde0672ae896663a919f64e4939764e21b6664caa73c647aab24642394a4641c84cb6274d204623e14e2620001ae5fa00ccd5bf39d3a5bafac8c5b794efd5aa1df3d56370fcf536bac1a511efd44501afa8a4d50896b480b13b74789dde645c9f76b45b931f544c40fa4
  | 5, 2 => 0xdf9c6b7fdde9aa2fddc13115ddb676d6dc0d00b1da8ccf57da75e7a6d99f470fd97fc8e3d88f1b14d8489458d831238dd5a2031ad4e04adfd4acd8e6d3c0077ecfef02f3cf80b473cf7e460ecf620141cd8f6148cd16b6b2cc4c2022cbdfaa51cb41fd06ca2b79edc7790d20c75de64fc5d37b48c429c98dc4034cd6c3fa3775c27ee988c24164b4c1c13b0fc111a5c9c0ccab5abcfc9b46bcd3013cbbbceac3bb54b5b0b7dd73d4b6d83db2b686c0b6b4a6cef1b3a58beab2ada7ecb24cc05db0c56063aead4d80ae233da8ac4d589faa414c7ea98f71cda8a0e90ca7d46140a6f5d577a6d4bbe2a54983bca273290ca1e300c5a1841c5aa0eb213c9f5af7b9
  | 5, 3 => 0xfb8047a9fb64177ffa72ae02f91b31aaf840a0b2f51a150cf4a8dc1cf452b6d3f3d4ef46f35d8c9ff353adf7f0dd32ccf0849a02f0831d82f051ad01ef2fc12eef290268eeea09a6ee7558daedcc4aeded06ac38ecb908c5e9ee5edde97dba26e4fac21be4d6b3c9e2b01c15e272627fe266222de1b19156e13f0746e0dd89d7e010ac08
  | 6, 0 => 0x41a37f503f6af7753e7591563dffed743d5622633d45a29b3ce606333ccb86da3c55fb053be970a93a9ef4f83983e33f396d0f6e385ec8e536af15f834996d14346ace1630d9886e3060454f305ed37a2eb3dbda2d2ec19c2cc19fda2b11d46e2a9d977c28d369af27a96b342788084a25f66452251b493a24bd8a782432575c24076732226cfde9213b33881f67255c1f65d2121ea56eaa1c311d641c2d5a561afd6b9b170178b315ba0beb1550288014ecd21f134e83c4125ffa721227ae8811ae1fc1104786800f0260ba0e6d31dd0d6ebd470ca4cb440bbb60490a625f7c09d5b74f0931029206b4a1570657c9850620e99a0447e24703876782029e0a34
  | 6, 1 => 0x795292f678f12a1a7713062575b96b5373f2fc8a7361c2ea734caeea71f4eae17010d4096ecbae436d380ad06cb2dc486af9280768cd907768b6b4d468420393638b81de5fa23d215fa00ccd5f90f1ee5e63dae35dd032dd5d06a59a5cf4d2525bafac8c5b7c3a935b725beb5af908cd5a4076615a1c091959092ccc58f1d00358550ce05708b79a56fd873c56370fcf552b40bc53de039150fd74fb501b71054ee98b7b4ee5c86d4e02288f4decfdf44db5d9b24d507cb84c80fcfd4c2c264e4c0bcfb04bbcd9454b7aca9c4a25c11449ce25c8494e4b3548d48d6a48727a0246fc9e734638bc0344dace2543e5a6ea43cbfcf34370c8e142ab3da941bbbb9d
  | 6, 2 => 0xc9193029c84a408cc5dd817cc59e75ecc5700b44c4261685c2e08f1ac025d92fbf67a6ecbd59f062bc640ccdbc5f363ebbe5f767bb78fa15bb341e12b960281ab8ac1506b5f0be62b3e83135b2a3e9edb1857134aa1a58f5a9833453a967b509a828d88ca5a38837a500150fa4a5e337a3ff4a9ca3f04d9fa30732c0a2c94220a1e300c5a1841c5aa15648f79ff078e79f150c9a9db359149dae82859d544d899d1f6fec9c836a599374a8b293621e3d92e607d592cc13e3925c6e2e912c7f738ec3f0f58da5724889a9dbc08902944a8850daf381729c498114018c807c05e37f95e64c7ebb14a77ea399d07e3338b37cdff2217bb003667a230fa47990861f
  | 6, 3 => 0xff8168a2fdd207b7fc9147a8fc4496c0fc34942dfba20aa8fb02aea3f9248aaef61500dbf33df63bf1098be0f0dc2aa3ef6113a7eec460d1ee31682cecb908c5ec490353ebb17d13eac8395de8c92918e6e07e95e59d0667e17805f1e13f0746e021f484dd329d31dceac13fdc502ae6daf47542d9ec5d2dd929f383d7735298d6e04b7ad6572792d57ca830d4ec02b3d2dbdfc6d2502e8fd0fd7416cfd7de03ce1d5439ce10085dcdf7ec3ecdef792a
  | 7, 0 => 0xbc640ccdbb341e129d544d8989a9dbc07a230fa478f12a1a6cb2dc48638b81de4638bc033d562263
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1840a00062031220080c000e10000000000000c1000000840c00021000002840c00000020000000c00021020001840f20802030020040c000a1000002840800c010000000006000e2030c02880048c020000200408480c200800188083880202c003880144c02000032040704c02008120080b000a200
  | 1 => 0x61000031440c000e1030032040e000a203c00188000008102000000120480203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x41032c02832440c40032000c71830c51030c2040
  | 5, 0 => 0x44939135d71b69954d35161735625550e4d24503ce34934c
  | 5, 1 => 0x6a07d138d6563920d235a5d824959c35640e44e44d45e40f
  | 5, 2 => 0x35334335844d84e6d534d6cd60e3955d16e134e35135169c
  | 5, 3 => 0x24985135864f40e24e34e38e24964e6d471b85c84e7d139b
  | 5, 4 => 0xd72496c344e36111214d3517d43630ce2495ce3a145b882
  | 5, 5 => 0x24a4db88944d70d40d2490cd24961f38d0d039a70d34f60e
  | 5, 6 => 0x4cd46139b6ce0d240e6ce51a48e3646cd71c38d38d01b351
  | 5, 7 => 0x15
  | 6, 0 => 0x6656d67d172699b5956d735539b5665654216d66156cd6d5
  | 6, 1 => 0x5554cd55384d5566576166d535b35b6d885b35554e6cd6d6
  | 6, 2 => 0x55185b35835772538d95b39b6d66d86cd35685b45635b71b
  | 6, 3 => 0x55b85554d3db6db59b3a786155c38d85435654d455395361
  | 6, 4 => 0x45b5563513559916dba0d5d744d6db8556d56d525b659555
  | 6, 5 => 0x59086835b6db4db54d8565686d56d56556d56d559535c59b
  | 6, 6 => 0x6d059b55b8556d385b58d5576e655586886134d5654216d5
  | 6, 7 => 0x85984d4d342155b54d
  | 7, 0 => 0x55559b55b6d56d5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 176 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 189 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 189 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (1, 17), (4, 12), (4, 36), (5, 13), (5, 21), (5, 37), (25, 9), (29, 13), (16, 17), (16, 24), (25, 17), (49, 17), (20, 21), (20, 28), (20, 52), (29, 21), (53, 21), (25, 24), (29, 28), (32, 36), (32, 40), (33, 37), (33, 41), (53, 37), (57, 41), (61, 45), (48, 52), (48, 56), (53, 52), (57, 56), (61, 60)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 5, 5, 5, 25, 29, 16, 16, 25, 49, 20, 20, 20, 29, 53, 25, 29, 32, 32, 33, 33, 53, 57, 61, 48, 48, 53, 57, 61]
def r2sG : List Nat := [8, 9, 17, 12, 36, 13, 21, 37, 9, 13, 17, 24, 17, 17, 21, 28, 52, 21, 21, 24, 28, 36, 40, 37, 41, 37, 41, 45, 52, 56, 52, 56, 60]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [67333226235912]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 3
  | 5 => 12
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6a6755a02e82b16520e38488
  | 5, 0 => 0xf71871df994db78c8ed0f67876b8825072d594b53b4929af31953ae52bddcd1520e38488117827ee0d5c65d20182928b
  | 6, 0 => 0xdda09adc788d02856921a5eb390efd912da9fcd21e3ea038
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8888cccc888a22200002222000004040c0c04040c0f232303032323030cccccccc00000003300330033003300c0c0c0c0c0c0c0c1111333311113333
  | 0, 1 => 0x88880000888a2222222222222220000cccc0000cccf333000033330000cccc4444cccc4445111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x326543240432104
  | 5, 0, 0 => 0x3218b53216053921c5321cd53a24c50324643216b53a24650321043a2105392185372165
  | 6, 0, 0 => 0x3a21c660321cb53a21cb637a21c6003216403a2165
  | 7, 0, 0 => 0x3a21c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffcffff373878cc0063c0180fce1ff3f8fff21000630684c02942f85f031e1ccff
  | 0, 1 => 0x30001cdcf9e33e600f0007fff87ffc03fcfffe323061cc19
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffcffff300019d1114a9012075ab7f6fcfff080486b5622caeb56f85f1fff98bbb
  | 0, 1 => 0x1f0007440f8677e607f001ddfc07ff113e0fff8bbf0798819
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 19
  | 5 => 40
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8ec2b079
  | 4, 0 => 0xec97f617e8d9067ad31593c9ce1703739ee2e0839b8928c35e0461395aeb2367597cbb4e513de8ef506f226d4e4113a44d1cc1de3b4929af36097d4633db6e7d2da9fcd2262494c906fd9b3e
  | 5, 0 => 0xf95e6e61eeb9a0b8ede1dae1eb9d8f5de33f72c1dadd7bbddac01241c5afca00b8c06905b0f9f4caaba958cd9a3f766195121869901fd3478df1c47e8db2fb438d74c8a68b84ec7a8b31e16b823037177dce12c67ced72db6b0b5371653667d861c1332d5bfdbe7b557334044441741442cff59040a1e6c732eb0d1330fc8bd62f3ba06f25c08170237fb07916bb06970fb260d80bb2578b0231f0340003e16b
  | 6, 0 => 0xe8865fd0e335c3d3cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b479dde1938a29818cff9f0a7a5c6096782e51cd6a777819653667d8433ec29136487f0130ead9672f8f293226460bbe1acbddc71944d73e1269e6c3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200050800002840400000020002101000408100028408001020200081000040081000000000100200008010124401011220080689004043880200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xca6188a2294412848300841
  | 5, 0 => 0x39c8721caa4bc8871c8d6116a3948b4a927220e5
  | 5, 1 => 0x390a421ca7
  | 6, 0 => 0x20d6c0cd6c1b0819ad336106b4d0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 0, 8)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (1, 17), (4, 6), (4, 12), (4, 36), (5, 7), (5, 13), (5, 21), (5, 37), (25, 9), (27, 11), (29, 13), (31, 15), (16, 17), (16, 18), (16, 24), (25, 17), (49, 17), (50, 18), (27, 19), (51, 19), (20, 21), (20, 22), (20, 28), (20, 52), (29, 21), (53, 21), (54, 22), (31, 23), (55, 23), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (50, 34), (51, 35), (53, 37), (54, 38), (55, 39), (57, 41), (58, 42), (59, 43), (61, 45), (62, 46), (63, 47), (48, 52), (48, 56), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 4, 4, 4, 5, 5, 5, 5, 25, 27, 29, 31, 16, 16, 16, 25, 49, 50, 27, 51, 20, 20, 20, 20, 29, 53, 54, 31, 55, 25, 27, 58, 29, 31, 62, 32, 32, 32, 33, 33, 33, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 48, 48, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [2, 8, 3, 9, 17, 6, 12, 36, 7, 13, 21, 37, 9, 11, 13, 15, 17, 18, 24, 17, 17, 18, 19, 19, 21, 22, 28, 52, 21, 21, 22, 23, 23, 24, 26, 26, 28, 30, 30, 34, 36, 40, 35, 37, 41, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 52, 56, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 130
  | 6 => 880
  | 7 => 1256
  | 8 => 302
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xafed40feaa8cd9378aae8ea23b55a96a097cae99
  | 5, 0 => 0x7e299c607e15a0af7d1ad5dd73e56393739cbc5972db9f5a71d8284e70dc078070c961cb6e0cdaa46a07b09b6685751a6571bc3564032628609dce795e55de145ccfa1b65a5a132a56473c1355ca1cd55462d1f853a3e40c5109fb1150d414694fe79ce24f8cd8b24e437c454a8e67a949ed760149208c1548f563d643aacec4400571a63e9ed1703e8c18f03ca88374379018c535ede80634af332730e2a81830c356fc2ee90d062e6531b02ce6a9a42bf89e3e2bcfef962a02a91d299c73f42984e1f728d42c4028367d9527620d0e239a85d11e2bf42e1def67d61d7e7dcc1bc771ce1ae5a50413a42a87126b5e3910da3ae50ed5bfce0c2c828b048de39a
  | 5, 1 => 0xfcaf1ef5fa785f7cf81e9277f6e42b60f418188cf204a896f0c6f7def090dae5f05daae3f012ba84ee83ca36e716a789e2da1461e220ed42e14bf9bde067d8c0dfbfec2adf0c4c78dd7f62c4d9676f29d8fead3dd66dba3fd635d3bdd30ea9c6d249fc4ad09e4429d05353cad01e36c4d00146dbcb9c29d2c981bf19c8c2017cc80c3c45c71a2856c631bec4c0d1715cc09b9241bebbc47dbd143a5cb7bad9f3b6ff1c31ae220ca0a93fe328a8a2347da6b518b7a653c067a57f33fda4063cb9a2f12c1da1fbfc3fa133718da06bd9f39e5ac7c89b515bec9946bb7795afa4f491ffa75190d1103a8ad76ff98935be1c843a08cf83d624e581251a4c80639b2d
  | 5, 2 => 0xff22d617fcc858c2
  | 6, 0 => 0xefd143c0ee65b990eaa05820e8372af0e46ee300e2351340e2146200dff82120d70ad190d60b27f0d2893920cb8d21d0cae0d710c6407dc0be946530bc500b50b51386f0ae80ffd0a810e390a0ee6d009bc920709bbd816093ccf4c08f12b6408ba3a1008ac8edc08a5139b088cedd708827fad08811ef408707bd208705ddb0830cc9d078579ab0759b96b06f34a7b06db73f5061ec7a90612a2ac05f9e29105250efe04f89de404e24b6f04dc272504a5bfb704701b92042dd472035a189a0319cf0c0301199b02c933190272d9a4024712d80242fc30020b623c01e272b901a1cd86012213f201034b7500b93685003609f00020cd9d001cea48000a7078
  | 6, 1 => 0x21d8ecbd219e3f7121864154213a198120fcc60520e1297420d921aa201db37f1ff1e3f51e8d52c71e08e4c21dc207701d83ca841d31115a1cafcd591bb9f6c01b765b361b663ed11b1503341b086a1c1b03b6891af56c211af1884b1aca34121abd4bb81a8a31b31a746ad51a660f961a3d012419cff154195c25f519504bf51832bcdd18319dc41822cd8c17fbdcbc1768b3491754c6fb17505a301653c4fc1620b2a915bbdfaf159a30701557aae5142062d613c8854913bcc61c13b78cdb13adf7bc137b7908131cc85013117ea012f1e78d12e14270128da6e912875f03123931b21206649d10c5d7920fb71aff0fb4d6910f6b431e0f3b19ef0f24e724
  | 6, 2 => 0x345153be33fcc48d33dd2d7a33bf6f82333bec7833288b0632ddcc2d32b37f683296f608327f64163269745f3209c3cc31eb1f1c319865be3188a82930d0e7f730688ded304efedd301770472f4c27a32f3aa9432e39d4f62dfa56b02deee4972debfe322deb8c552d88a0c02d6f6cc82cb046a22c77bcaa2c1fb7682acbbbb72ab3b9702a520aee28a3a14127fff7ff27f5688927e4d595273a388f271d4fe62709077926e7436b26d20e7c26cf282326620b562659a40626171af7261054eb25f6d21c25d2d38225b3fe50259033c32575dc7325482e2d25247027249b79c92448340723ec0e57235ce305234953f322f6a82922d3c4e021e0b40d21d9d0c8
  | 6, 3 => 0x49e5b89349abdd534968147649504f46492db86447e68fbe47ca54ae47bec87b479e97df46e21809466496c545f1d2d145ade4904516ee5f44fc357344b1e9d44448b9b5443f3e9143dcfda343d18b7f439b7ac9433dfa22424c63c74228065c41db520441d826a441c528a94126cadd412064dc411b790440d7d7133fd74fda3fba1ba73fa1571d3f7976743f55de1a3f2a9de83f1c86963ef9bce03e90df733d8f3b393d5997143d15e2353c1b91563bdd96eb3bd2c6a83b7d1aa53b308e5a3abc37383a6e02ad39ec9a3e39c1a41538528371384c5f0737e040da37dfb202376ad31937062fe535d92fb935b64a5f35b422c035088342349aa561348add36
  | 6, 4 => 0x5e4561695e2d01575e0dea5f5dafe6075d5b6f235d2e5c6a5ccb803f5c0439a35bf69d8e5b8e1bb45b5635325b2748eb5ad414f15a94ba395a8f2c0a5a5b692959c795e659bf986c599cb52358a1dd00589e91c25896dde458161349579d4fd35738c896569f21ff566807c6563b3e15560a65cb55dbfd1f5537d6d2552c6fe954fb016254026fb953f56c6a53d84dea515321f6514e1956513f3af951113d1750d3973b50a4fb1e504c9b224fde0d8b4fa2bed94f73da644f4fe1314f48ea404f258e044e83abf24e7dc5fb4de262f14dcc03fc4d1ff2134ccdeaf24cc9953f4cbc9d3b4c6d0f3a4bcfdc944bcabdf24bc33eee4a85b65f4a82c7324a3f60ab
  | 6, 5 => 0x6f58f1846eaac5956e474c536e2657906dd3dd2a6d6890156d59fecd6c20aa096bf248796be933226bd7698e6bcf3dbd6bc68d856b80718a6b2822246b0f20096ae95f756ac56cba6a857b8b6a7223ab6a0153b2695fe64b6903a2a868ca7a6e68c1f05d68aef262686fcfa06829b3dc67ecc2f5667b89e26663b6cd661467a165de5ea665bc40d06549feac650932ea64a6d1116499ee2364937611648d506e6471b8df64688049640dd4f5640a84c863eec3e56350b78e634f199a62cd95c862a7dfc5622259f861a039b7617f7d5360ce511760ab6dce608800475fb8a3a55fa0d4675f3c4d2a5f24cbf45f0a34595ef3c9055ee93e705eca0a935ea4966b
  | 6, 6 => 0x83ee054e83858d7e834473bc8328dc2d82c65eec825d7c3182365dcb821dfcf7821733e681d745488196b3bb81891135817f4afb8178f5c38136169e80e2afd980a2987a808c8485806c71ab7ff6121d7f794cde7f6bc6947e3f7c7a7de8fb6d7db6fcdb7d88ebb87d56143e7d2507ce7cf42f847cf246217ca2e0cb7bd9e4147bc03dbc7adbcf907a87fb107a367a3779d2660a79c55aac78a4424778951838782a975378240e8377efbb207742df6f7739821676cd369776a644447672753676360b0a762a2c5f75e576d97527448774f893b774d6127074c7126d72ef6dca71fae4ea71da795f70b5751b70800c2c704713e4703e2e2070311ce3702a14b4
  | 6, 7 => 0x9695e61a96053d6d95595f7594f5f19a94595dde93e72ff093bd90739306e8dd92bca19392a4c2c19286fd6e925c68ba924822c4920b0d6391e12e1f916609a190a8940790908629905df4b49007c42e8ff8c2168f85af878f4176b68f3516578f0780728e9a78868e8f081c8d7a67c78d79c5618d0646ed8bc342ba8b9f3fe88b8912128b75c0ff8b396a198ae93d708aa13e2d8a8bd3c589ba0a508944c8998874d7d5886ff63f884e8328882136ef881fe54f8811b1ce88050e1d8804c4ea872f0dac870b6f9e86b0ae3d866fbd0d85cddb7f85b310c185a5e4408566ef06855998d285568abc84f7b41884b6ff1684a852168476c50d841ab2b1840e6292
  | 6, 8 => 0xaa6ea393a9a6ff6fa989727fa8dfffcda8cd278ea843ec55a7dc88c1a79d40e4a78e6534a78906cea7725502a7563b64a7115df1a70575e6a6cdc23ea6696ed4a5b3e515a5363430a5247cdba4fb7fa1a470d36ba3b1124ca34c9d5ea30fc94ba2f96a56a2834ff4a26b1effa24961cda2003488a1745b98a151b6bda13545c7a0f8244ca0bc2fc3a09f28779fa8120d9f8ae0a09f77e2a59ebc5f909e66bead9e415a2b9ddf75719d76cbf09d18139c9d1678dc9d13f6189cdd57e49c2c34299b6f6d719b3464769af5e89b9aa03a009a9cb33499bd0b2a99ad77189907bc4098fef1d99896d7f49878928597ca9a6f97bc0aad979f3ed496e3c84d96d0bcc6
  | 6, 9 => 0xbbc0a45bbb432797ba58f30bba369944b99f1f39b8f3dfc6b85fa3feb841e606b80e2325b78677b9b780a717b773fb1ab771e6cdb762d9abb68300adb662ebabb6220147b5fbb771b5cb4dddb5b8eeadb5743a2ab55ec4a4b5400809b53f2d91b5299c59b4e609ffb451dbfbb4346eecb42dfcd3b3edf811b353b89ab34d1f33b31f3650b30cb774b2bcd41eb2adbb5eb25bc2c4b213ad2eb13f74d9b11ffe58b1155f52b1062ec8b0d2ee23b0819fd5af820378af715822af59bff8aeecfec6aeeaa0d7aebb92ebaea58bdeae57b51aae4cf411ad832daface37392ac826e83ac6c0f8eac463922abf2ec2cabdf0d12ab44bbb9ab37729faaedad98aabdc1d6
  | 6, 10 => 0xca1b09fcc9f478c7c96d19adc95fec6dc8db7e68c8cb3039c8b4d144c8437500c8418151c833decbc8245490c75e9dc6c74d6610c743236cc73b133bc720f4f6c6df2028c68c9066c647a380c61a89bec5f8dfddc422e59bc402e671c3ebe547c37d8d2ec37146bbc35664ecc315fde2c311c471c2e9d25ec25e6102c238982cc1fa7d18c1c5ae3cc1872fecc176fd74c16f5c4dc1593c72c0add7e4c09477dbc076268dc06e26c4c0456a9ac00d0e05bf9f8a05bf80a1adbf0dbf8cbf03f5b6befce039beea2732bebf4b2fbe9bbedabe8f5fc2bdb384d5bd60408fbd5111dabd1d10e5bcf13db4bce480d5bcdf2d5fbcb97ba8bc6ed483bc43292ebbdb7d12
  | 6, 11 => 0xdf4942a5df40f86ede361b0bdde36ecbddb8c8afdcefb83bdc488e5ddc28f74adb219883daea7e4adae0771bdaace2f1da83f116da1ec149d995553cd92d2bf3d90294ccd8564287d810d737d7e1153fd79ebb6bd7852006d7764e84d7449a40d740318bd70ba530d6f2128fd6d3beaed6519e6dd5cd3068d4a865b4d496ef65d37e4266d3310863d3225edfd2b5d3f1d293ee2bd1dba11fd1bed8ded1b8bdd6d18e0737d187ef47d14c0bc3d0d25c94d0bc9dfad090c928d044f370d0394436d027d924cf99042bce5c1ebbce2fada1ce296931ce115db2cdc9abd4cd70dbcbcd215fc2cd0a2ee1ccffac12cc5120b7cbbeb653cb780b12cb4022ebcae6a08f
  | 6, 12 => 0xf2ad3647f2a4324af2846906f2713185f216ff64f20c17daf1f85bc0f1630055f0e54b2ff07abfc2f0145544efca198eefbe5dccef90b3c3ef0537bbeeb4f1c1ee6e1273ee017f8cedd446fdedcdcb4bed786e66ed64d0b8ecb4ec0fec6603bfec534a6fec32fe97eb5ad69deafe0066ea80a165e9ed97c2e95b7a29e928f3b2e90f9a7de8fa658ee8eaf6cde8cd5146e8956ac4e881fb18e8134a83e805c6d3e7d32e12e794f372e74c990fe7441701e65b74c3e622b03be60fd2fae5d81844e5352a88e4f01c57e49d4e8ee47f20c0e3fb1262e3763f89e3251d17e3098086e21a3b07e20761abe1ce3c1de12a85d1e127b622e086bc66dfb289d6df5a8627
  | 6, 13 => 0xffe503c6ff9fd22bff9ad418ff7b3cefff62e385ff0a7194ff0316fafe80f1f0fd9c48a2fd1e88c9fd0e97b3fc568a30fc28ab84fbe9fb27fb3bdd95fa78c7d6fa1ad21cf9deee25f99f9daaf94acfaef8d39dbaf871b900f776c827f7576d90f6fb2bdaf658095ef64991f0f5fdb5def5a0b63ef591b2a9f58a996bf5851674f5585005f55560d8f54d0fcaf4bb8d9ff4b39367f46d9894f44750a0f3b49f14f3aecae2f394a44af3496006f32d3c19f316dd24f30c1971f30184faf2eca138
  | 7, 0 => 0xd4b6ee40d186e1f0d16ec7b0d152e4a0cfdf2310cec1ba70c0e0fa50bba01890b4b37440a668a080a51d1c70a2d480b0a2632930a200d4a0a1bf75d09a5fecf097f425508c04d1d083dbb8f07b7fb5607850d32076a18eb074a9e190737955b0721366606d1977a06c2272c06a947f106a471e5065a9a5a0620bd3c061ec7a905f81c9c05c241a405c0e5f605ad8c83056f9218053805270531dfde0527ddff04715e16041424720408974203d7f99c03bac9c50394931503824e660361e5ad034aa84a02dd53c802c7e1c602ac97280282eace0265ec620263fddc021a30de01dd076b012f02e4012a4ec10118105d00f3ca4900e24e8900bcc889000c4031
  | 7, 1 => 0x1a8c40601a76b50e1a1c165b1a0a201f197293191954cdfe19045873189a75c218917f941880e9fc185ae16017f0077617e17fa417d900ce17803e9d1751b79216c9ac7c165a2db316031c4915d111ca1593013315613a26155cb91f148f3e3a147c7b551429475b13deb8c6138bc72e131cc8501314cad612f5bc5712f1e78d12e9494d12dd98a112d4145e12a5b21f1289117b1231c29f122f0e7f1229b727122391de1210281711b78483119dd04e11845c721182c6e9116b45b311108452108dfb0010737b161068fb731042fee70fcf05c80fcdb3e10fb0fbd70fad36060f9362740f83d7b30f6446370f5e8c8c0ef455fe0ee65b990de050250dc46a8a
  | 7, 2 => 0x2ad714aa2abf74ef2a6a884229ebfa5729d53e9629979e4e297400f8293e105d28b6c72128acc3f328a3a141287b3b8a2841347c283bdc1f27a7040627872db92769357d271201df26dbc0be26ac2be3267ee6c025e5b38a25d9f48e25d1910e25714c412458196c23ef534823e95a4623d22bbe23b0b507234095ff22d3c4e022b7fe0e22b518b52299004d2284b33321a80e762181d30c213b82992117075420fb4f1320cb0c8a20b871ce1fce16b31fbbe0da1f9138c41f601c511f415ead1f1c9def1eb906901dfb45261de93ccb1de8a87b1de282d81dc6eb491d64beba1d05ad701c824ef81b8240731b5005df1b086a1c1af56c211ac426e21a957bb9
  | 7, 3 => 0x373e2dd737223166371bd762364c801335a4da96355a85df354c0f9d3532e67c35017f8434d3ac5d34c3851934b3dda73491b997347b5aa234321a273403b3df33dd2d7a33bf6f8233bc2613338baca1337098c03304013532f5b1f632f1e178328aacd03278a3aa326889ca3228d06732008a2931f3ad7631b64a83317940ed3141dd3a3120f06930f1c3a630ec4ec230b4684030988f17308f3f3f308a8d7e3039d3cb303247ff30239fd0301c9a442fcf65772fc5b03b2fa0d4092f6b818d2f4cd03b2f3aa9432ee11b4d2e4aff5f2e2b44da2d05800a2cfd4cb22c6de4ae2c002f4b2bf345f32bdc242a2bac739c2b6d142c2b1178802b0b53372af61e48
  | 7, 4 => 0x458ce263458c594644ad38f3448e9c834489c9a3444e189143f8662a43ce55d043a1de0c430988cc429e50b942881f14425bc251423d725a423d3c4e4227136541f8e2d841bf15a941953c0c417669594173da3e4159f75440b2af93406eef124038f65a3fc6f07c3fbcee743faaa6243f96f1e83f06abd23efb16aa3ee60e733e590d9a3e4848ff3e362a513dc8296e3dc651123db3cd263d7093d53d3ffca23cea94bb3cb7623b3bb15d483b80c1a63b6c748c3b5dde5d3b4344503b2c77b23a8b49083a7c283e3a67b0ae39f7320a39a6440b395f96ae395e790d3952aa083946f04e3918d83838f9f1d038879a07380acf4537ec5dff37b5a972377c2439
  | 7, 5 => 0x5073a025502eaa45502712395025ef305008758d4ffb3acc4f968dac4f83d5dd4f75793c4f5a6fd74f09552f4eec97cb4eae91df4eaa869d4e3ea2d24e26e7d94e1aa7d54e162c9e4e0fa8f84e0b8d3a4d5d034a4d5415874d3c625a4d3699634d194e6b4d121f5c4ceb75384cc3be474cc021bd4c585a194bd9cfc74bce85a34b5a26174b59e9114b210f854b0d0d604aee95694abd2b9b4a874bd04a058ddf49ffafd249e5b89349cba355498b14674957366b49473550491a0958490997204887d501486b9cc54819470e4804f0f947c2ddf3472fea2746f8474e46a5aa934697f60b4649a87f462fd8d94627e0b8460067fd45da715345b5059c4599525b
  | 7, 6 => 0x5cb2738c5c90af7e5c7bdf605c64fbb55c4e9cc05bdb091e5bb9c0fe5ba17ea25b96d7675b8d4f6b5b212d615aaa28805a8e3dc25a8a78315a7eec075a79a54a5a6ea6af5a6b4e8e5a656b815a5f46385a06035559f313b859d2e09259c808ea59b750da59b0e45a599cb52358ccc84858c7185158ab8d1058a0143c58405d04580aba2257a6a013578258d056dc016156a8a9fb569f21ff563e300a559f2394558b77de558166935539a68b5529dc4954c8529b5438ec195363e9975302a98252f39ba152f219fd52def36352bc8da35277ab61525c0e9b524b30b65247580751f0381351ccfdab51b23da8518fdc615171a2a850fc0177509d6acb50816807
  | 7, 7 => 0x6bd9db566bb879b16b7ee8ea6afb3f026af39b0f6ad542766ac0678d6a8a1f796a7530c26a625cde6a5f38936a31d7d769d7167669c5ee2469a941916986998d6930df5d691bc38168f036e668e2fc2568cdc736684231306799ca886773c1ad676ea3176746487b6722c01366d8601966c5123e667b89e26678e4496655cadd662141df655258d664a612bc644adac26412f44063f4ceb963df99ca63d803d463d45e7463d1eb70639a5bfb6390d3ff62d575d9628119d06245d4796241b5f7622d9ae5622d0e0961bfa8be61a039b7616c99a260ff7be260f2734e608375a0603fd012601407685f7fb7645f165cf25edf85f55e2b0c335dcc475b5cc5a5c9
  | 7, 8 => 0x783f599c77e54d0f77c7474e77c666a777b2125f777d31567754241076e199d176ccbe8c76b7686576b71ad4765f42f5765a0f5775c406ed75c117c075985b98755c77a17529fb5774f972b17450cb7a73951c98734d34767310265e72f451a372dce86d72dc8f75729292347251af6371faf6d871faf0d171ece1b871c71b6c71c12d5771afb5527171158971541dde70d5d98170d14bca70cd5ae4706960f6705402d670176ec06fe1c87b6fc727d96fc2e55f6fc2e2136fc1dd5d6f987e2f6f8df3716f72cbd06f508a4a6f3f30826ecf3bf56e8d7ace6e89a2ed6deaba066d3aa8d26d2479296d19a2926cd1684b6c9e3a186c4760526bdf2d786bdb5cfa
  | 7, 9 => 0x82d742e782b7dc9882b51ed7828b485b82771924825c2ade8232e664820384da81e0a19181a91615819b4b08819ab9cc819a19fb817986fa81715083816d22cc816cf5d78167be348160c73d81551847814c09da8147aab080f4d4d880e3c6c680a2987a8086b7e680762760801aad267fb1a60d7f348d087f2e03877f115c3a7eeda02d7eed37017ed849657e9f37be7e9e811e7e54dba47debd82b7de629e77d88ebb87d77b8657d6f894a7d6e9ad67d42df457d3455687c821d547c6b304c7c2e85b57bdb22907bac4d1a7afa5c747adce7bd7a9eb29b7a87fb107a6b9abe7a465f9c79f15f8f79e27bb279c81d307981f19c7913fea5789e7b0c786dfc59
  | 7, 10 => 0x8fb464b68fa6d0d78f70e3568f69047f8f4ddcde8f0596a88ef342fb8ee740ff8ed3aa658eb1aa198e8f081c8e6f71098e6302838e4b49138e23e19e8d95a0e98d7869e68ca1dd548be58ad68b90331e8b5806898b34a47b8a9bb92a8a7a9db88a278efe89c1bbc689b90d23896ae389894189468917649e88ee369588a97277888b0dc6887bae828856635b882c96a288013b6787af201c874a584a8743940187428a31870f8c9a86e3b0dd86dd8c7386d3c06a869ca76286767c0286659979865f7def85a3bc0f8574e5528539b2dc851ef2528507931584f3169584e0f7e784430e1383ff89a683ee054e83bb53a483b377ea838cae8a834bc15783346c0a
  | 7, 11 => 0x9d0420fb9ce0165b9c926e6c9c7a4f819c224ca49bd8f2ff9bd4a9df9b6f6d719b2dce579b2c44b59b2b31799ace43989ac5bc769a9d4eb79a56ee569a2089789a030f4099fe87bf99fc75d9995d02aa9947a0f398fd82ea98f5fe4c989b05a99865c5e9984429e79836ef2697ffd87497d1d21e974a5a3997356364970f84cc96e3c84d9677bd2a965c958995af214b9500463c94a11c329476caed94502a659445b554941f45fe9407d0e093c41c0193aa486f938673f4935a14d49340ec70933aba0792b1846c9247914a9239fb3791f0135a91cafb8a91b3d82e91a4fefe91a36be2919d043e90cd0e6890ae2800905656159007e3a18fcffd1f8fb9b388
  | 7, 12 => 0xab20a736aab8de38aab832bfaaae7d83aa996aeeaa7cb906aa452991a9e57dcaa96987aea91edd7ea91c9a54a8e6f272a84a90f6a83a05cca8359e37a82101fba80e2bfaa7b5d4dca78974f5a74ac3dca7352dc1a72e4336a6ea9da8a6602b3fa62086d1a60c73cca54b1580a4f18a74a477f477a468f3e0a419fe25a411ee8ba3e292d5a383bf56a3839c60a3625f11a33be304a30a0e8da2ac4ab7a28a69a4a2785d63a24c4c38a241a4fda1745b98a1687ceda13bd84ba1197445a10849b1a0be116ea0b0d0eba0ab506ca0840dbca06bbb55a05bb1f0a04cbae6a03a73ba9fb4b22a9fa3366c9ef465699ede3a489e2ffdbd9e2dbe589e2963479d537791
  | 7, 13 => 0xb954389eb9223513b90d0024b8d47297b8b815efb8b4c543b88ec8b7b88af7c5b81e088ab802dc33b7ae802ab7acd4f3b7401fceb732dc51b72bfc32b66db2f5b63f02efb61dd0eab5e1844eb53f2d91b46a8797b467f575b451dbfbb4122ae2b334208fb2f9adb5b2a00218b2634747b1eb51cbb1a60c98b0f356e2b09a7092b0901621b0860cbeb048b158b0316723b02b52ffb00f4313afcba01eafacb969af98b4e8af8ad50eaf4f6175af4456e2aee11953aedbeef0aeaa9342ae448bcfadf95653adcd7a96ad7136f2ad3be70cacd98761ac9f17cbac737897ac614bdbac5efcdbac0816faabe61769abdbb680abd61055abcc8859abc663efab40bcb4
  | 7, 14 => 0xc85246a6c8375860c7e93d08c7e3d975c775477dc722c4afc6b55f67c6a40ad0c69e7be3c6033fdbc5be1ec9c4cdd8c2c4bb59cbc48380a3c47ed87dc43d4267c364193ac3638169c32ceaeac23643aac1fd94bec1e22041c1d0ef29c1c5ae3cc1535ec1c1438dfbc10c93d2c108c354c093a4c1c033d3ccc0210169c01666bdbfe054e1bf8fc338bf7262babf4f14fbbf449ec5bf2dac83bf1f539ebee9f73abe5e60d4be4929dbbe1a2a96bdfaf221bdd94bcdbdc54dfcbdbafbd6bd40c60fbce2c1bdbc55608fbc3e1591bb9c4542bb6094a6bb0bfe56baf6fff0bad36796ba83957dba77465cba606b29ba567159ba312632ba1aaad3b9f8020cb9baf3f4
  | 7, 15 => 0xd5340983d5335dd4d5220327d51d6919d51a3e9fd4f171c4d4d7f2d4d4cd42abd466f399d440f37ad43ec294d4138bfad3eac63ed3d9ab78d3cbe778d388e184d35d4250d32f5de1d31ad94fd2f50777d2b65212d278c520d1d61c66d187ef47d1816841d176bfb4d105ebc0d0daebb0d008a737cf7ca7eccf73c5f6cef7f5b3ceef62dace8a9911ce7e9b12ce4e19d9ce4058d3ce37bae4ce361821cdebb28ecdc18071cdba5a30cd8a97b4cd58f545cd3ae17acd2585cccd197cd1ccd0ab72ccbf29a0cc7a28d9cc4e89a5cc3674dacbc9bfe8cb8775b1cb5012d4ca8e7a80c9f3d846c9d473bdc93615f1c91f5d7fc9026870c8c589dfc89d7b8fc88b6f27
  | 7, 16 => 0xdfc91f84df961ebfdf6c4d61df4ac80fdf4942a5df26c378df138139deef2220deea778ede9849e3de5a6baadd6aec7fdd2ae593dd0fb9f8dcfb6a0ddcb45465dca985b1dc733d9ddc4bda93dc447f56dc28f74adc0af2cddc04b77edbfc6670dbf38a0fdba0175fdb61d8e5dae3d806da551605da50817dda3e7198da2b4f54da1a3f7ed9fa4268d98a0fc7d920882bd8e66b2ed8ada960d8ac13ecd83e9696d823951fd8156ddcd80abb2ad7f9dca0d7e28531d7dce4b3d7a58e9fd7899138d78489b0d7802c80d73f0427d734ab98d730eb34d72b6c0ed70123abd6fbf4abd6b7954cd69eb6ddd6827ea1d5f60309d5b41e40d5920e95d53d21e8d534da56
  | 7, 17 => 0xed0fd5f4ed09f100ecc5cb2aecb8c241eca93937ec9bb7ecec87d0bfec32fe97ebec2872eba52384eaddda93eadc87a5ea8f881aea698b8eea4e9f6fea4a0cf7ea31a50cea181b8be9c4d5cfe9b07041e9a43147e935373ae91ae2a5e8e53c0fe8bab8e2e894ba39e7deeac6e7bd6f55e76c92fde7441701e72e13a0e7079fc2e6f6866ce6f44342e6cc40eee60d4725e5ea13f5e574e9d2e54b2a26e51820dde4dd6fc7e4c24696e4b2c0f1e4966ad9e437d42de414a759e3cc8b76e3a73d58e398d376e2c8a1c0e2aa89b4e283c095e24ebddfe1e99779e1c1513be153f1d6e13a07ffe11f19b9e0fc3670e0cb9acee0addcd6e0245a8de01ea943dfd4192a
  | 7, 18 => 0xf8d39dbaf8ab1084f8961f61f871b900f7c43d1bf7813a1af75b3d8ef675e2e9f66671a5f635a2a4f60c94a5f5471d38f545a6acf532c955f52f2ce4f4d2a7daf4cc96aaf4c296b8f4b303e2f4a423e9f49876baf467878cf421cbc3f4204212f41c0488f3e6b4a2f3a1c7bcf38d6f6cf38454f7f36d449cf34b22e2f2a7dc72f280ddebf22bae07f21939acf1fe0360f1da7bf0f1a7b5dbf1784439f1630055f1594b19f100029ef0bfb9bef0bf6798f0be3d76f0ba83bff05897d3f040433def95be8def7db586ef57b8faeee9f4a0eecaffd0ee7e9e40ee5fdd46ee2ae944ee28865dee091011eda96069ed8629efed41d782ed2d3eceed217aaded105b43
  | 7, 19 => 0xffff0634ffbea528ffbe385cff4a5af6ff2fa3bdff0a3806ff0316fafe6c20c9fe69f639fe58fe07fe461f6efdeaed64fd676c26fd44f826fd414fbefcc6eb4efcbedbcdfc91d61bfbf38323fbe9fb27fbe92245fbce9b1dfbc1bc8dfb6f852efb6b81eefb668744fb50f6a5fb43e5fafb2abd33fb26bad0faea6e76fa5d4e62fa54f1fafa2d097dfa0187f4f97d2043f91c22e6f9008fb6f8ffd0fff8eb63a8
  | 8, 0 => 0x368987d234bd92e3339b920632a7b16b31c32ec3315f0dca2fcf65772f164a2a2f1583e82eb1aa0b2c8995d12c321ad72aa9504828a5bcb427ded557273fec7026dddbc72595651923b78f481f601c511dbf2e791d3ebfa81ce606691b9b06e31b96e861196939d218ed5c08186b8f5c179ba5681723715416c885cc167506e1161ad83315303b8814e281d5147387c81439cce413b478a2131d3b5411f546a61106cdc7108a262d0ff454690dbed9ef0d4c5b2b0d2e3d660cda57470cd4669f0b0770120af1fed60ae68dfb0a5133e109efeca509d69a7106940e5504be9b5d0320d5bf02c7e1c6026f3bc201dd076b01c0cf2f01737d8800f26ece00851c91
  | 8, 1 => 0x6bf5ec266afb3f026ad542766a48894c6986998d690b818468364bbd67360e8c6722ad006521bac36438425e63e033f762740fe86271ccbe618ad0a160f5b6426091d258608a602b603fd0126013f4556001d5a75fb55da95ebd6c475d6720f55d3edab75cb7917b5c5f40f75c5597f65a910ab555fdc57d55da718055a8d8d053e9ff7852b2351451a2f1b55111b384509f8ca34df64e9c4afa316848be36e948a30f4846cd9c5043cfd02242de0743409f8ab44038e3473fbacbe33eca17bc3d7b1e3a3d4e78a53d4337b83d41059b3cc117773bcc4b8e3bb15d483b5dde5d3aefec363aef4c653ac228413a9cdd1a39dbea503889bf7236fa74a836de1e22
  | 8, 2 => 0x9b0132a1999e3acc98eb512997a2ad88979476b8966087349613053595feb81b95c8700794dbd1b4938081be917f8e9790dec3a290943691900cc7b68f0950aa8e9254528e6f71098e3118c78d8425078d452c7b8d29a2818c0b847c8969c355895dd9a188c8f860881c49d687a34c43878ced4e8646d6de85cf5b4385a3bc0f859d96c68513d73f84fccbd18402ce3783490ab0824f20f6816c4ed8813e6f72810644fc8077f71980067e947c3a52057b7c8fb07ab727867a98c0657a076bf279e8d72b7985c09778e4f5a276b73a4775aa92f9752fd48174e1c74f74289a00740279ad71e3fb21712a2db970227bd66f36b6b86ea16f056da70e656d7b8cdc
  | 8, 3 => 0xd51a3e9fd3f12e28d35f5289d304bc80d2c7c583d2598addd118e234cf584eb3cddc3d11cdc8ba32cb78c448caf302b8cad7f953c9983151c92fe007c66da089c66c1ee5c6579413c6457565c563420fc3827a75c3753fb4c2d474bfc2157f87c1ad5ec7c026c9e4bf75efa6bec4c482be871248bd880469bcd780d0bc41653bbbec788eba84354eba11faf3b9a45e1db7acf0edb6b375dab523cd87b141b29ab0b06ff8b0316723ae08364cadf62d26ad7136f2ad70b361acd99b96ab2fae5aaab832bfa8aceb64a77db8c7a6ea9da8a5dd0329a54e664ba3bebdf8a3ac4ce7a304b735a184c90da156df129e32a2319deb9d439ddb52d89cee05e09bce994c
  | 8, 4 => 0xfffdfc59ff7d1322ff0a3806fdf4a2a0fcf71076fb1f7172fab21684f98cef47f8ec2452f87f3071f8350b36f6c5c63ff6b22f67f6b00b97f4da989ff3c7c4c5f3bce318f1dccc71f1419069f029aa86eecba126ee18b783ec4ae460ec4713e2ebe13684eb6b0ca8eb5f51f7eb406b8feb0b7cedeace13c6e9877a69e8a202a5e892c0b4e6527f1ce46085a1e44b50b2e3bfbaace2ecd0b8e27df1c3e1c02f6edc95c869dafd40e0dad70576d71460e3d70ad8e7d5f72ec6
  | 9, 0 => 0xf61649e1ee12c54deab44034e92497e1c43bc065bc1d1430ba47a138b749d50ab40748eeb03b1c5fa423463090600b515d017f514e31041e46d957713ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf19570811167ebc1d0efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000fffefffcff00ff00fefefefeaaaaaaaaeeeecccceeeeccccffffffffff00ff00fff0fff0aaa0aaa0eeee0000eeee0000cccccccccccccccc
  | 0, 1 => 0xffffffff00000000ffff0000aaaa0000ff00ff00ff00ff00f0f0f0f0f0f0f0f01111333311113333ffffffffaaaa0000ffffffffaaaaaaaafefefcfcaaaa0000
  | 0, 2 => 0xfefefcfc000000000000ffff5555ffffaaaaaaaaaaaaaaaaffff000000000000ffff00000000ffffaaaa0000aaaa000055555555555555550003000300ff00ff
  | 0, 3 => 0x1010303ffffffffaaaaffffaaaaffff000000005555fffffffcfffcff00ff000000ffff0000fffffffffff000000000fff00000fff0000000ff00ff00ff00ff
  | 0, 4 => 0xaaaaffff00000000aaaf000faaaa0000fffcfffcfffcfffcf0f0f0f0f0f0fffffff0fff0fff0fff0fefef0f000000000fff0fff000000000fefe0000fefe0000
  | 0, 5 => 0xfff0fff0fff00000aaaaaaaaaaaa00003333333333333333fffa0000fffa0000fffafff0ff00ff00fffffffcffffff00fffc0000ff000000aaaaaaa0aaaaaaa0
  | 0, 6 => 0x5555ffff5555ffffaaaaaaa8aaaaaa00ffccffccffccffcc0000000000ff00ffaaaaaaaa55555555fff0fff00000fff0fff0fff0000f000f5555000055550000
  | 0, 7 => 0xffffffffffffff000005000f00ff00ffffff0000ff000000fffe0000ffaa0000fff0000ffff0000ffff0fff000ff00ffeeeeeeeeeeeeeeeefffefff000000000
  | 0, 8 => 0xabab0303abab0303aaaaaaaaaaaaffffffffffff0000fffffffcfffcaaa8aaa8fcfcfcfc00000000fefefcfcfefefcfcfcfcfcfcfcfcfcfcaaaa5555aaaa5555
  | 0, 9 => 0xffeeffccff00ff00f0f0f0f0f5f5f5f5ffff0000fff00000ffffccccffffccccffff0000ffaa0000aaaaaa00aaaaaa00fefefcfcaaaaa8a8ffff0000ffff5555
  | 0, 10 => 0xffffffffaa00aa001111ffff1111ffffeeeceeeceecceecc000f000f000f000fffffaaaaffffaaaafffefffeffaaffaaaaa8aaa8aa00aa00aaaaaaaaaaaaaa00
  | 0, 11 => 0xffff1111ffff5555777755557777ffffffffffff0000fffef0f000000000ffee0000ffee0000eeeeeeeeee00ee00aaaa5555aaaa000000000000ffffffff
  | 0, 12 => 0xfcfcfcfcfcfffcfff0f0f0f0fffffff0fffef0f0fffef0f00000ffff0000000001010f0f01010f0fffffffffffaaffaa0303030303030303fafaf0f000000000
  | 0, 13 => 0xaaaaaaaa00000000fffffcfcfffffcfcfffc0000fffc0000ffffffffaaaafffffafaf0f0fafaf0f0cccfcccfcccfcccf0000ffff0000aaaa0101ffff0101ffff
  | 0, 14 => 0xfefef0f0fefef0f0aaaaa0a0aaaaa0a000000000000f000faaaa8888aaaa8888ffffffff555500005555000000000000fffffff0fffffff0ffff1111ffff1111
  | 0, 15 => 0xfff0fff0fffffff0ffff0000ffff00ff05050f0f05050f0f000f000f00000000ffff0000ffff0055aaaaaa88aaaaaa88ff0fff00ff0fff00f0f0f0f0ffffffff
  | 1, 0 => 0xffffffffeeeeccccaaaaaaffaaaaaaff00000000555555550000aaaa0000aaaaaaaaa8a8aaaaa8a8f0f0f0f0f0fff0ffeeeeccccaaaa00000f0f0f0f05050505
  | 1, 1 => 0x5555555555554444000f000f000f0000fff0fff0fff5fff5eeeeeeeeeeeeccccfafaf8f8fafaf8f8ffffffffffffaaaa0000eeee0000eeee000000000000ffff
  | 1, 2 => 0xfffe0000fffe0000f0f0f0f0fffff0f0ffff0000eeee000000030003000300035555555555550000fffcfffceeeceeecf0f0f0f0f5f5ffffaaaaffffaaaaaaaa
  | 1, 3 => 0xffff5555ffff0000ffff0000ffee0000fefefcfcf0f0f0f05555000055555555ffffffccffffffcc0000ffff0000ff00fffffffffff0fff05555575755555757
  | 1, 4 => 0xf0f0f0f0fafafafaaaaaaaafaaaaaaaf5555ffff55555555fffcfffcfffc000001010303010103030000555500005555ffffff00ffffff00f0f0f0f0f0f5f0f5
  | 1, 5 => 0xff00ffffff00ff00fcfcfcfcfdfdfdfdff0fff0fff00ff00aaaaaaa8aaaaaaa8ffffff00ff00ff00aaaa0000aaaaffffffff0000fafa0000eeeeeeeeaaaaaaaa
  | 1, 6 => 0x5555554455555544aaaa00ffaaaa00ff5555444455554444ffffffff0000030305050f0f00000000eeeecccc00000000000f000f000a000a0f0f0f0f00000f0f
  | 1, 7 => 0x55555500555555000011ffff0011fffff0f0f0f0f5f5f0f0aaaaffffaaaaffaaffffaaaaaaaaaaaaffff0000ffff1111000000ff00ff00ffaaaa3333aaaa3333
  | 1, 8 => 0xaaaaffffaaaa0000fefefefefefefefe1111111111111111aaaaccccaaaacccc0000ffff0000ffaaaaaabbbbaaaabbbbf0f0f0f0fffffafaffffccccaaaa8888
  | 1, 9 => 0x5555cccc5555cccc555555555555ffffffffcccceeeeccccfff0fff0fff0ffffffff0101ffff0101ffff0000fffa0000f0f0f0f0f0f0f0ffffff0000ffcc0000
  | 1, 10 => 0xaaaaaaaaaaaabbbbffffaaaa00000000fffafffaaaaaaaaaffffffff0000000feeeeccccaaaa8888ffff0011ffff0011ffffffff0000aaaa0000ffee0000ffee
  | 1, 11 => 0xfffffff0fefefef0fefefef055555555000000000000333300003333aaaaababaaaaababfffafffafffafffaf0f0f0f0f0f0f5f5aaaaaabbaaaaaabb
  | 1, 12 => 0x55555555555555005555555055555550aaaafffaaaaafffaffffffff01010101aaaaaaaaaaaa8888fff0fffffff0ffff0000fff00000fff00000555555555555
  | 1, 13 => 0x5555000000000000000f0000000fffaaffaaffaaffaaf0f0f0f0f1f1f1f10000ffff0000eeeeff00ff0fff00ff0ff0f0f0f0f0fff0f0fcfcfcfcfcfcffff
  | 1, 14 => 0xfefe0000fefecccccfcfcccccfcf0000ffff00ffffffaaafaaafaaaaaaaaf0f0f0f0f0f3f0f3fffffffcfffffffcaaaaaaaaaaaaaaff5555ffff55550000
  | 1, 15 => 0xccccffffccccffffffffffffffffccccfffcfffcfffcccccf0f0f0f0f0f0f3f3555554545555545400000000ffff00000000ffff0055fffffffefff0fffefff0
  | 2, 0 => 0xcccceeeecccceeeefffffff0ffff0000ffffffffccccffffccccccccccffccffffffffffeeeeeeee00000000ffffaaaa000000ff000000ffaaaaaaaaffffaaaa
  | 2, 1 => 0xffffffffffeeffeefcfcfffffcfcffff000f0000000f0000ffffeeeeffffeeeeffffff00aaaaaa000000030300000303ddddccccddddccccffffffffffccffcc
  | 2, 2 => 0xffffffffffffffaaffaaffffffaafffffffffffffafaf0f0eeeeffffeeeeffff00000000000000ffff00ffffff00ffffffffffffccccccccffffff0000000000
  | 2, 3 => 0x330033ccccccccccccffff0000000000003333ffeeffeeffeeffeeff11ff11ff11ff11ff00ff33ff00ff33ff00ff00ffffff000101010101010101
  | 2, 4 => 0xffffaaaaffff00000000003300000033ffccffffffccffff00000000aaaaaaaa0000000000005555fffffff0fff0fff0ccccccccddddddddff55ff00ff55ff00
  | 2, 5 => 0xaaaaffff0000ffffffffffffeeee0000ffffffffff00ffff00000000111111111111000011110000fffefffefffefffefffffffafffffffaaaaaaaaa0000aaaa
  | 2, 6 => 0x8888aaaa8888aaaa00000000fff0fff00000005500000055ffeeff00ffeeff00fffffefefffffefeffffffff1111111100000000ffffff00ffffffaaffffffaa
  | 2, 7 => 0xffffaaaaffaaaaaa0000000000ff0000ffffccccffccccccffffff00ffaaff000005000500050005ccccddddccccddddaaaaaaaaaaffaaff0000111100001111
  | 2, 8 => 0xccccccffccccccffffffffff000000ff0000000000550055fffffffffffcfffcffffccccff00cc00fffaaaaafffaaaaaff00ff55ff00ff55ffffffffffffffcc
  | 2, 9 => 0xffffffaaffaaffaafffffffffffafffa0000000055550000fffffffffffffff0fffcccccfffcccccff00ff00ff00ffffffffffff00003333ffff0000ffffaaaa
  | 2, 10 => 0xffffffffffffeeee0011001100110011ffffffff00005555000055550000ffffeeeeeeeeeeee0000ff00ff00ff55ff55ffffffeeffffffeeff00ffff00000000
  | 2, 11 => 0xffffaaaaff00aa00fffffffffff00000eeeeee00eeeeee00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x501c0c0440481c0c0440381810044038180a0440180802004
  | 5, 0, 0 => 0x1884001e0da8342e200204940e0d020483ea0f03870001e50685c08120da8501a0c0207541e1c0004436a1a0c834001250983000150c281c0c170204941e0d060102ca0f0381808155050501a0c05a84c1a0c0004941e070004420a0f07034180b5
  | 5, 0, 1 => 0xa0bc1a0017280c0e020a8b54342c068002aa0f15800241b50180800150da81c44000a86142623068002aa0f150a4001550d0641a001428381a0c0009d40e0d0405c08a0f0383400265018384a000aa84c1a2400055406091180400a22008002a185
  | 5, 0, 2 => 0x781c38001b280c12350600540e020005468a0f03870081250983418001728280e0d0b81141a17020042aa0303884002850685c00120da8381a0c000cd412070685c08a03190002a1b5038342e1505a81c620d000554060e118545aa0f0387000305
  | 5, 0, 3 => 0x3834440008a83c00150806d40e0d110102aa1411800243450181c74000aa8d41a220085541a220080022a030708c720050688808010aa83c38000f06d442000a86c68a0303808720051c03402000aa84c1a0c0004541c230005468a0f0387000375
  | 5, 0, 4 => 0x388400121a2828280d210114060e1a83072a4503870001550181c88000aa81c0c170205547a0d2180024a0f07034840450781c0c0409283c1a410010147e3d108002aa0f03800243e50188400120da80c7a210004941e3c0e0002aa0f1d83400155
  | 5, 0, 5 => 0x268841a000929301a22008554064b108002aa0f03870004a50781c1a490229201a0c000cd41e2b0005436a0f06830802d50781c001208283c0e0d0211d41a17100102aa07068102a1f50183804000aa84c1a0c0011941e070682008a0d0b8102a1b5
  | 5, 0, 6 => 0x781c38550aa81c1a050b8114060e00054a8a0310800221b5038e800151a283ca61c0004941e070e0102aa0f01034020050781ca40028a8342e040084941a170005436a0303884005050501c9e0c02281c1a4e000cd40e0d0b84816a0f0e000241b5
  | 5, 0, 7 => 0x383444040928505e0d0004940e210004468a03118002a1650481c6a0c2d283c1a0c001654061400048a8a0f0e0a40012506888080109283444000a86d41a0c00100b0a450e0002a1b50181c42000f295c0e1c0005541a2200054aca0d06000661b5
  | 5, 0, 8 => 0x6071080060a5c2d83400155
  | 6, 0, 0 => 0x783402000a98d81e5306800246160781c1a040a9858c4030388400156078002a610c06d81e0d300002a1b606830242d0d96181e0c000b8301b60783484040a86d81e02068002a1b60783418000a97d81e0d06000bc1b6038341800281618ba1406830081260794c1a43000498060f0380024546
  | 6, 0, 1 => 0x781c040d0a8b581e070699c0015606830001e0916181e0706998001560783484200205581e07068900015607994b60d0005581e2506800241b6038341800231618060700054a85860783418001b99181e0712834002e60000c42000a86d41e1c068002a1b60d01c320d0005580e0d1100400156
  | 6, 0, 2 => 0x49201a0c001bd84a0d0005436586079b8da0d0005581e0c090b4301b60183c46000f06d81e0717834001260001c1a170004941e07060b85a186038342e04000558ba1406830003763601c1a0c0009d81e0d358545a1b60781c1a6a0004981e0d06000226960683008150d96181e0d208002a686
  | 6, 0, 3 => 0x60545a180d96181e140683000376038bc1a000a961800030a08c00125038841a000a9d581e4806830001262e85018000886180e0c001d03058603834d4000a9618e60706830007260781c1800230618060d060002a1660783400112a06d806710388400156079c0460d000558980d060042a586
  | 6, 0, 4 => 0x79f81a0c0004981e0d00048fa1b60781c1a0c1b8b58900d060002a5860383418000f16180623108002a1b60781c1a00089f181e0e118342a2d6079ec1a0c0005581e0d06000f41b62283486000a86d8a60d060485a5860781c46790005581e07068002a6360781cf0000906181e0d3b80400766
  | 6, 0, 5 => 0x783482001806d8120706938006f60183c0e6a000558000f07034180452e850460d000b981e0d06010e81b607834ee000a95981e1406800247d60781c1a000f15181e0706830088160183c4a000a86d80e0d0005500586078c81a000a86d81e4c060042a1860781c1a111695180e7f068002a586
  | 6, 0, 6 => 0x781c1a77001d980e0d060010c5860792018000a86181e0d060002a1660781c1a4e0004981e07060003c186078381a410004581e23068005c1b60483c0e0d0602d81e07068485a7d60783418010021581e0710834002860783482000f21181e0712834008360183c0e2f0005581e0706a0800116
  | 6, 0, 7 => 0x781c460d170b581e0746834001560783818390006181e0706905181560390400120c16180e0d45800e8586450501a0c000b98140f03834180b6038349c000a96181e0d3c000221b607834180008a258280d06000248860783418010a82d81e070689000466438501a0c0204988a0d0600022646
  | 6, 0, 8 => 0x683000152b16181e0706904009360781d240d000558280d060002a1d62281c420d0005581e0706a44001260781c18004806181e53068300040600028280d060114120f1a834180160001c42000a8d141e0706830008f60788c1a121686d81e0d060785a1b60781c1a000aa398120f0683008016
  | 6, 0, 9 => 0xa03000150c22181e0d20810241b60783418000919181e07069e0001e60781c9c000a8618460d0a8b4365860503c1a0c0200581e0706908240b62e850460d0004580e2306800e85860383418393a16181e0d00055281b607834ee040084980e23068005058607834ee000a86d81e071183400466
  | 6, 0, 10 => 0x703000150c16181a4100044365860781c040d1c8019320710834001160383418001816181e0d21010021260783000152b06181e0d210002a1b60383418120596181e07069040098607a5c460d0005581e0706830081d607930460d0085581e07068200012606a5800150d96181e950683008126
  | 6, 0, 11 => 0x781c4a000a8d181e4811834001560781c460d0007981e0d060002a69607834d6000919181e0d21080001560783482001b86d81e07069dc081260183c46151686d81e0727830081560781c1a001815180e0d0600066856079b4460d0004980e23108002a3460d08c1a000a86d81e0d06000249a6
  | 6, 0, 12 => 0xa03448000aa2181e0e118347200607a781a0c0005580e0d208003c5860790400110c06d81e072180024186018381a410005581e0706a74081560003c0e000a8414ba14069ac001260783418004e06d81e070685c081260781c1a960004581a0c020042458607a6c1a0c008558ba14068002a546
  | 6, 0, 13 => 0x3830002e0c16181e0d101ac001260383484040a96181a6b00054365860783482000928981e0d060c05a1b6038081a000a96180e0d06000bc5860000c0e210004941e070e0340012607a840e1c00055806450388c001560185046000a86d81e0706a800015607a7c1a0c000c181e0700048c2186
  | 6, 0, 14 => 0x781c1a78000c181e0e06830001e60383484170205580e2506800245860a08c1a000aa2181e3d06830007462e8501a0c0024d806090389400156078381a0c088b581e0d208002a1660781c82000f06181e0d060785a8460781d480d0005581e070681024a360600024180d961806090683002006
  | 6, 0, 15 => 0x383418001b9618060f03808001562e8501a240005581c23068002a5860003c38000a86d40e0c090b43058607aa41a6b0005581e0706831500460783486000886d81e23068002a56603834d6151696180e0d3c000945860783418004986d81aa700054365860781c460d0029981e0d060014a1b6
  | 6, 1, 0 => 0x2283418000aa698060f03894001260781d5a000a95181a780004836586078841a000906d8b60d060002a5860781c1a41002b181e0d120002a1b60781c1a0c498b581eab118002a1b60683000460d9618060711884001260781c1a0c002a980e0d00044a85860783400113086d81e230005436346
  | 6, 1, 1 => 0x483c0e0d208118060f0708c001560781c1a000f18581e07068902a2d60383400123e96181e07118545a346078381a4e0005581e070690c001e60383400155816181e07069042a0b60788d5e000a86d80e0d06000f45860783516000a86d81e0706ab8001563603418001386d81e0717834002e6
  | 6, 1, 2 => 0x783418371686d8460d000483658606830001e0d96180e23068005c5860783418000f1a590e0706831641260182446000a86d81a77008002a58606830222d0d96181e0d20800241b60781c1a780204981e3d06904001260383482001816181e07068002ab160183c0e000895180e0d06010e8586
  | 6, 1, 3 => 0x7a5c4a0d0005581e710c8342a2d60781c82001806181e07069a8001160001c1a170205541e070e0002a12607834001e2a06d81e4c06830021160781c6a0c2d0558a60d3c0002458603834f0040a96181e2506800221b63c0002a180d96180e14118002a3460783482000a9a58140f0383482046
  | 6, 1, 4 => 0x7894da0d0004981e0706830081e607830001e0c06d806070708c001560388c1a121696180e0d060785a586078381a0c000c181e070680024946079dc02000a86181e0c088b4301b6018240e230a8b59680706904001560781c1a78000dd81e071783400116018381a0c0a8b581e070680024b36
  | 6, 1, 5 => 0x781c1a0c002dd8120706830003360781c1a0c002d980e0d4b000245860383400154a16181e0712834001e60783418005a86d8060d218002a1b60183c46000906d81e073c000221860183c7a230004981e95060002a18603834ee000a96181e4806830001160a03418001722181e0d0600120696
  | 6, 1, 6 => 0x181c42000a86d81e0e1a834183960181c7a21000558340711834001260003c1a0c001014062300054365860781c46000aae581e20208002a1860783418151685981e07060785a18607034180037a1580e0d20810245860781c880d0005581e7006830001560781c1a0c002e181e0d060485aa26
  | 6, 1, 7 => 0x183c0e000aa5181e0d3c0003c1b60600400150c16181e0d060003c8960181c42000a8d181e070680024a360781c1a43000c188a21068002a1b60781cee000a86181eba06830001562283418000f19181e0c00240301b60383484000a9618060f0388c242d62e8501a0c0012987e0f1e88c00156
  | 6, 1, 8 => 0x783418000895980e4100044305860683000300d96181e0d060102a566078f41a0c000b98120f06830081b60181c2823000498280d060002288603a5800150c161806bb0388c001560383482001b96181e0d06054161b607838040d0005581e0706800606160781c1a4e0004580e0d2105c00156
  | 6, 1, 9 => 0x69dc44010005581ec003834183960788c1a000f06d8140f06830081b60781c1a41002fd81e0d060002abe6070341800089618065303884001560483c980d0600581e23068445a1b606830001e4216181e0706af400156078d41a0c0a95981207118002a3460781c1a0c002f181c0d060002a346
  | 6, 1, 10 => 0x781c1a0c001198ba14068300815606904001e0d96180e3d0690c001560781c1a430204981e2a03870001560781c1c0d0601181e0c000c0301b60d01c460d000a181e0d060485a1b60383418006116181e3d06830242d60383418301696181e951183400156038342e6b0004980e0d608002a586
  | 6, 1, 11 => 0x783418040a86d80e0d06001265860383486000a8d181e0711800243460191446000a86d81e070681024616078381a0c0031581e0d06004001e60003c0e1c0004941e0d30000241b60781c460d0f0b581e070683000c460783418000ab0d81e0d060545a6960783484040906d81e071283400306
  | 6, 1, 12 => 0x1183402000a961806090388c72006018381a0c1c80181e0d21080081260783418006384981e070689000126078342a2d2a06d81e0706b18008360781c18006106181eab0388c001260781c18301686181e2306801201b60781c1a003a15181e0d00054f81b60781c1a001415181e140690808126
  | 6, 1, 13 => 0x781c18004986180e0d330002a5860783504000a86d81e07068006e6160383448000a961814070a034180460a0341800090d181eca11834001560781c1ac90005581e4100078301b6038342e040004981e0d358485a1b607b201a0c0004980e0d3b888001560781c1a43000dd81a0c0204836586
  | 6, 1, 14 => 0x783418390005981a0c000dc365860781c00113086181e710c8340012607b2c1a410005581e0706830e8c560004c1a0c0005541e073f834001561f80c0e210005581ebb0383418046079201a0c0005580e0d458002a5860781c86000886181e0d06001201260483418001386d81e250688000156
  | 6, 1, 15 => 0x781c1a0c0033d8180008860365860783482002506d8e219068002a5860781c1a410033981e0d00054fa1b6039e000120c16181ecd07034183960000c0e210004541e07120002a1860781c380d000458120f06830005660781c1a820a8b581e0766034001560183c46010005581e070683000c76
  | 6, 2, 0 => 0x781c1a4e000559a20d060002a6460781c1a15169f581e0d00078c21b6078341800090598000706830003350783418005f86d81e07069ac001e6038941a000896181e4b06904001560783418000ab418120d06000de1660783486000f06d80e0d060dc5a5860781c1a0c0021981e2306800601b6
  | 6, 2, 1 => 0x181c46210004581e07068317e2d60781c1a0c0234d8060f38864001560683000150b16180e0c000783058607b481a0c0005581e0d06004003060781c460d0030981e0711834602d60181c1a430004981e0d06004240b60003444010005540e0c088b4305860683000125116181e0d208005c1b6
  | 6, 2, 2 => 0x781c1a9100055914d606830001260a034180009075806076a88c001560781c460d0024d8060f0389400116079c4320d000a181a780004436586078841a000886d81e0706904005060383418005a9618060711800245860781c38000a94581e0d060002a5666a01c460d0005593221068002a1b6
  | 6, 2, 3 => 0x781c18005a86181e0d208003c1260781c1a0c0035d81e35069dc021560783418040f06d81e4d118340012607834ee010004581e0d4b0002a1b60783000150c05981e07069082a0b60781c1a410011981a0c0f0b436586078381a000a95181e07328340015607834ee04008558060f2588c00156
  | 6, 2, 4 => 0x7a5c1a410005580e4d10834001560783484040085580e0d06054165860781c1ad90005581e0d21000241b60781c1a080005580e0d3c0003c5860781c420d0007981e9506830001160781c1a0c003618120f0383484046078941a000f06d81e9506830081561f8501a0c0004981e0d208102a1b6
  | 6, 2, 5 => 0x781c1a770205581e6e0688000156078348420000498120706830085860781c38000a84581e0727830081260503c0e0d2101181e0d20801061b6079c4580d0005581e0d10104001162e8501a0c003398120d06000de6960181db4210005581e070e0002a1b6078303c2d0c06d8460d0004436586
  | 6, 2, 6 => 0x781c1a170205580e23068445a5860783418010ab7181e070690400db60683008010a96181e4806904001560a03418002322181e0706904001e60783000120c19181e0706800229460683000120d96181e0d060019c1b60781c1a770004587a0d0600024586078341800091a581e6d0690400126
  | 6, 2, 7 => 0x383000300c16181e07068319c2d6078501a000915180e0d4b000225860183c46000886d8ba1406000241860388c1a000f16181a0c00054d25860501c1a0c0216186a0d060042a5860783400122a06d81e0706a74081262e8501a6b0005580609038d4183960683002000896181e07068005c546
  | 6, 2, 8 => 0x2e8501a0c0014181a6b000483658607b881a000ab8581e0d0600024e060781c1a121695181e0706904008660781c1a00091f181e0d06001781b60794c0e1c0005581e07069a82a946018240e020005580e23068002adf60781c1ade0005581a000a9503658607834184a1686d8e6070683000dd6
  | 6, 2, 9 => 0x78f41a0c0014180e0d060102a5860781c1a040aa8d81e0d06001c61b60781c1a780012981e0706908008360183c0e23088b581e0d538002a1b60788c1a000a85981e4806938001560783000150c1a581e0d101ac001560d01c460d0004581e4b068302a2d60383484040916181e4c0703418396
  | 6, 2, 10 => 0x781c460d0039988a0d06000246460783418001384981e2306801ca1b603834d6121696181e0706a08001260483c1a77008018ba140683000466038342a2d2a16180e0d2105c081260781c460d002d581e0d060b85a1b60183c0e23000799c80706904001560783418002806d8060f1a83002156
  | 6, 2, 11 => 0x2281c1a4300055806070a08c001160781c1a0c280b581e0d3c000241b60783418000922580e0d3c000605860781c420d000c181e0706ba0001560788c1a1e1686d81e0d06001881b60683000740d96181ea9069ac001260783418002306d81e070683000e76018241c23000558060f00054a81b6
  | 6, 2, 12 => 0x783000740c06d81e0d350002a1b60781c1a0c230b58060f038545a5460d01db40d0005581e230680024646068300015449618ba1417834001560d01c1a000a95181e0d060002aeb60781c46ea0005581e07068002ab060781c1ae90005581e4c068302a5660781c1a24000b981e072907000156
  | 6, 2, 13 => 0x2283000150c19180e0d20800945860983418000aa2181e0e208002a1860781c4a0d000a18ba1411834001260383400153e9618ba1406830001e6450381a0c001bd81e0706904003060689000150d96181e2f068002a1b60781c1aec0005581e0d06078242d60781c1a0c0010181e0706904240b6
  | 6, 2, 14 => 0x4381c1a0c5905581e0711800223460783418006386d81e07178342a2d624034180037a1580e0d060017e5860181c28000a9518000f03870001150781c38290005581e53069e000126018386a0c0005581e07069e008156079e000150c06d81e0c00054308960388c1a001816181e070e3b400156
  | 6, 2, 15 => 0x783418004806d814070683008b26078341800093bd81e19068002aee60181c46000aa15800070685c08125079201a0c0a8b581e07068303c2d60690400120d96180e0d3c010245860781c1a24000458120f060040018607aac0e23000459320710834001260481c1a0c2d00181e23068002a696
  | 6, 3, 0 => 0x79c4320d0004581e0d008002a5460781c1a0c430b580e0d27000de8560483c1c0d0601180e0d3c0006e5860790400120c06d81e0d45800e81b6078349c000a86d81e07208005c1862e84c1a0c0005581e070683000f06038505e0d0005581e0706a580012607834d6000f06d8060f0388c00306
  | 6, 3, 1 => 0x788c1a003a06d81e0d060e4e81b6039e000110c1618a60d20800245860383482040a96181e2306800501b6208002a180d96181eab038002a5462403418000896181ef236834001560781c1a0c003c581e0706908001560781c1a41460b9818000f06036586079c01a0c0004981e0700054a8346
  | 6, 3, 2 => 0x78341800093d58ba1406830003060781c1a000aa8d81a221c804001560781d2c000a86181e0706800946160781c1a007a15188a23068002a64638868320d0005581e070690400376038348400091618e00d060002a5860781c1a430012981e0706bcc001560503c1c0d0601181e07069382a2d6
  | 6, 3, 3 => 0x781c1a000a841806070690c00116079c4da0d0005581e0d21800241b60783482000abdd80e0d060019c5860781cf2000a95181e0d06000601b60000c0e020005547e1406830002e60783418120586d81e0d06000221660383484170004981e0711834502d60781c1a417b05581e23068002a896
  | 6, 3, 4 => 0x383400122a16181e0d00048c21b6078f46a0c0004981e0d0601024566038349c000896181e070e0002a1060181c46000abe981e0d060002af96018240e000a9518120f118340200607be01a010005581a780007836586078841a000f06d81a0c0012836586079c018000a86181e1406830240b6
  | 6, 3, 5 => 0x3834184a1696181a0c000b8365860783818151686181a0c001bc368560781c1a0c0030981e0706830602d60181c46000896181e0706b04001560781c8200418618bad606830001262583418000a9618000f038ac001250781c1afc0005581e070690400fb6078384a0d0005580e130683000156
  | 6, 3, 6 => 0x781c1a430205581e077e834001560781df00d0005581e0d0600080a260790c00150c06d8460d00078365860781c1a0c0024d8ba14060005c1860783418004821181e4c069dc02156038342e6b0005581e0d06010246460781c4a0d002b181e0d208003c1b60000c1c230005541e070683008856
  | 7, 0, 0 => 0x781c1a0c0021a02e090781c1a0c090b5cba0f0683000150db8001e230680400156000001e070e0002aa09038381a0c001bdcba0f1e83418000ab83c0e0d06002001570781c1a0c000550ae0a0783418000906dc1e0776834001530b83c980706831fe1570003c0e0d2180022c0f0383418003a371c120d060002a1b2c3bf81e070683000127
  | 7, 0, 1 => 0x8183c0e23068002ae0007aac0e23000558ba0706830002e2c39141e07118340015707850460d0005436e0f038381a0c00049c1e4c0683000120db83c0e0d0600094587038501a0c0005510e0f2601c1a0c000b9c1e070683000158138001e0706800226160783418000a848c8e000781c46000a8d18000f0683008120db1cc1e070683000157
  | 7, 0, 2 => 0x3418000886cb0c090783000150c06dc140f03834181216b83c0e0d060002a5672e8501a0c0005424f080183c0e2300055c1e0d0641c00150db8000e0d3c000245860003c0e210680024ced0683000150d961c1f060388c1a000abc141e0706830001570781c1a0c820002ae00078501a0c0204981e350683000110db8001e070689000156
  | 7, 0, 3 => 0x181c1a0c00044b0e0f0683000120d961c1f0c0683000150db83e160706830001577f03c0e0c0005430e0f0383482000ac29c000f0683000370db0241e0712834001570781c46190680022e0f03834190900045c0e0d060002a302c383c1a0c008002a1b7038381a0c00054b0e4c0683000150d961c06070683000157d383c0e23068545a1b7
  | 7, 0, 4 => 0x1c1a0c088b4b0c00079c4320d000559140f0388c1a000ab83ca623068002a1b70483c0e0c0a8b430e0f038352c000abe9c1e0706b18820008b83d420d060003c1b70781c6a0d060003ce990781c460d00045cba0f0383418040938fc1e0706830001170781c460d000782ae00078501a0c000dd80eed068302a2d2c39741e07060005c187
  | 7, 0, 5 => 0x781c460d00055b8e0f2614c1a0c00049c1e070683072156e383c980706830081570781c460d000561ae5d0383418000abe9c120f0703482000ab83c0e0e060002a1870793018000a86036e0f0383482000886dc1e6e038358c000ab83d420d208002a1b70501c280d0600024e000783000110c06d800030481c46000ab000060e0683000156
  | 7, 0, 6 => 0x781c1a0c0200424f03078381a0c00055c1e250690400150db83c0e0d871040015707aec0e0d0600024e5d03834180008961c1e07118841a0009381c6a0d060e42a5870003c0e250680022c00039e000150c1619fc0f0383418003a381c1a0c1c800225870003c0e0d060dc5ac000388c1a000916181ecd0383418000ab8000e0d060003c586
  | 7, 0, 7 => 0x781c1a0c02054b0e0f0683000110da89c1f1003834180025383c18000a860365878403c1a0c0005436e0f2d834183900055c1e4c0683000740db83c0e6d11834001570003c0e0c088b430c0f06830001e1386dc000f0683000125131741e0706830003778783c0e0d060002ae0f29834180100055c1e070683000154d383ca607118342a2d7
  | 7, 0, 8 => 0x781c4a0d0005528e0f0683000153a06dcd80f0383418000f383c0e0d060002b1370003c0e0d060016ac000181c1a4300055800030781c46000931741e0706000221874c83c0e0d00054a8e070683000122c3e9c1e0789034181516bc441e0706830004a70003c1a0c000542cc000781c18000f06181e530683000122c381c1a0c0004836587
  | 7, 0, 9 => 0x781c4a230680022e000181c46000a96181e070600024180db83d7607060002a1870483c460d0005436e030783482000a86de2e0f0383418000ab83c0e0d358002a1b707c581a0c0005436e8a078381a0c00055e2a0f03834d6000ab83c0e0d06450001570794c0e0d2080022e030783418000f06dc000f0703418000ab00c1e071a83072157
  | 7, 0, 10 => 0x781c1a410005630e0f03834180009315c1e4806830001542b9741e0711834002e72283c1a0c0004836efe0781c460d00055c1e0706904001551383c1a0c1c8003c1b70781c280c0004830e00018501a0c0004981e070a034d6000ab83c0e0d060003ca2707834ee39008002ae0f03834181516c05e220f0683000120db8001e0d060785a1b6
  | 7, 0, 11 => 0x781c460d00055dce0f0683000110d991c000f1183400110db03dac0d060002a1b70003c0e0d0605416c5d0783482000a86dc0e0c0005430587d38241e0d06004001570483c0e23068545ae0f0383482000aa15c000f06830001232303c0e0d06010240b72981c1a0c00048b0e0f4a834183900055cba0f06830001e0db81c18000a86036587
  | 7, 0, 12 => 0x783418040005436e000383418001816181e072d83418000ab83c0e0d00054a87c7000241e070683008c0f03834180009221c000906830006f0db000ba1406830001260383418000ab14b0e870781c1a0c02049c1e071a8341800183800141406830001562283418000a86cb0e0f03838460d00055c1e4c1183400150db83c980d060e42a1b7
  | 7, 0, 13 => 0x781c4ada068002ae090781c1a4100045c000f0683008010ab4441e5306830001278883c0e0d060102ae0f0383482000a8b9c1f1003834180008b81e320d060002a5870781c4a0d00054a8f110783000150c06dc1e07069dc72000aba281e0706830002e70003c1a0c0004836c0f06830001e0906dc1e0706831fe156e38001e3d0683000126
  | 7, 0, 14 => 0x3c0e23068003cc000783418000a9a581e0706938001542b800140f03834180462283c18000a86036e00078d41a0c0085581e9b0683000150db83c460d00054365873101c1a0c00054b0e0d060e402000a961c1eab03bb418000ab83ce20711834001170003c1a0c0080022c070683000152c221c1e0d208002a120db8001e0711834222d6
  | 7, 0, 15 => 0x3c0e0c000c030c0f03c681a0c00055c1e0e0683000150b39741e0711834001170781c1a0c848002ae0f4f81c1a0c00045e060f03834180008b94c0e0c00054305872283c0e0d0600022e0f0383418000a875c1e140683000110db83418000f0543658703834f0000a86cb0e0f038841a000a86dc1e0706830001e32383c0e0c000558a187
  | 7, 1, 0 => 0x3c0e0d2101024c0f060e402000a861c000f069ac00120db03c0e0c00054308870481c1a0c00048b0e002e85018000a86181e07069dc02000ab83e240d060003c1b7388680e23068002ae09078381a0c0a8b5c1e0706830222d0db83d420d060545a1b70781e360d060002ae000783400152a06d8120f0383072000c381c1a780005422587
  | 7, 1, 1 => 0x781c28230680024e0f0383418000f045c1e070a03418000f383c0e9506830001570483c960d060002ae0f5081c1a7800055c1e6e0690400150db8001e14069ac001260781c7a0d208002ae0f060003c150c06dcba0f03834180009383c0e2306800241b707aec0e23068002ae0f0383418000f06dc1f120690400150db8001e070698000126
  | 7, 1, 2 => 0x781c1a3900054a8e0f03834180459055e22450683000150db8001e07069ac242d60781c1a0c2d0002ae000383418040916181e7103b681a000ab81c460d00054365870781c1a410005468e6c0783418000a86dd140f03834180008b83ce207068002a5470794c1a0c0004436e0a03834180009161c000f038342a2d2a32281e530683000127
  | 7, 1, 3 => 0x781c1a0c0024036e0f0383482000aa0dc1e070683228000f38001e0706a08001563983c0e0d0600060e0f8e034180100055c0e350683000112c39741e07068002a5470003c1a0c001d036c4c03834180009161c1e0d063fc001e0db83c0e0d10104001570388c1a000a961f4e5303834f0000a961c1e070683000116e383ca6071083400157
  | 7, 1, 4 => 0x783418000a86d0ae030783418151686dc1e070683000158eb81c1a0c008002a587079301a0c7f85436e0f6d08c1a000a86dc004506830001532303ca60706830222d70481c18000a860b0e5d0781c1a6b00049c000f0703482000ab03c460d00054a81b707c300e0d0600024e0f8b03418000f06dc1e0d060002a1b513bf81e0706830002e7
  | 7, 1, 5 => 0x2281c1a0c0005510e0f0383418000ac7dc060f0388c00150db83c980706000241878601c1a0c00054b0e030781c7a2300055c1ea103834820009383c0e0d06478001570781c1a240005510e000383418001b9618000f069e000150db03c9807069ac001570781c4a6d068002ae000783418000aa25a220f1183400150db83ca60706830001e7
  | 7, 1, 6 => 0x2981c460d00054b0e0f4d81c1a0c001e9c06090383482000ab80c1e07118002a3470781e240d0600024f050783418000a86dc000f0383400153eb03c0e23068545a54707a840f12060002ae5d0a03418000a8b9c1e0711834001562b83c0e0d060545aa271f83c0e0d06000a0e450788c1a000a86dc1e0790034180018383d760e0683000157
  | 7, 1, 7 => 0x783418000a8b836e0f2601c1a0c0038dc1f220388c1a000ab8001e0711834003060781c18010005430e4c0383000150c161c1e07068302a2d42b9741e0706830007475081c1a4100054b0e000383000110c16181e070683242000ab83c0e2506904001270003c0e0d2080094c030781c6a0c00045c1e076d08c1a1516b800120f0683002006
  | 7, 1, 8 => 0x781c180009060b0e0f8601c18000a861c1e0711834001544383c1a0c000543724707bc80e23068002af080781c1a0c00049c0f120683000152c3800ba141183400156019140e0d060002ae0f0383418000ac8dc06140683000150db9741e0706830009370781c1a6b00054b0e090783418000886dc120f0388c1a390039741e0d060545a1b7
  | 7, 1, 9 => 0x483c0e0d060445ae0f0383418001806dc1e07068302a2e16b9300e0d06000e85870781c1a0c7f80024e000783482000906d81e3506830001e0db83c460d000782a1b70781c1a0c0004a02e000781c1a41000b99fc0f03834180008b83c0f2506830001570781c1a0c0004816f0307834180100055c1e23068e402000ab8001e070683000bf6
  | 7, 1, 10 => 0x483c0e0d060003ce030781c1a4100049c1e0707034180008b83c980d06000221b72e9140e0d060002ae0f508381a0c00055c1f0c0383418003a3974280d060002a1b703bb41a7800054b0e0f0383418000f211c000d060003c1b2c300c1e530388c001570781c1a0c000564ce5d0781c1a2400055c1e0d06054242d0dba1c1e070683000127
  | 7, 1, 11 => 0x2e8501a0c0005422e070683000153a161c1e0d8710400150db8000e0d3c000225860003c0e210680022c0f9383418000a86dc1e070683000460ab83c0e0d208002a8470383418ff00054b0e000690400150d96180e0d06000225842b83c0e0d211ac001570483c900d060002ae004c81c420d0005581e070a034180018381c1a0c0005602587
  | 7, 1, 12 => 0x781c1a410007836e0f8903418151686dc140f0383482000ab8001e0c00078301b61f83c0e0d208002ae09078381a0c1c801c000f038352c000ab03c0eed06830001e72283c0e0d060002ae0f0683000150d8d1c12071183400152c383c1a0c0005436fa7079300e0c001d030e0f0683000150da69c1e07069e0001509383c7a0d060002a1b7
  | 7, 1, 13 => 0x7abc1a0c0005436e0f2981c1a0c000c1cd80f06830001e0db8001e5306904001260003c0e0d208102ac0f2601c460d00049c1e4c0383418390939881e0e06830001570781c7a0d060545ae0f2601c1a0c00079c1e07063fc00150c38001e4100054301b607b580e0d0600024e5d0781c1a4100049c1e0d06000221b2c383d560d060002a1b7
  | 7, 1, 14 => 0x783418000aca036f110781c180009061c1e071183402000ab9300e23068002a5872601c1a0c1c854b0e000388c1a0008961a220f03834d6000ab974a61406830001570483c0e0d270002ae0f03894320d00055c1e07068302a2d1a38001e07069080012607a840e0d218002ae00079c01a0c0005581e0d0645000150db83c0e0d2101000157
  | 7, 1, 15 => 0x7c300e23068002ae0f0383418000f161d320f038941a000aba281e0706830001570483c1c0d0600024e0f2983418000a86dc1ebb03834180008b83c0e2310834001170003c0e0d2080106c0f5083418000906dc1f290388c1a000ab80c120f0388c001570183c1c0d060002ae0f0383418040906dc1ea103834001530b83c0e0d060003c157
  | 7, 2, 0 => 0x383482000a848b0e5d0781c82000a861d420d060002a1b2c38fc060f0388c001570781d900d060002ae0f03b54460d00055c000f06830004a0db00c120d060002a1b707a84280d0600024e070683008000a961c000f07034181516b03c0e0d060002b2b70781c280d0601024e0f03ca8460d00055c1e9b03834180009383c0e230680024587
  | 7, 2, 1 => 0x79300e0d45800e8e070683000112c3e9c1ea103834181216b83c1a0c00045ba1b70003c0e0d00048a8c0f2601c18390a861d36070683000152c381c280d060002a3470503c1c0d0600024e0f07034183900055c120e0683000152c383dac07060002a1879683c0e0d060002ae070683000110d961c1e070690400154a383c0e0d060002b2c7
  | 7, 2, 2 => 0x3c1a0c000b836c0f038501a0c000ddc060903834181516b83c1a0c00054c88470183c9807118002ae0f03834180097855c1e0706830001e37b800060f0388c001160003c1a430005436d2e07834180100055c1e0706830002e44383c0e0d060006e1b700174280d060005cc0f03834180043055cba0f0703418000ab8001e4b0683000156
  | 7, 2, 3 => 0x1c1a6b00048b0c090783818000a861c1e4c0388c1a003a383c0e0c00044301b7079300e0d060e4e8e0f03834183900215c06070703418000ab83c0e0d21104001570781c1a0c8480060e090781c1a0c000c1c1e71038641a000aba840e0d060545a587079b80e0d2080024e000383400152a1618000f068002a610db0001e0706830942d6
  | 7, 2, 4 => 0x781c1a0c00044e4e0f9a034180100055c8a0f0683000110db83e660706904001570783418000f06cc8e0f03850180008861c000f11834001e0db1741e0706830004a70183c1a0c0004836f320781c1a0c00055c060f1e834180009381c1a0c00054b131707cc00e0d208002ae0f03b68420d00055c1a0c000543658443c441e0d06000221b7
  | 7, 2, 5 => 0x2e851da0d060002ae0f03c4818000ac05c1e070683000155cb8240e0d06000de8570781c1a0c0004944e0f0a03418000aa11c1e0d060002b370db8fcba1406830001570003c1a0c090b436c071183400152c4d9c1e070683000159ab94c0e0d06000225870781c6a0d060558ae0f118641a000a86dc1e0711835fe000ab8001e07068305c2d6
  | 7, 2, 6 => 0x4c83c460d0005436e0f0383418000ace1c1e0706904001118380c1e0706830242d70781c1a0c000542ce3f0783418000a86dc120f038d41a0c1cb8fc1e3d06830001570003c0e0d060008cc0f0683072000906dc00030781c00152a303c9807068300030707a6c0e0d06000e8e030683000150d961e5c0f0383418000ab83c0e230680024547
  | 7, 2, 7 => 0x3c1a0c0007824c0f06830720100045c000f03834f00009303c0e0d060545a8470003418151686cb0c5d0783418000906dc1e07068300011443c441e0711834001278883c0e0d060003ce0f06830720400855c005d0a034180008b0281e0d060002a1b7078358c410005436e000383418003a16181e0706830001242b83c0e0d0600272157
  | 7, 2, 8 => 0x383418000a9610ae0f038381a0c00055c1a0c1c8002a1b2c383c983d06830001572283c0e0d060003ce076d08c1a000a961c1e0d060003c110db83c280d060003c1b70781c4619068545ae071183400152a161c000f0683008150db03c6a0d060e4021570781c1a0c9d0002ae0706830001551161c1e6e0390400150c383de4071283400157
  | 7, 2, 9 => 0x383418000a96204e990781c460d0a8b5c7e0f03834181516b83c0f3406830001570781c1a0c000c0b0e035d81c1a0c00055cba0d060002a1b2c383c0e23068002b3b70003c980d060042ac450781c1a4100055c1e0d208002a110db83c0e0d218002a127078358c20208002ae070683001000a961c120f038081a000ab8001e25068002a1b6
  | 7, 2, 10 => 0x783072000a86036e090383418000a8d1d14d60383418000ab83c0e0c0005430a270783419140007836e000794c1a0c090b5806070a03418000938001e0c0a8b4301b60003c0e2f068002ac0f03834001509185c1e4c0388c1a390ab9741e0706830242d707a840e0d2080094e0f03834181e1686dc000f03834d4000ab0281e07068302a2d7
  | 7, 2, 11 => 0x794c1a0c0007836e000781cf0000a86181e4c0383418002f383418000a848365872e83c18000a86036e030781c1a8200055c1e072688c1a000ab83c0e0d06000246470481c1a0c00044b0e030781c46000a951c000f2403418000ab0001e0706830001e60781c18000a8610ae0706830001517161c1e71038941a000ab83d42070683000bf7
  | 7, 2, 12 => 0x7cf01c0d060002ae5d038501a0c00049cba0f038941a000ab83c980706830081270501c280d060002ae8a0781c1a4100055dfc0f03834180071b83ca60d208002a1b707a6c0e0d060e42ae3f038501a0c00055c120f0708c1a000ab83c0e2306800221b70781c1a41000782ae5d0794c1a0c00049cba0f0383418040ab80c1e076d08c00157
  | 7, 2, 13 => 0x3c0e0d060010cc07068302a1216961cba0f038302a2d0c383c0e3d06830001270003c1c0d060e400c0f1288c1a000a86dc00070690400122c301c1a9600054b0fa70781c1a0c0012a02e0f0383418000acf9c1f120683000120db83d4312060002a1b70781c6b12060002ae0f03850460d00045c1f3d0383418000ab8240e0d06000de1b7
  | 7, 2, 14 => 0x781c1a0c00054d2e0f0683072000aa25c1e073683482000ab83e600d060002a1b70781c6a0d060042ae0f038341800090d1e240d060002a1b2c380c8a0d060002a1b70483c0e0d060018ae0f03834180100045c98070683000112c383c0e0d0600024fa707a841a0c008002ae0f8e03418000a86dc1e070683008010ab83c0e0d06001ba307
  | 7, 2, 15 => 0x781e5425068002ae030481c1a0c1c801c1e0d060002add0db8001e072080024186000241c0d06000dec0f0383000150c191c1f250683000150db8001e07069380015607c300e0d0600022e0f0683002000ab15c1eab03834180009383e7e070683000157079300e0d060006ee071e83418000a961c1f0c29834180009383c0e0d0601024587
  | 7, 3, 0 => 0x79300e0d06000f4e5d2283418000a86dc1e07069ac00120db83c1c35068300015707cc00e0d060545ae0f06830001e0da11e2a0f03834d60009383c9807060002218707a840e0d2080022e5d0385018000a861c000f0703418000930241e0d060e4020070781c1a000a95036e000a03418000aa21a220f03834180018383c1a0c7f800241b7
  | 7, 3, 1 => 0x381a0c00054b0c0907a541a0c00055c1e070a034d6000938001e23068545a1b6a003c0e0d060002ae090783482000a86dc1e070683000372c383c0f12068300011707c401a0c0005436e0f0690400150da11c1a0c7f8002a1b2c38001e0d060002a5660001c82000a860b0c0f0683000111806dc120f06830001e0db83c0e14068002a547
  | 7, 3, 2 => 0x2e83c0e0d208005ce0307834180100055e100f03834180008b83c0e23068002a8578183c1a0c0005436e0f7683418000f06dc8a0f0683000150db83c460d1c8002a1b7079b80e25068002ae0f2601c1a0c021d1c1e0706830001570383c0e0c0005430fa70781c460d0005544e0f3803418000ab15c1e0712834820008b83ce223068002a1b7
  | 7, 3, 3 => 0x79c40e23068545ae0f03834180008c05c000f03834180018303c0e0d060003c30707a6c0e0d0600094e0f2603418000f06dc1e0c7f8002a180db83c0e0d06000e81b70003c0e0d0604816c0f7683482000a86dc1ea106830004a0db83c0e0d060102a0b70781c1a0c088c05aea103834180009161cba0f1183400150db83c0e0c0004430587
  | 7, 3, 4 => 0x2283c0e0d060545ae0f068302a111686dc1e070683000154439140e0d060002a6470781c6a0d063fc2ae0f0383482000a8c1c1e070703482000ab8000e0d06000945864383c0e0d060102ae0f03c641a0c00055c000f0703000150c303ca607068002a5470781c1a0c7f80022e000783482000886d8000f03834860009300014140683000126
  | 7, 3, 5 => 0x503c0e0d060e400e0007834180400849a220f03834180409383c1a0c000782a1b707a840e0d061285ae0f03834f0000a86dcba0f0683002000ab83e385b06830001570183c0e0d2080022e0f0383418000aa25c000f5d83418000931741e07118342a2d70783418040004836e0f03834180008a4dc000f03834001230b228ba140683000157
  | 7, 3, 6 => 0x3103c960d060002ae0f0388c320d00049c6a0d060002a1b2c38001e0706904001e60483c0e0d0600400e0f03834180009075c000d06000241b2c303c0f4106830001570001c1a0c000b8b0c0f03834f0000a845c000706830006f42b03c1a0c00078365870781dc423068002ae8a0783418000a86dc1e350683000120db83d80070683000157
  | 7, 3, 7 => 0x383418000aa10b0e0f2601c460d00045c1e4c03834183908bc441e0706830003770003c0e430005430c8a0781c1a0c0a8b5c1e53068302a2d0db9740e1411834001570181c1a0c00048b0e0f6b01c1a0c00045cba0f03834820008b83c1c0d060002a8570781c1a0c0f0545ae0f38034183900055c1e536b0341800093cb41e0d060002a1b7
  | 7, 3, 8 => 0x781c1a410004836e000783000120c06d8060f2583418000ab8001e0700054c21860001c1a0c090b4b0c07118641a000a961c000f0383484040ab0001e0d358002a1b60781c1ac62080024e000781c040d0005581e0d0600120150dba641e0711834001271f83c0e0d0600024e0f86034180100055c1e0d060025e150db83c1a0c00078de1b7
  | 7, 3, 9 => 0x383418000f06cb0e0f5083418000886dc14070683000152c38001e0712834001264c81c460d00054b0e000785018000906187e070683000152c383e8607068300015703834183900048b0f110781c180008861c1e07a108c1a000ab800000303884001550781c460d00055f4e000781c380d0005581e5303834f0000ab8241e07068002a547
  | 7, 3, 10 => 0x3c0e0c090b430d440781c460d00055c1e2306bfc00150dba840e0d3c0002a5870014c1a0c00048b0c000781c1a6b0a8b580e0d208002a1b2c38000e0d060102a5860781c1a0c022c824e00060002a180d96181e9b03834180008b83c0e2306800225870183c6a0c0005436e5d03834180009161c120f07034180008b9741e070683000ce7
  | 7, 3, 11 => 0x1c181516860b0c5d0781c180009061cba0f06830002e0db83c0e0c00078301b70781d8c410005430efe0783418000a86dcba0f03834d6000ab83c9807068002a54707a840e0d060445ae000781c1a00089518060f0388c32000ab8001e0e11834001560383482000a844b0e0f03834180023221c1e07068300015a2b8000e25068002a586
  | 7, 3, 12 => 0x79c00e0d060002ae0f0683000151806dc1e0e0683000150db800060711884001562283c1a0c0007836e0f3701c1a4100045c0e0c1c8002a182c383ca60706904001270483c1a0c0a8b436e0f0390400150c06dc1e0d060545a1b42383c9807069ac0012707a840e0d060003ce0f668381a0c00055c000f2d83418000ab4441e0d060003c1b7
  | 7, 3, 13 => 0xc1e07128002ac0f0383400152a161e060f4a83418000ab8001a7800054365862e83c0e0d06000a0e00078841a000a86d81e4c038341800613d200e0d060002a5870781c1a0c000456ae450783482000a86dc1e071288c1a000939741e070683000e370781c1a0ca38002ae5d0383000150c161e8c0f0383418000ab8001e0706800247d6
  | 7, 3, 14 => 0x781c1c0d060545ae5d0781c1a0c00119c000f069dc02000ab03ca60d0600024a270003c1a0c088b436c071288c1a000a961c1e0706830001e13b8001e070690400306079300e0d060558ae0f5081c1a0c00219c1e07069ac00122c383cdc07069040083707bb41a0c0a8b436e530383482000a961c060f0683000110db9741e07068305c2d7
  | 7, 3, 15 => 0x781c1a0c0005416e09079300e0d060e5c0f1c0683000152c383c0e0d060002af570003c1a0c0007836c0f03d281a0c00055cc40f0383482000ab83c0e0d06000941b7a483c0e0d060002ae0f0383482000aa21c1e071183400112a38fe200706830001570781c1a0c003082ae0f7901c1a4100055c1e0706830001151383c0e0d06054602d7
  | 7, 4, 0 => 0x3d2a0d060002ac0f2981c82000a861c1a0c000543658923cc00e0d060002a5878883c0e230680022e0f038b0460d00055c1e0d208003c150db83c460d0005436e17078d41a0c1c85436e0f03834180008a15c060f03834181116b83ce20710834001570783418390004436e0f0683000120d991c000f1183400120db03c0eed069e000157
  | 7, 4, 1 => 0x781c1a0c0005526e0f298381a0c00055c120f03834180400383c0e0d218002a1b70183c0e0d060003cf4c0781c460d00055d0e0f0383418000ab9740e1406830002e73983c0e0d0600022e0007850460d0004981e072583418000ab83c980d060e4021570003c0e0d3c00022c0f03d2c460d00055c1e070a03418002539741e0d06000221b7
  | 7, 4, 2 => 0x7aec1a0c0005436e0f118841a000a86dc000f0388c1a1216b0001e0d10104001560003c0e0d060785ac0f0383486000a845c1e07068002a610db83c0e3d1a830001570483c0e0d2080024e0f0383418001706dc1f1003834180009383c0e0d060002b4d7078d6240c0005436e0f03c581a0c00055c1e0706908d600093800460d0005436586
  | 7, 4, 3 => 0x181c280d0600022e0f0a03418000906dc000f03834ee000ab03c0e35060002a3470003c1a0c0024036c0f03834183900079c0e0d0600022302c383c0e0d00054226170503c0e0d0601000e5d0781c1a0c088b5c1e4c0383516000ab83e780706830001570183c0e25118002ae03048381a0c00055c1e710388c1a000939741e071783400157
  | 7, 4, 4 => 0x683000150d961f4e0f03b681a000a951cc4030781c46000ab83c18000a8603664703834f0000a848b0e710388c1a000a961c000d0600400152c30281e0706904001270001c460d0a8b4b0c5d0781c460d00049cba0f0383418000f383c0e23068003c1b70783418000a86cd2e000781c1a000aa51a060f0383418000939141e070683000127
  | 7, 4, 5 => 0x3bb41a4100054b0ea103834180025161c1e530383486000ab9740e23068002a5870781c1a420200024e00038352c000a96181ea1038341800183d381e0711834001570000c1e230005436c450383418000a961e220f0383400152a383418000a844365870388c1a3900054b0e0f03834180008991c1e0706830242d0db8001e070690408126
  | 7, 4, 6 => 0x781c1a0c0205436e0fa781c1a0c00055c000f0600400150c303ca607068002a6170001c1a4100044b0c0f8903418000886dc1e0706830001e0938241e07208002a1870383418151686cb0e0f038341800181c9cba070a034180008ba28120706830006f72ea84280d060002ae000781c1a4200055a220f03834d6000938241e0d060002a167
  | 7, 4, 7 => 0x781c1a0c00049b8e0f038501a0c02055c8a0f0383000150c381c1a0c02000245870781c4a0d0005436e03079c40e2300055c1e14060002a180db8001e0706904003760000c1e07118545ac07068302a1116961c001a0388c1a000ab03c0e3d06830001174503c0e0d0600024e0f2983418000906dc1f500683000150db83c0e2506b1800157
  | 7, 4, 8 => 0x7d440e0d060002ae8a0383418000a961ca60d060002a1b2c380c1e07118e400157038d41a0c00048b0e0f0388c1a000a9d5c1e071183400154a383c0e0d06000223470783418000ab1436e0706830001e0a961c1e079503482000ab83c980706830021570794c280d0600024e0f03834180008be9c0609038d418000abc0c1e07060002a187
  | 7, 4, 9 => 0x783418ff0004436e0f0683072000a959c1e0706832a6000ab81c1a0c00055b85870483c1a0c1c80036e000781c82000886181e5303834181216b8001e0d06000601b60783418000f0c036e0f03d481a0c00055c140f0703418000ab974060f0388c001570781c18151686036e5d0a03418000aa21c1eab03834180008b83ce2071183400287
  | 7, 4, 10 => 0x781c1a000a9521ae0f260381a0c00055cc40f0683000150db9141e0d060545a1b70781e240d208002ae0f0383504000a8d1c000f07034180008b5101e0712834001570783418000a86d10e450683000150d991c1e0d060004e150db80c0e0d060002a857078d41a0c7f85436e000783418000f21181e4c0383418005ab83c0f1206830001e7
  | 7, 4, 11 => 0x3c0e0d0600184c0003834d6000a96181ee21183400150db8001e0706830602d6aa83c0e0d060002ae8a0781c18000a861c1e53060002a180db83c0e0d21104001272981c1a0c0a8b4b0e0f0683000150da25c1e07060003c150c383c0e0d060002b5470781c1a0c0005662e000181c2823000558060f03834180018383c90070683000157
  | 7, 4, 12 => 0x788c1a000a86cc8e0f0683002000a959eae0f0383418000ab83c0e0e06830720070781c1a0c0a8b510ed10783418000a86de22450383418000ab83cfc0706830001570794c0e25068002ae000383000120c16181e07060002a186e380c1e071a830001273603c0e0d060002ae0f0383418000ad59c1e070683000155ab8fc1e0706830004a7
  | 7, 4, 13 => 0x794c0e0c0a8b430f590781c460d00055c1e077683486000ab83c1a0c0f0545a1b75081c1a0c00044b0e5d0781c1a0c000c1c1e4c03834180025383c0e0d208002b0170781c1a0c00309b8e0007b581a0c0004981e0706831fe000f38001e0d208003c1b60781c1a0cac0002ae090783418000906dcc40f03834181516b83c0e0d060e400307
  | 7, 4, 14 => 0x683000150da10b0e090783418000a9a5c7e0f03834180017383eb40706830001570781e2c0d060003ce0f0383418000aa89c000f03834180049b0000e0d538002a586
  | 8, 0, 0 => 0xc0e1406830001570483c980706830001580003c1a0c00054241b7000241e0706830001178883c0e0d060002a1b8001741e07068302a2d72e80c1e0706830001580183c0e0d060e400158000001e07069e000156001741e0d060002a1b7004441e0711834001570003c0e0d060002a8570000c1e07068302a2d70794c0e0d060002a5880003c1a0c1c8002a1b70003c0eda1183400157
  | 8, 0, 1 => 0x3c0e3d06830001570003e4e070683000157000000e0d208002a5860003e240d060002a1b70781c1a0c1c804001580003c98070683000117001740e1406830001570003c0e0d06054242d7079300eed068300015807a840e0d060002b018000001e0706904001260003c280d060002a12707cc0a60706830001582283c0e0d060002a1b88883c0e0d060002a1182e83c0e0d060e400158
  | 8, 0, 2 => 0x7a6d420706830001584503ca60706830001580003d42070683000127000001e0e06830001560003c1a0c7f8002a1b78400c1e070683000158000001e07208002a1860003c0e0d06000225870003d560706830001570003c0e0d060002a3470781dda0d060002a5880003c0e0d060002afa78883ca607068300015807c300e0d060e4001582e83c0e0d060002a1280781c1a0c000782a1b8
  | 8, 0, 3 => 0x3c0e230c83400157000001a0c00054365860000c1e070683000127000001e140683000126004441e0706830001170003c6a0d060002a1b7000001e0d06000241b6000001e07068002a6168883c0eed0683000158000001e0706830002e6818241e070683000158000001e070690c001560003c0e0d0600022dd7002840e0d060002a587000001e0706830004a60000c12070683000157
  | 8, 0, 4 => 0x1e5306830001260003c0e0d208002a1b7000001e0706830081562e83c0e350683000158000001e0c00054301b6000000e0d060545a586001741e0706830001270003c0e0d060003c1b7000281e0706830001570003c0e0d6310400157002641e071183400157000fc1e0706830001570003c0e0d060e4001270000c0e0d060002a587450241e070683000158000001e0706830242d6
  | 8, 0, 5 => 0x7a840e1406830001580003e600706830001570483c0e0e068300015807a840e0d060002a1b80003c0f1c06830001570003c0e2511834001570003ca60706904001570001c1a0c0005424587001741e07060002a1870003c0e0c1c8002a187000001e07060545a186079300e0d060002adc8001740e0d060002a5870003c0e0d208002a117000001e0712834001560001c1a0c1c8002a587
  | 8, 0, 6 => 0x183c0e3d06830001580040c1e070683000157001141e0706830001570003c1a0c00054221b70003c280d060002a1b70003c0e23068e40015707a84a60706830001580003ce2071183400157000001e0d0600400156000001e07118342a2d6000241e0706904001572e83c0e0d060002a2e80003c0e0d06000223070003c1a0c00054366477f03c98070683000158000001e23068002a1b6
  | 8, 0, 7 => 0x2e83c0e0d060002a118002281e0706830001570003ca60d060002a1b70003c0e3506830001270003c0e0d060003c1572e83c0e0d060002a1b80003c0e0d06010001270781c1a0c1c8002a1b80003c0e0d06054222d7000001e0706904001160003c0e0d060545a1b70183c0e0d060002a3480003c0eed06904001570003d420706830004a7001741e0711834001570183c0e0d060002a1b8
  | 8, 0, 8 => 0xc1e071a8300015707a84980706830001580003d420706830001172e83ca6070683000158000001e0706000241861f83d420706830001580794c0e0d060e400158000001e07069ac001560781c280d060002a1280003ca607068302a2d70781c1a0c00054241b80483d420706830001580001c6a0d060002a5870183ca6070683000158000000e0d06000245860003c0e0d060002adc7
  | 8, 0, 9 => 0x3c980d060002a1b71f80c1e070683000158000001e0d06000221b60781c1a0c7f8002a1b8000241e07068302a2d70003dda0d060002a1b707a840e0d060002a588001741e0706830002e707c30a6070683000158003f81e070683000157018241e070683000158000241e0d060002a1b70003c1a0c00054368470781e240d060002a1b8000000e0c0005430586310241e070683000158
  | 8, 0, 10 => 0x1e071183400126000001e0706830001e62e83c0eed06830001580003c1a0c000543658707cc1420706830001581f9741e070683000158000001e0706830222d60183c980706830001580003c0eed068302a2d70000c1e0706830001172e8241e070683000158000000e0d3c0002a586000001e0710834001560483c0e0d060e4001580003c0e0d060002a3070003c0e0e0683000157
  | 8, 0, 11 => 0x1c1a0c0005436587079300e0d060002a1280003c0e1406830001270781c6a0d060002a1b88883d4207068300015807a86200706830001580003c0e0d06000241b70003d760706830001570003c0e2310834001570003c1a0c00054de1b7000000e23068002a5862e83c98070683000158001741e0706830001170001c1a0c00054b12470003c0e3506830721570003c0e0d060e400117
  | 8, 0, 12 => 0x1e0706830003060014c0e0d060002a5870003c0e0d060002ac57001141e0d060002a1b70003c0e14060002a1870794c0e3506830001580003ca6070683000127004441e0d060002a1b70003c0e0c00054301b70781c1a0c00054245880781e380d060e40015800000060f0388c001560001c1a0c00054225870794dac0706830001580001c1a0c00054b0fa707c3098070683000158
  | 8, 0, 13 => 0x3c0e23068002a1b7000281e070683000127000240e0d060002a5870794c0e0d060002aa288883c0e0d060002a1280483c0e350683000158000241e0706830001278183c0e0d060e4001580003ca607060002a1870003c1a0c000782a1b7001881e0706830001570003c1a0c1c804001570003c0e0d060002a887079300e0d060002a74800000ba140683000156000241e070683072007
  | 8, 0, 14 => 0x3e180706830001570781c1a0c00054221b80781c280d060002a1b8000001e0706830003760003c0e0d0600400157001300e0d060002a587000000e0d0600022586000241e07060002a18707a6c980706830001580001dda0d060002a5870003c0e3506830001170003c0e1411834001570003c98070683000127451741e070683000158000001e0706830081260781c1a0c0005436648
  | 8, 0, 15 => 0x1e0d060003c1b60794c0e1406830001580003c0e0c00054305877f1741e070683000158004201e0706830001570003c980706830007470794c0e0d060002a1b80003c0e2506904001570483c0e0d060002a8580003c0f1206830001570003c9807060002a1870003d42070690400157000001e0706000221860003ca60711834001570781c280d060002a1180003c0e0d0600024587
  | 8, 1, 0 => 0x4441e07060002a1870003c0e0d06010001570781dda0d060002a1b800000120706830006f60003c980711834001570003c98070683072157000001e071183400116001741e0706904001570483c0e0d060002a1b80781c1a0c0005436848004441e070683000127000241e0711834001570000c1e0706904001570003c0e0d063fc00157000001e0d208002a1b60003c0e0d060002b017
  | 8, 1, 1 => 0x7a840e0d060e4001580781c1a0c0005436588000001e07069ac001260003d4207068302a2d7000001e07068002a5460483ca6070683000158079300e0d060002a1180003c0e1406830001170003d360706830001570003c0e23068002a587079300e0d060002a1b80781c28ed0683000158000241e0e06830001570003c0e0d06000221b70003c0e0d208002a1270003d420d060002a1b7
  | 8, 1, 2 => 0x2e83c0e0d060002a8880003c0e23068002a5470003c0e0d060002aa27000001e0d060545a1b6000001e0706830007460781c1a0c00054de1b80000c1e0d060002a1b707930a60706830001580003ca60706830001173100c1e0706830001580781c1a0c1c8002ac580003cdc0706904001570781c1a0c00054225882e83d42070683000158
  | 9, 0, 0 => 0x183c0e0d060002ae000783418000a86d81ea10383418000ab8001e0706904001568883c0e0d060002ae0f0383418000a9bdc1e070683000152c383c980706830001570003c0e0d0600022c0f03bb41a0c00055c120f0383418000ab83ca60706830001570781c1a0c0005422e0f038501a0c00055c1e070683000150db8001e071183400156
  | 9, 0, 1 => 0x3c0e0c0005430c000383418000a96181e071a83418000ab8001e0706830001260781c1a0c0005424e5d0781c1a0c00055c1e070683072000ab8001e07068302a2d6
  | 10, 0, 0 => 0x1e070683000156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0xffffe07ffffff000fcffe07ff0f8f000fcfffc7ff0f8ff1cfcffe07ff0f8f000fffffffff0f8f000fcff807ff048ff00fcffe07ff0f8f000a8db606dc0e0a000
  | 0, 1 => 0xffffffc960b00000ffffe07ff0f8f000f0fc007e9048f000cce38071ff00cfe003001f800f070ffffffffffff0f8f000fffffffff0f8ff1cfcffe07ff0f8f000
  | 0, 2 => 0xfcffe04960b0000000001f800f070fff54b6dc37b0d8ff1cffffe04960b00000ffffe04960b00fff54b6c037b0d8f000ab4923c84f2700e303001f800f170fff
  | 0, 3 => 0x3001fb69f4fffff54b6dfb7b0d8ffff000000000f070ffffcffe07ff0e8f00000001f8000000fffffffe04960b00000fcff807fff48f0000f03ff816fb70fff
  | 0, 4 => 0x54b6df812090000057b6ffb7b0f8f000fcffe07fffe8ffe0cce38071ff00cffffcff807fff48ffe0fcffe04960b00000fcff804960000000fcffe07ffff8f000
  | 0, 5 => 0xfcff807fff48f00054b6dc37b0d8f00057249f923f1f5ffffcffc07fffd8f000fcffc07ff0d8f000ffffe07ffffff000fcffe07ff0e8f00054b6c037b0d8ff00
  | 0, 6 => 0xab493fc84f270fff54b6c037b0d8f000f8ff607fd0e8f000000000000f070fff54b6dc012f9700e3fcff804960000fe0fcff80496007001fab4920484f270000
  | 0, 7 => 0xfffffffffffff00003003f800f270fffffffe07ff0f8f000fcffe07ff0f8f000fcff9fffff48f01ffcff80496f070ffffcfffc7ff0f8ff1cfcffe04960b00000
  | 0, 8 => 0x57b6dfb7b0dff01f54b6dc37b0d8ffffffffffc960b00ffffcffe07ff0e8ff00ecfbe04960a00000fcffe07ffff8ffe0ecfbe07dffe0efe054b6c3b7b0d8f0e3
  | 0, 9 => 0xfcffe07ff0f8f000cce38071ff07cfe3ffffe07ffff8f000ffffe07ffffff000ffffe07ff0f8f00054b6c037b0d8f000fcffe07ff0f8ff00ffffe07ffffff0e3
  | 0, 10 => 0xfffffffff0f8f00003001f800f070ffffcffe07ff0e8f00003007f8000b7001ffffffc7fffffff1cfcfffc7ff0f8ff1c54b6c037b0c8f00054b6dc37b0d8f000
  | 0, 11 => 0x1f800f070fffab493fc84f270ffffffffffffffff000fcffe04960b00000fcffe07ff0f8f000fcfffc7ff0f8f00054b6c3b7b0d8f000000000369f4fffff
  | 0, 12 => 0xecfbe07dffe7efffcce38077ff4fffe0fcffe07ffff8ffe000001f800000000003001f800007001ffffffffff0f8ff1c13041f82001f101fdcf7c04160900000
  | 0, 13 => 0x54b6dc0120900000ffffe07fffffffe0fcffe07fffe8f000fffffffff0f8ffffdcf7c077ffd8ffe0abdb7fedc0f7a01f00001f8000000f1c03001f8000070fff
  | 0, 14 => 0xfcffe07ffff8ffe054b6c037b0d8ff00000000000007001f54b6c037b0d8f000ffffffc96fb70000ab49204840200000ffffe07fffffffe0ffffe3fffffff0e3
  | 0, 15 => 0xfcff807fff4fffe0ffffe07fffffffff23083f880027001f03007f8000b00000ffffe07ffffff0e354b6c037b0d8f000f3fc607e90fff000cce38077ff4fffff
  | 1, 0 => 0xfffffffff0f8f00054b6dfb7b0d8ffff000000000f0700e300001c0000000f1c54b6c037b0d8ff00cce38071ff07cffffcffe07ff0f8f000331c7f8800b70003
  | 1, 1 => 0xab4923c84f27000003007f8000b70000fcff807fff4fffe3fcfffc7ff0f8f000dcf7c077ffd8ffe0ffffffffffffff1c00001c0000000f1c0000000000000fff
  | 1, 2 => 0xfcffe07ffff8f000cce38077ff4fffe0ffffe07ff0f8f00003001f800017001fab4923c84f270000fcffe07ff0e8ff00cce38071ff07cfff54b6dfb7b0d8ff1c
  | 1, 3 => 0xffffe3fffffff000ffffe07ff0f8f000fcffe079ffb0cfe0ab4920484f2700e3ffffe07ffffff00000001f8000000000fffffffffff8ffe0ab493fc84f2700ff
  | 1, 4 => 0xcce38077ff48fffc54b6dfb7b0d8ff1fab493fc84f2700e3fcffe07fffe8f00003001f800007001f00000380000000e3ffffe07ffffff000cce38071ff07cfe3
  | 1, 5 => 0xf0fc1ffe9048f000ecfbe07dffe7efe3f3fc7ffe90f8f00054b6c037b0d8ff00ffffe07ff0f8f00054b6c037b0d8ffffffffe07ffff8f000fcfffc7ff0f8ff1c
  | 1, 6 => 0xab4920484f27000054b6dfb7b0d8ffffab4920484f270000ffffffc960b0001f23083f8800200000fcffe04960b0000003007f8000b0001c331c7f8800b0001f
  | 1, 7 => 0xab4920484f27000003001f800f070fffcce38071ff07cfe054b6dfb7b0d8ff1cfffffc7ff0f8ff1cffffe07ffffff0e300001f800f070fff54b6dfb7b0d8ffff
  | 1, 8 => 0x54b6dfb7b0d8f000fcfffc7ffff8fffc030003800f0700e354b6c037b0d8f00000001f8000000f1c54b6dfb7b0d8ffffcce38077ff4ffffcffffe07ff0f8f000
  | 1, 9 => 0xab4920484f270000ab4923c84f270fffffffe07ff0f8f000fcff807fff48ffffffffe3fffffff003ffffe07ffff8f000cce38071ff00cfffffffe07ff0f8f000
  | 1, 10 => 0x54b6dc37b0d8fffffffffc4960b00000fcffdc7ff0d8ff1cffffffc960b0001ffcffe07ff0f8f000ffffe3fffffff0e3ffffffc960b00f1c00001c0000000f1c
  | 1, 11 => 0x369f4fffe0fcffe07ffff8ffe0ab4923c84020000000001f8000000fff54b6dfb7b0d8ff1ffcffdc7fffd8fffccce38071ff00cfe354b6dfb7b0d8ffff
  | 1, 12 => 0xab4923c84f270000ab4920484f2700e054b6dc37b0d8fffcffffffc960b7000354b6dc37b0d8f000fcff9fffff48ffff0000000000000fe0000003800f0700e3
  | 1, 13 => 0x3800000000000001f800000001ff4fedc7fb0d8ff1ccce38071ff07cfe300001f8000000f1cf0fc1ffe9048f01fcce38071ff07cfe0ecfbe07dffe0efff
  | 1, 14 => 0x1c0000000ffca8db7fedc0e0a01f00001f800f070fff57b6ffb7b0f8ff1ccce38071ff07cfffffffe07fffffffe054b6dc37b0d8ffffab493fc84f270000
  | 1, 15 => 0xa8db7fedc0e0affffffffffffffff000fcffe07fffe8f000cce38071ff00cfffab4920484f2700e0000000369f4ff00000001f800f070ffffcffe07ffff8ffe0
  | 2, 0 => 0xa8db7c6dc0e0af1cffffe07ffffff000ffffffede0f0afffa8db606dcfe7affffffffffff0f8ff1c000000369f4fff1c00001f8000000fff54b6dc37bfdfff1c
  | 2, 1 => 0xfffffffff0f8ff1cecfbfffdffe0efff0300600000b70000fffffc7fffffff1cffffe07ff0f8f00000001f800000001fabdb606dcfe7a000fffffffff0f8f000
  | 2, 2 => 0xffffffffffffff1cf4fedfffb0d8fffffffffffffff8ffe0fcfffffff0f8ffff0000000000000ffff0fc1ffe9048ffffffffffede0f0a000ffffe04960b00000
  | 2, 3 => 0xf070fffa8db606dc0e0afff0000000000000ffffcfffc7ff0f8ff1cf3fc03fe9f4ff0e3f0fc1ffe9048fffff0fc007e9f4ff0000300038000070003
  | 2, 4 => 0xfffffc7ffffff00000001f8000000ffff8ff7fffd0e8ffff000000369048ff1c00000000000000e3ffffe07ffff8ffe0a8db606dcfe7a0e3fbfd207edf6ff000
  | 2, 5 => 0x54b6df8120900ffffffffffff0f8f000fffffffff0f8ffff000000000f0700e3030000000f070000fcfffc7ffff8fffcfffffc7ffffffffc54b6dc0120900f1c
  | 2, 6 => 0x925c2580c0af1c000000369f48ffe000000380000000e3fcffe07ff0f8f000fffffc7ffffffffcffffffc96fb700e3000000369f4ff000fffffc7fffffff1c
  | 2, 7 => 0xfffffc7ff0f8ff1c000000000f070000ffffe07ff0f8f000ffffe07ff0f8f0000300238000270003a8db63edc0e0a0e354b6dc37bfdfffff00000380000000e3
  | 2, 8 => 0xa8db7fedc0e0afffffffffc960b00fff000000000f0700e3fffffffffff8ffe0ffffe07ff0f8f000fcffdc7fffd8ff1cf0fc03fe9048f0e3fffffffffffff000
  | 2, 9 => 0xfffffc7ff0f8ff1cfffffffffff8fffc000000000f070000ffffffffffffffe0fcffe07fffe8f000f0fc007e9048ffffffffffc960b00fffffffe07fffffff1c
  | 2, 10 => 0xffffffffffffff1c030003800f0700e3ffffffc960b000e30000038000000ffffcfffc7ff0f8f000f0fc007e9f4ff0e3fffffc7fffffff1cf0fc1fc800000000
  | 2, 11 => 0xfffffc7ff0f8f000fffffffffff8f000fcffe07ff0f8f000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00007fffff0410fffffffe0c04facacdfffd81b9d9ff9c00db64edf3fba535fffffffe0c04facaffff9b01b900ff880000006df3fb041000db64edc2e2a125
  | 0, 1 => 0xffffff8008000880ff000001b9d90410f2fc127e0404f24acde38971ff00cfe0ff249b120c045acaffffff81b9d90c90ffffff81b9d9ff9ccdfbed81b9d90c90
  | 0, 2 => 0xcdfbed800800088000fffffe4626fbef00b6dc01b1d9ff1cff00000008000000ff0000000800f36f00000001b1d90410ff4923fe4e2600e300000001f3fb0535
  | 0, 3 => 0x3204127ff7fff77f00ffff81b1d9ffff0000007e4626f36ffffffffe0c04faca00ffff800000fbefffff9b0008000880ff00007fff0404000d03ed81fbfb0db5
  | 0, 4 => 0xffff800000088000006481b1d90410ffffffffffe6ffefcde38971ff00ffefffff9b7fff04ffeacde3890008000880ffff9b0008000880cd00007dfffb0410
  | 0, 5 => 0xffff9b7fff040c8000b6dc01b1d90c10ff249b123d1d5edaff00007fffdd0410ffff9b7e0c04facafffffffffffffedaff00007e0c04000000b69801b1d9ff18
  | 0, 6 => 0xfffffffe4e26fbef00b6dc01b1d9fe18f2ff76ffc6e6f36f00000001f3fb053500b6dc7e46260863ffff9b000800fbeaffff9b0008fb0895ff00007e4e260000
  | 0, 7 => 0xfffffffffffffeda00006481f3fb0535ff00007e0c040000ff00007fbddd0410ff0064ffff040405ffff9b01fbfb0db500fffcedf3fbff3dffff9b0008000880
  | 0, 8 => 0x32041203b1dd141a00b6dc01b1d9ff7fffffff800800fbefffffff81b9c0ff8ccdfbed8008000880cdfbedfdfffbeff5cdfbedfdffe2efe500492381b1d904f3
  | 0, 9 => 0xf2ff76fe0404f24acde3897fff26cfe3ff00007fff040400ffdb64ffffffa535ff00007fbddd041000b41001b1d9f618cdfbed81b9d9ef94ff00007fffff0473
  | 0, 10 => 0xffffff800800fa88ffffff920c04fbef00fffcedc2e2fb2d0000648000fb0015ffb6dc7fffffff1cffffffffbdddffde00b6dc000000fa0800b6dc01b1d9fe18
  | 0, 11 => 0xffff920404fbefff6dbbfe4e265aebffffffffffff0c90ffe3890008000880f200007ff7ff041000fffcec0000fa0800492381b1d904900000007ff7fff77f
  | 0, 12 => 0xcdfbedfdfffbeff5cde3897ffffffffaffe3897fffffcff000ffff8000000880321c76820004300fffffffffbdddffde32041202001d101acde3890008000880
  | 0, 13 => 0xb6dc0000000800fffbedffffffeff5ff00007fffe60400ffffff81b9d9ffffcde38971ffd9cff000db64edc2fba13500ffff800000fb8c32ffff820004fbef
  | 0, 14 => 0xcde3897dfffbcff000a28801b1d9cf100000000000fb001500924401b1d9a514fffffffe4e260880ff00000008000000ffff9b7ffffffffaff00037fffff04d2
  | 0, 15 => 0xffff9b7ffffffffaff00007fffff0535321c768e0026300f0000648000000000ff00007fffff043100b65401b1d9f71cf2fc127e04fff25acde3897fffffffff
  | 1, 0 => 0xffffffedfbfbadb500b7fd81b1d9ffbd0000007e4626006300b6dc000000fb0c00b2cc01b1d9ef14cde38971fffbcff500db6481b1d90410321c768e00260003
  | 1, 1 => 0xff4923fe4e2600a10000648000fb0010ffff9b7fff26ffeb00fffcedf3fbad35cdf3cd71ffd9eff4ffffffffffffff9c00fffc800000fb2d000000000000f36f
  | 1, 2 => 0xff00007fffff0410cde3897fffffcff0ff00006dfbfb04100000000000190010ff4923fe4e260080ffffffedfbe2ffadcde3897fff26ffef00ffff81b1d9ff9c
  | 1, 3 => 0xff4923ffffff0490ff00007fffff0410cdfbedf1ff00cfe0ff00007e4e260063ffff76fffffff77f00ffff800000facaffffffffff04ffeaff4d33fe4e2610eb
  | 1, 4 => 0xcde38971ffd9fffc00b6fc81b1d9ff1dfffffffe4e2608e3ffffffffffe60c80320412020004100a00492380000000e3fffc127ffffff65acde38971ff22cfe1
  | 1, 5 => 0xf2fffffe0404facacdfbedffffe6efe7f2fc76fe0404f24a00b6dc01b1d9ff1cfffc127e0c04f24a00000001b1d9f77fff000071ffd9041000fffc81b1d9ff1c
  | 1, 6 => 0xff4922fe4e2600630003ed81b1d90db5ff4920fe4e260021ffffff800800188a321c76800000000000db6480000000000000648000d90014321c76800000300f
  | 1, 7 => 0xff48027e4e2600420dffff800800fbefcde3897fff26cfe000ffff81b1d9ffdeffb6dc01b9d9ff1cff00007fffff04520003ed81f3fb0db500249b01b1d95eda
  | 1, 8 => 0xffff81b1d90c90cdfffdfdfffbfffdff0003120c0400c200db6481b1d9a53500ffff800000fbce00b6df01b1d9ffdecde3897ffffffffcffdb6481b9d9a514
  | 1, 9 => 0xffdb64fe4e26a125ff4923fe4e26f3efffdb64edfbfba535ffff9b7fff04ffefff00027fffff0412ff00007fffdd0410cde38971ff00cfe5ff00007fcee60000
  | 1, 10 => 0xb6dc01b1d9ff5effb6dc0008000800ffffdf01b9d9ff9cffffff800800088500db6481b1d9a514ff00017fffff0490ffffff800800fb8c00fffe800000fb6f
  | 1, 11 => 0x7ff7fff77acdff997dfffbfff8ff4923800800008000249b0000005aca00b6de01b1d9ff1effffdf7fffddfffecde38971ff00cfe300b6dd01b1d9ff9c
  | 1, 12 => 0xff4923fe4e2600c2ff49037e4e2600e200ffdf01b1d9fffeffffff820804088200b6dc01b1d9ad14ffffffffff04ffef00ff9b000000fbea004923fe462600e3
  | 1, 13 => 0x492380000000800000648000000005f2fede7fb5ddff5ecde38973ff04cfe200ffff800000fbadf2fc76fe0404f24fcde38971fffbcff0cdfbedfdffe2ffef
  | 1, 14 => 0xfffd800000fbed00df76edc2e2b12f00ffff81f3fbffff00b6fc81b1d9ff1ccde38971ff19cff0ffffffffffffffff00b6dc01b1d9ff3dfffffffe4e260880
  | 1, 15 => 0xffffedc2e2fbefffffffffffffadb5ffffffffffe6ada5cde38971ff00dfeaff4921fe4e2600e10000007ff7ff041000ffff804222fbefffff9b7ffffffffa
  | 2, 0 => 0xfffcedc2e2fb2dffff9b7fffff0c90ffffffedcae2fbef00db64edf3fba535ffffffedfbfbffbd0000007ff7fff71c0003ed80000009a500b6dc7ff7ffff1c
  | 2, 1 => 0xffffffffffffffffcdfffffdffe2ffef0000000000fb0010fffffcffffffff3dfffc1201b9d9f618000412000000100affdb64ffcee6a125ffffffffcee6fbef
  | 2, 2 => 0xffffffffffffffdef2ffffffb5ddfffffffffff1ffd9cff000ffffedf3fbffff0000000000000125f2fffffe0404fbefffffffedcae2a9a5fffc120008000000
  | 2, 3 => 0x3119041000db64edc2e2f36f000000000000524af2fffefff7ffff7ffffc137e0c04f2caf2fc9b7e0404facaf2fc127ff7fff65a3200020200040002
  | 2, 4 => 0xffb6dc7fffff0c100000890000000880f2ffffffc6e6fbef00000001b1d9f71c0000000000000063ffff9b7fff04ffea00db64ffc6e6a167fffc127e4e26f24a
  | 2, 5 => 0xffff800000fbefffffffedfbfb0c90fffffffe0c04fbef0000001204040042ff0000120c040000ffffffffffffffffffffdf7ffffffffe00b6dc000000fb0c
  | 2, 6 => 0xb6dc0180c0fb0c0000007ff704f76a00012180000000a1f2fc127ff7fff65afffffdfffffffffdffffff920c0408c20000007ff7fff65afffede7fffffff5e
  | 2, 7 => 0xffb6dc7fbdddff1c00000001f3fb0410ffdb64ffcee6a125fffc127fbdddf65a000020800022000100db67edc2e2a1e700b6dc01f3fbff3d00000300000000c2
  | 2, 8 => 0xdbededc2e2a9a5ffffff80080009a50000000042220021ffffffffffe6ffefffdb64fe0c04a000ffb6dc7fffddff1cf2fd33fe0404f2ebffffffffffffffff
  | 2, 9 => 0xfffede7fbdddff5effffffffffddfffe0000007e46260000fffffffffffffffaffdb64ffffe6a525f2fc127e0404f36fffffff8008005acaff00007ffffff71c
  | 2, 10 => 0xffffffffffffffbd0d00010008000080ffffff80080008e3004923800000f3ef00fffcedf3fb0c10f2fc127e4626f26bfffffeffffffff7ff2ffff8000000880
  | 2, 11 => 0xffb6dc7e0c04fa08ffffffffff040c8000fc106df3fbf618
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 347 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 347 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 347 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 347 then wireAt i else 0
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
  | 3 => 2
  | 4 => 15
  | 5 => 256
  | 6 => 2355
  | 7 => 3888
  | 8 => 900
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xad89132c945d7119
  | 4, 0 => 0xf5f478b5eca65d77e05b47d2ccdbbb26bc4ef36aa7bba397963bbb6382bc2eb77c4877f779f24582513fb63a4f12657a4686a43b3cbddffc38141427
  | 5, 0 => 0x3ecb99443d68bba73b0729283a9f5114380bf89a37b93777377094943673572434221ac432dec13332be2836321d1e9532018f852f5bbc722ec4021f2e44c1642e161e7a2d1362192caf7e2f2bf8d9282908e66d28fc36062672d1c52663e5f42643064224fe208124483407239bd835236d36a221b8539f219c160e210a0e911f7f0ec81f1be7a51d3444101d0f47e11caac1f41ca418f319cde5671965b2aa18f130aa17fbdcbc15d1f3281319c8fd114224280f6f10230f5a3df50e8372af0e62ddb60e5480f40bb425930b4ff15709ac44bd093ccf4c06f786ca0699aa6a0671112504c56a6604bd3a90047f40250467430003e39a1303d9bdeb0282eace
  | 5, 1 => 0x803f0add7d5712227b33e40c7ad026ad7a802c6278c1958373cabfa972d3bb4c71c330477116694670925e34707994477035d4446f0b180e6e96c1276d9302876cf92d3e6c355f2a6bcca6ac6aeb0b076975b35367109423666d100563bdaba563abb50961c5b4a75f4d61765da66e3f5d5b6f235d3f50185c920fb45c7cc0be5c3cf8f05bc75eed5bc710c45a82d759596ce20956f6558d564f30be55214351548394a6525f45f851a2dbcc50d3d9394fe7a0d04e85297b4e1144174deae3d04cfddd024b6808264b17f08f4931b1e8492db8644732bc1546029d95451b09424434e25d43b73c1f4252e153410cddb23fb9a17a3f80cf683f4033583f2ac79b
  | 5, 2 => 0xbc90311abbed499dbbdd6f8abb8555c2b92e6269b63858a4b611333eb607a03cb5c0d288b54fb9e6b47ac7d0b4261b15b2f99483b1a97e0fb159b8d6b0ce2f1faff02701ab988cd0ab878f62a930d044a7fc2f61a5795d86a51edaaca481d7d4a33024f3a02ddf889f3b38179dbb2bfc9d9ffaf89cfa59d19cdf75459c7e53409bf999ae9bb6abac96e73ea59699712c96597cc2963a595395c2ca6495663c4094a70303929b4f3c9296220191e5c1928ef26bdd8e6afa3d8e0efb4c8dfe85fe8bb36dab8b48c17a8b2b22b989a88634894f811e88cbf2988757130d86dcc80d85e0ee978524595a82a614928240c87382229107821733e681ecd6ee8093831a
  | 5, 3 => 0xffab9f32fceb5b3afb3bdd95fb389f42fa525b71fa4c4106fa210620f9ebae8cf9ad6db3f6874ecaf54c60f3f0e54b2ff0c230d0eacfff1deac21cddea93a29ae9e16a3be954eff5e776916be6ba3d44e57b797ae571fac3e5609ea2e54c3419e258cf16e2365b9ee07627d4de79d4c7dcfdc69cdcfafcf7dcefb83bdbe68eecdb71b565d968eca0d9513e78d92086b1d9175b0ad7449a40d7251be9d58cfa39d4ab8b88d4885c86d25e3b41d23c600cd2239a27d0004c93cffd8d07cfd0ba27ce289c3ecdb02ee8ccc3fb0dcb9a4d70c9bab6d0c9b5f078c9b09ecdc65f14b5c5b29409c5a6faa1c08cc7b2c0187161be985a70bdfaf221bd69992dbce8f9da
  | 6, 0 => 0x69d73710685118c06719c30065a9a5a06474048061940850618ff2d05b3731805ada71c0564b9500514ad1204e9f79604e9af6e04c554b404ad807804992455049540fb0468a3470454068d04251f5c0401b2bc03bd8f5103b34bc003ac249f03824e66035a2eed0347e14a0320d5bf031e6a7c0302d5ab02f8b3d202f1976302ef062a02ed76e002e7340c02c68b1302b42c960290781d0282eace026492fa025c9cc3024a020502305aa5022e7f12021f2948021e56b00207ae47020679880196fffc018e00230153444000eda6d000a042a00096c39a009692f5009460830091daa4008a45b1006e230e006237a8005bb8a0005988590020eac5000b2702
  | 6, 1 => 0xdff31450d9a1f260d9371530d8786d10d587b960d089b3c0ce732c40cdeca3b0cdc4ca20ca1613f0ca0cfd00c87ca9e0c6fa14d0c5b0d1e0c50b34f0c2365bd0c1e936e0c0e0fa50c094aac0bb7f2590bb478620baa2bbb0b8e0f7f0b8248460b7ed43d0b456ffd0aeab8a00a9ed8df0a5e03e80a5cc6ef0a5699f50a118e5609d61b6709d0e694099e9d3f0955cb830951b4db0946300209368fa0092e7e4f092b6f9b08d7f62e08d22e8508cfd43008910dc30873f301086a4e2a0861fceb085c73e4084b6cb40835f89607f5c40707c5b0a7078f5bad07522af60737955b072a21520728c521070df62806f8b81806e30c3d06d6d34906d42cff06cc847a
  | 6, 2 => 0x15aa681b1584a148157431ad15626a95155d9d82155c002a1531892614e281d514c5752014c27d3214baca8d14b39e48149afe81144e596f1429475b1422bef61413bf8413f75f5e13dc92bf13c2b8bf13a59b54136db4d2135ed4d512eb949112e6408512a5f0cb129855be1282a36b127a5a401276a3ca125e997e1206f9081204e72a11f6c8a811a89dce117615d81110845210f7781810f2e59110be6d87109492571087b78810740066100bc25f0ff454690fedfe750fd8e60c0fb83d130fb606520f9498c20f6b2c8f0f6174440f5d3dff0f0fdf7a0eefda9f0edf60a10eb244900e9fc0db0e97c6920e8ccaab0e2d86a70e2a1d980e22ae350e1a999d
  | 6, 3 => 0x1bf54fdb1bf141251ba9c3f91b9a9b3c1b8d61451b63bd291b3044941b0a0df01b0618091b046f1f1af4d2841aa94bde1a9a11231a8c12d41a65d4661a6333941a5e225f1a59ef5b1a435e511a3cf1781a2bc1e71a23d4d41a16f64b19f9994b19f7efec19effb1b19b9c86819b71e5a199e74e81982bcc0197ea6d019799bfd19790a2e1946090418e84a7318e3578118de295518d6b6df18a663bd189b0450187585ab185ae1601823fdfb181fb9ea17de9cac17d0331317ba9f93176b21e01734d7dd170b83b116c9f33616be7d8a16ad8a1616ad367416a65adc16904f3f16597d23165701d01625405d15fddb7015eaf48a15d1f32815cfbd3115b45781
  | 6, 4 => 0x22b87ca422afdc652283b12b22725c46226f2cb6226035f92255fcb9224f4f822246e2e521fe11cc21e1c0e3216e7182214a8b7b21400b6f2108a4b020fa703320d45f9020d3e93f20c3baab205ad1642042a0d22039ec4f201c8dc42011147a1ff2102c1fdbacdb1fd528dc1fa64a3d1fa35a421fa2e5251f96eeca1f601c511f4175881f32b6a61f0b41cb1efc13d11ee09f6b1edd18f21eda63d71eb15bc01e8e76981e5d01b71e586d1a1e214df71dfcafb51de8a87b1dde58651dc1a4da1db513871d9c05f61d98a1821d8a61b51d6a54de1d4a39ee1d0ce0b51ce606691ca8e91b1ca2238f1c87af0a1c7aabdd1c607a4e1c5d36711c53e8b81c07a01a
  | 6, 5 => 0x29dbad1429d7e45929cb053129b91f8b29711cf9295bc1bf293c0c3328e9a92228df5ca328cadbbc28a847bc28a3901b2866f0592844ff582834a94427ded55727b9656427b7641d27534172273268db271c402526ff986526eb0246268f39bd26660f1e2633c0c42618eeb5260ebbeb260acc7c25f58af925ef89fe25d5d4de25cef41d259c0b72258a9194253e0ff1253c14a22537e208251c6931250ca35b24f3eec224d3bdbe24d0f92424c5a89e24aabea12491f6ed2483e9122458196c243a1939240d75e123eee45c23b90a9a23af96b023ae626723a27b21237f47f02376dbed2369c365236192a3234e24d622fedd3622f32c9722c3483722bd74ac
  | 6, 6 => 0x30df8ea830b8ee4530b17a1b30a28f5030a260ec30a045da308669df3072394f3048da732fe85a292fcf65772fbb54072f7ad77c2f6b818d2f6346b42f60deb62f164a2a2f1612dd2ef064a32ed593102eb1aa0b2e80e4e22e43c1832e33740b2e32ba102e2b44da2e0e51102df15f842ddde0ce2ddb3bc92d676a9a2d4461a42d2a56e22d27a7602d25d3a22d02c8e62cfd1e302cbea28e2cb1f43b2ca8fbfe2ca7cc942c6fe6122c6de4ae2c50ed702c42e6152c37b6d92c321ad72bedc5d12be8ff182bac739c2b983c732b7a60812b50c1662b4fd7bb2b44183b2b3c1c9b2b3162bf2b209c402ab7fe012ab5c3042a661c5c2a0c4a9529fe059729f3cf52
  | 6, 7 => 0x37c6b7cc37a08720379a7acf377e5c10377a77ba375db788375335f4374712233744c310373e2dd7373976af36de1e22367f024d366e59d63655d9c13647e956360d155b35ef82c635ef20c435dcd1bc35cdbc1435b847f635b61821359aff573534f1c4353007c2351a954d34fd9d4234c839b734bd92e334b8849d34b51e5934702ab834497dce3444f37233e5ce0d33d1d7f933c6144d33b2438f336957d13347b365333c7658332e7013332d09c6331bed9932fc7e7c32d3811132c592c432a7b16b32939ffb3288d06f3280180f325db4793215f77b31e2878231d370fb319963de3173bc373136c3e1312dc070312a8495310bc47930f1c3a630dfecad
  | 6, 8 => 0x3dbbcc8a3db54a233d7b1e3a3d7319cb3d6089e83d5cbad63d4989f33d4337b83d3ffca23d3a8c733d0c07d63cdba1be3cc117773cb986ea3ca9f1eb3ca2ff6d3c97b1a23c9623c03c5184be3c43aa6f3c36c5d23c315ccc3c07c4dd3bda3af93bd6dcde3bd55c8d3bcc4b8e3b95fadd3b920d203b7342fb3b3d39543b388a523b2ea43e3b1f613a3aff939a3a95f4a63a8b49083a67b0ae3a655dd23a231f303a0b8f743a03ccc439ec84d839dea19739d4239a39c4ea2239c2852039b03b3839ac9874396c6d243949f542391d77bd39033f3838e746f338d4a3b238d20fe038c71cb738bcea35389760d4387faa8238471546382bf0e737fdc3b137e0d9bc
  | 6, 9 => 0x449239204488c270446221da440fb80943cfd02243b0230743a97aee43a1de0c438693be436f0aa84357266d43399b5643378f5a4318960143170a4742ec560042ec4f9642e0aa8742ad9c6542a8c405429ad41f4247c480422ec1864226a3c44208f6c041cf31b7419009154183cd8d417b2e304176695941652ae74159f7544145ef664107d3b140f3410940da7e9940d3a2cd40ad1c4f408984f040405d43402cd5ed401ebbc6401aa51e4010ad953ff858663fc476753fbacbe33fb9c1a73f7e6b503f613c1c3f55cdf13f2aed2e3f25fd303f082ffe3ec522fb3ea9be103e9ebe6f3e8930653e7d97283dfe28943df392da3dd9c5403dd719173dcbf777
  | 6, 10 => 0x4bcfbc074b9921f24b520d334b27d5f44b26955e4afb3fbe4aefda944ac5524f4a4b5c5c4a4b49144a446f0c4a21ae1c4a1b698049f37a7b49d8237e49d17d9649d1060a49cba35549c8648d49a38168494c171f494735504940b5f6493f824649355c6f490b8e7148fce46a489c6ed44831c4a748284047481471dc47cfd14847bd546947ab02c8477cfb084778e29b475962ae474844334741eb7c47416fbd472e71c246fd417446f8474e46e624f846d32f2046b6d1e446b5f49846b0c40f468d23fb4688cade467102534665867f464506fd46341cd2462fd8d945c9a08d458a4b52453a2ed1451875244503f0ff44ca853544c698cd44b865034493e701
  | 6, 11 => 0x51c74f21519b656351917fdd517ef84b516474b2515f012d5153d3da5139d775510d797d5108d17e51056b6550ea6af550dd523450c33d7f50ae792550a44ff050661d69505d1074505bfdf1503c710f5025ef304fb965aa4f7e157b4f7aea7a4f735dc94f4303f84f302ef64f1ec0974f0cca814ef755754ed7441f4ec477954ec0e3b74ead508a4ea8f3604e838fd64e7f18cd4e7c43824e7be19a4e681b594e5dc19d4e4ba9544e3dbf714e3b60b84e26e7d94e1126184dff04c14debc70e4dbfeac94d63d30c4d35b9f34d1c66ab4d1483af4cf9e4f34ce8f0c84cc4a7854c9e6ed44c6b89114c61664e4c58a61e4c25a70a4bf2428b4bef001a4bd51013
  | 6, 12 => 0x58149a66580dbe8957f3f16d57f0855e57c3df5957c1802e57ac9dc457a0f679576d9832575353535718d2c856b531da568a2bd6566c71ba560e443756066f6455fba6e955f3c92f55b7ac0b55a8d8d055909c5b5589de9155816693552376a7550fb03554f11b9c54ef863654dca6e254dabca754bd1de654a6b8355481c055547e03ca546f0da55446ba0353fc140353f5ff4253ddce7253da5ec753cd093a53bc83ba538997d153874fa0537bc7e55371d95e5362b45353569780533da136533a3d3d532cafce5325f6f6532180925302a98252ce335352ba316852af22675293031e52893af3527c3024527bfd52522be0d151e93d2751d7d85e51cf084c
  | 6, 13 => 0x5ef8376d5ef034b45ecc03995eb35d135e4a6d1a5e398fca5e215d8a5e177c725e0cc5375e04f39f5dff2b7d5dba74a65d97b4845d6c51db5d5800315d3edab75d2ac9475d0d058b5cd76c4b5cd5b01b5cb7917b5c9fe1da5c97e4605c7cf9a75c64fbb55c137df25c0d382b5c086b185c0700345bd8c86e5bd744525bae85f05ba4872e5b77bcbf5b73aee45b7027a85b41fdcc5b39ef025abdb5fc5aa367b65a86ec075a644a7b5a177f9259ffad0a59db6b9959d84ae759d06ea7599bdd77598311f259816ce75956a68a5953184e58d046b158c16e0758afb4c058aab126589165cf5884663f585b5cc258536b64584db3b1583adc82581b989858178a29
  | 6, 14 => 0x66d3900e66bf861a66b14a6c666b0c5c6602338465bc478d65adf7c165875f866521bac364d7415364b5915964add09c649b68f4647b0a866446fceb64182a7d640ca1f26409a3dd63f097a363ed0f9463e664d963cbb929637dd59063773378636cbca7635e23ba635783f26353fd73632b9e82631bf0d66307a40662ad044762a46704629484bb628562b1625a987b623601966203617061e2cd9c61c31d006165f5bf61559a536136b10661207aa261059bae60f2734e60c6f5da60ae35ba60a1bfe5605b07cb6049427e602f53366023d7c460181efa5ffb71ab5ff875235fc4b2425f8051105f3d06d65f15ed155f026a375f00ce085f0096795efe4cee
  | 6, 15 => 0x6e30b36b6e2c863c6e0b38006e03c0bc6dd9e4066dd3ca176dc803d66dc003176da70e656d92fcf56d89a1566d32f9506d2cee786d19a2926d14c3856ced8dcd6cc220206cb379da6caa55a56ca0588f6c939d876bd5884e6bc736c76ba22ebc6b9c09196b724bf16b3263f16af164976adbdc966adb503e6ad0fe806aac26a66a8b03dc6a7530c26a719a946a5a64466a26dc516a0f5fc769f9206a69ad4ed069904ec9697bbfc969591ee76951f911691a93546900ca4f68eb822468d1d5ab68c17c2f686ac0ac68307b1f681c262967d243ea67ba6b7a677782896774bfd567734ea9676b512f67682069674a04d3673d4fec673c0df167336aad66d86019
  | 6, 16 => 0x765d2782761ebe3476066d947603a2dd75ead0e075c71a8875bfffab75aa92f975812d2475803af1755c77a1755220a875441ea4753e7ad4752ae1647500a64b74f6a46174bf278874a4463b749d4aba74645a4e7454fbd674297a2b74289a0073ca121973c232857382772d736c3eab7367117d735cf22e730c9ab272fc183b72ef2da372c00c4072a74e58726174b27259cf00721d71a272119fad71ff6bd371d95e1171cf89e971c71b6c716db0df7161fbfe715f3dbe7143e1bc7104d23070dec19470b41e89706e9ef6702d387070294bff7020915d7016f1d86ffe0dc56fef62296fea8aed6fdae3ad6fba30706f4d002f6ef5db166ed3015d6e6855f9
  | 6, 17 => 0x7dd0a4a57dcaccc77dc700267d9c1f637d9644667d61e71d7d2431377d19276c7d0ec62b7d08d3687cc0f2277c80a7cc7c6b304c7c489e6e7c45e5137c2cfebf7c24ae267c2375297c1969117bbabc287baca7117ba184d07b9375787b63ddbb7b5eaecb7b52a9cb7b51d8317b3b793c7b3832d67b330f977b101f467afabe2f7ae169ca7acc2fde7ac203ee7ab6d2f37aaad8ae7a98c0657a82c4fe7a819ad97a5fed7a7a5d11257a276aef7a12718a79e9aa4579dabe187990936f796887ab7965f9dd78b8f9af7863fdf1785741c6783f599c782415f178168edc779fae40779c9310779a13d97763d5ab77608325775138f777365ae176b8477b76a32f63
  | 6, 18 => 0x84af913c84a8f62a84a8b5d8849e60708453977a844379378443281c84298a1383f72a4d83da6d1583d1e64383a6dc39839259cd833bb76a832dea8e83051936830418b083024a6482d742e782b51ed782971ec38285088f8272df248240e040823edf5382376f7b8236b26f82257b4781d6625881d0bc99817986fa816bc9d0815ef8c981496d758123554b81191fb981144c9f80e976c380c5a2cd80ad4d1480a7c6db80854553803284898031bc2b7ffe4cb27ff33fb47fba106a7fa3c8657f52cdb57f3baf237f39b0ef7f04dc867ef826717ef3a5a37ee1b5137ec56ac67ec498217ea0277d7e85c4cc7e6f20df7e5dc07f7e5123b87e0cc2fd7e0069e1
  | 6, 19 => 0x89fa27c789f5a01189eee6e789ea70d589e25cf089c682ed89a887e589a8863489a5d76e8999b6f589972396897d7f0d89551f398953a5b9895124c789468bf6892ff6fc8917d133890a008d88ee369588e5fdf388e46bbb88d605128895dc118892e0518888c9e7887f5ae9885a7020882d2f108817099987d1b6a287aa5f3987a34c43878ced4e878a0d1f877f66e28748fded87428a3187191cef870e73df870561528700d75586fdb9b2860cf502860bdd1a860824c785d5bac485d2363985c25d3885b2a1f285a831dc859fa3f78587ea56857d7839857640cd856f6ab78534d07985310b9c852864be85244f8f8522bc2084fccbd184eb354f84dc81bf
  | 6, 20 => 0x90ff8ecb90fbd24a90f9298090a4cd6a90a4b1319059b9039026859d901f9c8e9008497e8fd91ed38fd8dc358fbb2d1e8fb8af628fa6d0d78f9517088f65cdf58f3be7bb8f38f5ce8f3292408f2b830b8f1aa0338f0251428f013e468ef5bd5c8ee07a6c8e9254528e6f71098e63ca018e5fc8038e45aeb18df553d18df483118dddf53b8dd93f588da184068d7dfcb68d6f8e1e8d4b466a8d47f9fd8ccded7a8cc4b6ec8c9dddd08c809c4e8c746e238c4ca8018c3bf4848c0b847c8c03ea658ba3acea8b8e0ba38b857db88b754fb08b65e5a48b434d768b175d7c8af982e38af21be18add10de8acc627d8a9e6faf8a62581e8a44b8288a278efe8a0a5427
  | 6, 21 => 0x98cab360989e750f98940abd988802aa980fefa997a8179597a7848897852996973c747f97181c849716021d9700bb9196fc981196e7d77e96a3cfb3969a8ba796875dae967df8e0967355c0965ff6929656ab729655cd5d9652c6a295fe23e695d8028095ccefb295c9546a95c0e7cd95b07dad95521fb2950c25619500463c94d408ce94c5d23e94c1fdf894b1cd8f94a19ac8947f766c946aea6593e95f1a93d4fd5693c6f49093a7317e938081be9368d21d935d6c88934e5c3b934dd917932b8eee9301fdea92e0957292b48f8392a02000928d9b309247e376922c9ed691db2e50919aa82a917110c9915ec326915b644d9134031491184a54910bd74a
  | 6, 22 => 0x9fa2c3689f9ac5ee9f5088be9f4f10979f3c33659f20049d9f04801d9ef465699ee098e39ec6662e9e69a7589e3c3eec9e3b1f799e35e4779e32a2319e2dbe589e1a57919e00210d9dae390b9d967f6a9d90f8cd9d5f2b019d32ad139d0dda779cfc29cb9cf9762e9cd35f659caac1ff9c9c57f59c82eb559c70292e9c6818209c5eb2f09c479f3c9be06e1a9bd1d8019b9e68ad9b9bfb7c9b8dbf299b7e003d9b6c56b19b4387769af806419ae2c51d9ac5a6439ac2a88e9ab7b1ac9aaf15399a799d4d9a67952b9a63a6d49a57326b9a15b96399e4e11999a836bc998f883499811a179952a833990f1d2a98f5fb9a98db010d98da521c98d57cb098d32e99
  | 6, 23 => 0xa7d83ee8a7c5efe0a7ad52f2a78fdec1a6e3ee4aa6e242a7a6b930eba69f77aca68c6787a65948dca63adfd7a6380a7ba5cc8ecda59cf55ca589d411a563ffd6a4fc1fe6a4e9a085a4e0dc78a4b792cda4969632a46b4488a458a840a45809d9a409ce84a3e292d5a3dae019a3934aa5a38d46d6a35cda5ba33aecd4a334ed99a310ed1ca2fae7cda26e30c9a24bd05aa22e6b53a1ff928ca1e865ada1d16139a1c0b286a1b64263a1aaf7b1a1aa83cca1957d42a18ecca8a1849eaba182b46ba1708b40a16b1b70a1583c8da14c9d87a10538bea102766da0ffc976a0fd2261a08bf04ea0839461a06f3d49a05e3b57a0593304a0034d2da000de489fbb0b2a
  | 6, 24 => 0xae0546b8adb52752ad86c63cad7f1901ad7e5da4ad7a0982ad4fed57ad2617c5acf418f0acf145b3acdb9e1bacd99b96acc407ebacb44d5dacaeb5e9ac7267ccac3677c1ac27ae5dac042f2aabe61769abc856cbabc64b78ab99d814ab88e456ab8765cdab83d5a4ab4c32eeab40bcb4ab3d6133ab18021cab0b75d8aafadfe4aab832bfaa8b22c8aa687df0aa1e81f6aa1bd188aa082301a9fa6574a9f266e0a9e378a2a9c1f159a990f9fda98cb0a0a98398f3a97a21bea96987aea967eceea94b138ba946d5aca92b99fba90f55a0a8f00ad7a8e9ea14a8a435eda8a0602ca8773922a86fb23da86b0790a8494382a843fe72a8048cd6a7e8ff9fa7d96716
  | 6, 25 => 0xb52a21f0b5243b85b50e03cfb50c7d4cb4a041f8b491e65ab48ff069b48dd1acb48a7b3eb454180ab4351023b42fd091b4259dc7b41eecf2b401d2e5b3f16d26b3c582fbb3a5d8eeb37b8fd2b34ec3e4b346a801b3468ca7b334208fb308923cb2f46208b2ebcef7b2e7db00b2c6ddfeb2bcc0f1b2a00218b2984a4db2813036b2617938b249a416b215f411b2046103b1a27f24b17bcc16b14a5a40b140190cb0de1484b0d35bf7b0afe2f7b09721a5b092519eb0860cbeb05b79a3b055e6d4b03ee8f2b03b1c5fb03177eeb0270aefb01dbf0caff8a1dbafef75c9af957422af4f6175af39c502af164332af104888aed44c62aeabf98fae79fa09ae4c15e2
  | 6, 26 => 0xbc4a7f45bc05c673bbf17ca5bbd6d262bbd002c4bbba9bbabb976f3cbb95a876bb8a5aaabb2ee672bb1e57f5bb0e3f4ebb02ef9dbaf6fff0badae0e5bacb07fcbac80dbdbab6ad22bab13ff2baa876aaba93dcb2ba77465cba6c6004ba5dd418ba4a5470ba272a0dba170c41ba0e68efba04a7adb9e7acacb9ce814db98347cab9799f85b96110d2b91a75eeb904cbb0b8d11fafb899acdcb88a84c1b8326eb4b82eb703b7c5596ab7aee648b78b9ddab787fed5b76daa1cb7262f7cb713434fb70ec0d2b6f0835ab6b3a359b67e40c3b65b39aeb623bb72b61cda90b60d1479b5d907ebb5bf0e13b5a0a8acb5864c35b56fa43ab5400e9cb53d6126b52f6095
  | 6, 27 => 0xc35aa7a9c3520d3dc347b637c31ccdeec2f2092cc2d474bfc2c95465c272d1c1c2605faac24e6dfbc24941d7c23d0d1dc1c27326c1a98f31c1394bddc12d4955c12c16c9c0b44affc09fb24bc09d3170c09c3b1bc0966eaec0920075c07c647dc06ec7b1c0632892c05fca4bc0383ea7c011a7b9c007c4afbffa443cbfe822e5bfe5e786bfb47d19bfb467eabfaeee36bf89fc4dbf7f5b24bf1cee05bef5589cbece7b28be868541be69df7cbe1d797dbe157cabbdff3c05bdf823d7bdd81e3ebdd4728fbdc89dd1bdace158bd77bebebd3c0043bd38dcf5bd1efafebd15572dbd10c700bcd780d0bcc07379bcb7feffbc9d13b4bc7cfc36bc580815bc55608f
  | 6, 28 => 0xca535851ca420111c9fdb88ac9ee40eac9dd0f91c9c932d0c9c8b989c9c5f7bac9c5d5ddc9b7ce07c954eb6fc954a993c92f9b5dc918350cc9111307c8b81a29c89d7b8fc8441820c83a010cc82e19a3c816b9b0c8169766c7dcc938c7c29604c7b272cac7ada264c7a0ca2fc793455ac777e09fc766f1ecc7641a60c7581aaac74d4583c7451d52c71d2860c7114420c6edabc6c67c5d9fc665928ec62357e2c604d7fec5fba86bc5efc125c5ee49d6c5d8a2a3c5c421f1c5a8c9b7c59dc6bac563420fc52c5fdac50f8b1ec50a8985c4fd7ae0c4cdd8c2c4acc54ec49c84c8c4725917c4588553c446ecf9c3f1cfb2c3bd291ec3b5f127c37a9e01c368166f
  | 6, 29 => 0xd0e76b12d0e51301d0a9f965d06ea518d044bf0ad03d85a0d0284ca3d01a0a89d00bc225d0044998d004469bcfd0886dcfa6fef4cf54d149cf42fb07cf330d3bcf0b2f4dced9a446ced74d10ced22ca5cec17e02ce992e4dce822074ce58c524ce576593ce513842ce4e19d9ce1dc8c9ce108c9acdfc6471cddff26ccdad6139cd8b164acd759540cd6cbff6cd008e6eccec3f88ccd0ab72cc95dff5cc7d39e0cc4a718dcc383861cc2845cfcc1b0ff5cc0ff548cbe70a9ccbbdc41bcbb3cbe8cb957945cb8111c2cb7f2204cb6beadbcb6a8b0bcb5ee6b2cb36b098cb2d6b0acb20e824cad7f953cac8ce5ccac77d81cac4a9d2cab24f5dcaae937eca6a5320
  | 6, 30 => 0xd8533997d83f9346d83a0440d82bec2cd81f1d0ad7f56e8fd7ea9b06d7e56535d7e28531d7c9c0cad7c3da68d78489b0d77b0abfd76e469ad7630e4fd755c946d720e8c2d71593ddd7157fbbd70ad8e7d6f13860d6a7bcd6d699bfc7d66bb3abd65f8017d61f1dfdd600338ad5f59579d5e1756ad5ace93ed5a28d4fd547bcd9d540a216d53d21e8d51a3e9fd4fe8f5ed4ed773dd4d93dfed43ef783d41f1fbad399014bd38e7c74d32dd03bd31fcf2ad31ad94fd2feba44d2feba06d2eb21aed2eae098d2cb0215d2bb43e1d2a95e5dd27943b6d26b0923d210793cd2013d1ed1fdfd20d1793065d1765b09d1553f02d125c1b8d125657dd11a300dd114979b
  | 6, 31 => 0xdf4f1839df46ab94df42c45edf1c4d41df104d53decd531fde73f250ddaea2dfdda19bbddd8e95e3dd7df447dd71a4dadd605718dd0d0aabdd061ff6dd0213f2dcec4949dcd7c593dcd02a35dcbf125fdcabea48dca52eaedc742200dc715342dc6bb563dc4655dddc447f56dc2f340ddc0b096bdc03ad27dbc78eb0dbb33002db8e4e51db886716db6ccb8edb64ddeddb348cf7db1795e7daf2a2efdad41f55dabcabe1dab550b0da7fcaecda61d994da2e87d5da03dd17da010b0ad9f9fb5ad9d65c84d9cd0dd7d9c25d72d979c1ced96fbea0d933dac3d92989bdd901646ed8f96912d8eec5f5d8d08049d89a517cd8752833d871bda6d85b50e8d85a5b5f
  | 6, 32 => 0xe5d233c4e5afe7d6e596a70ae5866eb9e574e9d2e5218b8fe4e617b2e49d8156e49783c8e4817793e47d5c7be47858dae475ceaae458c67ce45732d2e3d14854e3c41115e3bfbaace3b8a80de3a73d58e399afa5e35fe094e34901bce322c745e3190771e2f3729ee2f3632be2bfe79ae2b9cc7de2b0f429e2994488e26f1858e26d1475e258cf16e230512ee21f39bde219abc9e2175cb6e201e85fe1fd7feee1f4796de1c56b03e1c1513be1a53230e17ecef2e17beefee1715296e0d11344e0c1ba6ae0af6b62e097a3fde08ae19ce0733226e04a7d4ee042936ee006af77dfef50e3dfcf9821dfcbf376dfc48667dfc0f894dfb9185edf88a49adf63ee55
  | 6, 33 => 0xec0dca4fec004e52ebe74499ebde02d9ebb2c36eeba63c73eb9e1ad9eb9d8e7feb8333b7eb66b224eb56c1efeb4cd050eb470726eb459fd9eb2ed50deb2a0786eaff6f93eaddda93ead27330ea60cbd0ea39a7a9ea33d5c2ea176e26ea09d60aea01bb75e9dbd2e5e9bf0f28e9adb043e9a8b6c4e99a9b33e985b134e9449737e93807dde92497e1e918fe3ee90c43e0e8ffbe0ae8d497d8e8d06de5e8c8721ce88e6630e8878dd3e87233cbe833238ee7ee3300e7b8fd36e752ee6de74e6a98e73c5be8e72798f8e723a023e71a0adfe7156822e7107349e707d935e7058a22e6c7b3c5e67794a1e6689483e6527f1ce62cf525e626fce8e5fd690be5fb1339
  | 6, 34 => 0xf3534629f30843bff2aec0f1f2637c39f2323363f1ecc207f1b7aa95f1af98a4f19c1916f18935c8f179d438f1750596f173237af15b6484f1537619f1419069f13d4dc1f1256667f122cf13f0d0d5daf0cdcedef0c8c797f0ab6697f098ef58f078b16bf0620849f0534fe2f006fa02eff5e121efe3bb54efb15abdef9d1edbef7918dcef6d3817ef6a7b83ef537504ef2de1d9ef22032eeef7a746eea952d5ee9a8dc6ee983d24ee8a242eee894bbfee839dc7ee69c5f0ee423e1cee369a5fee0440fbedfeb3ddedf49b17edb8fb97eda11d62ed8e89d8ed817abded7c939ced59d45ded2150faecd98adeecadebaaec4582deec413f36ec23bed0ec1ce32b
  | 6, 35 => 0xfa16fc6afa059577f9f15a3df9a038fcf99244a8f9860e9af97fea30f97b8d06f9523c79f9393ff2f919a8dff917a91cf9117ebff9084673f8fa42f5f8ee09e8f8e3bfbef8d19e67f897ee73f87065f3f85db49af83187bef82dacccf80b025bf7f61326f7ddbdccf77eae92f779b5edf75f5ef1f7560a7bf71461e8f6dd756bf6d85e0bf6c199c0f6acd769f6a36f71f69881caf652045cf637757cf5f7b50ef5f41b56f5e9d54bf5e49298f5dedc51f5dd0b00f5aec51cf597ebf5f58ba1b1f5497d79f532c955f524d58ef4e669c0f4d68130f4c82c48f4a4173cf4998b8ef437a56cf421cbc3f3ebd2dff3dbda3df3bf807cf3bce318f36d449cf35e5b31
  | 6, 36 => 0xffeae642ffe1254fffdda135ffd85ad2ffb7273fffaa7e12ff7d737eff240698ff20cde8ff04cbd1fefe1ec5fef3fbebfeef57b3feb70b9efe96ee08fe69ba72fe544638fe4d1684fe3d3b23fe095271fe071c3efdff4974fdf4a2a0fdec2e16fdd4340afd8f43d0fd64ea73fd5e6dd4fd5bd499fd08e7b6fcf71076fcf33583fcc6f6f1fc91d61bfc869f6cfc641983fc5191f1fbb74ae2fb9b3bfcfb6de648fb0f9e05faef8566faee7be6fae54147faca5bb6fab73a6bfa861961fa487373fa438e44fa1f3f5dfa1ba4b4
  | 7, 0 => 0x4bbb60204ac7a7b049fdf160478c491046f3483044904a9043d33b904186bdd04074ed8040486150400d1a603fce46503f28e3f03ed92a803e863b503ddb4b703d42f3f03bd0fa703bc375b03afd08103ad58cf0399a176039588ff0371beab036584f1034d668403476395033e93a1033e35840331cac60320d5bf02e65fec02db817802adda4e027b432e027a6b3d0235e701023034670229a8290229321f0221091901e36a0e01dfe0b301ddb6fe01d1256801be086c01b60d150194953e018c69430186bbbe01782383015f401001534440015055d400f903a300d64fc300d639f000c5aea200bd3d0b00ae951800a8eff10095b9cd0025265100114778
  | 7, 1 => 0x8f222b908cece0a08cb9ce108c73dae08b0deb9089ef0bf0895d519087d4564086df8bb083591010830b99c082d6e1308165c6808161621081475360812e9d2080a2bd208028ac807fe25ca07f8a01807df892f07ce1bcb07cb813407b2b3c607a0920907983db6078c515207898ae4074e7af507493bb10740f978073f35800735b008073325e0072d2450070b8f3806ba7c7a0672c3e8065b88aa0634607c061faf89061f18c7061a24e8061721530613f48205f3a13e05ee8e6e05db450a05c6c8a205b2eac505ab6a770581b0c60573298d056f8ba1056af0ba0567fa510563a45b055e9a90054815c905406a46052c79380514ad12050cdc2204fa6d9d
  | 7, 2 => 0xc7e4ac30c7d955a0c79ed370c76b2fc0c7515ce0c6b776b0c5f52d20c4098890c3025590c2d1daa0c219a160c1f09b30c1b94cd0c11c00d0c0f63d20bfab2b30bdcd57b0bd00f4f0bb355150ba8a9e60ba345680ba2b5cf0b9ee2060b678fe90b66943c0b53118e0b4d58720b32932f0b2ec5a40b0d46330b0770120ae68dfb0ad8df7b0ad1e5480acbc8520aca6ef00ab3f5760ab1ebd10ab15ee20a9cd3050a82aa110a61674a0a5e03e80a5db90d0a5a9dcf0a561c400a3643350a2e9e960a1153a30a110a380a10e9490a0f27a80a01adfb09d41c9d09c8d28f09baeccb09b242de09980d660993718c098a34cd097b237f097a53e009426d5e090ca597
  | 7, 3 => 0x101cf3101012c72f0ff0ba130fda3c340fcc143d0fc1a4240fb9c5eb0fb89c5c0fb645bd0fb19ba80fa21c940fa110ce0f9f8c4e0f7d0cdf0f71bf2d0f573c4f0f52f7e70f44efe30f4449ac0f3c26be0f2e5edc0f27162b0f232de10efe0b3a0ee2931f0edabba70ed51c0e0eac46d20eabbbcd0e68f5ce0e68bc0a0e61175a0e5c11b30e5684bd0e4719060e4510300e4468b30e41de8b0e25de390e17fd410e0711980dfad3030dfa82c30de1de8b0dde4b6f0dc2251c0db8a9780daeef0b0da4082e0da37dfd0da2bae40d8ed33f0d52fdb80d3a1d900d2f75e70d2ba0550d223ba40d17b2ad0d0593ff0cd48c5c0cbb9b490c9328990c9069710c8c3c3f
  | 7, 4 => 0x147387c814701acc146907d91460b592145317e414529040142726ca1425a5261412e86613f0737913d2147913b6ff7f13ac2e7a1383ce79136fa3e51357233a13525f60133bd6551335f19a1325a111131aa0e812e4a74a12d17d7312d14cd912c399d112b621211255565b12489638123727b51227f09d122638ae12235b8f1204e72a11d6bf4f11ced07a11b80c61119a20571194d57e1194261f1149fa7a1149f222113fcc38113c00b6112ec5f5112e0729112cc2a0112b6c90110fc782110addc81100bba210f31c5810d2d02c10c7913810bb35d610ae9f6f10873aff108456531082e40b105736f11056c74b104dd56b1039159510287fa9101e59b5
  | 7, 5 => 0x18ac88f918a297e518a064fc1883ea011882c7a118786d7f186b8f5c18572526183e4131182077a4181b6ec817e0543f17ce3e9517c0c8c917bee38a17bc20f017a485a0179dff0a179857981783d36c17797130176844eb176707ad1751e5f6174866c01747ce401707196716c4ecbb16c1844516a0d74d168962f11682538b167ebc1d1674e95d162c9eb516202697161ad833161a947e1602b10815fe579715f03c1c15e3d4b915d9e63015c5698315c53b8515c0800a1599514b157ed9321563a5d815626a9515527e7c154ef37815303b88152d86e3151d464a14fea39314e8b4e814e8740b14db084614c1c47914a47329149a4ea1148d3aeb148cd5d7
  | 7, 6 => 0x1ca711891ca1fc5c1c933acc1c92c2ce1c8d91dd1c7c34b81c711fd81c59b8491c54452b1c198c1f1c0377111bfb65241be9b7251be4486a1bbb453c1b9e85b81b9b06e31b96e8611b8f4bc21b7ed3771b77905d1b5aa7ce1b5236211b3926621b23c71b1b184f6a1b10f3781b0cee2b1af0de741adb9ef91acbd2a21ab5d55c1a812e9f1a51bd241a5007ad1a4ae68b1a347cf11a0397ba19f1274919ed959919ed676819d6e25419d3606619d201d719c939fa19bfab7f19b9c868197c632f196c97d4196bb609196926bf1968ee0f195e48381957081119324a891924cda4191c8807190ce7aa18f7b2bb18f4e10a18f4153718da7e6718cd0d0118b26e22
  | 7, 7 => 0x20f7268520f4c25f20ea4c2120e5768320c9f23f20b6d82820b14afe208cb32420814bc4205f91de2051b98a204cfb9c202b40b22016bee32014b8842013111e200eb3ab20067cd61fcef5c61fce055d1fc35d531fc1b3651fb6b1241fa9b9161fa34b5f1f90ec081f904b671f865e5b1f78d0de1f72fc451f69c4671ed3372d1eceb30c1ec8714f1eaefdcf1e85d81f1e82e74f1e6e6ef41e6c77dd1e574cfa1e56cbc31e52b2131e3469b11e1b2e8b1e15d2121e0cf3d91e0c97d61df5c4f81dc7c5df1dbf2e791d7fe65b1d78db171d6dc7ad1d57bc371d3e3c021d3526381d1a31a91d134ea11d11d4f41d03d48b1ce29ce51cbc6c011cb7f2231cb35624
  | 7, 8 => 0x254a6c05252e6d24252529f324fd06fe24fce11724f3d61424cde72424c4815c24c45f2824bff09524bc32c924a4de90249b166e2485e17f246fb86d245dbecd245b813824579327244697012430e173242a74e02422aaa32405f5cc240171f623efb98523e2c13923cd0e5323c6ccfe23c4c63823b78f4823a12dde23763cf223602ca323457a662343ced922f2103122eebb1f22dbc8ec22b12ef022b0f35f22a68d3b22877ab2228611c7227a492c226fc5be22670883225dc316224e6b1f223cd0d722272e9b2222da932216ae9921f5914321e3ed0d21d6d25821c06e8b21883b5721701c6821677a512161cccc215c2f81214d3e852118d8ca21125065
  | 7, 9 => 0x2a71ab6e2a71985b2a7096fe2a5f79ad2a58f1482a4f4eaa2a2da8412a24bd872a20277c29f45a9a29c7eca729c5ba632990012d297cc0d42966b97629314a1e29301617292d555f28e9a92228e7b6a528e07b2128ab8693289b7f93289b69732898a3ce2892c93528908bb7288c5320287e885d28708577285eafc82853d837282ec36b282e9b58281cdb4328037b0a27c9fb3927c22b5627c003a927bcdd6727bab7292781b8a62773e4862772c188275c72f52737a5c4271aa6fe2714abfd26fd3f2e26eb1c2526b85e48269d048526786960265db1f02652ef7a2618e1f326144d362608ac4425f58af925ee678e25b6ee0d2597e269257d279f25613c15
  | 7, 10 => 0x2e23cb902e1f778a2e1add622e160d0c2e11824d2e08cd932dfd8d012df9d4d02df79ad92df27d242dd5e4112db8ca292d9c7f642d9b9f0a2d9502332d8a763e2d7eac952d2b746f2d1928f62d0b08af2cf695192cf45da32ce31b062cc6b4a22cbfb75d2cbb319d2ca651be2ca5acfa2ca054372c9c3fd02c6fea422c60eef42c3a514c2c3331482c148a7e2c0ba0a72bec93a82bd487d02bc002992bb7e6892bb261b42baf016a2b93415e2b8818f22b77caf02b68f2ff2b433da72b411ce62b3d17b42b2a190d2b0e1be42b08aee72b0571b82aff1c0f2afbe5a92aecf3e82ae3339f2ada82fe2ad101ba2aca669f2ac5b9242aafe6892aa950482aa6fee2
  | 7, 11 => 0x3310bcf433102a5c32c69f3432b0148932ac8e8132a1551e3292c57c32816d03321a0be23214bfa631ef11e031d72c9a316e3c87315708a13146060b3117d85f311656bb310a34483107d3ae3102705630fab30230ecf62730dec58c30c9794130c49c1730b6d8d530a656f930a3e249309c69a1308ead5a308b8d4b307c5741306461c7305231523044b910303d924f302a880b301a4e323012e409300d79e52ff39f242ff00c9c2fedd83d2fbe19942fb4080e2fb224de2f9ebac62f52df4e2f2664432f00e7672efe40192eee49e82eee210f2ecb96122ec3c8822ec2c0172eb1aa0b2ea07b222e80ed852e80e4e22e54e6e22e4fda7f2e36b4d12e2cb24b
  | 7, 12 => 0x3735bf5a371fff31371f939c371be021370d950e3709d18b36fc90e836b4f17a36936f68368a398236817d76367e8cd6365b88e636595b00362a41203622fc1e3622b46f361a5810360fa012360a8ed03601f30235e54f3735db239335d968a535ccf2f835c4726635b7831a35ac22d835a12425359b177d358f846f35823129357a84273564cd08353ffe8934d1c21a34c730bd348f1b31348ee9a3348e967734866aeb34835fc434770d1b34647388344849423434cfff34310db234173658340c055d33b9b7a933b3dc6c33b2438f3395ef8d338b1457338929b933744924335da70633513a603344a17a333fecef3331c9d2332ff082332bfc6b331102a8
  | 7, 13 => 0x3bfff8103bec512d3be89f973bdd30063bd58c493bd23dc43bb88a8e3ba453603b8ce1873b85415e3b63e6bf3b27d3a13b22fa393b1437703b02a7df3af510bc3aefec363ad8ad553a9deb413a9cdd1a3a8e31643a87e35f3a84352a3a7d2b673a720e8b3a6bda603a55b58f3a498e253a46f6ad3a1fbb533a046aa13a009a2339f7df9039ecf7dc39dbea5039bb472c39ad638a3975ad5339636bd73946c7173939f50f3909eeaf38e8965b38df448338d31d1138d2815e38c5032e389e3ae4389b0376387cf5323872f208384d86bf384956683839e430381a9d303811290137bd2922378dad9c378a07dd376a4f693765c5443753a69637410a95374100aa
  | 7, 14 => 0x4028b1024027cfa6401f2b8a401cc43c401ca162400b15324006330240026967400015073fed7e433fcfecc43fc476753fbefea83fbb12fc3faa646c3f9fabee3f9f06203f6203463f610f843f4dab573f45042c3f3b4be43f36e8fe3ef2c9303eadf8b13e51fe3b3e4816123e4085f23e33dd3d3e2e4c473e2a98cc3e2548743e0ae8303e098a5f3dfb723b3de6cc3b3dccbcab3dcbf7773da7b1ee3da22b0c3d927cff3d71fd593d6b71c53d4e78a53d4d12c53d4337b83d35d18c3d2718ad3d1bc8603d03c2b33cfa499c3cf600ea3ced2cc43ceaa2313ca9a0453ca68b293c9e943e3c8a3cae3c83a7e03c7bdb083c771e663c6b132e3c5fea2a3c05e1c6
  | 7, 15 => 0x448eeb01447f4c80447979074474f5eb447435874458557d4421a80f43ff470e43e12dec43c2fb0343bdd24743b78a8843a70ae543a46cb74394feba435959b443524e70434d002343473b06433fa33f4336437e43327a6c432c864e4316c38d42fd434042f9159c42e4851042c2d49842a4684d42869af8426ac36b4266a4e94258c7cf4253ddd44222f01b41ef889d41eec1fc41df900c41c5b64e41c390a941be98b941a9c89f4197cdb14194b8954182617a4169412941588a44415846d041513a6441384189411f0c834116e9954109dfad40e3342440b04b7940ac8d6940a1669c4087a18d4073066640677ecd4045df0b40423fab4038e3474036bcf1
  | 7, 16 => 0x48a98b8848a217de489ad1804888af374879a973487273a648699d504860daab485e935b485a8312485598bf483a13a94822f11948136971481091ad480d16eb47ea9e3847d6c49c47d40c8447cfee0247b8fc6b47989971478a6e5d4774ed2a476e0a9b4759497b47458d354740003f473a6d92470a306646e8148746de703346da15bd46d9577146cfadf846b676c446b17d454687337a466cb1ec466217a9465ec409464506fd463c9e974605170145e32b8845c9387e45bd00e645a47fe445a23f734591ff1b4590247d457b4206456133d2455b33364559b20f453e04d54519a0db4516992c450d58f644f0fb4f44e4a4f844c5818044bf6ebc44a494fd
  | 7, 17 => 0x4d10dd8a4cefaf374cd1a6274cba213e4cacc4fc4ca53e9f4ca38ea54ca0b7c64c9c79784c87034d4c7503a04c36b62c4c1a16784c077a304bfbeabe4bef9b8c4bed02054bd03a0b4bb6a0f34b9c124d4b9921f24b7eba714b6fa6144b6d7f204b685d854b4abf9a4b4480574b39c8124b3060ba4b2460544ae9d66f4ae934054ad5d5c14ac781234ab776c14ab096b74a9c663a4a55062d4a4cbebc4a403ee44a2947ba4a27d3e64a1749a94a07ce474a06e3244a04c69849ff13b449f8341a49c2701849b6faac49a0cb71499b5245496c5f8d495faea7495d7be849476e954941ca84492e513d492c7a694922911749066e9248ea497248d0566f48ae4b26
  | 7, 18 => 0x517cb2de51790cd0515d39d75158431f513569f55109f32650fcb6f250f4e59f50f4996050ea8c8450e104eb50dee51150da5c0050d632f750b9f53e50b056b450b00b3f50af841c507c18da506f7319506a9b635051ca7b5050832f5047705c503e3f225028c2035013ea85501354455011dd4950039fe04ff094e94fe884164fc4320d4fbcef414f961a4d4f8a52cf4f2d34ea4f23a3794f2308104ef588884ec129fe4ebdb7684ebb1eb14eba17464eaeb7074eabf50f4e47f1844e42b01a4e31041e4e2ff7f04e2e2ce84e10be834e0b7a274e089b954df95b794df6cd324defa2b84dab360f4da41fa04d97cfe44d7c1ea04d4c34e14d38e8324d1a6302
  | 7, 19 => 0x55ad9b265593c9de5593c3105582580355784b9c557784d65543a067553eb09b55283ab7551ac638550243ad5500c4df54dec25554d939e754d197f454b9eeba54abc921548cc5b55478803b54617bf9545e5daa545cd27954373f355431b23f542a9fec5417daf85410031f53dac53753d8282e53c41a2b53a281e9539fb7ea539ce473538f338b538c22f4538571565378f2115375f2bd5373c67b5359b3fb53568220534c3a7b532862f05315d082530f7a3a530dd69552fe543752ca0c5852b64cc852b2351452996d67528cf08452751fef5271f78f5270ec6c525ccee85247c3ba52084b2c5206038951e93d2751e1ba9751de4cb951d37fe351cea8ce
  | 7, 20 => 0x5a3cffa55a39c8685a24f22f5a20f6e85a18df4059f1917d59e3aa5b59a0f1e5599d706c597be60c59776df3596f62e65943b165592d30f05910cd9858fc5c9c58f9f4ac58eb648158cc699658c94f5558c2ef5958c0f65358bd7e3858a5bb2858a2c8505892eb4b58871ddb5874c9ef58737dd358305ca0582eca52580cf40058039e4a57f84be757db40a857bcb2af57a28212578136a35778fdd05757ea76574a3c075718f8f75710d06856f51c3656e255e956cabbf056c33a9c56b59cc556b1551d5679d043565e118d56572be5563881a456381351561e2c695618d88a560989cd55fdc57d55f8209255eaa36555e7a0d655e3586255d9162255ca7c5c
  | 7, 21 => 0x5e0cc5375e008f9d5dfc82eb5dfc34645dee6b6b5ddd51965daddaaa5d98136b5d83daf25d763cfa5d4e783e5d473a4f5d3edab75d22bbac5d1ceaf05d1a5cf55d1815015d0c7e285d05c6aa5d017f515cef67b55cd935075cb20cc55caae01b5c8c99095c8704475c7c04cf5c6aa0065c60339a5c46243c5c4617e25c44b3105c086b185be7e2d45be4d7ab5bde49cb5bd8f5bf5bcfb5ce5bcd8fcd5b9aaa725b791fcb5b7860305b6d297d5b63c4ae5b4c7f215b26af105b10aa1d5aef23a75aedd26d5aeaafac5aca5d735ac04dda5ab8a9c85a9cf1fb5a96d7c95a9189f85a910ab55a762c4a5a757c235a6f97535a6a0df85a64b4d15a50f5d35a4eb54a
  | 7, 22 => 0x61e76f2761c7627361ac1b6261a1ead66184e4f561821f506178d6cc616dfee361597ca76158bd67612d7152611b224a61183eed60f6988460f003c160d6c19560cfe67b60aba6d8609ba3ab60995c9c608a602b605c2bfe6051f21a602bde88601d50b96013f45560078b9c6006ceba6001d5a75ffed7895ffe277f5ff7d54a5ff7ccab5ff1f1bf5fdec53c5fd497a75fcd3a315fae7b465f993e9e5f83829a5f6459b65f597bfa5f4dc09b5f3975ba5f300e235f161abd5f105a035f0fe0325ef22cfa5ee0b70c5ee0352e5ed1d7c75ecc6b4d5ebaaa545eba33625eb355125e8ce5aa5e88f3ec5e6d15f35e4f53365e4f04e65e3a0bf15e2bef145e1f8913
  | 7, 23 => 0x662e53226625159d6614eff16602e2d76602245b65f89ee365f614bb65e8cdc865af630c6599d44465948655655c4e5a6555e6036532b632651e778565033ab064f2b46064ef0a7e64e3ac1764df374764d5f5f664ce772864b7c16f64b7656c64a1620b6494341264499c766438425e641d01ce63f22a6963ea40ce63e43a6763ccaf2163c6203c63b72ebb63ac53e563965c28638353a3635d433a635ccb64633e4e9d633cbe4b632c8d19632a33a4631b9b4d631723c36305ed4162e9c1c962d8cb5d62d0549d62ce0a6862bc2e5c629e55bc629c08166287f6c7628562b16283139e627d29de6271ccbe62453d4162415fa3623567bb62088a6161eea8e6
  | 7, 24 => 0x69904ec9698f8f77697c3d59696a7a8269548d2469506ea26944a17268fa1d1868e6746468cf673f68c5faea68c3f13e68bee2ec68badc8d68a3fc9b689eda7668883648687ddba66845c133683c236c68364bbd67f8c41b67ea62e967e9fe8b67c3a34567ac52be67a1484c679b211f679a9a756796e3fe6793dcd067833bf867767087676f473c6767de4a675d008e67539f086742a7d36739e7116728f1d767287a976722ad0067209e43670d4712670a5f74670425a966eee81266d7641166d5e2bb66d5491a66d44b6b66cfefe166cfd18f66c490a266c18c7966bf5f9366b9814166ae51336673126166704cbc666782f666531f0b664bccff663744d0
  | 7, 25 => 0x6cee2f236cb455396c92f61c6c873f416c7692176c748fd96c6b07056c62595d6c5dc4a66c4919c46c2da2a36c24c4ee6c11f35b6c0ecbaf6c0241676bfb747e6bb6c94b6bab9a0f6ba8875c6ba70ca76b9ca6a46b9b9cb66b960a036b8826616b7a5d706b78b4ba6b6b267b6b584cd06b5844706b3017626b2a5e396b1054cc6b04128d6b02ee206afca83a6aebb7a76aea83286ad963c86ad0fe806acf03966ac5e7666ac4e77d6abaf32d6aa680f36a9f8caa6a57b8096a41b0736a4084236a38ec4f6a26dc516a210a886a1b4ff26a18a62f6a161b426a03c48169f8ea3769ebebd869d2fab169ced13669cae70769b46fdc69b423db699d81266991cd35
  | 7, 26 => 0x70e680b970e5328170e3dc6970d8105170cbec1270be612170ac39d17090f4657084376f707fa669707653cd7063f33c7060cb4f7045b5c4703431b17026e8ed7008d5c370055ba37002bb136fe4a1f76fde315f6fa7339d6f93c2616f6d0f5f6f68f40b6f45d2e66f2eb18f6f1b3ddd6f0fbf896eec8df16ee7eb306edf7c9c6eda19446ec2e4276eb51e9f6e9007ec6e83e6036e7b8b376e7696f56e73d1506e6656486e6252416e28915f6e27620a6e0e8d8c6e0c2cba6e09f0ed6dff1bfb6df1abd96dea05066de2735a6dc839ec6dc5812b6dbdca856da913f96d9d58d86d89a1566d72199c6d6cdb466d40eb2e6cfdbd106cfba4ef6cf39be66cefd97f
  | 7, 27 => 0x7669dadc7647eb127629f6887625fb8f761777c47603a2dd75f83f6675f001ec75b1a7e875992e307599177e7590c5d1757cf4647579e848755497e5753c1a05753745407527fdbd751e1d4c750fce2474fb6bb774f73c8a74e4177e74e0d48374dc14e974cc5706749470847480d24774653a04744d33b17440dbf174125043740bdf8c73fa791d73e7dc1673ce7ba173c4e75773b11193739f2b3973921489738b1b167384b354737778e6736f9ef6736c3eab733676a3732864177306a1f172d87a3472ce96f472c54b4072ba3b1172b32e9c72a64171729b2e07726581d47255cf7c723f8fd371ebea7c71d3a0287162bd45714dc655712a089d70e8ab96
  | 7, 28 => 0x7a5931837a5716df7a4dc34a7a390bfb7a372d217a0b8ded79fc07f679ef6f1079eba11879e743ee79d5350479a6a934798d444f798c309f796d3e7d795984b5794f76a6793f01e3793d554f792dabaa7928a430790a25d578ebe05e78db4aa878d8d13c78d0df7878cd0efa789627c6789571ab7881ab04786bac27786911c57862d689783581f47834c39578213713780e15a1780bf5367806e96477df76e277d62f1f77c708b577b45ddb77af7d44779f24447797c3bd779178057771a6e7776f492b77540ede77496a0977397528772d50a8771e7005770c04af76e3013076dea87076dd9dd876b13fc476a914fc76883f0f767a085176790efa766a83c4
  | 7, 29 => 0x7e6b005c7e64bd887e62c7897e5eb0787e4c27237e37c5be7e3030dd7e1b01e17e151cff7e0700227debcb257dc78b817dc7732a7da6eaa77d80f6937d7bf56b7d66c07c7d4a419d7d2554457d1eab907d0d29257d0b23917cf70da37cf4097c7cee56067ce96d467cd8a32e7cd892447ccfd06b7ccd82057ccc37567cc88dd07cbd48d97cb75d5e7ca74dc97ca027e27c9f7e7c7c85f1297c5a9d587c3f68397c1ebfe47c1558e17c14ddb87c08c4527be2911e7bddeb747bd6da417bbdc1c07bb3936c7b9e74417b8055d47b7c8fb07b7baad97b64eb377b5eaecb7b483cc37b4243517b3657e27b1a410b7afe1dd67acc2fde7a700fb17a5e0f387a5d1125
  | 7, 30 => 0x834b0d80833e3f828339f19c833241fb832e757683180d778315c73283079e2782de9b5f82d3578682c9e5be82b0af5c829d4c55828a46f3823fe56f823c15fd8236f38f8236cb1e821e523581a30f9181a2966481957b3581741dcb8168cc8a813e6f728119fa02810ac0a18106891180f5fc9980ea1d7680df4c1680c5100980bb9d7180a53e7c8084d4d28077f719806137ac805199b48042de308032d812803070bd802a692c801965a97ffd68267fda735e7fd190097fcd9c997fc3913f7f7cb5047f7439d97f68fc7a7f5109407f4a638f7f483f8b7f1dbf9e7f18940b7ef7c8007eeb3ab57ede64a67ebee03e7ea67c687e941fd07e7b7a9d7e76f86c
  | 7, 31 => 0x87832a298778d8088778745f87749ead87693cd5875a1cb38738119c87197372870c485c86f1b24686e8582086d1922f86ca105686c9f92086a3fbbf8694b191866c953e8667888c8657e53886453eb9864345b386412037862f3cd3861a5c81861792ec860c2be685dd836685cf5b4385ca9cb485c93bbf85c3ded685bb21a985b33c3885b1d8b385a98f2185721f6a8568cd8f85575c348549cd2085437c80853476d28520d5d0851f0fbe8515b8cd850bebc3850b95fe84d9565e84cdc56e84c8f40284bfbd7584b4191c847305c08444c72a842dfbd9841371a8840e973f83facee083f3c8c783a7f6e48394a9d48381dbc08369a809835f03da8352eaf4
  | 7, 32 => 0x8c030e3a8bf682a68bd6858c8bc200e88bc03b8d8bac2b128ba609258b82defd8b566f888b55b5f88b49d0598b3b80918b226ac38b07fee68af91e358addff2e8aa94f158aa3ab568a6689f98a3c9d7c8a31c6088a1656d28a0a542789de612189dd480289c7447a89c21aea89c0a41489abca8c89aaa1b489a6227a89a245148999bfdc8998ffc9897d0b8e8977e058895d1ba7893fd4808928487389148cd388fa20b088d6b67688d6051288d1ff9888c3bb4f88c355e788aee93288a8d2a68869664f8838fbc38833f5518820d241881a721687f2185f87e5a18a87d4a50f87ba31dd87aaa58087a34c4387957091878ce9308789fb9f8787c237878389bf
  | 7, 33 => 0x8f2f8aec8f2d48e08f295bc48f0608458efac92c8ef536da8ef1cae28ee6b5b58ed938fb8ed6728c8ecc8e8d8eaad25f8e95d4808e902fad8e6adda78e61c71e8e61a9a18e5910f58e46ca478e3d634f8e371e3d8e3270a98e0fbf168dfa8a278df269888dd8b1cb8db72a9c8da5d4788da3c9108da11cc88d9aff0d8d8425078d7aed198d7641378d7452248d4af77b8d47ec548d15c3858d0b17a98d0a84aa8cfa119c8cd8809b8cd297818ccad26d8cc9e67e8cc365cc8cbc091e8cbb13f68cb5433f8c98d2ec8c9493468c8ed1078c8d50fe8c839dfd8c78d5b38c7501948c5d41fd8c4cf9f68c3afb688c3adb488c39f18b8c2a30e88c13567c8c120b35
  | 7, 34 => 0x93c9e23693b3d8f593ac614493a98caf93a54b6293a2254a938411c19380534b93757c6c9366975a935bb2a1935ab4b693593a8c93539955934ff48a934f2dc493384e8a9307f6f892fb6e8992e5ce679297d5c592890d2d92646ea392415073923d794b923924e79238ce43923619c0922628d2921a903591fddc5f91f26bdb91f2313691ecb7d991ea244691d7069f91d3f18391b8a0d191b813ea91b7a4a791a3d2b9916f7d5c916277b5914b6f69911fadd9911845d490a4109a9094369190914d1990721e52907147ff906c057390600b5190512715904f7eee903bd037902038488fcac2898fa710478fa232728f8f0fa98f6f7fe28f58e8148f519c35
  | 7, 35 => 0x974d8840974af35f974a88e2973444a39729b94e9728674f970e481796fce5c696d72ef996d3be8c96d0132196c2df7c969684d996818eed967edfc8964ecda7964c72dd96444fef96305e10961305359606734095feb81b95cc8b0495c9546a95c7433b95c62ad995c3b19895c0e7cd95bf9f2e95b46faf95a06cc0957c05189575de8b955a7cc09556175c9553881e954c91e4954a07bc952e2e9295111d3194e8795694c484a094ba105794b701b2949a1183949410e39492ddb29490138394872291947cc7b29475b1e394726a86946f515e9466b5f3945c2a619456a4ff944b4964941fa722941f7fc49413414f94102a9293db5acd93d89f2993d56e6b
  | 7, 36 => 0x9c0945a09c0635639bea9eb89bc290909bafd4dd9b9a17409b8c98c79b65def89b53b7ad9b52b2589b1a9d6d9b0132a19af3a5179abbbe959ab8455a9ab0844d9a799d4d9a759f419a6ee7c19a67f3379a663d7f9a4707359a44d5079a43ff869a3db8bf9a23b0e59a1dcd2a9a1c5bfe99e0140699ba47d099b7e8e299b4927d99b2b20c9972845b995be1e199542108994fc5ae994ef3fd9937be1a991a12f199162afe990e95b298ffff2198db402d98c6cc9598b3b7a998a206619897bb25987e4d79986311b7985348ae984dd5389836e0fd9827a1a897fd6b5a97eea95497d1cea797b23759978d6b2a9781008d976c89139768b549975691759752bd69
  | 7, 37 => 0xa0195ee59fe80ba59fbed9729fb94d119f95246c9f8844ec9f7c5e859f67cab99f56ae149f55c7409f31eb719f2debc79f2bebe39f20049d9f0c24059edb2a369e99c5e79e7b41be9e6f30de9e60f45a9e59e0c39e5912e49e4ff7719e45c9dc9e33d4ec9e1d00c29e109a329df4f9a79decb6329debb0569deb9d439dcf7e389daa7bcd9d78660b9d76ab5a9d7137169d51e9419d4e037f9d3f16bb9d3df8079d3352c09d185a189d14bd429d0dda779cee05e09ce83a339ce503cd9ce4fca09cd5fbe69caed7489caaf3c29ca253849ca0aa3d9c8009d79c77f9af9c73ed129c72f38f9c6d66999c5eb2f09c44bee19c420f6c9c14133a9c13af269c13384c
  | 7, 38 => 0xa4862226a47fefc1a454edf6a4414996a4234630a3f6f2dea3dc1d61a3d083eda3c3b2faa3bd8ff3a3b74bbea3ae62ffa3a3d1d9a3a12717a3590f50a33576f6a333f748a31cb54da304b735a2f3526ca2ed4003a2dae39ea2a0d34ba299c9a1a280c122a26fa34ca26b8c33a264cce7a24f97f8a1f4e361a1e3989aa1d72d82a1d18e73a1d119efa1c22db6a1bcf586a1b636a0a18ed7a9a18855f8a1607947a14a8c27a11bb6aaa11a685fa115b150a101dc92a0ff525ba0f9ab16a0f982e0a0ed920da0eca533a0cfbfc5a0cf4c71a0cbc47ea0c2a23ca0b893b3a0a58af5a093d74aa07ccb62a07a6a93a072054ba06a0ba9a028cb9ca0277048a01fd2f5
  | 7, 39 => 0xa974f4a6a9744f92a9536d8da94b138ba927f774a902c6c2a8e11366a8d0e661a8c30515a89c906ba8923cbda87357a6a86f31f2a8697853a8255610a81ce379a7f2f8e0a7ed6f8ea7e1d616a7db6d6fa7bef85aa7b59551a7919135a7752a14a76cd643a76b4f4da763a1a5a76199bca75d1072a747b3a1a73369e3a72e8ba0a72b3a68a721479da6d43588a6d1c606a6768364a672bf8ba65b951ea6375980a621dccca60dc2eaa6081633a5fd1685a5f1ecc4a5ef34eaa5ef21d7a59d0498a59a240ca57de989a571e416a54714f0a53f8738a521b2e4a51dfb43a51841d6a50738fda4f94880a4f84731a4d4300ea4b7b929a4a77a7da4912a2fa4900469
  | 7, 40 => 0xadf62d26adf473f8addc392fadda0e1badbb5be8ad8005a8ad777513ad6ee3eaad5c62cbad560c42ad4fc582ad2bb445ad14b2e6ad09eef0acfdeca1acfbcbc5acf6fa26acf4fbe3acf2e6cbacebc603acea1909acd64ebbaccfe86cacc1cb79acbdc9beacb391a9acb0fcbaacaaff11ac94aec3ac88a6bbac8550d0ac6d534eac5d7629ac4ef3ffac349d4fac31d9b6ac08d977ac03f35babf9e0bdabc121e9abbee1c4ab79d2ccab65e7feab49c28aab141e4aab0dea2bab0b474daaf860f8aaf7e2b6aade6832aab955c8aa78017daa6baa8baa6547cdaa5027c2aa442fa1aa4263d7aa18c738aa076f32aa0163e3a9c2e99ca9925c3da988d27da987160e
  | 7, 41 => 0xb176d427b172ef94b165918ab1526c2bb1514e89b14b4590b1418783b135d172b1350c96b1200722b0ec7e09b0e12fb9b0c810ccb0b4915bb0912b08b0799eccb0752c83b067750fb0544a6cb045c333b044ba39b03e1077b03d8a60b03b1c5fb03a3b95b032a7d5b02d9629b0154818b00c731fb0040039afedb434afdef203afd59b76afbef052afb5dacfafa392a4af957413af822155af821051af81c9c5af7e5c2daf5262acaf485126af3e8548af368f00af2bc6ccaf2514f9af1869e6af0a25aaaefd9f21aecf8e82aebb9167aea94c66ae928931ae882697ae7a07f8ae57092fae49084eae45eeb5ae43e66cae40f7faae28e28aae08364cadfcddb8
  | 7, 42 => 0xb46a87eeb466e83ab4660b32b464d06fb4646e5db4603763b457cd60b453e18fb44ea222b448d8a7b43a73b1b4265a72b41f3c63b4188cf2b40748eeb3d6fdccb3cba2d6b3c5e788b3c24a54b3aebd22b398c0aeb36c0fb2b3686ebfb35f22cfb3510a55b34e00c1b34d471eb341a868b3409261b32c9660b3215fadb3162dc0b3129c5ab30f35e5b30ab7f0b2ed23ebb2e78f07b2e58378b2e2d239b2db4104b2d6c33fb2d0bf70b2c612eab29c2d66b299699db274a0a9b25a6d49b247c34fb2466a4cb244cfebb23f27e3b22e5d43b20860e4b2069b61b205e260b1e9f931b1e34f28b1dcc1b0b1d69c67b1b96547b1af7eb6b18a9ed7b17f7c7eb177d426
  | 7, 43 => 0xb87a7005b8448a1db813ad3cb8110090b80c3e08b80431b8b8020f8db7ea4c53b7d3b0e4b7beecdcb7a3cdffb79ae05fb791368db7869644b77c5827b763f319b7630317b75ab982b749d50ab72f4b60b72a27efb6e2d1dcb6deff47b6d3575bb6c4937ab6bfb898b6b24b4fb6af85aab6a525bcb690da00b6664fcab651061fb64a6d16b6468ad3b645a547b63e8ff7b6376ec3b6231270b5efd1feb5df9bc7b5d90d32b5ca4c10b5c668b8b5ac1927b5a0a8acb596df42b5902909b58c339ab58b1f69b588faecb581834bb56f6cabb558942eb554a760b54a1540b533f09fb52bb7ccb52b8dd9b523cd87b51960c5b501fe01b4fc39c8b4d88d36b4c0b458
  | 7, 44 => 0xbc1d1430bbf7137fbbf0f846bbecc5edbbec788ebbebc4febbe6e79bbbdea910bbbb2494bbb4f983bbb35c23bbab8e3cbb9f5d81bb9a2adebb982e9abb8894a4bb82aa29bb49c479bb42564bbb37a523bb35131dbb2960f1bb206f11bb151e4fbb067030bad76d08bab76194baa876aaba9df7f9ba9c640eba98f8e2ba84354eba6ddb7aba506113ba47a138ba3f7614ba395bbeba35e8acba301858ba2cb096ba0e68efb9e14439b9dd9279b9cec865b9ca7d3ab9bd2aa8b9a8cac8b9a5abf7b97a58bbb96cd53bb96a9a87b96455b7b961ac1eb959c6a4b93a9098b932d39fb9238bb6b91f90c3b91637dcb8fa157bb8f3b578b8db102fb8b836d3b8b38436
  | 7, 45 => 0xbfcd2c5fbfbc18bebfbb0db1bfb0bb14bfad2d85bf945e1fbf86c849bf851e63bf71c2e9bf6dea7dbf6ce847bf653cc4bf471083bf195232bf09b205bef99761bede261abedd8025bedb42d2bed6f643bed6e330bebe65dcbeb3ccfabe9f9425be9f0fa5be871248be7b933dbe76a2b3be69df7cbe672923be4f2cdbbe1300c5be088b40be00032fbde508e2bdcd0c10bdc4d661bdb740f0bdb59ca2bd63b217bd5c6ceabd569d44bd517ba9bd2dda18bd17c943bd16353ebd124211bd015709bcf03cf9bce5a140bcd780d0bcce74a3bcaf6157bc9d13b4bc8cd216bc580815bc55a6dcbc4e049dbc45cd57bc4566a3bc3b9256bc3aad6cbc2fc6b6bc23b977
  | 7, 46 => 0xc4755f1fc45e3e13c45b15b3c43f317ac43bc065c42a97ccc3f04a81c3c77ab0c3c143e6c3c0a7dec3bdc268c3b875f4c38aa067c3827a75c3665b6ac35a0575c356ce49c3559500c30f82eac2f6b8acc2f087e7c2bf3383c2a705d7c2a56e5cc29ab5b4c29a41a0c26caa13c24c0ad6c245343bc23da4f7c23ae89fc237bdbcc22f4791c22b236ac21fe4b5c1de320cc1b1df49c1b1a64ec1a1f633c18b2b00c16eae9ec157bd32c124aa0ac114d755c10adb92c10593c9c104a4d2c1009540c0df4715c0debd4ec0c3705dc0b58cbbc0b195f3c0aa5d7fc0a7fd53c0a411c7c0a273d9c08ae272c062bd7dc0324461c0222c96c0218d1ec019e591bffbc7e5
  | 7, 47 => 0xc8c9026fc8c6b35cc8b4fbe8c8b2c915c8964421c87d6749c87c4895c81b12f1c8144c74c8122111c7e9128dc7e4a317c7b9162ac7b58e37c7ae7d54c7a25d6cc779ab2fc775e74ec76fcc07c75463afc74a271bc7482359c73a3842c72fa268c726ded1c722d832c71fc81ac6dcb93bc6d9a3e1c6ca0f67c6936dd8c686c8f2c68530b0c673f56fc66da089c66c1ee5c661e568c64c00a3c62a8d91c5f87b2fc5f6023ac5e38d1ec5d82793c5c0a9d5c5a5e5b9c57c701cc563420fc53be89dc53b428bc532c1fdc52456cac51c8085c50fba8ac4f4a60cc4f17c22c4e571b1c4dfec6fc4d63160c4c8bfc2c4c331fbc4c0010ec4b44e87c4a1a20ec4828b8b
  | 7, 48 => 0xcd083060cce0ba88cccd1d36ccc52a17ccbede5fccada8e1ccacbfb1cca526a2cc930831cc86101fcc67d89bcc5e9a47cc42b60ecc40c6fbcc3c99e2cc3c7c97cc3b72efcc32a41fcc2a050dcbe4ea0bcbd552eecb9f0c58cb9dc8a2cb6cf6becb619c20cb5b9707cb4f5e73cb46da6ecb418ca9cb3a78bdcb349801cb1f9542cb130389caea07e8cae95889cad1ba8acacfaa16cac188fccac0bd15cac05273cabe2c2bcaac0d7dcaabf5cccaa18f6cca809efaca7c096fca24a2e4ca011952c9f8ee7ac9f6bf38c9c932d0c9c45eccc9c03996c9a14cb2c976101fc966dd57c95580f5c928a34fc9254bb9c900de10c8f6461cc8e2cba9c8de3ecdc8cb5915
  | 7, 49 => 0xd1966206d17fd6a4d1793065d17225bbd16ca0bed13b6713d130e37ad1214eecd10ff778d0e8fe4fd0e6e6dcd0e47907d0b92cb0d0b349a4d0b1121bd0a9f965d06fa9abd06f0e94d06a7c0fd033d5bbd0232a15d0170cb9cffb8d46cff7c399cfed907acfed2907cfe55288cfd785f5cfb0c8eccfa62661cf7fc48bcf6baa89cf554b94cf3dbcd6cf38f447cf2aecf3cf26d599cf200b65cf0b150dcee27a34ced40b9cce99c02dce9359fece846d20ce8368cace68043fce4d754fce43ae61ce328fcdce317d5ace137925cdfbffc3cdd100f8cdc8ba32cd838d05cd745328cd66b897cd524fcfcd4c91c8cd43454dcd4016e2cd359d45cd1c0494cd18a10a
  | 7, 50 => 0xd546cc03d546738fd5443201d52b8aeed4fef663d4f2c122d4f194c2d4f0f799d4e7b833d4e5f105d4e5d0b8d4dfb9a3d4c5e9aed4b397a1d4a7688bd475a5e5d44f5a7ad430d163d4283aa2d41f667cd41890d1d40806fed3fcff7dd3d3e2c2d3c51035d3b865fed3b6be68d3a9581ed3a8e0f7d39eec29d39ec4c8d39223e2d35f5289d3571d07d342b7c3d338bdb8d32e8ab0d323a349d2e4209ed2e08393d2d954e0d2d82b2fd2d4b27bd2d200f6d281ea23d271ba71d2621a14d2598addd2551922d24ce525d24a03a1d2467e2cd23889ebd21a4668d21608cad203e773d1ff6ae2d1f4f67fd1e29601d1d4b423d1cce4d6d1cab815d1c7e360d1a120dd
  | 7, 51 => 0xd984ba31d95b6233d953872bd94804e8d93d87e6d93cbd2cd931b984d90ccea5d9094e77d901646ed8f3c676d8f29331d8ed43cdd8df48fdd8d69c0bd8bf10e2d8bef6d1d8b7b395d8835026d85a9eb2d85670a3d851463bd8443fbdd82f9641d8286997d825c4b2d81a38fcd80e38fad7f219efd7db0a89d7ad4458d78d448dd7806269d7781e3dd768b3fbd71e836ad719f753d71460e3d6f1bbdfd6f13860d6e2b88bd6d828a2d6ccca3bd6c15bebd6bf8748d65ab298d64732f5d63b8ca5d637cf4fd61a4d78d5fe0fffd5f30c2ed5e245bed5d51448d5d1b5b5d5ce7f4fd5a576d8d59fc158d59852cad583dafdd57f7a4cd55ef992d55cd284d558a97b
  | 7, 52 => 0xddb228ecdd9fe76fdd926bb2dd864f99dd82a33bdd5c2e0fdd4c907edd3b4b0add2a8101dd2587bbdd193586dd076004dce97599dcd80bdadcd323cfdcc5e0e2dcc2d6ebdc990143dc8e32f7dc6a6cc4dc56894adc508e93dc47429bdc46d9ccdc411175dc20ac21dc15be7adc0b8b92dc080ac1dc054a56dbff3966dbf8d41fdbdccdeedbc217ebdba8edfedba270bddb94eee6db61cf48db4ac3addb48e004db3dab48dae88803dad3c4a1dacbece6da8de37fda868036da803c01da7c49b4da6a175ada61dd2cda5196cada4f6143da4651aeda413bedda40191eda3f7e8bda3011aada2f32c7da19b2b5d9e51144d9e0ee8ed9aa3c93d9a58b3ed9a14ef6
  | 7, 53 => 0xe173acfee1739e37e171c2dee15cd328e1410c7ae1314d6ce12ddecce1231cafe10d1fe4e0f9e26ae0ed067fe0e1b77be0d36f7fe0cafb5ae0bbe842e0a0b0e3e07f22d5e0783363e069de67e05da8a7e054cacfe0500651e02ae3ace010dfbae00a998be0063acedffb16f0dfc6ffc2dfb96348dfa83d6ddf9b17d2df99d6a4df88fa2fdf739b43df6e211fdf6ad04adf63ee55df49a6c1df38302cdf382235df1cb809df0bc77bdee4c313dedd0372debc3eecdeafeb57dea5dff7dea52671de9c937dde9976eade8d1472de8a8201de786353de6620dfde62cc22de50ece8de4dbcd2de262b8ede1bdf38ddff65f2ddf77be3dde39c4edde2c402ddc3b88e
  | 7, 54 => 0xe5ab46fbe58ce943e58ce7fbe58863b2e56dd178e556ced0e543ac24e542f83be531cb14e50cd6afe507941ee505742be4f254f9e4aea01ae4ae4b03e4930f01e48f5f95e486cdb1e4844c2be458c67ce4058e38e3f2b4c2e3b83e5ce38f2d78e38d9811e381f648e3764d97e355c158e3518b52e3412cc1e3409cfde32ad76de3156161e30df211e2e8daabe2dcb27ae2d1c9bae2c64f63e2c0314fe2b50a36e2b0f429e2a3a791e29557f5e28aff25e2808961e27b5cc0e278fb6ee2785dd5e27552aee26c0d58e25821fce23ce90fe2385eeae22ed3e8e221226ae21d3ceee2096b8be2085900e1f74cd8e1ca8d02e1b9431ae1a24e89e18aa857e178769e
  | 7, 55 => 0xea5d0618ea5b94ecea59e197ea5236fdea44fc3cea0982a4e9fd841de9f1eafae9ed1c0de9e08265e9c3c2e1e9a0ee09e9840b59e964c3aee9521099e94bd022e93d90ece93d8c93e934e052e92497e1e910a478e9108671e9060583e8e13f4fe8cf8ba4e8ce7feee8c7fbc5e8adb9a5e8a202a5e89f5651e885e39ae86b1749e84356ede8396428e8086b32e7c18b14e78ddb80e75a9efae75814d2e75621b1e746d5bee7410002e73283d0e72b167be7253829e71f4036e71c5ce2e71705cde6e489dbe6e3c11ce6d3c175e6cd35a2e6bd3aefe6b6f618e6a4d76ae68f460fe658d9bae645ac2ee645392be6341ff9e626c786e5fd94e7e5d8f550e5d54185
  | 7, 56 => 0xeda075d2ed9f710eed9eb038ed90dda1ed8d83bded7b3b92ed59ca43ed3d5d11ed3bdb6ded26731fed25ffc0ed1c0faeed03d35fed00522aecfead04ecf958ccecf6989eecdc5d87ecd53446ecc927e5ecc8972bec99ef6dec83f7cfec5fcf85ec5169afec4ae460ec4713e2ec3b58c1ec2b23eaec20b13cec1d97a3ec0adb2febe8a748ebe7f7e6ebde02d9ebdd62dcebcc5e3cebb2e6e3ebaef547eb9e1ad9eb9e1840eb938e81eb8f5511eb82e51feb69f210eb5f51f7eb576e8feb4ba032eb406b8feb37b9eceb222eefeaf3c587eaef5de2ead8cca8ead47602ead3dda5eacca4d1eac017e9eab44034eaa78c21ea997467ea8b3a97ea8706daea6a2fdc
  | 7, 57 => 0xf20d0738f205c88bf1e56bfbf1e29650f1dfb028f1ce1097f19c47b0f195bf85f17420e8f165d328f1411580f136cbbdf1195156f1167821f0f9089bf0f73096f0ec13fff0cfaa24f0a4ef4bf07d3df4f0799319f06840fef04df3e5f047ce9cf019cc81f015cc17efeef973efebc632efdd8b4eefbb8016efa703a7ef93a3d9ef81852bef5fc13aef335fc1ef2ef44eef2e9b0fef2c4c96ef19a4d0ef0d7a60ef015542ef0000a9eefa0b00eef7c7d6eee49af9eec36cb2eeb3c792eea09446ee9594a9ee91d2c2ee8ca3acee8a242eee894606ee79a48bee6efb64ee4e8528ee3cc995ee33f0d4ee2bf35aee12c54dee10cbb9edf34286edd69c6fedcf02ba
  | 7, 58 => 0xf7153a95f710fef4f6fb34a4f6f4507cf6ce8464f6b5bc52f6b2b91df697dcf6f6920647f68e4a3df6782e31f643ef68f64018c6f63af72bf61f6178f61649e1f60f6f16f60f61a4f60d4914f5ff2455f5ece40cf5dbf51af54c8b6bf5373f08f4fa1d32f4e8dec8f4e6b36bf4bc46d5f4a1f9dcf49509bef48e01d5f488d54ef4782ca3f42bd9dcf428b99cf42435d0f4081177f3de0afdf3c19c9af3bce318f3bae781f3ae7779f3a8a818f396896af378519af3733036f37209e4f367d1f7f35d005ef3337451f31a1c8cf30a63c4f308e7daf3031826f2d81a6ff2c6f385f2a6a62af2a52486f2809105f26c7b8af24880d0f245a6a0f2358b48f21bf636
  | 7, 59 => 0xfbafb367fba7f2a8fba57992fb9c1d90fb88fb78fb8746a9fb835accfb7bd62efb62f4eefb56d375fb3e6e67fb2e4632fb246421fb157fd0fb155584fb10d8c8faf96fb8fabf7c7efab6ff8cfab0dfb1faac740bfa9321d7fa5b25cafa2f0f11fa2bdd19fa25ad8bfa01bfd3f9b38880f997820bf990510ef966a265f9554771f9552142f94176f9f9294765f919a8dff8f541e1f8e9349bf8de13cdf8dbc959f8d7630ff874971ff84eb846f833c14bf831507df82e5cddf821a1bdf81ff185f81aa65df80beab6f8037aa5f7f54a0af7f3e07af7e10fe2f7dd5dcff7b5ac65f7b1c9e9f7ae3710f7a84e94f7717167f76a7837f768559bf75095bbf7236b4b
  | 7, 60 => 0xfffec726fff63976ffe565dbffc10572ff98582aff86098aff7d1322ff6f41f0ff640b3dff4da10aff48690dff46578cff3babfeff2cfa84ff123350ff0402b5ff00cb24fedd3cb7feb63db1fea6e711fea4321afe92907efe82066dfe7e7e7afe770e46fe6b4daffe24198cfe19f26afe15900afde41d6bfd90ee05fd6c070dfd47b995fd449135fd3ce5b2fcf71076fcb47adbfcb0afc1fca924f9fc3926edfc2978a8fc02cecffc019be2fbfba3a5fbdae3c7fbda32f1fbc42e5bfbbcb1d0
  | 8, 0 => 0x12a5f0cb128177ed126f593f126ac74e11c9fc591183fcbc117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d10af5719108a8de8106602d20f970d4b0f8db40e0f52f7e70f1faec60f1c517e0ecd7e060eccb7400eb2ba8a0de1f81f0db6ae630db3a33c0d359d660cc8f8e50cc838990c11c00d0c041eab0b203b970b15b6280a9f6c030a4a180909c8d28f09703723093db6800907828d08cb2a3508165c680801277907a3890607852a5a075d3abb07540f080700687906d33f740626d89105c078cc05a02dba0544cdf60499b2c10426a54103e5727602f5fddb0296fcee020fff7e019bcd0d0132a60a011dc737009cec3f003d46f1002f4827
  | 8, 1 => 0x2238b79e2205790021f40ce021d460ea21b4474221a9023c2136416c20bd10b42085ba6f2075d0ad204508b5202503f9200eb3ab1eb180c41e586d1a1d42c60e1d0c61251c91f0b51c8d2d2f1c7f660e1c3bd1d81c1160c61b54b30e1b36540e1ae554351ad3e37a1a52295d1a51558f1a4bcaee1a3039c419edd2a919b15e6819959b0d19728323196926bf194eea6e194d07b41917953718b98c20189246be180f157b17c2485d17c028151773f9151742223f1703b38d16ed45d5169f5cd9167ebc1d159b56a61599e57a155d9d82155b070714f312d414c25be7147be17a14445611141f8fdd140ddc3213ec0a3313cb5eb4133606d912d88d1712b53745
  | 8, 2 => 0x380b1a5e37fc88ca37a1d1e4376a4f69375c328c36aa157735db239335a83339352b3a5934d1c21a34bca48e33e83ed833c0c90033ac494933833edf3354954533513a60333c765832db8bcc32c96d1e327c9e7a3265f7993263f9b830ecf62730b17a1b30a9414830797d6f3069bd2d2ff1212a2f21b87a2ee5f83b2ea7d59d2d7c3bfb2d6782ad2d2b64b72cf45da32c9d909e2c33b3742b7a0cc62b384c952a9cb8fe2a5066c52a339e2929ac83962990644b292c0d972900b4f72870704727a4a97827928aca26c74c062563fe192547379b24f1d90e24c639ab24ba3ed6248349f2241a19e723937e852370825c2358f6eb22f2b39022b3913a224f4f82
  | 8, 3 => 0x490e14d748e44213482cc71147e5621747aec13b479295b94749554c46d95771469d1ebe464f4406461f18e845c5716345a22c6045900db2455fb1d04541e848452bb7f644aae86244333198440fed9243fdcee443ee7c4343cc419643cb072843a4cbbe438a0115434d744142b7c1be41cd32dd41a234a6417604ab414c6349412582f040b9cff8409e34a4408d4406403d8a8a4026c499401f2b8a400015073ff1a89f3fd89f2f3fd242ec3fc0243e3fbcbaf63f643da43f521ef63f1911403e7442283e22f7d83d9cd9ed3d88f5423ce7d84a3c79d3023c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a4a87f9392a1219387f886f386dc6753860df7e
  | 8, 4 => 0x5a44828159bf3e135975055f59428c4e58bcfd2358652e3d57c4634856c66980567057c4563d6c9d563a36375619d07f560409b255e7a0d6559741d6555e780a5516b86d5514da2a54bb11625400b90d53fc1e2653fb90b353ebb6ee53d9433553cecfb753ad13b65325690852d41b94526f455b52377d0751bfab7251529dc45123e01950d632f750c1bb7d50ba5f8b50a840dd50637a814f85907a4f4e6d214f1c75a54f01e97c4ed13bb34def43ed4dcff4e94d476b1d4d2e4be94cfebf194cae6cf64c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc54a0c99e049e5240849dfd61949c137dd499102a14937a4af
  | 8, 5 => 0x6bf2d3266bee9c076be3cd786bd02c766b5b14ca6b3d020a6b2bced16a8b03dc6a75398c6a314b076a20792e6a0e5a8069a97cd66999900369904ec9690b0d3968f8c50e68d753bf6874221a685bd80f67dd590167a3692b679e3ab8679b211f6716b47367108e52664b1a33664a2e4d6640f86d6616fde36608c41365c285b865870c20655e0be1655be55d64ede01564d6e24c64bb1a68644d152063e020e463ce023662a89ff7621b7fc5620d6f8d61c88a10619f6a4561318505611f665760c081b760965ffb604bbc7e60364b425e4f53365e4e7aea5e471a635c8aa9605c6c86d75c4884d65bf8a09c5bcd8fcd5b8a9b545b7badac5b1760205ab5abb1
  | 8, 6 => 0x7b901b097b4367897ac3e1087ac297f57a7938dc7a6a09bf7a5bb7ea7a5ac6337a51c30479ff8fe979fc07f678e9908978d7caf178c21ab178ba6f2e779b444e773a3b4c76e1ad9c76cf8eee76abcfae76a6ae137673e45e7663a7c676518918764401fc76374ac775a337077584e2737500c0a6749a204b742c1b037414985b73f742fa73e927a1739f2b3973793d2473125d1272f58c2c7278be20724ff73c7230429971cfa26f71801e4470821968706ffaba705b213270519bba700149d46fef2b266f1f7e7a6f014b916ef5db166ee55b736e04382c6da913f96d97aec66d6ed5cb6d42739e6d16df326ce0bd3b6cd46e566cb455396c96dad26c769217
  | 8, 7 => 0x92427637923c767591ffdd07915051969097011990761323903af60b902d5b0c9021fca58faa1b9f8f95124e8f66a91b8f0252678ed4acb68ea1b5b78dbf9f568cac4f718ca877188c5ba5cf8c27a7848b9a7c8c8b3625d88b1d15ca8ac1d32889785c7f893a84f288c3fb858899f1fd87a84624877f470c8726336286bb2776868acfaf861b4d85861a5c8185db428985b3ccb185823cea857f377784135e9584013fe783d13bd983b31a7d836cb1a6836a9b7e8319913682fc963681a2fbbd814773118128f3f38124f5e780d29a39801c3ae37fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e2b63ca7e2a903d7dd7bdf57db3707d7db0481d7d57e2b5
  | 8, 8 => 0xa039bc45a022680c9f9b20929f36c9de9ee8568d9ec303e29df24a1a9de491ff9dd97e959d717a869d3b975e9cf9c3bc9ca6bdbc9c6b500d9c4dfd449c31e4e49c26fc249c0a3ca09bed4a379bea8a5f9bca85189b8406529b4c7f429b0e75849a8d182a9a7af97c99d4553f99661cd8991cda3d98fd6fd798e639c898c8770b98a7fe43989ed4679839f57d97eea95497de4ccf97b3be839790a9e0977c745d9738ceb897181da996f519d9966e67f0964fc4fc960bbbd995f9626495cb9afe95b97c5095a70165959b5dd2958aec45956af0e495546bd09542aab194ea21509492ddb2948431fc9452b81d93080b4c92e1305c92bd46099291ef96928a0576
  | 8, 9 => 0xb7794bf6b750509fb5611d4db535655eb51da5ecb41a71fab401a675b3ef6d88b3c7f7b0b399a266b35ff266b25ec8e9b1f1f8aeb1838f47b158ad0fb14a7c74b0bd8805afe37ca7af8e44b8af7aafbbae6ff2a8ae5dd3faadb8d1c0ad1f9a1cac584a90aba98afbab858806ab7128a0ab2b8525aaea7c7eaabb0592aa6baa8ba9d2705ea99d0106a9536d8da92e1f67a91c00b9a906a98fa8fc3611a8f48ae1a8dc75baa888922ba7de7870a7787976a6bea662a64e8b36a643b4c5a61c3eeda5ef21d7a5c5513da57263d1a558841ea549f6c7a52b97c7a4c9dd97a4c92733a451de4ea429100fa3dc3944a3d3d878a0bdc985a08ce91fa07a6a93a05927dd
  | 8, 10 => 0xc90dcec6c88323f1c87c4895c82a4e78c7fd48dcc7b1441dc7abb727c77d5d96c76b3ee8c638f60bc613a061c5ca4838c5af49adc58557c3c5825014c5742e9cc5547d17c52d073fc492f2f4c483f80ec41fa15ac33bcbb0c3101f35c242cba7c18ac36bc182a07dc169a7a0c0debd4ec09467eac08ae272c088584ac016ba9bbfeb7902bfd6d0e9bfb0bb14bed6e330bebd2cbbbeb3ccfabe769f18be620e8cbe2c3e52bdb79b24bd95ab3dbd541193bd4946fdbd15572dbd124211bcc844cbbc9c95ffbbcf9da7bb553d6fbb389c78bab4727aba7a062eba2b822db9fc0058b981579cb93140c9b9046fc8b8db3bf4b8b93da7b806c79fb800f691b7f96484
  | 8, 11 => 0xdb747efcdb4ac3addb2c04c2dae1e332dabcacbbdab6ff36da70651bda49f4c9da067d68da025fd3d9e2caf7d963f390d916e5cfd8286997d80e38fad7cf11d9d7c3a15ed7a6873cd6a4388cd69e5019d676da41d6494dafd6363344d58f793dd4034cd6d3f99519d3ba0645d358ca24d2b37aa2d277431ed271ba71d23eabb7d1c37e0ed175aa0ed111535ad0bc3a17d0ab1f49d05c4bd1cff609b7cf7791e2cf54f589cf1a6defced40b9cceca0d03ceb7c1d8ce904c00ce16f6e3cdef810bcdc54d36cd79adfbcb694c08cb5da1a9cb41d630ca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c9d81675c9ad816cc98e47ffc972257ac9123a57
  | 8, 12 => 0xeb5881baeac36ef1eaac3b0beaa4dc92ea5d0618ea57a2c0ea36d74ae9f914b3e9f6ba3be9e3dfc4e9b88a37e95ac8b5e9430aa7e8f3ed30e85619d1e78c552be778fdfae76e1fb8e72b167be6c3db03e68136c5e680a6d9e5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e4386609e3cc9162e3a3bb46e382daabe3412cc1e337d007e286305de23ce90fe2182b15e1f09bdde1edd638e183f5d5e1175dc0e1120fd1e0b0bd65e069de67e042b81de0404e8fe03fa7b4dfcb65f5deae0fc1de49087ede2570bcde199192ddf5fcc6ddce86eeddb2f137ddae2572dd8613dddd44ebefdcf66048dc742200dc06615adbe0235adbcf7b96db7c6105
  | 8, 13 => 0xfee73185fed07470feceb7ccfe87aae0fe09dc14fdf7bd66fd76da79fd1304b1fc4e4806fc453af5fbcfa734fbadfa39fb8cf931fb3c38d9fb25dc2ffabb6945f9d0f0ddf8efc2edf8a2ddc1f8437cc5f8037aa5f7a272fef7601a9af6a010b9f63e7977f5b49804f4ed8e48f4c886ecf4b6683ef46969daf4643038f452118af39ec08ff36e4cfcf29bf981f28c5bebf2084b3af1de1c4af198da04f179c596f074c606f0715766f071128bef2e9b0feee28738eeb98278ee9a4055edd8922eedbd194fed6973f8ed070007ece124ddece046c1eccf062fecc97b8eecc677f9ec9f0221ec663512ec01c0ebebf3dd49ebeba476eb8687baeb7d2b56eb5bd121
  | 8, 14 => 0xffb3f673ff89d50dff257e59ff123350
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871deb158ad0fa0e1879595c9546a9437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff744efaef6448b58423d084ce717a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2128618060a00000c831080d3a8c0aa60200c7455430c0405000000021820c0000000000000000502c84982800000000a1030000086180404000000031040c0084a9880982c6518304c0405000008a08240c000000000001800000006008000118154c030100000001902060045508038c140084a1807182f65000590140500000000000120000000200410004ca0807182c7099350414020020284980603012150930100400001800510000101350413020000005180400000001230080000001826010000000144c0200
  | 1 => 0x14200000000003040000c628284982800002550420600202600146030d430c0029014008498009182800003404120384a30429808030c06940435014008c0aa601828010d430c0305000000001c20000424d4104c1400000000000380101154c03010020242a126020000000018410aacaa1860202800d810412302c6b1880a0080a00054c0038c040084980031828010903812305000000b18040200000000084000084180071828018c424c0305001326a08260400000000284100000000070818009941002301
  | 2 => 0x230a298060a0042402048c140000000030840010805909305002126a02460b0d43016301014000020260100a1509430c040100000000042080000115300804aa86a1860202c31804340a40500132821806030d460c130101400841a8011829558c454c04058e1322a9808040026504038c079a84a1860202f64c0058c1405eca180b21a80a004250c008c14aa8aa1860202800154200e305002120100c60b4143140435014008090a601808001a25504301002100101c60a00000c0038802000d29880a028000042501201
  | 3 => 0x100043540314c140000014091028000050485202000004000c41000000c0018808000002c86902800004350c202000000b10a4020006416324c1400ca98007182800000000000200000a6a1240a0000101028804000018a601010000005841202000b2600246040000015038804006c02a07180801090180e305000346a08260400600c9420c14008c1a8209828018c424c030100212a420260b95430020390140000000040825250c5010d4050000020a02404000000020040caac620260202c301a154c0405
  | 4 => 0x3008a98a60a0000015038808008a8140718280000000c0101000006a0824040063101400c14000000000001800004100a201000aa8618060a00000002004200000000600830000053101202000000008220c006550c038c14000000000002000000000000a003288680460a003000a048c140000100031020011832402305003188a88260a0046441028c14000008207101000000000e1060021a0301c60a000000e048808000001c09102801013504130500000030244040030006048c1400000000108400000214c0201
  | 5 => 0xa6202402000010930080400002020710080000000c5108000008201c402000000e048804008c82c8698280000008122020021a8601c60a0045406038c14000d1a820982800003000a205000006a8044020006514038c14000012a82100800c00180a3050000042804402000000000840c00000000708080195430c0305000000301440a000000020041c008602c8698280000300122010022a0101c60a00000c0038804000a80c07182800000280e2050000084a1840a0043002038c1400000aa601008000030012205
  | 6 => 0x3006482460a0000148434808000002c849028018c4040a305000000102440200000d4204804000002807100800d81040a3050022a8618060a000008530080800000aa051028019430402305000000501c402006050d430c1400c0a18601808000000812205000342a98060a00000c0038808000021007102800000004110300000a621240a0000049038808000002c84900801191540e3050000042824402000550c038c1400001800510080119350413050000c0502460a00000004104180000182601008018c40412305
  | 7 => 0x60a1040a0063101008c1400000040310100000028122010002a0a01c60a00464c1018c14006001c0918280000500c9201002326a00460a000000202880400c021a091828000000002106001b00101c60a0000000048418008002c809828000021509201000006a0044020000114214808000101407182800d8154c0305002286001c602000000a048808000100c0718280099154c0302000006a004404006050c300c1400000000000280000404852010022a8281c60a000000203880800c6a0207182801094540e305
  | 8 => 0xc20600000d4104804000aa2a071828010c3000a305000000001420e00460c1300c14008c8aa6018280000410c0205000346002460a003000a038c1400c6292809828018c454c03050002a0501c60a0006416314c14008628086982800000180e2050021aa620260a0036002018c140000024061000000042501205000006a10a404003000a048c0400001024010200000514c0205000000001c2040000016300814000100c05182801950080e301000008a81c40200404c0048c140000000030830018c40406305
  | 9 => 0x8482440a000080e048c14000001c401020010d3000e3050000060024404000010402881400c622a40982800d8254413050001c6a02460a0021509048c0400002126010280055300123010023042980602000000c008800000000c07101000593000e305002020502460a00000850388040000180011008010c35002305000008698040200001090088040086a80649828014553101305001826002460a00164c0048c14000022a429008000021402202000004281c4040000104038814000501c091828000035041205
  | 10 => 0x2020100c60a003250c300c14000010a091028001a30006305000320702460a004350c028c14008c98003182801190540e3050022a6001c60a0000095048808000010a0910100000430c02050000084a084020063505038c140042980091808010d30006305000008498a40a000180e048c140000210011028010c058c0305000002a98040a004340e048c140082a80649828000025504205002020101c60a000008002882000ca8040718280180454c9305002326001c60a00000000000040060980091808000000806205
  | 11 => 0x840044040042514214c04008c82c20982800004240e201001b02082460a0060505008c1400000926010100194314023050000020818400001054c404c14000010a809010010d0180a305000000001c20e0021509300c04000d29880982800005210120200000821804020030016304c14008c92a07182800004240a205001b20b20260a00460c1028c14000aa02071828001a35012305001828698060a0000002038804002aa1a601828010d0280e3050020a6001c60a0000041048808000018003102800d80080a305
  | 12 => 0x30a6a08260a0000006048814000010240104000d80540e305001b00102460a0000108038808002aa026018280002028123050000040a1040a0005509038c14000100c091828011930412305002286001c60a0063101300c140086a2a07182800000080a2050000009100410000510c038c140042a120118080181434c0305002324281c60a00164c0038c04000009209101000c1414c030500000400144080015505300c14000028242900801050280e30500000820044020042402038c1400c6a02801828010c0080a305
  | 13 => 0x346002460200434c0048c14000d28086982801192040e305000008080c40400600c5038c1400c29a82098100000420c02050031a8481c60a0000016124808000021a60102800c0350123050022a6a08260a006250d430c140000202071010001a154c03020021860014602000000004840800002028490080000000061000021a6a08260a000000002842000001a809102801054540e305003288081c60a0015515300c1400809a8011828008535041305002120b10a6020000055028808006c08201182801193040a305
  | 14 => 0x21a8600460a0000109008814000c82c869828000005901205000004a81c4020000016214808000010005103800001540e202002326281460a000014043480400c021a03182801805250d30500300a2a1a60a004340a048c140042a186018080194324023050023264a1860a0000104008814008698005182801804340e305000000a02440a0046481018c1400051a8091828010100812305000008a192404000000c018800008c1920718280119314c0305003282081c60a00464c0048c1400849a8011828011932406305
  | 15 => 0xa018a40a0045514038c1400c019207182800c005885301000004098040200001011048080080a000718280000354852010020a0101c60a0050540434c14000301407182800154340e3050000084180404000000001440c006c82c209828010d00806305001b02a980604006550c300c040000212641028018c51501305002306080460a00000d521480800868040718280119214c0305002020a81c60a004640e048c14008aa8062982800002000e207000008082440400414c0028c1400a6a9880982800c0058c1301
  | 16 => 0x8080440200314d4104c14008618007182801010180e305002324082460a00434d4008c14000a9800718280118324c0305000008a01c404000010d300808002aa2a601810000050509205000006000c4000043140324c14008c99209182800c00180e305002320b18a60a004654c404c1400c0a1a011828000042485205002326498060a00464c1300c1400001a84290080055214c0302003006480c60a00164c0048c04000028a849028000012402202002320b19260a0005505038c14000019264101000854250c301
  | 17 => 0x2320b18260a0043416300c14006001c091808011931402305001b02080460400650c9048c14008680409182800c535041302002326a02460a0021509038c0400428aa60181000593000e302001828618060a00008d4048c1400c021a051828000042508205002180501c60a0045514324c14008c882071828010535002305000004a02440a0051540434c14000c82c60982800004350920500000a018a4020000109104814000000001083800c130006305002180b1806020036514038c140000192841028000042406205
  | 18 => 0x8490a4020063515300c14008a2806498280180314123050010a6001c60200404c0018c1400a4a808698280000324c0201002020702460a0000109420808002aa186018100055404c0302002026001c60a001550c300c04008aa8064982800850590930100292a620260a0046485008c14000022860102801050080a3050010a84a0260200000c001880400ca1820918280105058c0305001800501c6020045509038c14008680405182800004540e20200230609806020041455300c14008c8280718280109430c0301
  | 19 => 0x8a81c40a000005530080800000000308080000405002050000086a184020000014048808000021a86102800001540e20500000a019240a000000002840400000000908280000058c920500000a021a40a00000004344080000000820808000000012101000000101c40a000001503881400001a801102800005050c205002306081c60a00464c9008c14000010007104001093000e305002020301460a000010903881400001800710280181414c0305000342a9806020000000430408008aa2860982801010280e305
  | 20 => 0xa021a40400000c1300814000020a0710280000430c020100000000042020000016300808000022a629028000000085101000004a81c40a0000081038814000000086880800000000a106000008082440a00000003204080000000050810000000085102000008298040a0000000420408000021a071028000000006105000008281440a0000000300408000000020881000004300e201000008098040a00000000184080000000628810000000109101000000020220200000c9018814000000001081000003040a205
  | 21 => 0x8001c404000010d008814000021a011008000045485205000000010a20000000c104880400000006088100000104c0202000008601c40a000011520481400001aa429028000053101205000002a8244020000114214804000019207102800003140e205000008a98040a0000101104814000028a80902800000010110200000001822020000101028814000010203102800003041220500000001922020000016104814000021807101000004300a205000006288240a000010c0088140000228071028000043406205
  | 22 => 0x8a98040400000d510481400002020710280000314122050000080a004040000041038814000020a0110280000058c1205000004082440a00000c90088140000280629010000021402205000008698240a0000041008814000018a6010280000214c02050000064a1840a0000041008808000010a609010000030402205000006081440200000c5048808000000042883000000010510200000a0a1a40a0000105038808000018a209010000043412202000004a98040400001140088140000228011008000053501205
  | 23 => 0x8290240a000010c0288040000192071008000030406202000000018020a0000145434814000022807100800004241220100000a4a1840a000010d04881400001820710100000000c5101000008698a40a000000003842000001aa801028000043481205000000000420a0000149434814000018a0110280000214c12010000080a0040200000000384140000192091028000043501205000000001420a00001010188140000192601028000040402205000008298240a00000c502881400000280710280000454c9205
  | 24 => 0x8220200000c10488080000202091008000035481205000004a88240a00000c1300808000018a011010000043402202000008a18240a00001151048140000182011008000000108105000008098040400000c101881400002286490280000104c02050000042a1840200000c1038814000000082082800004000e20100000a4a0240a0000000204404000010207100800002140e20500000829804040000000124408000020264902800000500e202000008a0044040000041028814000020007102800004340a205
  | 25 => 0x648044020000101304814000021a05100800003040220200000868244020000000424408000010a8690100000000851050000080804404000010d10481400002184090280000000c8105000004288240a000010532481400002128610080000001091050000082804404000010d32481400001828610280000350122020000042a0240200000002044180000202429028000043002202000004082440200000163148140000082091028000043002201000008681c4020000000204408000022a609028000032412201
  | 26 => 0x200204000000041441400000008008280000000c1105000000021a20a00000004304040000000628828000000041105000000010220a00000004304140000000808828000000100101000000019220a0000101314814000021a42902800002150d201000000a024402000010930481400001a8091008000043406202000000019220400000c5038808000021a07101000003040e201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x801c0000006014000000400c000080000400
  | 5, 0 => 0x740404410040150580a0701b068190581802817058150501003c13048110400f0380d0300b02809
  | 5, 1 => 0x281f0102c0ac2a04c110a41a040130a01a09c26044250902301410000220842006c1a0681a07c1e
  | 5, 2 => 0x2800098320c4100c00a0282203c160bc0c028110440e0280a0880a0442e0b40a0400b0281102821
  | 5, 3 => 0x100100fc0f044020f8110682e000160003d0f00a0ec330e8390e0370040a0d804028130d4100d033
  | 5, 4 => 0x684f1380a1344c0e01112c38128161243f0580a1200a03c1311c3f11810114440b4431080a02841
  | 5, 5 => 0x13c3f03c5a04c59088111600f15c561540a1500f0fc53124521440a0440f0bc331401a0441000000
  | 5, 6 => 0x201a18c0a0445707c0a1301d1203c01c1303c5318833184110680f0f06017c1615c5e1745c03c5b
  | 5, 7 => 0x1b41003c6c1ac260484b1a8181a41604c1003c260e06815c1104c0a07c671980f15c650d0220d464
  | 6, 0 => 0x2108320811204801fc121f87d1f01a1ec7a1e4781dc761d40a1d00f1cc121c82906c711c0571bc6e
  | 6, 1 => 0x2509926097258110889525093248910e021048042408f2388d2308b22889220872188503c181b811
  | 6, 2 => 0x2b41f2b0ab24440084aa258a9028112a0a7298a5290a328827188a1264a006c9f2789b2749c26c9a
  | 6, 3 => 0x2f4bc09cbb2e880234b92e00a2dc122841f088b62d4882d0b32440f028b22c49b2c00b048af20cae
  | 6, 4 => 0x48c73182303c7d06c7f3141a060c42809330c3f048112ac90060741d0c2244c1220c02fcbe06088
  | 6, 5 => 0x1640b354d4280d30d485068d226cd103c0a1f4d033cce06ccd330cc32cca0cca606893244c932084
  | 6, 6 => 0x38c1a09ce2264120580f08888384cc1dce02b8c2250df24c7f378dd220dc36cda364d835c1a35827
  | 6, 7 => 0x3b8223b491188273b00a1e8eb2649c03c3f058893a8a12a0e93a0e709ce629891048103946506ce4
  | 6, 8 => 0x3bcfa394f93e0f721491108f63940b330ef3d4ae3d0f33c81a220f10287d3c09602c2626ce53bc22
  | 6, 9 => 0x4143e411034080a2787d31501400ff33c2e09c6f284ce1fcfe06c990b00a3f4993f0fb1b8bc284c0
  | 6, 10 => 0x2857068bf2643344d12259114410f4390d430171881a15d0b2950a3c8960449e425080c48841d06
  | 6, 11 => 0x2fd1c1d02746c1806c1b0291a03c1a43418464df05c3e4609145d160c91523914290332081a2449b
  | 6, 12 => 0x28ab284224a10d068be49d260452549123489210441b2000f480880288f2649e2411f04c114791d
  | 6, 13 => 0x4d5341d1332b93231c90045313e5302a01702d2f4401103c993d4124b81a4b4122c12c1dd2b4a929
  | 6, 14 => 0x36ccd4e9390441a2e4804e0e52440a47cc34309b470974dcd72213629834264d0000cc1649927021
  | 6, 15 => 0x3c132e0c550cdb0e4e22bc9905882245420291a504ae2bd404fd3e4f41a4f0aa258a14ed2133ca0
  | 6, 16 => 0x2014c47cf052c881654a0580f09d495214700946068f4048811593b24d1a358c72441a5154424c73
  | 6, 17 => 0x3b55549c3e3a43e055265503f1881a4847a22553549512795053d3b0fc740680f5394d2643d2ccf0
  | 6, 18 => 0x2d09b1b82157d5e24c0a15c2e0689743875574f21b8f65715b084335687c39d5956157508005581a
  | 6, 19 => 0xe11f03d6d30c055b0a6568f05ad6a5a40a24d68245675996525c1a22d641596303d621fd6158126
  | 6, 20 => 0x264123301a061722857144d700cccc294591b8271b80f5bc022987d028740d00a068e5414773bd6e
  | 6, 21 => 0x44ac0280a5301a274e2424ee08978394b25dd4d508855d86e258d9305755d01a0294c189730d0d7
  | 6, 22 => 0x61183608210481a3e0ae24c2104981165805fc225f97d0481a47c1a258115f17b2586e244f25e979
  | 6, 23 => 0x6381a5018d2fc0a2517e6301862c9a6298903c1120123048b12643e0298861d86264a7295852b956
  | 6, 24 => 0x3c8d81947f0613d1c82264991158912449809c0a2c4fd05931264b60cca1045900295a0b89963d3b
  | 6, 25 => 0x65421098f22809c164163c96c0294b220a633cc56506211c852786224c9b0680a069930280f18919
  | 6, 26 => 0x901666c0b3c8ef6695c28599298cc0288d224b10699847c5d4b43f220c0474e565cc655962658ae
  | 6, 27 => 0x44913f9a21dda1044fb0489e68161598330697b67c56299566793d044a13419d3cd9c19496044ee
  | 6, 28 => 0x6adaa41caa2bc0a0b8ce394a8640d733da9028dc1e0905602e6a1053b9a7699a5690882d1a32844a
  | 6, 29 => 0x1d088219af6b9ad2d4053408e1f41005dac244c1284151f4110683344960068d34a8990450e304e5
  | 6, 30 => 0x34093298a5109552508f39457315b26c49e2847a334126c0112645903c223d0213c41102d1a0854b
  | 6, 31 => 0x1093026d1f36816088833e526049b802c0a298a8391b76d833245b544cef54db4299236cca8264ab
  | 6, 32 => 0x6f40a06cd96f099028e539c8103cef3949b330970fc12244cc6ecba365750680a6e8a86e4e530493
  | 6, 33 => 0x61d170cd077140f3308e711c3221c22985706c911641124daa704ee4f8a0331c04ec126fc1a6f92d
  | 6, 34 => 0x1b812730222852128562210920281a72c18531ca028cc724a1280d3258be7201171d1107c18515c6
  | 6, 35 => 0x1d0335715b258b12fcd9001cf2fdce3d01a4b8ed18c3f1c01509cb1660f8048910280a6541b73496
  | 6, 36 => 0x3b801251d4004ae2bc7403cdb255d3748184b442745d0098a63941b03c864949b324113c81a15cf2
  | 6, 37 => 0x4557285db044267689061ce5298b1765050296e2441b670a0061d875c803940a759324a9d52a0b6
  | 6, 38 => 0x214cd09c1b7849c0b9e0069df2a1de215dd56c1a069713d1132f87f0980f770215601b2653e26893
  | 6, 39 => 0x68b87a08679c1a5541a2b8917987448de516cd63c80f6c077028a62b4935e0f679057061ae78de2
  | 6, 40 => 0x26513444a5220b300413254881789e7b0e5654a10441b245eb7a8f74440a084005f91a7a41a02cac
  | 6, 41 => 0x264bf20c0f6a4a17bc2e061b1279ee24c7d220e52b81626c3109c1f31490084a056c337b47f3b924
  | 6, 42 => 0x2835508227d4cf05cbf7d02e7cc85008916a99329df203df14717e2c4114c49d7c0b82989b2fd2e
  | 6, 43 => 0x281a060967e9627e422424347e0d97ddbb3d1f63c8776409935c110289c088f4394273c8f424c0a
  | 6, 44 => 0x7fcc5165fe60d9f3309603c1b09c9e285fd77ca867057299fc0919b3300f2a1000f97e0600a665fb
  | 6, 45 => 0x2b93b5f011474120441b3a99669cf2029a63743302d3969094330626a5b606e0148da106811800f8
  | 6, 46 => 0x441a8202224c0f58207818cf6e205730813141b2bca609c0a02a0403c2680d018080a284ef2440a
  | 6, 47 => 0x4b91006c1b0689609e0e15cba834138320b0460a02e0906088068782981a56811358a907c8575932
  | 6, 48 => 0x66e113b8577685704c1a2d6104f41b2181133c1a3b8ba02906060fe755190685d15ca82440f2020f
  | 6, 49 => 0x2c6e258cd85cf00b84246cd0774a985800068594d1704980f03cf459a15508cc8501b84e12068a8
  | 6, 50 => 0x681a088c17f81834c1605c1126cee20c9c028994c59186d30868746a81a06d424b6198609102dba
  | 6, 51 => 0x68cf0846e400a145e2087c0f2cd900980f3d1c33086287826251573ca1d244d750065870f227021
  | 6, 52 => 0x9e28099ad210f52b80f89cf24ee26896240697e50ce27d4942ba2326cdc06c1a8887f03c0288480
  | 6, 53 => 0xe09305c0b2fccd244e5164932562a1654b285a65acbd2662947c162003425827220126601b02c18
  | 6, 54 => 0x24c0a3941126e2e068a07e86239559028fd2a22d28c18740623d01a81d421952618a2c8adf226418
  | 6, 55 => 0x28178d4761953e8800a5341a8d165044a85d85d2a2338ca318c0bb2b8970849e5989d2641a8bd9a
  | 6, 56 => 0x44a6194cc061160491b084c524e130540a06a3845d1f842370880f220bf2909c56dd54c4ce44236
  | 6, 57 => 0x1e156538d70cc995f80f05c968ed1c314f455a3a26c278e40f048b603c00058a11b01a2649b35c9e
  | 6, 58 => 0x2c00b3c81a165063c89644c11088f228c7d028e5900ab26499484188fcac265988fa3d1e8658f01a
  | 6, 59 => 0x34422700a06e45910968151a50971028572b8a890c119086802a410680a03dd6214fc044ae084b5
  | 6, 60 => 0x5f01856ca8394170fd2e264573c8a4480a10681209e478900a30c18029f526ce504cef7c64603d56
  | 6, 61 => 0x558942fa4a370c1028b134027400bf924629209c394b13588535077194211880a03c6209c3333d6f
  | 6, 62 => 0x304e61b822358a6284160552a7d0912ac0a254ba29c9747cae15dfd174422664b06cdf5589b15cc1
  | 6, 63 => 0x8c0342a24e068784900f0689e2c4dd0ba4d244c502a4c558ec39d1121539298a0259063c1555082e
  | 6, 64 => 0x4ed4c2a250338800f8d31b9f92a0a893c1a3942620161244f91641281dcc2406b068912201a39c1a
  | 6, 65 => 0x3cc73c80b6a48b1965494c1b948a12781a9442a54cd06a94b044164763426daa664112fc9906c1a
  | 6, 66 => 0x1f59c39c1503d7f2000f459a706e1006a1402e413c82206a0275656218c70847f6e0f1264f023655
  | 6, 67 => 0x22027089a996e5a2b4a60991c4fddd2a10926a590281a05906028c530405960658c09b3140f95d45
  | 6, 68 => 0x58da1d02109cfc02842265309780f3652203d2707d260689a2ae5d865216254e3d00a77db59714c
  | 6, 69 => 0x3b8184ba6140e1e3c0cc19660264f624c0f0447d09c9b0cccc06c0a204cc3e25f5707f088a14b4b0
  | 6, 70 => 0x53664015d859a63768182c48076e240285933857046627d5c24e0b86e0880281b3600f5f0a0220cc
  | 6, 71 => 0x2b89955df24fd665be683a16b8a42426524028b3471f399ce7395ac0280f998110689c0cc3304665
  | 6, 72 => 0x358121e94e5865809ce59acb402a5c2440106c65585721b8b1470ce028a14ba6a098861b82224669
  | 6, 73 => 0x1113c92302d855d8210680b8809426ce90ccf40a0bf250ef
  | 7, 0 => 0x264a0271aa4fe749ccf6048182b49b3be7259a719c0cc9ba6f9ba6d394ad24c12994999b0ad34c12
  | 7, 1 => 0x3d549fa7d264737726d0454206caa9eca19f27b06907244f29e89155279272789941a9de769d503
  | 7, 2 => 0x220339c4cca1e860cc915509c5509ca168426684a0e8221418a04c5a0507049aa2d2807fe7f06091
  | 7, 3 => 0x2ba8f9e491a394f3401a5008539e8da328b220e20281877812a29202466d1d1a9a111b2668906a88
  | 7, 4 => 0xa4a6ea18a6a44992d0b803e62048fc395611f47f9f673068742e27904833a4012048e5068120489c
  | 7, 5 => 0x24697a3286a586e2449c4428d045422b9cb06811a4295a52931fc12245060989b02dff9967098888
  | 7, 6 => 0x2b69d04a8a3d1ac2447c552706ba981e012a24a426491a701224499a6e9a2449502a999f0742ba98
  | 7, 7 => 0x214cc04499a149c508baa2812a54991f47427012a854267aa09cc333d0e57581241e9f2669e9881a
  | 7, 8 => 0x4961a41f83967f9968a9caa52727004a9b1b81a06899a781a0994b04aa4a8c229daa2a6ca43ca73
  | 7, 9 => 0xa5c8806a9ba627702aaba389c04891aaaa952ea804aa049289a9d2a5d465a40742666e3caa62f89c
  | 7, 10 => 0x2147450aaf988122727602e86ab81a2b68b41c886ba6dab68104aaca609c4d45752d666ba6f0689c
  | 7, 11 => 0xa9d4b482b59e4bf6a41b270a41e4913049c85cd31d080ad2799beb34c6b206cabac59e06ab0a2885
  | 7, 12 => 0x6aa29f81a04a6faac1136d3fae54b2668404ab834142340120ceb79d81a2192e2b4269f29e02eb6
  | 7, 13 => 0xa050755a893d0273c89909a980cd061fe8d4ed3534262264f46ba8008a909b68a2be799c26eaca98
  | 7, 14 => 0xaf8ab02ca4af68d068806ba811b9aea0a6e1d2bc41e783ca16046bb2847408542a609127aba05a76
  | 7, 15 => 0x3e265060991fc1a2213fa107f1d0b820e6f0489c419ae34287b02bf1c6819c4212654239c7441d23
  | 7, 16 => 0x7fcc79b90798a9ab18b8b167d0492e1d2c441a8eb0c89028e5220122b426b09902e81829ac10b940
  | 7, 17 => 0x9c6afb301a3c8222b4742b6cba4ecab2412a25107c87fa4107aa2c8b1c12441425509c52e8a9966e
  | 7, 18 => 0x8a8cb4161758ad3d10724d4b2649cb3ce59b4339fa6608899272ce99411640e50680bb3426a8099
  | 7, 19 => 0x6b821b543fa889c4401ab52b3244ccb4ed235ad17fec80f8a63942150910ac077a1012a74ae4ec1a
  | 7, 20 => 0x2fc6e24c912aa91a71079b8e527281266d9b6085264e52869d2728136e812b6c2b5c99b596104812
  | 7, 21 => 0x2b6dcb6ddc50ac3246203c07f2ea95266b43949c342da1d15d50942396b9aaab43967c264e506a70
  | 7, 22 => 0x1d0e52654b5087f049069c14206099270912b4623be8d2409e3ca869e41204a9e15c1255499a0520
  | 7, 23 => 0x1fc57a18186c49c27adfa626e028912151b41ca0b788159add244b4a28993b920a552e0fcad0481a
  | 7, 24 => 0xa24742e2e16b8993c80a9d92326676270ad06a732467e15e7f0291bb56b726474292e028412a60e2
  | 7, 25 => 0x3301a99485a3c122b87f306e40481a27099b8ee206a77a806e086c31f4d36b8ad55a78a3a9877190
  | 7, 26 => 0x55091271bba189ca08a652ee70681aa6094271200459ea5e8a1d09c1d2e6832e5265400581a04a76
  | 7, 27 => 0x244994801a26457a46d70c6c32589144107342e8048af1d272ab00aa6cefaceb49b418394fda9c91
  | 7, 28 => 0x9947d2641a6401abb01a50abcbaeea04812a6c9c2b5ff3d2b49ce7c2728a9ec1227ae99e542501ae
  | 7, 29 => 0xa701204a9b04683a6eee2b6eda9e6e9b421ad874508939d48904491342dc9c0d02581a2656167874
  | 7, 30 => 0x2b4cba1893ab09541aaf9e0999c1ae04af1a04aea2a81281b5bc154342979d02e2a94252d42bbc90
  | 7, 31 => 0x2b6f40481204af341e8b15ed92f6bea6c1a830211d27c069aebc812ab49c068850847f0441a15c91
  | 7, 32 => 0x2b48506a899d899048e5088a604af6272b44c4ee376f51d1105ceb439411585b53c89924491b55a9
  | 7, 33 => 0x48a8b25dabe90748166be477175209b81204556be27e342f706812ab1542647f2728f6409929093
  | 7, 34 => 0x286ab0489c06afbb5cd605c990699ead2f65527824eab0627602aa72662033874264b428012a4283
  | 7, 35 => 0x26491bf69b6ba9e1fefc2727952c3f05c1aa048847c12a78adad14b06a9ba6e622b45da1942a4156
  | 7, 36 => 0x481a0fed1068a150aa34b8e204691270ad9dda9c0486a247d26700068aba5266bfc1ab3298962fe
  | 7, 37 => 0x9b857a800bb0cb49f2ddc090604a982441a27896270ae272b9a12d91e83122298b843152e72b96b7
  | 7, 38 => 0x9c1ff0681a432ac6a9ac3c94ba5c1a1d29b3d30002ab936e7f778d0c0c1a3cb004ec992b54b1b874
  | 7, 39 => 0x68fc06942ac4ada288309e730fd06ba47f816206a510b70d3ac8999da8bb7a77270912454206831
  | 7, 40 => 0xb9891340d627290a41b524704062b5b08123be7e2fc1a0b89c9941aae41aad0331f66fb0812b6e65
  | 7, 41 => 0x6ab350923069ff04a8e3956102891a13065501a04b0539c12a88910c5425529b1d26fa109e2b412
  | 7, 42 => 0x996e4272900687798b07a980a4c480a6c85ae1101e273b689c214f6088999b665642d5419422a107
  | 7, 43 => 0x48a39d2d92200a273080441a551612709c2fa8a508912469d245619d55524682b887f06966bd923
  | 7, 44 => 0xab899641353ca70a614021491b20213e0119d47424554068f2280e5a101a244f2c2107a129b330ae
  | 7, 45 => 0x9b99e049fa586d12829ba5499a628c02885264910689cb8156a0e6f31c12c266f068740cd6204566
  | 7, 46 => 0x27074c394bb330d271ff52f0c24ca448161a7c916bb0b028a4ace70ac907a61079dc99c299e6b81a
  | 7, 47 => 0x6891c41d6c3c996b81a266706ba663c92b06add50a9ba046e068999b907a2899c0110a428f0c69e
  | 7, 48 => 0x26491292904a8fc72eaf251402989c6a94024ec9b82c9394b42b49c9bca8222c867adc9f41a3d031
  | 7, 49 => 0x395ae52c6e15c91264a41d10c02edb27270509102701a24d4252c1a6d54b0680b7fc12a166ea0eac
  | 7, 50 => 0x3c01a02e7e048e52642ec490732c919d8a00c4aa2ac119b8ce251de2b69ca1f119b8abb629e2201b
  | 7, 51 => 0xa6c1252ddcc50aa880dd552fb058c1b98ba55a70a0507aac12b68e5c4e8a480ad2467fa0e9b1fc0a
  | 7, 52 => 0xa4cc59daf7988c72aee29c27006b161fc1a0b9421d01a9fcf4085429d67604a8d358a19971505c3f
  | 7, 53 => 0xa16e8a2c9c77a763d14278c736baafb1e819bab62aca01d11f02e8a508e5a60915cd07ab879550db
  | 7, 54 => 0x508ee0481a508fc2b6bc394afa68120490739702264123c07450b1809a91a28a8216865cf171e8b8
  | 7, 55 => 0x9da77a1a14bad07ad27c28c9627a659ce767fc12ab099048e5b90a0c6499c00c1272a004ab3264d3
  | 7, 56 => 0x15ec8044212640b395ae2671a852ab028ce33012c29071f41b394a8a60f676aaa26c1a06a9f2fd42
  | 7, 57 => 0x61510a410c0481b41ca49c666bac912447702dffa90cca38f0265da6b81206a856b812bb8e524d54
  | 7, 58 => 0x3c01a1669b58486ad29b048990c49c2807f6b81204a7e9bc880690704891270749881a048171fe7f
  | 7, 59 => 0xa1961a1aed508749b49c5981806ae79e4991fc9904ad458811a428a1f6e7266712531ba3022264a1
  | 7, 60 => 0xaceb204a9502a792669b9c0c726412bc4b49f49ca6e810481a0480aa5cad3e31c9e41a1e924c6a77
  | 7, 61 => 0x9c6724801a2787f6a488a24992643306a8aadc912b6a109c91c2b1d1d2899ce254c4778807403ccb
  | 7, 62 => 0x3bc262649902e8a9cf1a044aa48cae0ce7e9dd7c5087d048112449c3749c06a26480832871e0299e
  | 7, 63 => 0xc1a8e086c950a8341d3b9f091298229b4889cd3547e6506cd0246f79f5909b681bea6d75a280ce58
  | 7, 64 => 0x6872265200495404a831fc122b5545085706b1f9e2799d8882b4994827b264809d49c04a6d1b942
  | 7, 65 => 0xb9c122eae1266730493f2ac85bed42aacad06c33c827306ca3a40f4ad287220f23669ca70eea601b
  | 7, 66 => 0xa0561a60c533af2c8a7b4ba906b01a99716272d69d8c77fdda06a709fce524e6fb66b70ba9fc8499
  | 7, 67 => 0x3d03ec289ca26c808474270e5a4e775090724ee5a6091a18330481226412a6cf43c89924499b0c85
  | 7, 68 => 0x365ac4329ba06852149c2447404af29d89c044f220698443233940b52d0705caf3315441e6e04a98
  | 7, 69 => 0x2731005c331d0a024c1220690502b229283ba6709bc7f442b31fe7767811508fc0c4860fc1a7fc12
  | 7, 70 => 0x1d099c92c20482635899084121fd42218c16789c9d8e50482652edb2707a2b68506a9e2814b5841a
  | 7, 71 => 0x7a8f0a1b2102ca8c38ad26698aa812272d050899342be9be659c01a048e59beaba909c9baaf8947f
  | 7, 72 => 0x69429ceeba405d9fc18049102710667aabc94991b80b6b8a052e752914b09a6d9883306081b42ac
  | 7, 73 => 0xc21ae222b4a609b3beda04a769f085c6a7e6b0e59969e2b4ab3314003ebe52efb36d5528244adf26
  | 7, 74 => 0xc86c024d075503350026c19073c87f6a5072ea73502b19baa2a7a7f9fa05a6ed90495dade702d142
  | 7, 75 => 0x6b2a0cc9c9dc1aca485ca29141ce5314122ac9e15cae388742670a6413534312a2727a1dae340db
  | 7, 76 => 0x252c3a5942266a858665a869847d561f68e1fd073c8122b69048d06a13021f47f04899088aead107
  | 7, 77 => 0xc42861d277ba686a6cef04a8208a8a0689152e654fe84291aa2729398906cad4250899048742d099
  | 7, 78 => 0xa0cf22647d678126d590831549ba9b9edae64298abcfdacee01f491b5a9426c222a32cbb6703c812
  | 7, 79 => 0x273254401a41e8ac52a9049ae9badd5840aa7a624ed4b27a70396e1a28f2068a4cb69b04a952e286
  | 7, 80 => 0x26524266654c69806812440a19bef69cc1ab549c9beaabdc1aa6d079dd61a2a83a62620ce80cb891
  | 7, 81 => 0x481420489c088bc9ce98376716b8a4a12b50ccc5068186b8854901a0492e02907a6676a50a6af8ad
  | 7, 82 => 0x264992926f04818b981a36c992701a264262fc0b552b4a249950090a58ab049102228324491ab14b
  | 7, 83 => 0x2e8126a68408b301d26f5588546e9ecbc1a2be6e9887f0628a1d2cea28859f6fbc286e04aa4a6e76
  | 7, 84 => 0x39e7615c74068ce2fe9b1e535284912154003e81a5f319e6c89b5402b4fc1d2b4ac00a264c126702
  | 7, 85 => 0x9bab404a8a05874270229b874a60ad508113752002aaca1a72246852808806a7ec01075840f41c91
  | 7, 86 => 0x449915cad06f3227074a6c2250a9da36a92b4995081a5093b9b0f4a55ae6b82604a7f77a9c9b81a
  | 7, 87 => 0x6140202b906a722709c2193f3e0e50481a9dc912b81a67899044129b8122ac9c502ed770ae7cac3
  | 7, 88 => 0x3d286c969848278a181a04907a7a819f0852454b34e28c481aa10991d290292d99ba9b9b4a60481a
  | 7, 89 => 0x1e671b0cdbbaa6d220212b491a70226b81106a629b71bb48992b5542727906a8026e6e266a7266af
  | 7, 90 => 0x35ac941e62a40bea6c12c70ad2b412af81acd0749c27752c91a81ae048996a566ccc7450a9b1fc7f
  | 7, 91 => 0x24c120281acd8a6cc0d0246259970e266e450812acb359f5aebbc93a30992649c09dd6394999cc77
  | 7, 92 => 0xabe6fa38cc9f2e7896a29bc999c30104a6f988ad3cb38cde8152d07a8690240121d0aba6e8aad056
  | 7, 93 => 0x3e266214a0280e73d81124412246735589c2728127291a49559b4e51fef804924a726555142a766c
  | 7, 94 => 0x24712282ab26478264f29e4802206e246c9048919b4d0550126ba90c701a04a651d1422a3393c8ba
  | 7, 95 => 0x41e9824c0b26d4006aa45027648316a193155284a28990494224f3a21418046729da71c6c12a60c1
  | 7, 96 => 0x52e7f994c7b9811beea79beb7358a0508ad34099a6f30264856a5b5ab2ab4aed8a285704a94a2811
  | 7, 97 => 0x2714b1fce2332ac0ba94044d36b8a42d3061deaa0694238961048999ba201fc12a66dd2841ac593b
  | 7, 98 => 0xa38a406c9b0441a04910bec1a068889ca89a6f3b1ba956ba94b75074ec946b80aa2a76304ad9de9e
  | 7, 99 => 0x681a394914429b1f66d340912d2a90fe6da9c12a6dff044992b49904a9e04ae7a74852654ba6156
  | 7, 100 => 0x1f4ad9e4fdc367fc854ba15429e71aa79ae4b9ff5514252c99a041aa928ea0c91a861f50091292c3
  | 7, 101 => 0x2649108554642d006a9b1d2a8332e6270a306857c426ead0990fcd0a54fd04a89a9891cf0d041940
  | 7, 102 => 0x9e491ab874a6cad0866d048ad41c7f04a8acf68f27a6ec9a8a47c7da28a8c86e2b94f0c3a6d2441a
  | 7, 103 => 0xfe9b0281ac957cabe84a281106b3e440212ace51d074244917fca0244e5b9f26a409c270a450924
  | 7, 104 => 0x259dea25909bddb049ae08b3f04a839d6e90ce9006826048123bab6028990692006a9c574791fd20
  | 7, 105 => 0x1d1072707da9c3f2441276a892b41aa00af2729fa6ce5c4a6e2449c41cb81fdd859990430189981a
  | 7, 106 => 0xa4099396eb06899ae4a0a16e4d0091acc7fac859a288806812044f227074244e5acea26b8ce0281a
  | 7, 107 => 0x1d1ae06e87c09541e01a282982649104af205e7f41e629d4992d01a998749c80b394cb440889fad7
  | 7, 108 => 0x3762026701218313f2662654008ab406c99048f638ab4069610590704aa43bccc9bec90601224c91
  | 7, 109 => 0x20290b246e4b89c2647d330919bb141ea860460cd04990cc1a159ff246d6bc49106a6e0881a52e7f
  | 7, 110 => 0x244932701aa189306a99244995859e220f806899b76c9c5b42abcf40281a2729b0b907b84e51c0a0
  | 7, 111 => 0xa6d241dc9c9c0a006c12d0c838801a3f542a2812342861fca02d14b502d23405d2b812270b42709c
  | 7, 112 => 0x9cc9e6a6fb41812b50add1012c68a09bab49fab99bc9ca64912709c0b818086d15749131dae33a62
  | 7, 113 => 0x281ac500b1f4d00840aaaf45028122701a396969c1202849106818b52d726ea79d689a299e3ca8a
  | 7, 114 => 0x2446ec23482af472b4d09e28aa428a09c4002812a3c12279b52b49cab2aaa24f4084859cae6d1b06
  | 7, 115 => 0x2d01a39caea12cc4187a03cad640f26b8886ba9e430e572d239b49cad2b0d249c2a29a9c1209bccc
  | 7, 116 => 0x44289270abaa41204afbd2a8b2b82ebd9de222701d0a6b90a30491bad07d282de39c1a9d920068ad
  | 7, 117 => 0xb81901f433a29402a28a06b010681a2709c2447d0489ca24743970a2669b9d83ea6c991e0939f173
  | 7, 118 => 0xa6d552726e02e832668124c7da780b068852eab9a6c99291073267604812b8b0ba9c12264e206a7e
  | 7, 119 => 0x270c70b81aafa8b9bb0050a7772e70a3c919b8889bab4ccc12088912fc2e264dba5ed2a10ce49542
  | 7, 120 => 0xaf0d031411ac5ff6b8863f491a7684824ad244a84d4a0aa09c09eac0fab304a9b26684273149fdae
  | 7, 121 => 0x2649975a6e1f701b9c0f41c74048d04301a2ae86
  | 8, 0 => 0xb2330d34122674ed3412a6142265ae244adcc2ea5081206812508749c812a2a891d34cd2c1ab9d42
  | 8, 1 => 0x2729bd4b51bbd421d142ce330d3750ce283264adbec1abef4fd2d422668c9d907ba87f06812a2a84
  | 8, 2 => 0x9c942bbc1aa6f539d412d4ce5a2412d434fce30aba942a42fbce012a1a75a33509d412bee9506b53
  | 8, 3 => 0x9d542a3270a2b55beee7d2c9c0494204b30396abd514204ae7246e727012baafbd46759d41250aef
  | 8, 4 => 0xc676d3d42baa89069aebbf53bbf38d574c24474bbf4ed4e701d350266ea264742468a50812266e7
  | 8, 5 => 0x50942bee9b267506b8121d012c2aa7d2e8c9c3541d0e5a06621d35450a8a1d074d5b3041c91bee83
  | 8, 6 => 0xbaaa7bec7427091048ad9c2eabbf4ebeeefd381aa4142ae499baaea0481a395425081ad2f5350b56
  | 8, 7 => 0xcc0741d074ce01ad3275a2a98bec1abbf4e266ea9c27506aefd3812a134dcc27504aea5081a04b38
  | 8, 8 => 0xd4c1a2669bd4b54bbf50bbeacd50742b49cd441ab9eefa3295d4daebaa75d535450b50d3d421d275
  | 8, 9 => 0x481a1d2fb9d685a047404874509423941ad3b381d2753949c264910c6fbbeeead36ab26474246e7
  | 8, 10 => 0xbee86d4751d42efbbc9906a8c1d34fd374fa0662b9e816bb4d41c9141efbd547fd341ad36abd3ce5
  | 8, 11 => 0xae6750683150b56d46ef9d6720489126751396e7bbc9950a89d3f57a3012ce091d3c12396981d142
  | 8, 12 => 0x41c912b6ea9d70ab9e8a270999d69bd4b5206aefd381ad58e550831244ad0c675baa839d4121d074
  | 8, 13 => 0x396abbbf5450b55988e5ce07441c9cd56fb3974b1d2819894250ac8bbf4e50874a6e8524755d5412
  | 8, 14 => 0x50874a0676b9f4ca06efd3942ba874d5a75d5ab904aead535526738d2c12a9c12bee709c3309d6ac
  | 8, 15 => 0xa334fba81ad2c99049421d142d4f30a13546bb5050a832674dba8adb9e8c50b5626684d5b3039685
  | 8, 16 => 0x2674f50812d3efb24753a2a951d14204942d5eefd3b5004b51a6f3050aef2475550aacbab0aa134d
  | 8, 17 => 0xd3474bec9c04a989c07406a75a9c1a24685a57556b8e5d4491a0474bbc12264911d01a1d012ce074
  | 8, 18 => 0xa43512b69bd4aefbbf4e04b38508913974f2b6ea2641ad4351d3012b23556b8991d27506b540481a
  | 8, 19 => 0xd5b51bee9504942246abd535650b4bd3675b9c741d0e52441abbf4e50a840c757ba942d575650812
  | 8, 20 => 0x4891068991d07fba899ce3571d09c245421d074bec7fd4499bbec850b56ae754d3b551d34fab34b
  | 8, 21 => 0x9c3500687424542d5a8198891ce0e550a8cd4e9ba0f4d41efb2727506b309d753048315081206942
  | 8, 22 => 0xc6e79da86d3f4bd46c82654204b4b50b51a6eef04874c281ad3f4d1d355d2f53d2c9141ee79d683
  | 8, 23 => 0xa9c1250aea9c099cc2fb04b302b7561d29004b5639754baa709d74dbaa7204b51a26ef06afb6bab9
  | 8, 24 => 0x6b55d4c9cd4e8c3949150874d401ad433041f30cc09150942d3355a328a1d28cbeeea1d275a6074
  | 8, 25 => 0xa12750c6fba6f4dbee98ba9421d01a26542d4cad508999c353cc3502641206874d40e550942ab28c
  | 8, 26 => 0x2669550b4bd5aea508adbee729d676bec911d290272eaa16ef0c74ed3942d5a811d0741d30a04b4e
  | 8, 27 => 0x1d28c2668a0481a1d1429d7571d142272a704b4b04b38a26ea41f54bec1a2641a6baefd3874a6f52
  | 8, 28 => 0x24754aae86
  | 9, 0 => 0xe5508e5394e51d0e5508e51d142394e5394e51d0e5395423954239474
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 8 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 9 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 10 => checkCutEntry dom_58 roots_58 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 130 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 130 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 880 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))))))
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
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1248 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1256 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 302 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 302 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (1229764157510713292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128404__k11_aux

theorem PEqualNP.Outside.V_meta_128404__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764157510713292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764157510713292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128404__k11_aux.upper, PEqualNP.Outside.V_meta_128404__k11_aux.lower⟩
