import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95431__k11_aux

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
def goal_31 : Nat := 0x575f777f575f777f575f777f575f777f575f777f575f777f575f777f575f777f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x373f373f777f777f373f373f777f777f373f373f777f777f373f373f777f777f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1f1f3f3f5f5f7f7f1f1f3f3f5f5f7f7f1f1f3f3f5f5f7f7f1f1f3f3f5f5f7f7f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x151f373f575f777f151f373f575f777f151f373f575f777f151f373f575f777f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x555f777f555f777f575f777f575f777f555f777f555f777f575f777f575f777f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x151f373f555f777f151f373f575f777f151f373f555f777f151f373f575f777f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [7, 11, 7, 21, 7, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31]
def r2sG : List Nat := [3, 3, 5, 5, 6, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd08f93e2d6f9dadaf7fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c639ca5a5319daf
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_55 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (21, 5), (7, 6), (38, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (46, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (54, 22), (27, 25), (29, 25), (57, 25), (27, 26), (29, 28), (31, 30), (62, 30), (38, 34), (39, 35), (43, 35), (38, 36), (39, 37), (53, 37), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (47, 45), (61, 45), (53, 49), (57, 49), (54, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 11, 7, 21, 7, 38, 11, 11, 15, 29, 15, 46, 21, 23, 27, 21, 23, 54, 27, 29, 57, 27, 29, 31, 62, 38, 39, 43, 38, 39, 53, 43, 57, 43, 46, 46, 47, 61, 53, 57, 54, 55, 59, 53, 54, 57, 59, 62, 61, 62]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 13, 13, 14, 14, 17, 19, 19, 20, 22, 22, 25, 25, 25, 26, 28, 30, 30, 34, 35, 35, 36, 37, 37, 41, 41, 42, 42, 44, 45, 45, 49, 49, 50, 51, 51, 52, 52, 56, 58, 58, 60, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 16
  | 6 => 47
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x20aa8238
  | 5, 0 => 0xd780a295d30bffc2aa44cd58a408e8dd8e2c264789d46d5b6861c7ec5cc999ca53cac931421a49b52e1bcdde23396bd01b35e73c120326cd08ea9412015da88e
  | 6, 0 => 0xddfc13c3c2d474bfc060a091bc896e54bc282286bbc01f92b749d50aaca10b94914b1dc68c0b847c84fccbd179200ff0701786986d5d4dc16c15eb1f6861c7ec60c081b75b5871ae53fedf874c42c72c4378f070419ad8b2410be4d83e51fe3b3cc117773bcc4b8e36df2b5134bd92e332b9d019326a887e2ba848fd2ac299d12668afb323a42b1a21f40ce01ec41a3a1e586d1a1ae55435174feef71579d6e90eccb7400e6b1e3e0a42f4950737ed1e06e4120e0670b57b03343bea
  | 7, 0 => 0xf92dd199ee12c54dc02871debc896e54b749d50ab40748eeb03b1c5fa42346308f8b65ae69904ec95df820a75d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa008800aa008800ff00ff00ff00ff00aaaa8888aaaa88880f0f0f0f0f0f0f0fffffffff00000000f0f0f0f0f0f0f0f0ccccccccccccccccaaa08880aaa08880
  | 0, 1 => 0x5555777755557777ffff0000ffff0000faf0faf0faf0faf0a0a0a0a0a0a0a0a0ffffcccc0000000000ff00ff00ff00ff00000000ffffffffff00cc00ff00cc00
  | 0, 2 => 0xffff0000ffffffffccccffffccccfff0ccc0fff0ccc0f0f0c0c0f0f0c0c0aaaaaaaaaaaaaaaaccc0ccc0ccc0ccc0aaaa0000aaaa0000aaa0aaa0aaa0aaa0
  | 0, 3 => 0xeeeeeeeeeeeeeeee8888888888888888aa00aa00aa00aa0033333333333333330000333300003333ffffffff88888888ffff5555ffff5555fff0fff0fff0fff0
  | 0, 4 => 0xffa0ffa0ffa0ffa000aa00aa00aa00aac8c8c8c8c8c8c8c83333000033330000ffc0ffc0ffc0ffc0ff55ff55ff55ff555555555555555555f0f0f0f0a0a0a0a0
  | 0, 5 => 0xffffffffff00ff00ffffff00ffffff00fafafafafafafafaffffffffccccccccffffffffaaaaaaaaffffaaaaffffaaaafcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0
  | 0, 6 => 0xfffff0f0fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xd6081414338140452c65014d4354205350c85014d4338249050ce081414308145050c60813d4338d04c52c6081154308114a5182045254320204550c20451d431811445
  | 6, 0, 0 => 0xce8c205360d61824dc60ce18205060ce19370460ce88206160ce1a005360c605311760ce08174c60ce09375c60ce1827de60c205375760ce6024dc60c60814db668e18205360d918205360d80814d76
  | 6, 0, 1 => 0x338205050ce05310a60ce34205360d6202053638205374960ce0814d060c609372463980814c960ce18206160c2053297638609370960d60814dd61820535c960c608146160ce05374460d66020536
  | 6, 0, 2 => 0xce602493638608184960ce1a9a1360ce60205360c205345d60ce9c205360ce1824dc60ce0814e660ce60206160ce18285c60c608185760ce194053658b18205360ce18295360d61820456
  | 7, 0, 0 => 0x338609371af0ce18205370031820535d83b8e18205370ce1ad0814dc00ce182053600318205345ac0ce18205370ce1820684dc33860814de70d63860814dc00ce18206160ce18205311eb0ce18205370ea3860814dc33860814e17
  | 7, 0, 1 => 0xce1a90814dc03860814c960f03860814dc00ce6020536
  | 8, 0, 0 => 0xce1820536
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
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
  | 0, 0 => 0x592ce23f11f0be4bf89fc4fc25bbcfb3f7df7c6483883440c2ffffffc4820839b7c77cbbf3db5c7afe9db7dd6ef3ecfdf7df
  | 0, 1 => 0xa44304c082083ffe141fff208ffffffffffffd0a7064c9b71dffffffc4820801b407603b03d0000003b7df7fe4bf89fc4fc2
  | 0, 2 => 0x7af80037dffffffffffffffffffffffffff9b7c77cbbf3d5bbcfb3f7df7ed71ebfa76df75bb8503f7c8216ef3ecfdf7df
  | 0, 3 => 0xffffffffffffc4612aca565d7592ce23f11f0928e1405892080000000000003ffffffb76df7fffb54fffe8a3ffffffffffff
  | 0, 4 => 0xfbbffb7f7ff7c0a406401b01db5c7afe9db7dd28e140589208fdefefffdbfdff5bf9bfe4fe2a44304c0820839b7c77cbbf3d
  | 0, 5 => 0xffffffff93f8bffffc9ffffcafffffffffffffffffffb76df7ffffffffffffffff3edfff7dff7dfbffbffffe931c37832d35
  | 0, 6 => 0x3fffd77ffff3d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x700003e03f81fc0fc001b003071c00ce7c78e3c70c3ffffff8000003183871c38f3c31c183e8db2cc0000001c0000
  | 0, 1 => 0xfe4ffcf8e3ff3ffc001fff000c60e7c77e3df000306000030cfff18380000001fc07e03f03f0000007ffffffe00601fc0c80
  | 0, 2 => 0xfff8003fffffc60ffffcb3fe01807fe32c3180001c38c3001bc7b071cd3cc00601a30cb001b000071c0000031e01c034c
  | 0, 3 => 0x31fdfbefdfffc06000c006003000c600700d0338f9f05c934c000e7c0000d33fffffe006003fff384ffff2c3f83ff1ff8ffc
  | 0, 4 => 0xf80ff87f03f3006c06c00700f01800360db0cf38c0005c9000f80fe07fc3fc3f93f93ff8ff0fe4384f8e32c318387000030c
  | 0, 5 => 0xffffffff03f03ffff81ffffc0c7be7f77ffdffffffffa36cb3ffffff871cd3ffff1edfff34ff7cf9ff8fbefc000001830c30
  | 0, 6 => 0x3fff871ffff3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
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
  | 6 => 23
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xee12c54de6527f1cb0b62913b03b1c5facd99b96902d5b0c69904ec95df820a75d3edab75391b86c43a4ce573d7b1e3a3a36cad530b17a1b2ad82ba320c3fe2c2039fdd71f601c511cbb6efa178028051658ec56098a3f7e00f8abef
  | 7, 0 => 0xc68acfd0a0e187958ff96af68302b3d64e31041e46d957711957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x14a4a4a20891
  | 7, 0 => 0x6162
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff0000000000000000, 25, 89)] (by decide +kernel) (by decide +kernel) low_31

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (21, 5), (7, 6), (38, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (46, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (54, 22), (27, 25), (29, 25), (57, 25), (89, 25), (27, 26), (29, 28), (31, 30), (62, 30), (38, 34), (39, 35), (43, 35), (38, 36), (39, 37), (53, 37), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (47, 45), (61, 45), (53, 49), (57, 49), (54, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (102, 70), (75, 73), (89, 73), (75, 74), (79, 77), (93, 77), (79, 78), (110, 78), (85, 81), (89, 81), (87, 83), (91, 83), (85, 84), (87, 86), (118, 86), (89, 88), (91, 90), (93, 92), (95, 94), (126, 94), (102, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (107, 105), (121, 105), (107, 106), (110, 106), (110, 108), (111, 109), (125, 109), (117, 113), (121, 113), (118, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (123, 122), (126, 122), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 11, 7, 21, 7, 38, 11, 11, 15, 29, 15, 46, 21, 23, 27, 21, 23, 54, 27, 29, 57, 89, 27, 29, 31, 62, 38, 39, 43, 38, 39, 53, 43, 57, 43, 46, 46, 47, 61, 53, 57, 54, 55, 59, 53, 54, 57, 59, 62, 61, 62, 71, 75, 71, 85, 71, 102, 75, 89, 75, 79, 93, 79, 110, 85, 89, 87, 91, 85, 87, 118, 89, 91, 93, 95, 126, 102, 103, 107, 102, 103, 117, 107, 121, 107, 110, 110, 111, 125, 117, 121, 118, 119, 123, 117, 118, 121, 123, 126, 125, 126]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 13, 13, 14, 14, 17, 19, 19, 20, 22, 22, 25, 25, 25, 25, 26, 28, 30, 30, 34, 35, 35, 36, 37, 37, 41, 41, 42, 42, 44, 45, 45, 49, 49, 50, 51, 51, 52, 52, 56, 58, 58, 60, 60, 67, 67, 69, 69, 70, 70, 73, 73, 74, 77, 77, 78, 78, 81, 81, 83, 83, 84, 86, 86, 88, 90, 92, 94, 94, 98, 99, 99, 100, 101, 101, 105, 105, 106, 106, 108, 109, 109, 113, 113, 114, 115, 115, 116, 116, 120, 122, 122, 124, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 6
  | 5 => 72
  | 6 => 453
  | 7 => 1181
  | 8 => 497
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe2ac053cb1eacd266a5f79d6585736813bc818791e0463b9
  | 5, 0 => 0xb185ee28ac89d84bab90de9ea8d8da70a7c159a89f38ec3999dda85c95d0e3c28e8388538c9c249c87bd192d8565501e80c93fd97d42149c7cc21e257818f95d77c00c136baa86d06734648566fba6af6404e3e56018e1bf5fcab15a5b4a20d75ab1d76f5717cd29509bdb4d497da17b4410a83c41b8f00141411cb13da05d7237da84dc376931f73635edbf3046250d2bb544f12b3edb0b2a2455ee294c53e926d6db87253a405f22f16eee22628b3620d645901fffda7a1d385f2c1ce52b0d1cbc4fde1cb7da951bd6ff401869a54917c308451475ba5f1411512f1381ba8913287fb51209f88311f1f83e0ccfb96908f8115a08551cce0806d52d04b80d6e
  | 5, 1 => 0xe04b9b22d78fb747d440f6d3cdba78edcd001fcac5b3c1aaba0d40b3b4d75c95
  | 6, 0 => 0x14e5ae8414e1bd5e14205fb814098d9d135d1d5c1292436b125a37b5121548ae1162a49011407fae1059ed920ffbd2830f6d7cdf0f35a93e0eb3140a0e4719da0de4f5e50cf4b36e0c04c1040beebe480afa72a80aedb7ca0a72f22f09cfcb9a09b53cae098011ea09409ae608fa044808ba475b088e0a18087c78ca085d7651073ba3ac070fea46070e45a106a6a7bf06a39acd06893ab10644ab7b061f6c8105d10d07057374c705515c06053f545304d3c4ee048817370465390903eb20ac03cd6f82038406160301379902f3ec6002ebd78e02b7a3a4028eacf7028825d0023cd604021db324020389920195da38016c2acd011ced0e010371d80022ebe5
  | 6, 1 => 0x268a43a2265a756625a0b574259c6c1e253ad41d2420e7d6240c3ef223f3b88123f0de3123ac2a012277dee922139fe521eee72f21bd8d8f21bcacb821a8d51f2148085420d8900220cf254d20958013202c3d8c202beddd1fec73cb1f47801c1ea5aa041e482fb61e2cb1091e2aa2761da0b2ca1d2cc11b1ccea7e41c6a42df1c53c4e81c4e25bd1c30eb921c2810b51b21bf131b0e34591aa0ccd91a94e8b61a6599391a363c5b1a1d612b196e3541194e554c192dd62a18f7977018f6bfb218df418b18b90d3c187192b4182da1031812574717f6bf5a17e959611783ee57177a75af16f6ca611669c3b9159efa11158d6ca8155524971551a75115504e5e
  | 6, 2 => 0x3c1c7bb63c0ac02a3b756ab538ee9018386d48ff3839734e3805ff0937da84dc37b246d6371552a4370fa92136aba347369b4e263697e28c35e048563594c60634e6222034cf9f0a34a5732a34a5123b3353516232ad844d321ecbb7321dbce231fd015e31f7288131e5ad9731a4d654314d63f9312eea153102b6b730d6b87e30d05c9f30b8edec302738942ff4a6c02f9c81402f8f5b072f487db72edaba642e945fd32e091a2e2d8bf7a42d16878c2d0efce72c6c06d52c3800312c07adec2c0753bf2be545092bc3e6bc2ba2eca82ae4059f2a705cdb29bb1acf29acc84329abc69f29a8bd5e2959cf2d29008b7e28d4043a28848e3b286b248d282f0007
  | 6, 3 => 0x503139144fd022e54fa73a9d4ec282424eb33de44dc700894d4a05cc4cefd6ff4c2fa9ce4c16d2d44a70327f4a6188c84a219f0049e7d12849ce20d6495f478448e5b18d476cb69946f6811a46ecbcab464efec4461c2cac45b4bad9453b97994537c01c4521f679450a6d8b4509a09445031b1044f5678a44ed612644a57ad8448cab46443bdf2844383fac442ec16643f8ee7643c0615443a637c24377f796431f1700430a07da43020bcc42e0ad7f4295b6534200b74c41d58b784179bb0940da410640c5842140631cea404769bd3f9f533b3e7f2fea3e2658c13d6d9c853d50f8183d3ae3563d258f2a3d02fbc63cde05003c73006c3c67336b3c64b309
  | 6, 4 => 0x6ec890856eaadf856e95811f6e64706f6dffea816df9bb076dc4a1386c74983e6c730d4f6c5ddca56c0d0aa26b35c7b669ed1aa969c09bd46846c3da667e1514661266ca65fa37cb651fc0cd64e3adbf6354aa256353b6a362a8354861fb67ed61ca427f60c79ec6609ad6be5f93c5ed5f76d8185f5771ad5ecaef935ec509a05e0fbf2e5e0cd01e5dc8a26f5d1d2b1c5cce3e0d5c67f9ff5be667b05b4fe1815a2cfa5859d8192d59b2507a598387b0597c87bd591270ca5828b1a557db5cd357589bcd56f6673d56284ec155a0ad705596d1bf5471dc03539d9d2752ca793f51aac39551615228515ab1c95149d06c510d5af450f7fb0050bc5e8d5051b755
  | 6, 5 => 0x99f41371989ef74798792c4a978bfe639728fbb796e90595952d99bf94e6a6079490b74492a9a9f091cbf07191a0f6bf907e80cf8fa3d4998ed7a7828e621dd28c12e0af8b91ae9f8a2998908a1c07df8a11bc8389e608f9891e849f890afbd688e4d6ab882b3dfe88055054861e2a9b85fdbd3f853eb281845b6a338399304a8329b85682fea82782ccdecd813171368128f84d810e542a8044ad7d7fdee8697e0585b37c49245f7bef515c7a23da4d78de4e4f788fd01c77c513067698138b760c703a7579cd40739b9ff572840a6e725ada0271c80fe87144a2c770df03c970523cb070007c6e6fdc776b6fb909786fa86a996fa62a6b6fa09ae76f79f4a7
  | 6, 6 => 0xea48b051e763dbb8e704dad0e5f2a8d8e48d91fce4537487e449a04be27271d8e069f990deb515a2de9a64c5d9f50d78d43bfdb6d3b27667d204f1edcfd509bace807f90ce54ac37ce18a866cd001fcacb74bdb9ca3f4417c5411bf4c3697454c2d6af7fc28e44c3c168adb6c0ded7edbe31f148bba5d299ba9311f3ba2a09bdba1dc3aab9dc2eb8b942497db8b842f7b7240e7ab4f254e2b4130b6db2d91fe5b2b15729b1cddac7adf4fb33acc62bcbab481eeeaa249702a9a54f8fa8a1c453a8221cdaa75220c7a6d2960aa623706aa5ec256aa3cbbf92a1fd25a2a1e3eb39a1c01681a16c5b77a11986489ee27a7f9dd6a9ee9dca36a09b082b189a97992d
  | 6, 7 => 0xfc94c03ef89377d6ec8ef169ec64c0ebeb94b449
  | 7, 0 => 0x800c97f07f6e68107f108e407eebf5407c02bfd0796f16d07531a490732605c06d3db8506702c4b0657949e060a6a3f0607700706058d050602efa505dfd8d605b3046d05adbcb605a4cc0905808838055fdf550559d884052f63ab04fe885e04d91a4104c4662904b79d160484cc9b046afc860418f83d0411d98304107b1404106249040002e003f1578503804ce3033088f4031902ed03188c6902e1e2c502dd727602a8b174023c0b1401bea72b01a5ffd701a4701e01a2f6fe01a196cd01a10fec0197fbf40177420701507c2501255ebf0121807b00f43dfe00ddacaa00a81dce00a7915b007b5c68006d33ce0065946b006590fa001cbbe800166312
  | 7, 1 => 0xf41c54a0f386bd50f0ee0ba0f0441c00f0196f50ef1e44f0eee0ab80edc40770ed365380eb93ba60e99d5ab0e8866b00e7e82610e779e8b0e6da0f60e4b32f40e150fb00df9f58d0dbd9d4b0dba4b770d93936a0d5bd43e0d1bc7330d0946940cf446a20ced001d0ccebde90ccc35900ccb350e0ca42c5e0c7135af0c2bd6c40bda75390b98b7d50b81e4470b7620ce0b6124c50b5a9d9e0b541c400b14f6d90b0f4dd20af9a9fa0af435d70ae0600e0ada0c450ad840d80ac88ad90aa9374f0a43a2c80a35e04f0a240c48099233ce097f320209744d75093e883809380fd40932ec6308ec05ad08c457f108c240fe08a4e28f0875066f0863fbfc082dc8af
  | 7, 2 => 0x1752f6dd174e2d18171c5308171991a816e68eae16c187c3166af424166030cc164c7bca15d0527e15c94d7515c72b3c1590fb76156569ca154e119615322f4f152fb4ee15138aff14e124ba14dce85614d0330b14857c8a147b83d4147650d014528ecc143be736142b739814298876140e2ab213a9910b135c295e134c716e134569fd1315221413045ca712c0440d12ac65d012a243681287b47c127a8f3b1257fa3612542bc4125300e012373fbc122c76681228625411e6f51911a581a2118cbf29115000b51145b3e5113d029c1129c2641129b4bb1101f55910b6cf4c10b570dd10a6c78c10a2e60d1097216f1014f6eb0fa059af0f8e5a3f0f49b415
  | 7, 3 => 0x1fec73cb1fe8ef321fe298bf1fc12f9d1fa2caad1e9ac82f1e99ebb21e6e40961e482fb61e186e901e129e6f1da6eb221d9e8e0a1d59316e1d25394c1cf3abc81cbc460c1cbb52841c70f6401c5fdd8f1c5b8e121c463f541c1b4f211c0afee41bf5e1041be6bb131be51b771bd7173a1b82ae311b7574581b02b2151afb31971acee2f11aa6cdb81aa030a61a6599391a5c3ef51a5325ff1a48036e1a2f70fa19e7bc9119ae9e4319a372361990eb47193520121911154b190ee44f19011df918f7977018f7261518d0c2cd18cfe43318c6294d18ba358318a230931863a8fb182bcf8318078bb21801f32918017b2e17de049917c4581e17992ba01767f21f
  | 7, 4 => 0x29689b072945291728ff60d628fe65ab28e7344628a985ec287b3a162832d20827fb34e227c02e21277cf210275bc6d72728d3aa26fd1a4426bde4b62693d7bd26766aaf2673578e2631db7926046e4025de118e25bedfaf25b60b14258bd4d2254d36b0252bac0a25209d8b251e8f762503636024fa888324d206b72431c40d23f4142323e0ac27238a0ac2237cdf752373e6c5233c6da622f4070f22ee67972290c111227deb88227d3eb22279f7902277c83322776461227713f92248d61a2240ad0f222c149521d4aab721a8d51f2192358f218b850a216a9568215b7f6720ed1b2620d2366e20d0696120858d8a205fdd7a205b4efb20088fc11ff83c97
  | 7, 5 => 0x321b92e731efbfad31cb1f3231c6aa7e318650c43159e5053157b04a3156995f310177d530e893b330b3d2e530a7b316309849103096061d3056d59930166e862fee56932fc963242fb959702f7374ba2f6e15832f2ced342ebc2b892e9b89c62e93880f2e6ee3ec2e6248822d7b5f222d772c372cdeb6c02cc663a72cc42d5f2cc355ff2cbcab8f2c8a7ba42c7ea1cf2c6d3d172c6d3bcb2c6cc4b42c4ef6122c18ab382becf9ce2bd6c2f32bb7946e2b9ea0882b8f25252b603d862b4d2cc72b3f02d92ad468722ac2e7ca2a9d14172a994cca2a95d5372a90055d2a6042412a55399d2a4e6ff52a4c4b222a23a6d429fc97fd2998a191297ecb20296f9c0b
  | 7, 6 => 0x3a542d033a41026039eb70bf39e8328439b23158398c0966395d73d239529d45390fc926390aed1838f53e6838e7f62038950147386c039138548d83383d0e8e381af5853812d84c38095fd837f2229037b3fc773779afd6373c43c53720881d3715035a36e9b4de369312473675ac15365e6f72364e2cd83648cb9a360c183d35fed05135fa780335dc32e035b2263135a6f5cd358c2a0f356f47ae354254953514407d34f17e8634dc223f3499b9753499246d347febe2347c9b2f3475647634223dc53416970033a2557d339d2cfd331dd4443319ae6432ee31cb32d18c0132a63d72329b7dc1328181fc327f4011327e204332699c3932677f4d32483317
  | 7, 7 => 0x446036eb4431718943e0e87f43c547dc438de5084384788b435b2a1342e7f93242d3f7df42c406de426320434211d02241fde52d41d58b7841c107e641736a694141199a4131d7c8412f3f7f4128b858410199fd40fe227940dd688c40c821be40bfb1b8408e95a24043898640383abf4033457c4009abcd3fe220ef3fd08c5a3fcf42193f890dee3f0ca2f23ef440913eed28e03eb2c0243eab433c3e71e6113e37de0c3e19e1073dc5e4f53db2c7903da1925e3d6d90453d3ed6b23d2edc593cdba6723c5979803c1fa50b3c1c7bb63c1464d73c0adfaf3bf207ad3bd335423bd1da953b7af2253b2b372c3afd72ea3ae58e0c3acf792c3acd503f3abc3754
  | 7, 8 => 0x4dc4d5984d7b36354d25fd534cfab1f64cf516034cc2b5524cc298d04cbe08404cafc42b4c574a4d4c50723b4c4a6f644c31219a4c134e3b4bf18ece4bed2fe94be247ec4bdc7fa84ba1a81c4b99365a4b96cca04b9545f64b91fd494b7c15dd4b698c904b5089d24b2aacde4b13d9c64ae7bf164a9e4dc54a9b4b264a9105ab4a3074094a00b350499c06d44934e3b248de354248a31787481e3e9847f67d0e47c017e047788200470d96614698084d46976279468d284d468651414654c25f4649b3f746401453462eb54245b4bad945a39e63458baaaf4545ff5b4537c01c45372ad744d2e88c44bfff0944bafc8644b7ce1544a2226944904b14448e0804
  | 7, 9 => 0x57d99d4457cf4b6257acf5a35795859a5767ccd857500c3f5725e4935719d89556a9f6ab5698d345567f98a6564a9f79560b7c0555cf86e755c6575155a0e9345551505d5532aa7a54b63726548979ee544689e954357bce54255337541d77c953fa6de353e1aa5953ab7bbc53889d775386cb655346b53252eae2e9529d0229527ec8e7524be8e45200ea5c51ec3fef51ea315c51cb327951b4b41951991d105194edea517b616c516f604e5135259f5105728151052cb450d7ac8050cef81b50aea6fa50abda6a5092c9a15085de48506a8aee5014689250145d9c4fa73e7e4f5032164f4815b24f475a144f214f3f4e6690584df26bfa4ddfe2b14dc7df58
  | 7, 10 => 0x637b095963794d07635eaffa635c1026634eaca4633afe7f632d56986310e58462f0314762b071ce62548e1c61a56128614df1f16118717160ad96c66068c858605e201760504ce8603bb373602d9340601a647d6006c3d55ff78f175febaafb5f317d6a5f22052f5e8fdea55e8efd5e5e6c7f605e2b480b5e1dd2775d6ec2905d2306715d19a6835cce3e0d5c8767fb5c604bd35c226c915bf3cfaa5b8326a55b672ffa5b3f6eb25b3d3dbf5b28fba05ae8d4b65aa9b1995a2d29975a12e7be5a0761a25a06572b59ff99ab59eaab6659b50b98594ebbc4593f69f9589dbf2d589b46975896bb39586e969a5867447e585a78fd5859a8665855fe6a583bc269
  | 7, 11 => 0x703ee753703af843702cd2847003a5c37001187e70007c6e6fd5d9066fbccec66f6cd7e26f03e9176ef381cd6ecf4b7c6eccaf996e35892f6e295eb96e1597c36df643806d1029866ce4cf136cb4568c6c74983e6c2c8a2c6c210f466bfcd44d6be95e2c6bcd062e6b91184a6b8b92b76a7920b469982383695a900f69507cea6930fa256884e64b686eb7e9684d5acb6829e97b67dc0ae867daed8f6785f0ee67607f7d67475bac673f4c2866515dcc6620b1fc660d1cb5660b6b3d65dc913465a1aa9e6546fc196504efe464fb07ee64e7d4c564e4a61b64ba5b5864a24fce647e4f74647e0c12643cfea66422594f63e67dd563bac07e63afc1f6638c302e
  | 7, 12 => 0x7d49cbba7d0a8db37cfa965e7cc6eb497c5fa1537b8f93df7b7846a47b72c8097b6057077b57d4507b3f20127b18f47c7a4160107a0cf46879f6d084799fe624798b91e9798992de793b97007936fe3d7911f3f078d64f7c787ae2677878a239785e0f07784437a378324c6678273e6277858f1b776f1489774f5b7177270a447718e9d576e5fd0376d8eee676d2624f76c17edd768497d975fe789e758401bd753c5f717505d0cc7478813574650842741cb33e73d53c347318b35072efcbd272eea11272cc7d5d72a4dfd4722f1a6071d572e171ca70c671c8eb3f71aa69337197f39370e6e34f70e52afe70dfada670c0e72d709d93e6708662167063e139
  | 7, 13 => 0x884a06e788340abd881a039e87ffda0c87e6404787d77bc587cf051687c518e887a8d570877ec3c3875bae1687501d5186953e18868e9052864bf39e85df6f7d85b68b1c85853f9485361f078505c938846045eb8451744084346287840fbd9f8406884283bddf9e8395fa12835e36428341da23832d3dce8328b1c48327345182af60f18278ac338251d1848240dd86823a07fb820c092681f99a1681a81155813fe591813648db811cd3dc80fe3d14809b5ed7806ade3c805cd3f8803ca3b1803c46b18021a2577fd990097fb9bcc77f7acd587f480f877f46b03e7f39ee897f17214b7f0bdbca7f0243f17e5e47097dec23c97d6e248f7d6d98b07d6c15fc
  | 7, 14 => 0x98d14287985cac54985999b29834cc9797ed1a8297ad9c0c977030e69759558c972cc10596579cff9653038795c8425494e0f02d94d223a794b5fc8c93eebb8d93bd454493910185937d20e0934735ce92d6862f92a18dff91e912f391d4862d91b2561391560a88915057e1914b90ad9103144590faa97290f82cd790ef23d690a9efe29058e34190356a2a8ff1716e8f9568fc8f3b2d0a8edc8e0a8def29128da15e9c8d3fa94c8d1371f08cbe056a8c6793118c52d3ad8b97481f8b7973b78b58968d8b389b8c8b354c5b8afdd4418a8db7938a0c929589e75e7989da4aa789c1a69789acb6c389992199898530ae89099ea988bc9966888863b0887a3a62
  | 7, 15 => 0xaab19a0eaa4d2080aa2fb372aa09ed8ba9eb243ca9b39a3da999d69aa961c74fa95ccc89a85aec82a7ac38f0a79cf0cba77c7965a776870ba74c6600a6d3cc8aa6a7b05aa458f83ba3c00b54a39151c6a2f5fa18a2d4b0bba29e7d11a257c8cfa1ec7f24a13bc272a12ecd69a10b87ada0d667bca0c6a2d0a08139bea07c15f6a04185529f3bf6f49ee5b60a9ebf4db09eb96a409e3eed729e3dc2b29e0089cc9d68ba619d645d4e9d1992669d14fadd9cc898749ca44e9b9c6b1e629c54ffba9bc40be19bc095f69b92dd359b5960779b471c519b0bf0669b0985389ae050849ab836d29a9f79e19a5e93519a19798f99f40b7299c49bc399bf2c91993a6305
  | 7, 16 => 0xbdf0934dbd9fbbe9bd3adb21bc6e8374bbe874b5bb66ab8abb5378c8bb51ec42bb0381fbbac04667ba3d9ccfb94572d2b942497db8fe4167b875c797b849abcdb83574f8b7fc88feb69361a9b5f18713b5c738d6b562dc55b538a613b532cfe4b51906dbb4ca88c3b4ae2333b47f45bcb3269d65b316b22cb2de4f3db2dd910bb1c8821cb18bac2ab1826e3eb17be717b13335bcb108c248b100766eb0e530d8b0b64e01b096b845b07990e8b06ad461afac493faf8218c1af476e04af11c8caaeb20c1fadf0f520adc0bf04ad4f36eead316011aca9c1cfac9d4b7eac4af598ac3482d9abf2da24ab8b6851ab8128ceab73a471aafd3e3faafa63baaae21c6d
  | 7, 17 => 0xdf8152ffddf2f7dddcc2a131dc88f91adb6756b3da1970d4d9fa87a1d9f50d78d969bdaed7fd5592d6a92867d65437e4d6211dd7d54e36add43f270bd43bfdb6d4169cedd39d8d9dd38ad66ed361e42fd354e00dd218fcc4d204f1edd1a91410d165e10bd0b14ed6cfeb1ad8cfddd77ecfc2b188cf2d7a78ce584217cd5ae5fbcd3bf0fdcd18951eccab5ddbcc439624cbedf5bbcbacd149caad2211ca0fed5cc9ed222dc93f59bcc8b97133c85a0578c7f26690c659b809c61c6906c53766f3c2ed5498c2906b34c1e73e6bc15dddcdc14faa22c10e17abc107ff9fc0d4ca20c0177112bfd5fd9bbfc77b96bf863eebbf07bd26bedd66b6be709ce2be61faec
  | 7, 18 => 0xfe7af1dff86d325df57e43cdf55ab403f42bc336f22a3494f19ff405f18ad609f16ea5d9f143522af0b53a11f0159999ed384bc6ed09c5adec64c0ebeafa1bbce93fb4ede8b1e3c8e7a6c6a4e779f8c6e6036a68e5f51f3ae485ba91e3849698e13cfe9de10a7e13e0f0c2a5e068287bdfa56737
  | 8, 0 => 0xff546020fd78a7a0fccaf800fc45eb20f4fc88e0f0eb80d0e0815b50db707c50d552f9b0d4abfac0d3268a60c5d09e50c0d30c80b2b37830b0609310ab35a530a7b81a90a756ecc0a5094c20a39349c0a1fa6d609f7d68d09de22d109d68ccf0985763108f35af208ed0ac9089092cb0833f081078c2302074f616d072f7f9a06f1fc1006f173f9069910f8068a02260653c13a06154010050fba7704d9263804c0635404802b8e0449746d0442b31803d0e2ac03c2c1ef03b7b653039fa6b5038efa67030b9f2e03028e2b02c61e3b02aad2c5029f3d0301bc888d01b58339019a688e012c9525011ae94c00e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x2365b7f7233811072337f35b22a83ace21cfeb6a211ed87821149d5020ed1b26209f677720413c61202ec0801fe8ef321f30158c1e995aee1e3e88b51dedaf2f1de7d8d11dde28381d3206d31cf928861cb620801c429a3b1c149d851b5837d81afe2ed51ac0a6871aa42cdb1a97e4a01a7c3e521a702cc51a64ce491a1f54ee1a0a90471a05425419fb91bb19adf71319793f5a19056fde18d249fc1895a00018391aa4180f4c4a1795e897176c4d79168f19c116864f0b166637bb15bea2f31526407d14e4c6381464369913d4756313a6f52f137f559c13172ba712f6841612d340b412afea6012a47fcd128e6dbe126a08af12034bf4119d6b9d10067393
  | 8, 2 => 0x37839df3376d5ad8373450f136c157f036b8da2f35c8138a35758c3a3562c8a7353ad8eb3517af453499b9753415ef4933b6820b3320e7c332f7a626321af59831cd2cc2316461b03152d1b930f8a76830e2f8b8302c15b82f2a78582e5ad0f42e4d59812de6aff22dbc729b2db352fc2d8ab2772d85324f2cfa12642c07c3d52b7606152b0027cc2a709c152a55399d2a134ad929cf964b29c1469029bd37e229961c03298a64c929652ddf2946da2729325548292cd5a0281f543527dadb4827b71d7427612f0a271aa78426b675c3263c19f425b281e725ad0e8c254a64ef25195b0f24ebbc0224ad4d7724582c84241156fd2406283b23f844cb237cdf75
  | 8, 3 => 0x5043b8ba4fb656414f7001984f5e5f244f47666b4f3dc68f4f0792e54ea4dd984ea3b7004e1079c34d1f0d0a4c976bcf4c197ce34b8bd0864b7de2204b68370a4ac120834a3e12424a0285d24999d4f84982a83a49749549493fdda9490a413548812873485f64c6479eb2bf4775063a4751ba5d4747e7a84719203d46710d20466ebc0145719815455463f4455186bb454ab35b44a1f912442689d9439fc80d42890576426fb33d4210a9cf41af37b4416b83fa4127055140fbaa5140bb7374404bf199404419283ed463d33d6e44253b6409d33b1380523ad1ad2e3acd677c3ac240543a54d7ca3a2a281839f652f3394fb8b438e133903820ffcc379bce51
  | 8, 4 => 0x6c3fb0cc6c0a6d8e6bdfc9916b70b38d6a0030ca69a020e969982383698f193a69033c0068d49d9f68aea17d67c3833566a00faf66849277661d9a4d661ad9ab65a3f96a6589e6d065348fde646192be6417eb23640b0b2163edca6b63bac07e63794d07636c4ec06310ce0162ec7d2c62d21179623d59bb61aab76f619f9a7f61693307611f4c955fe8db155faa0f485f42f66a5f0070025ec4e5225df314645d9313835d6ec2905ce8c23e5c99a7b05c8529465c09abb45b642e405926e5ae59062bc158f2430657071c3856bd2aed56167e7d55e4d37255cccda355ca6f1f55b569575522ea0954faa4b653064a7252da947052c743405288adbf527d522c
  | 8, 5 => 0x88e8cebf88c337078836d176878bfb77863e57cd8552cf1785096e7584973b66847d64f584554d6183f51b858315e72a80f8674380b4a4e98099304a80761e008059a252800a23d07f4c37c27f07cb617eb7bd647e29b6107e22c1777dc0c5337be06ce07b18f47c7b0689127a4a86af79fa243b79eed83c79b5eae5796de2c77885f9ca77e2767776f5200b76deaa6d7610422375d35468757c98e9757993917451b6ed744b2fc67433b9e773f5bfea73f2d57473c806ee736600f472b85b11724cc6ed723243b5723112c2722f1a6070c409cc709f29e0709007b36ffad12e6ff842d26fa584746f534a0a6e50717d6def1a866dc9ac696dc0f7796c6fb538
  | 8, 6 => 0xba5dd9a6b8c5c946b8abfda2b87c35b6b4cd11d0b4a29fe5b45a1eb8b21419b7af8218c1ae2e8767ad45c27dad2b887face500f9ac040c56ab5143c1ab2cfff0aaab0016a920f00ca912b9cca8d2b317a7bf70fea615137aa42edecaa3c00b54a3615ec1a12276089fcaa3459ea809f79d7dd3be9d4346a79cbba7049c5257c39af4a6149a352d2099a889eb9980045f98c4220c988a940b981d7f5c971b78fa971576b396bfd52d96215a7395a5e40294679700943ae8df9415222e93809785931eceb792e93b1e92e0a5cc924c0e4491b25613916cbbed90bdf75290bb5efa903fc8418eab66738e6174548d8d8c8c8d7d2b808cf9d90f8b44b64e8b0bc2d4
  | 8, 7 => 0xfae06f9dfa48f885f7705476f3f7ad9df110d2ecef8f5aa1ec67ea40ec64c0ebea52f08fe65b44bde5dfbd34e2b1e16edfbe34bfdf632782df3041e7df1d7703dd455b17dcdb46dbdc0897e0d744e4e4d7202886d70629ebd2ef6187d18f0176cf7e006acf539ec1cd80cb62cd3bf0fdcb9ed109cb0a7545c88e04d1c702c5f5c6c4a684c5be8018c401c7bcc3cac511c35c2706c31a71ffc2838668c1718d44c14a3a8ec0327cabbf8a0a7fbe46a967bdadf2e6bbaadb1ebb3c7b0cbb22517abaf17c84
  | 9, 0 => 0xfbb07c3ff7e6f7f4e77c9626c56e85b2ac905a35a11191f49222e770900b39ac8c28a32f85e9baae7b9511f56aa615615c4f4d0e586cdc5d4bb8176e475dbbe84328eb013dd5d1c13d421e4436c21e2330be63352eaf12402a92cbe4227957f715d5932112859ef0120d0f3e11f2fca40c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffffffff00000000ffffffff00000000eee0ccc0eee0ccc0eee0ccc0eee0ccc0aaaaaaaaaaaaaaaa8888888888888888ff00ff00ff00ff00ff00ff00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc00000000cccccccc00000000aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 1 => 0xeeeccccceeeccccceeeccccceeecccccaaa0aaa0aaa0aaa08880888088808880ffff0000ffff0000ffff0000ffff0000f0f0f0f000000000f0f0f0f000000000aaa0aaa0aaa0aaa0aaa0aaa0a8a0a8a0ffffffffaaaaaaaaffffffffa0a0a0a0faf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xcccccccc88888888cccccccc88888888aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff00eeeecccceeeecccceeeecccceeeecccc00000000ffffffff00000000fffffffffaf00000faf00000faf00000faf00000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 0, 3 => 0xffffffffffffffffffffffff00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fff0fff000000000fff0fff000000000aaa08880aaa08880aaa08880aaa08880ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00aa00aa00ff00ff0088008800
  | 0, 4 => 0xfaf0faf0aa00aa00faf0faf0aa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaa88888aaa88888aaa88888aaa88888faf0f8f0faf0f8f0faf0f8f0faf0f8f0fffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 0, 5 => 0x8880888088808880888088808880888011113333111133331111333311113333ffffffffaaaaaaaaffffffff88888888ffffffffffffffffccccccccccccccccaaaa8888aaaa8888aaaa8888a8a8888833333333333333333333333333333333ffffffffaaa0aaa0ffffffffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000000000
  | 0, 6 => 0xeeeecccc00000000eeeecccc00000000fff0fff0aaa0aaa0fff0fff088808880aa008800aa008800aa008800aa008800aaaa8888aaaa8888a0a08080a0a08080eeeecccceeeecccceeeecccccccccccceeeeeeeeeeeeeeeeececececececececffffccccffffccccffffccccffffcccce0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
  | 0, 7 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0eeeecccceeeeccccececccccececccccee00cc00ee00cc00ee00cc00ee00cc00ffffccccaaaa8888ffffccccaaaa8888ffffffffaaaa8888ffffffffa0a08080aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a00000ffff0000ffff0000ffff0000ffffaa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 8 => 0xf0f0f0f0a0a08080f0f0f0f0a0a08080aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffffffffffffffffffffffcccccccce0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0fafafafa00000000fafafafa00000000fff0fff0fff0fff0fff0fff0fcf0fcf088888888888888888888888888888888ffffffffaaaa8888ffffffff88888888
  | 0, 9 => 0x55555555555555557777777777777777ff00ff00aa00aa00ff00ff00aa00aa00eeeeccccaaaa0000eeeeccccaaaa0000555f777f555f777f555f777f555f777fc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ff00ff00ff00ff00ff00ff0088008800fff0ccc000000000fff0ccc000000000fafafafafafafafafafafafaf0f0f0f0
  | 0, 10 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f000000000fff00000fff00000fff00000fff0ffffffffffffffffa0a08080a0a08080c8c8c8c888888888c8c8c8c888888888f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 11 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cc33cc33cc33cc33cc33cc33cc33cc33ffffccc0ffffccc0ffffccc0ffffccc0ffffffffccccccccffffffffccccccccfa00fa00fa00fa00fa00fa00fa00fa0000000000000000000f0f0f0f0f0f0f0fffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 12 => 0xffa0ff80ffa0ff80ffa0ff80ffa0ff80ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaa8888aaaa8888555f555f555f555f555f555f555f555faaa00000aaa00000aaa00000aaa00000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffcccc00000000ffffcccc00000000ff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 13 => 0xff00ee00ff00ee00ff00ee00ff00ee00ffffffffffffffffffff000000000000ffff0000ffff0000f0f00000f0f00000fff0fff0fff0fff0fff0fff000000000000000000000000000000000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff5555555555555555
  | 0, 14 => 0xff00ff00ff00ff00ff00ff0000000000ffffffffaaaaaaaaffffffffaaaaaaaafff0ccc0fff0ccc0fff0ccc0fff0ccc0555555555555555555555555555555550f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000cccccccccccc0000cccccccccccc0000
  | 0, 15 => 0x55ff77ff55ff77ff55ff77ff55ff77ffffaaffaaffaaffaaf0a0f0a0f0a0f0a055557777555577775555777755557777e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000ff00ff00ff00ff00ff00ff00ff00ffffffffff0f0f0f0fffffffff0c0c0c0caaaaaaaa00000000aaaaaaaa00000000fffcccccfffcccccfffcccccfffccccc
  | 1, 0 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffffffffccc0ccc0ccc0ccc0ffffccccffffccccf0f0c0c0f0f0c0c0aaa0aa80aaa0aa80aaa0aa80aaa0aa80ff00ff0000ff00ffff00ff0000ff00ffa0a08080a0a08080a0a08080a0a08080fffffffffffffffffffffffff0f0f0f0
  | 1, 1 => 0xffffffff00000000ffccffcc00000000ff00ff00ff00ff00cc00cc00cc00cc00ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffffffffffaaaaaaaa00000000aaaaaaaa88888888aaaaaaaa88888888ffff5555ffff5555ffff5555ffff5555
  | 1, 2 => 0xeeeeeeeecccccccceeeeeeeeccccccccaaa0aaa000000000aaa0aaa000000000f0fff0fff0fff0fff0fff0fff0fff0fffafa0000fafa0000fafa0000fafa0000aa80aa80aa80aa80aa80aa80aa80aa80000fffff000fffff000fffff000ffffffaf0c8c0faf0c8c0faf0c8c0faf0c8c0eeeeeeee00000000eeeeeeee00000000
  | 1, 3 => 0xffffffff00000000cccccccc0000000000000000000000003333333333333333f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0000f000f000f000f000f000f000f000f0000000055555555000000005f5f5f5fffffffffffffffffaaa0aaa00000000000003333ffffffff00003333ffffffffffffffffffffffffffffcccc00000000
  | 1, 4 => 0xffffccccffffccccffffccccfcfcccccffffffffffffffff8888888888888888fafafafafafafafafafafafafafafafaa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffeeee00000000ffffeeee00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8000f333f000f333f000f333f000f333ffaf0faf000000000faf0faf000000000
  | 1, 5 => 0xfff0fff0fff0fff0fff0fff0ccc0ccc0cccccccc88808880cccccccc88808880aa55aa55aa55aa55aa55aa55aa55aa55ccccccccccc0ccc0ccccccccccc0ccc0ffffffffffffffffff00ff0000000000fa00f800fa00f800fa00f800fa00f800ffaacc88ffaacc88ffaacc88ffaacc88fffcfffc00000000fffcfffc00000000
  | 1, 6 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffffcccc0000cccc0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffff0000ffff000000000000ff55ff77ff55ff77ff55ff77ff55ff77ffff000fffff000fffff000fffff000ffff0fff0fff0fff0ccc0ccc0ccc0ccc0ffff0000aaaa0000ffff0000aaaa0000
  | 1, 7 => 0xffffffff88888888ffffffff88888888aaaa8888aaaa88888888888888888888ff00ff00aa008800ff00ff00aa008800cccc0000cccc0000cccc0000cccc0000ffccffcc00000000ffccffcc00000000ffffffffffffffff5555777755557777ffffffff88808880ffffffff88808880ffff0000ffff0000ffff0000a0a00000
  | 1, 8 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffaaaaaaaaffffffff00aa00aaeac0eac0eac0eac0eac0eac0eac0eac00f000f000f000f000f000f000f000f00ffffccccffffccccffffcccc00000000ffffffffffffffff00ff00ff00ff00ff55ff55ff55ff55ff55ff55ff55ff55ffffff555fffff555fffff555fffff555f
  | 1, 9 => 0x50f050f050f050f050f050f050f050fffff8888ffff8888ffff8888ffff8888ffffccccffff0000ffffccccffff0000aaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8eee0eee0eee0eee0eee0eee0eee0eee0ffffffffffffffffffffffff88888888ffffffff33333333ffffffff30303030ff008800ff008800ff008800ff008800
  | 1, 10 => 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0ee00ee00ee00ee00ee00ee00ee00ee0033333333777777773333333377777777aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaa55555555aaaaaaaa55555555eeeceeeceeeceeeceeeceeeceeeceeecf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 11 => 0xffffffffffffffff555f555f555f555fff00ff00ff00cc00ff00ff00ff00cc00ffffffffaaaaaaaaffffffffa8a8a8a8aaaa8880aaaa8880aaaa8880aaaa8880ffa0cc80ffa0cc80ffa0cc80ffa0cc80ffffffffffffffffa0a0a0a0a0a0a0a0ffffcc00ffffcc00ffffcc00ffffcc00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 12 => 0x33303330333033303330333033303330ffff000000000000ffff000000000000ffffffffffff0000f0f0f0f0f0f00000fff0cc00fff0cc00fff0cc00fff0cc00aaaaaa88aaaaaa88aaaaaa88aaaaaa88fffffffffffffffffff0fff000000000ffffffff00003333ffffffff00003333ffffffffaaaaaaaaffffffff80808080
  | 1, 13 => 0x33333333333333333333333300000000ff00aa00ff00aa00ff00aa00ff00aa00aaa0a8a0aaa0a8a0aaa0a8a0aaa0a8a0ffffffffffffffff0000333300003333ff00ff00ff00ff00f000f000f000f000cccfcccfcccfcccfcccfcccfcccfcccfc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fff0fff0ffa0ffa0fff0fff0ffa0ffa0
  | 1, 14 => 0xffffffcc00000000ffffffcc000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffafaf8f800000000fafaf8f800000000fffffffff0f0f0f0fffffffff0f0f0f03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cfffffffffffffffff0f0f0f000000000fffc0000fffc0000fffc0000fffc0000ffffffff33333333ffffffff33333333
  | 1, 15 => 0xffffffffffffffff0000ffff0000ffffffffaaa0ffffaaa0ffffaaa0ffffaaa0ffffffffaaaaaaaaffffffff0000aaaaaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ffff0000ffff0000eeee0000eeee000000aa008800aa008800aa008800aa00885a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2, 0 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeecceecc00000000eecceecc0000000000000000555555550000000055555555fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffc0c0c0c0c0c0c0c0ff0000ffff0000ffff0000ffff0000ff3333000033330000333300003333000000000000ffffcccc00000000ffffcccc
  | 2, 1 => 0xfff0fff0fff0fff0fcf0fcf0fcf0fcf0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffff550055005500550000000000000000000000000033333333ffccffccffccffccf0c0f0c0f0c0f0c0aaaaaaaaaaaa8888aaaaaaaaaaaa8888fffffffffffffffff5f5f5f5f5f5f5f5f0faf0faf0faf0faf0faf0faf0faf0fa
  | 2, 2 => 0xfffffffffffffffff0f0c0c0f0f0c0c0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffff000033330000ffff000033330000ffffffffffff0000ffffffffffff0000ff55ff55ff55ff55ff55ff55ff55ff55ffffffffaa00aa00ffffffffaa00aa00cccccccccccc8888cccccccccccc8888fffff0f000000000fffff0f000000000
  | 2, 3 => 0xffffccccffffccccffffc0c0ffffc0c0af00af00af00af00af00af00af00af00eeee0000eeee0000eeee0000eeee0000ffffffffffffffffddddddddddddddddfffffffffffffffffffff0f0f0f0f0f000003333000033330000333300003333dddddddddddddddddddddddddddddddd44444444444444444444444444444444
  | 2, 4 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa055505550555055505550555055505550ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffffffffffffffffcc00cc00cc00cc005555ffff5555ffff5555ffff5555ffffffffffff00330033ffffffff00330033ff44ff44ff44ff44ff44ff44ff44ff44ffffaaaaffffaaaaffffaaaaffffaaaa
  | 2, 5 => 0xffff555500000000ffff555500000000ffffffffffffffff00f000f000f000f0cccccccccccccccccfcfcfcfcfcfcfcffffffffffffffffff0f0f0f0a0a0a0a0aaaaaaaaaaaaaaaa00aa00aa00aa00aafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f0000000000000ffccffcc00000000ffccffcc
  | 2, 6 => 0xffff0000ffff0000fff00000fff00000000f00ff000f00ff000f00ff000f00ff00aa00aa00aa00aa00aa00aa00aa00aafff0ff00fff0ff00fff0ff00fff0ff00ffffffffffffffff000000000000ffffccccffffccccffffccccffffccccffffffffffffffffffffffffffff5555555550505050505050505050505050505050
  | 2, 7 => 0xffffffffffffffffffffcccccccccccc333f333f333f333f333f333f333f333fffffffffaaaa0000ffffffffaaaa0000ccccccccccccccccccc0ccc0ccc0ccc0ffffffff0000aaaaffffffff0000aaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222aaaa888800000000aaaa888800000000
  | 2, 8 => 0xffff5555ffff0000ffff5555ffff0000fffff0f0fffff0f0fcfcf0f0fcfcf0f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000cccc8888cccc8888cccc8888cccc8888fff0fff0ff00ff00fff0fff0ff00ff00
  | 2, 9 => 0xbb00bb00bb00bb00bb00bb00bb00bb00aaaa8800aaaa8800aaaa8800aaaa8800fff0ffc0fff0ffc0fff0ffc0fff0ffc0ffffffffffffffff3030303030303030ffaa0000ffaa0000ffaa0000ffaa0000ffffffffffffffff00ff00ff00000000fffffffffffffffffcfcf0f0fcfcf0f0ffff0505ffff0505ffff0505ffff0505
  | 2, 10 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e000000000ffffffff00000000ccccccccfff0fcf0fff0fcf0fff0fcf0fff0fcf00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cccccccccccccccccc8c8c8c8c8c8c8c805050505050505050505050505050505f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0005f005f005f005f005f005f005f005f
  | 2, 11 => 0x55550000555500005555000055550000fffffff0fffffff0fffffff0fffffff0ff30ff30ff30ff30ff30ff30ff30ff30afafafafafafafafafafafafafafafafccccccccddddddddccccccccddddddddffffffff0c0c0c0cffffffff0c0c0c0c000000005f5f5f5f000000005f5f5f5faa88aa88aa88aa88aa88aa88aa88aa88
  | 2, 12 => 0xffff5500ffff5500ffff5500ffff5500ccccccc0ccccccc0ccccccc0ccccccc0aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffffffff11111111ffffffff11111111fffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaa0000aaaa0000aaaaffffcc88ffffcc88ffffcc88ffffcc88fffffffffffffffffcfcfcfcf0f0f0f0
  | 2, 13 => 0xffffffffffff0000cccccccccccc000000005555000055550000555500005555ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffffff11111111111111111f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fffffffff0f0f0f0fffffffff0f0f0f0fffffffffa8a8a8a8ffffffffa8a8a8a88888aaaa8888aaaa8888aaaa8888aaaa
  | 2, 14 => 0xffffffff00aa00aaffffffff00aa00aa0000ffaa0000ffaa0000ffaa0000ffaaeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0fff5fff5fff5fff5fff5fff5fff5fff5aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0fffffffffffffffffffffffff0f00000ffffffffffffffffccccc0c0ccccc0c0aaa0aaa0aa00aa00aaa0aaa0aa00aa00
  | 2, 15 => 0xffffffccffffffccffffffccffffffccfff0fff0ffc0ffc0fff0fff0ffc0ffc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03030303030303030303030303030303ffff4444ffff4444ffff4444ffff4444ececececececececececececececececffaaffaaffaaffaaffaaffaaffaaffaaffffddddffffddddffffddddffffdddd
  | 3, 0 => 0xaaaaaaaafffffffffffffffffafafafaf0f0f0f0fffffffffffffffff000f000f000f000ffffffffffffffffc8c8c8c8c8c8c8c8ffffffffffffffff0033003300330033f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffffff30303030ffffffff30303030cfcfcfcf00000000cfcfcfcf00000000
  | 3, 1 => 0xffff1111ffff1111ffff1111ffff1111fcfcccccfcfcccccfcfcccccfcfcccccf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffcccc8888cccc8888eeeeeeeeeeeeeeeeeeeeeeeeccccccccfff0fff0fff0ff00fff0fff0fff0ff00ffffffffffffffff0c0c0c0c0c0c0c0c
  | 3, 2 => 0xffffffffffffffffffccffccffccffccffffffffffffffffcccccccccccc0000aaaa8080aaaa8080aaaa8080aaaa8080ffffeeeeffffeeeeffffeeeeffffeeeeaaaaaaaaaaaaaaaaaaaaaaaa888888880000fafa0000fafa0000fafa0000fafa0a000a000a000a000a000a000a000a00ffffffffffffffff000f000f000f000f
  | 3, 3 => 0x33003300330033003300330033003300eeaacc00eeaacc00eeaacc00eeaacc00ffffffff55555555ffffffff5555555555555555000000005555555500000000ffffffff000f000fffffffff000f000fffffffffffffffff00aa00aa00aa00aa55555555555555555f5f5f5f5f5f5f5fffffffffffffffff4444444444444444
  | 3, 4 => 0xffff0000ffff000000ff000000ff0000fff0fff0faf0faf0fff0fff0faf0faf0ffffffffffffffffcccccc00cccccc00ff00ff00ff00ff00ff00ff00aa00aa00ffff0055ffff0055ffff0055ffff0055fffffffffffffffff0f0a0a0f0f0a0a0ff00ff33ff00ff33ff00ff33ff00ff33ff33ff33ff33ff33ff33ff33ff33ff33
  | 3, 5 => 0x7777777777777777fff0fff0fff0fff0fff0fff0f0f0f0f0ff00ff00ff00ff00ee00ee00ee00ee00f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0fffffffffffffffff0f0f0f0c0c0c0c0ffff3333ffff3333ffff3333ffff3333ffffffffffff0000ffffffffcccc000000000000000000002222222222222222
  | 3, 6 => 0xffff0000fff00000ffff0000fff00000ffffffffffffffffaaaaaaaa8888888800000000ffffffff00000000f0f0f0f000fa00fa00fa00fa00fa00fa00fa00fafffffffffffffffffffffffffcfcfcfcffffffffffffffff0000cccc0000ccccffffffffffffffff00cc00cc00cc00cceaeac0c0eaeac0c0eaeac0c0eaeac0c0
  | 3, 7 => 0xff00cc00ff00cc00ff00cc00ff00cc3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffffffffff0f0f0f0f00000000fffffff000000000fffffff00000000000000f0f00000f0f00000f0f00000f0fffffffffffffffffcccccccc00000000ff00fff0ff00fff0ff00fff0ff00fff000002222000022220000222200002222
  | 3, 8 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c00000ffff0000aaaa0000ffff0000aaaaff00ff00fff0fff0ff00ff00fff0fff0ffffffffffffffff000000ff000000fff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a077777777777777777777777777777777aaaaaa00aaaaaa00aaaaaa00aaaaaa0033333333000000003333333300000000
  | 3, 9 => 0xaaafaaafaaafaaafaaafaaafaaafaaafffff00ccffff00ccffff00ccffff00ccffffffffffffffffffffccccffffcccc000033330000ffff000033330000ffffcf00cf00cf00cf00cf00cf00cf00cf00ffc0ffc000000000ffc0ffc000000000ff00ff00ff55ff55ff00ff00ff55ff55ffffffffffffffff0000aaaa0000aaaa
  | 3, 10 => 0xffffffffffffffffececececececececaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000f0f0f0f000000000f0f0f0f003f003f003f003f003f003f003f003f00000000f0f0f0f000000000f0f0f0f0ffffccccffff8888ffffccccffff8888cccccccccc00cc00cccccccccc00cc00ff80ff80ff80ff80ff80ff80ff80ff80
  | 3, 11 => 0x32323232323232323232323232323232ffffffffffffffff555555550000000000000000fafafafa00000000fafafafaffffffffffffffff0000f0f00000f0f0ffeeccccffeeccccffeeccccffeeccccff00ff00ff00ff00550055005500550000000000fff0fff000000000fff0fff0ff000f00ff000f00ff000f00ff000f00
  | 3, 12 => 0xffffffff00000000fff0fff000000000000000ff000000ff000000ff000000ffffffffffff00ff00cccccccccc00cc00fafac8c8fafac8c8fafac8c8fafac8c8ffffffffffffffff0000ff000000ff00ffffffff00000000fafafafa000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffffffffffffffffffffffc0c0c0c0
  | 3, 13 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaffffffffffffffffa8a8a8a8a8a8a8a8cccccccccc88cc88cccccccccc88cc88fffff0f0fffff0f0fffff0f0f0f0f0f0ffffff00ffffff00f0f0f000f0f0f000fef0fef0fef0fef0fef0fef0fef0fef0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffff0c0cffff0c0cffff0c0cffff0c0c
  | 3, 14 => 0x303030303030303f0f0f000f0f0f000f0f0f000f0f0f000fffffffffffffffffcf0fcf0fcf0fcf0fffffffffff0fff0fffffffffff0fff0ffffffffffffffffffffffffcccc0000ffffffff80808080ffffffff80808080ffffffffffffffff0055005500550055ffffffffffffffff00000000f0f0f0f0
  | 3, 15 => 0x3f3f3f3f3f3f3f3fffffffffffffffffcccccccccc00cc00ffffffffffffffff0000000055555555ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffff0000fffffffff0f00000ffffffff00000000ffffffff0f0f0f0fffffffffffffccccffffffffffffccccaaaaaaaaaaaaaaaa8080808080808080
  | 4, 0 => 0xfcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000cccccccceecceecceecceecceecceecceecceeccffaaaaaaffaaaaaaffaaaaaaffaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff80808080808080800000000000ff00ff0000000000ff00ff
  | 4, 1 => 0xff0fff0fff0fff0fff0fff0fff0fff0fffccffccff00ff00ffccffccff00ff00ccccccccc0c0c0c0ccccccccc0c0c0c0fafafafaf0f0f0f0fafafafaf0f0f0f0fffafffafffafffafffafffafffafffaffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffffffffffaaaaaaaa0000ffff000000000000ffff00000000
  | 4, 2 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 4, 3 => 0xffff000000000000ffffcc88cc88cc88cc88cc88cc88cc88cc88f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffccffccffffffffffccffccffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 4, 4 => 0xff88ff88ff88ff88ff88ff88ff88ff88fcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa0000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffffff00000000f0f0f0f000000000ffffffffffffffffffffffffffff0000
  | 4, 5 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcc00cc00ffffffffcc00cc0000cc00cc00cc00cc00cc00cc00cc00cc00f000f000f000f000f000f000f000f00000cccc0000cccc0000cccc0000cccc005500550055005500550055005500550f0f00000f0f00000f0f00000f0f00000000ff000000ff000000ff000000ff00
  | 4, 6 => 0xffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfc55005500550055005500550055005500fffffffffffffffffffff0f0fffff0f0ffffffffffffff00ffffffffffffff0080808080808080808080808080808080fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000
  | 4, 7 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18120441040180203c0e40340c0200b4028090200740180201404400c02004004
  | 5, 0, 0 => 0x1815008080ad4060081c0a81a50a40d008080a140d09c080981a507c1500817001406008250901a50182308808001406084020201e5034030800805941f0340205c1e5074020201c06941b0240801c1a50180d0241104141500817064075034180081705941500814010135
  | 5, 0, 1 => 0x181500814011415008370b00050343600808059406008080d43450b41500814011406054020cc0050183102408041406054020c80050c40300801059406054300b00050b415008080014060080f0bc1a50180908808001406054020102e50b40d00808079406008050b0165
  | 5, 0, 2 => 0x34430880807940d1080c0201650183d0c041069440054020200050180205038011406034090203f5018150083e001406008140f404507c0205c070e143c0540202019507c060080807143b054020200050180d024080e942d0540205016501809020100e540a0080801c385
  | 5, 0, 3 => 0x180d0884b079406008051041a5034150801706540d1280205c165124020201c06940d0540205c3a50080807013069406034480201e50540205037011406008250701a5018030081405941f054470200050180d0240811944505402004005034030081705941f03444020385
  | 5, 0, 4 => 0x1815050041414060f4300b0165018150081413d40d13820020195018020201c06941f05402134415018020204c069406088020201c5
  | 6, 0, 0 => 0x185d008080781a602831054020201661700d008010781a601815008140b004601857008080901a60180d16c0202010601815008080005a601859008580001a601857088020200060180d158090201660180d02455020166018020201e1501a60181500808000536018150082c0582e607c0d054021481660180d144080781a6
  | 6, 0, 1 => 0x180d0086d0201e607c060c4020201e60180d1b0020941660180d008080786b607c0d030080e06a6018020201e1a41a60180d00808078686018220080800038601867008080001a601815008081986560a41f034020201e60180d020641401a6018020941e18c1a60180d188080781a61846017c080581a60180d0085e0581a6
  | 6, 0, 2 => 0x1860020161cc1a6018150086d020006018721c4250581a6170150084d0581a601802020640e41a60180d17c080781a601815008700001a60186f008080001a6018600082c0200060180d024220206a6018150084d1041a6034020782a04c1a617015008010001a60180d1b8020201e60180d0242204416601802094070781a6
  | 6, 0, 3 => 0x280d0540805850607c0d1380205c16601802020351f41a60180d1f0381041a601802020070e0046008080007b04c1a61e80d05402020166008080786304c1a60f015008081e41a601878008080781a6034151dc0205c1661d80d054020203a601831008080e010601875008081d01a6054020002a04c1a60186e05402020006
  | 6, 0, 4 => 0x180d054090201060181517c2c02000607c060340807850607c06008080003560180d0080820c1a603482008080581a60180d00c020207460345710c220201660180d0880c0201e607475008080581a601802020352041a60080801c1e04c1a6018020f4080001a620006034020201e601802020001fc1a60180d0087e020386
  | 6, 0, 5 => 0x1d80d054200201960188d008080001a601815230080001a60181522c080001a603415080080588a62000605402020006028150080805839601815008142241a601857008080001a601888008080781a6018150207d1401a621c86008080001a60180d008850941e60341d088020201e601815008140b01660186000884020166
  | 6, 0, 6 => 0x1894008080781a6018020200724c1a60180d0203804050607c310540205c16603415008170586b60186017c080001a607c0d0542002016601802094162481a601872008251d01a601802020000e01a607c060080807839607c060540800050601891008080581a605402240071041a60348f008082381660180d008251901a6
  | 6, 0, 7 => 0x180202038040396018020b0080003860180d274080781a601802020002701a603415008080589b60180d008080789a605402020002641a60180d088020782a6018980540202000601815008970001a6018570082c0200060346e0540205c1660a40d008082581a601895008080001a601875008160a81a60180d024081a81a6
  | 6, 0, 8 => 0x180d054082901a6018310201e1401a60b4310540202016628c15008080001a601815008142881a60180d00c020582a60180d0242c0206a601815088020002a6034020206404c1a601831024220201660180d008080e838601802020162841a603420020790e01a6034a0008080781a6034030080827c16601815008080009e6
  | 6, 0, 9 => 0x180d008ac0781a6034152ac0205c16603443008080781a6018aa008080001a607c06034020941e6018a9008080e01a618415088020200062000d0540205c166034a8008080781a6018a70540202016601822008080007b6018150081429841601822008080786360180d294220201e607c06054020504160180203c080781a6
  | 6, 0, 10 => 0x18b3008080001a60344316c081a81a607c3c0540202016601820020070e01a60180d0240202010607c061805f02016601831054020c8166018b2008080781a601802020000781a607c0d054170585060180d008082c41e6018b0008080781a60180d2bc020201662000d15c0c0201660180d008ae0781a60180d008082b41a6
  | 6, 0, 11 => 0x180d0081e0a81a606cb80540202016607c0d008b70203860185717c080001a60180d008082d81e6018720082c0201e6018b5008080781a6000060540205004507c1500817058396018030080805807607415008080001a60180d2d0020201e60180d17c0820c1a6018150c0080001a605443008080001a60180d15c48020166
  | 6, 0, 12 => 0x18c0008081901a601809088080583962fc0d008080781a60181500808000be6018bd008080001a607c0d008080041e601815008082d80060181517cbc0001a6034bb008080781a601815008082e87d60b40d0540805850601808000351401a607c0d008080781362e40d008080781a6018020503d0b0166018b405402020006
  | 6, 0, 13 => 0x1802020003101a6018151f0071041a607c15008080040060180d0082c0782a60280d008080e01060180d158020201e60180d008550201e6018c30540202000601875008080001a62ec15008080001a601808078500e41a60b4150080805839601802020003087b60185f020160d41a601815008000a81a60180d00808040c16
  | 6, 0, 14 => 0x1d80d0080806438607c150084d02016601815008140589e601831008080701a63180d008080587b62fc15008080001a601802020001ec1a60340202038040136018020201e18c1a6018020502c0583860180d314081a81a60180d024080e01061d80d15c02020196018571c4080001a607c0d054022dc4160180d08802020646
  | 6, 0, 15 => 0x34b40540205c1660180d008cb1041a6018150081423816601872008850941663280d0540205c166018020b0080007b6018020b0080786363240d054020582a60180d0080807828607c0d080080583860180d02408058106018c8008080001a60341531c080581a6018150082c0002a60180d008080641e60181500855020006
  | 6, 1, 0 => 0x340c020260e01a618460008080001a601815008140b074607c061d4020201660180d008170781a60180d0941e1401a60180d0206a33c1a601815008080701a6018ce008080781a60180d008080780e601860008000a81a60180d15c2212c16601815050411401a6018cd008080781a60180d05402020cc60c4020201e04c1a6
  | 6, 1, 1 => 0x341d008083501a6034150080834c1a603409280081a81a607c0d054200207460180d008081901a60180d008d20bc1a60341d1c4080781a601815008170001a6018020941e0e41a60b40d060020201660180d008082141e601815088020207d608415008080041660180d344080581a60180d340080781a60841500808058136
  | 6, 1, 2 => 0x180d008080e04661841517c080001a60180d02408058da62fc15008140581a6018d9008080781a6034150081705819601831054023600461d8b0054020201960341d008082381660180d35c080781a601872008082381660180d3587c1041a6034090880805813615c1d008080001a607c0d05402058d561841500884020166
  | 6, 1, 3 => 0x3800d054020201660180d00808078df60180d16c4b1a81a6018de008080001a601802000380a81a6018020201e2481a6034bb008082381660280d054020201661d80d054020642a63740d054020201660280d054200201660180d008082281e60180d0084b0781a601857008253701a601809048081a81a6018db008080581a6
  | 6, 1, 4 => 0x180d0081e39c1a6054020504104c1a618402020000e01a639815008e5020166018e4008080581a60183100c02020166018600080838c1a60180d00808078a661d80d008080647b607c06034020201e6034e2074020201e618457008080001a638415008080001a6018150084b0001a605402050370b016601815020001cc1a6
  | 6, 1, 5 => 0x180d00c08058506018150c0071041a61d81f034020201e601860008081f41a60181500808000ec60341d0081e0a81a60180d008eb0201e6018720081e0a81a601809020071a81a607c15080080580761805f0201604c1a60180d008ea0781a6034020941e04c1a6018150082c3a400607c0d3a0200201660181500808000a66
  | 6, 1, 6 => 0x180d008080781063c00d05402058ef6074020201e18c1a6018ee008080001a601815008140b000601872094161401a607c0d0542005c1662fc02020070e01a601803008080583960180d3a4382881a60344e080081e41a60180d008083b41a601815008eb02000607c061800202000601802020160701a6018150080801c4f6
  | 6, 1, 7 => 0x1857008081f41a60280d008080583860180201c1e0a81a60180d024111a81a618415008000a81a6018600885f020166054020dc071041a63d0210540c02016601815008f2020006018020201e0701a6018150080800010601875008250581a60180d054163cc1a601815020070105060180d008f20201e6018f1008250581a6
  | 6, 1, 8 => 0x180d1dc02094166084150080c02016605422008080001363dc15008080001a60180d024083d81a601875008080701a60183117c080781a607c06008080003860341d008081901a6054f5008080001a603422008080781361d4020201604c1a601802020381f41a61d8210540202016618402020001ec1a601812008110581a6
  | 6, 1, 9 => 0x1802020003e81a60187508802020166034020201e04c1a601831024081a81a60186017c2c02016607c0d074020201e60180d0082c0941e601802050080781a60180d054083e41a607c0d15c0205c1660180d054f80581a61d449008080581a607c0d1382002016601857008083701a60280d054020207460185b008080001a6
  | 6, 1, 10 => 0x180020200004c1a6018fe0080818c1a607c150800805839600006008080701a51d81f0080801c3863f40d054020201662000d054200201660185d008250781a601857020001401a601878008250581a6018150502c0585060b40d008080583860180d008253f01a60180d110080e01a60186022c080581a601815008fb020046
  | 6, 1, 11 => 0x18020782a0e41a601802020003041a601902008080581a6018020782a4041a60180d0782a1401a60181500808000ff601802000350a81a605402020004001a607c060340202064606c0d024081a81a60180d00808078ff601815088020200060180d088020201e6200060340902016601875008080581a6018090206a0e41a6
  | 6, 1, 12 => 0x18751c4080581a603415008080650560180d410e90781a60180d008080781a60180d0080840c1e6
  | 7, 0, 0 => 0x7c0605402020161a5c0603408058c11401a7034570201614013069c060c4150885f0201670180d0080800038069c0603415008080590c70180d0540242c08059c0603415008084281a7328bf0341500808059c060c4151f0080581a70180d0550900808059c0603508008080581a7018150200710450069c060341541c081a81a7018020201601c1e069c0d00906020160e01a7
  | 7, 0, 1 => 0x180d44c02020161a1c1510c020201601c1a70180d3b8020b008059c0603402020b60587b71d80d008081e438069c062d402020161ec1a7018d915c0202016069d1207c0d054020201670180d0540244416069d1003415008081d01a70180d16c2200808059c06034b4008080587b70180d0550f00808059c060350e008081d01a700006180020200006980603415008081d10d7
  | 7, 0, 2 => 0x7c0d05402004160a9c0603415009160581a7018cd0540202074069c06054020b00801c747018310547700808059c0d020160e05004c1a7074150080805807069c31054020207404c1a73d0310540c02016069c0645415008160a81a7018150c00805807069c0d2ec15008160a81a745006034020201e069c0603402020790781a707c0d054020582a04dc06034020582a3087b7
  | 7, 0, 3 => 0x18154740805850069c06034150091c02074707c0d008080587b04dc0646c0d05402020167018150880202016469cbf03415008160a81a7018020201630439069c57008080583904c1a71140d054020201604dc06034571c4160a81a7018ce0540202074069c0603415009194601a70180d008160a8c4069c1f0180d0545f020167018310551717c08059c06054160a9011401a7
  | 7, 0, 4 => 0x180d0540205c74069c06054160a8500e41a7450060540202000069c1f03402020010587b74880d0540202016069c0603521008081d01a701831054020201e069c0d054023604104c1a70180d0540805850309c6103415008160a81a706c0d0542200808059c06480ee0080801c1a70191f0542200808059c450341500808004167034bb008080587b069c0603408478161401a7
  | 7, 0, 5 => 0x180d0540202126069c0603525008080581a70180d0540840c16141cbf03402020161ec1a7018310540202016169c060c459008580581a70180d0542200825059c02020160e03904c1a70183115c2200808059c0603457008080588a70180d05456008160a9c0603457008081901a70180d05402154160a9c060345700808490167018150080810523069c0603415008681d02a7
  | 7, 0, 6 => 0x1808058501ec39069c884bc15008080581a7018570080805892069c0603402020161ed2e70180d0084b05838069c06034150092c020167018571c80202074069c06034150092d0201670180d0552c08008059c0602016140c40e41a70180d054020b008195c0603415008080592b71840d008080587b069c1f0192a05529020167034150080805928069c0603527020161401a7
  | 7, 0, 7 => 0x180d0082c0582a1edc06035130880202074703415008080580404dc06034020b0080e06a71d8060080801c38069c060c422008080583870181500808058c20e5c0603402020162283870180d15802020161edc0603402154080587b7018610540202000069c0603402020681d07b7018310080800035069c0603402020384c01a70180d410020201e069c0d15c1d008081d01a7
  | 7, 0, 8 => 0x170310540200416069c06035251f0080581a70180d4d00805850069c0605402021030583972ec150080805807069c0603415008080593370180d05402058190a9c1f054020201601c137018020201601cc21edc000181517c080001a60180d15c0202016299c06054024c8160a81a7018b54380202016069c0d15ce2074020201670183105422008bc059d310180d05402020747
  | 7, 0, 9 => 0x1831054021c016069c0615c710201601c1a70180d1c8020201e069c064dc1508802020167018020201601cc4069c060c46f008080581a701831180020b008059c0605402020160b81a707c15008080041601dc0603402020164d81a7018b00540205c16069c06055043a4160e41a7018150880205008059c060c402020164d41a7019270080805839069c0605420020160e41a7
  | 7, 0, 10 => 0x4400d054020582a069c0603415088024f01670180d00808058191edc5707472008080581a70183105402020161a1c0603402020160e0a67018310540800050069c0600932020161ec1a703415008081981604dcbf054020201601c1a70180d438020582a069c0603402020161901a74ec150080805869069c06034150093a4e41a70180d054e9058a2069c0605402020004e01a7
  | 7, 0, 11 => 0x280d0542200808059c0605402020071a074707c060349500808059c060c46e05402020167054020dc0805807069c06034151dc080585070180d15c020593e069c0d054081d05004c1a7018152500212c16069c06034570081639c1a7018150082c02016405c060c4150086d020167184150080805807069d3d07c150080805807707c062201500808059c060c415008080586b7
  | 7, 0, 12 => 0x6054020502c059806054020214101c1a73d0060841500808059d1439815088020201670180d008d602074069c060354008802020167034570082505813069c060341502422020167018cd054020582a069c06054020b01601c2a70188844c0202016069c0636415008081d01a7034090080805813069c060547c020160e41a701815158020201601dc064fc0d05402020167
  | 7, 0, 13 => 0x180d054a5088081a9c06034020201e1a81a70180d0540807850069c0001857008080001a6018150080800035069c060341552402020167019480540202016069c0651c15008081d01a70180d15c023a816069c0603415518020201670180d0554505944069c06220150080801c1a7019200540801c50069c0603457008740a81a74400d008080587b069c0650d42020161401a7
  | 7, 0, 14 => 0x180d1645805850069c001d80d054020201960180d15c2202016141c1f01815250020201670180d054020582a531c762c015008081e41a705402020740e413069c0633402020161ec1a73d0150300805839069c060082c0201601c7b752c150080805813069c0603460020161401a7018150201648c50069c0603402020161ed4a703415008d824041069c1f0180d008080589c7
  | 7, 0, 15 => 0x1f034150800805980605402020164681a70180d054020208a1d1c060341500808490747018571c8020582a069c0622015008740a81a70180d0540212c74069c060354d008080581a70000600808000380698060352700808058da707c060345700808079c060540202016064077034150081705879069d2f03415008081d01a72fcce0540202016069c06034020e0740a81a7
  | 7, 1, 0 => 0x21c312180202016069c0615c2200808058397440150080805807069c000180d024081a81a6018600080805839069c060c41517c2c020167018ce3200202016069c1f0180d00c0202016706c0d0540202016069c0d15c1d008160a81a70190e0080805807069c1b03415080080581a701815008080006a069c06054020201e0e41a70180d15c023ac08059c060c41508802020747
  | 7, 1, 1 => 0x180d0555102016069c8001831054020201670180d0201614135069c0603415008250581a70180d0080805950069c0603422008080e01070341500808058ff04dc5c03415004161401a71d81f0345700808059c0605402020161683970180d0094f0582a069c0622002020741ec1a70180d0080807864069c0616402160160e41a70180d16c020b008059c0605402020165381a7
  | 7, 1, 2 => 0x18150201614069069c7607c0d008080583870180d0540805868141c0d00808058c104c1a70180d0542200953059c060c4152ac02020167018570080801c74069c0603415008082987470180d054081a952069c0d054430084b0581a7018312340202016069c06034023a8162701a7018310548c02016069c060c41522c080581a7054020200710413069c060341508802360417
  | 7, 1, 3 => 0x180d0555702016069c0600808059350e41a706c0d054020b008059c060c46017c080581a7034150582a14013069c5c05402004160e41a70180d1b81502016141c060341500808059567018150082c02016469c060c555008080581a70180d0540805850551c1f0180d008080581e70180d0546d02016141c1f01831054080585071d80d054021e42a069c0603415020161406b7
  | 7, 1, 4 => 0x7c061c81500808059c060355d008160a81a70180d0215c0e050069c7603402020791ec1a70180d0540256c16069d5a03415020161401a7018312540202016069c0d0542200890020167018150081402016069c6103415008080001a7054020582a40413069cf403415080080581a7034150080805959069c060080801c381d01a7018150080801d58069c060540205c1601c1a7
  | 7, 1, 5 => 0x18312601500808059c1f018b0054020201670185700808058ff0e5c060c415008970581a70180d1380202074069c150091d0201604c1a70180d0556000808059c0605402020160e46b707c0d15c0203008059c0605402020161a03970180d15c0202016041c06220150080857c1a70180d0080801c1e069c06034150082c0941670195e034020201e069c0603402358160a81a7
  | 7, 1, 6 => 0x34150080840c1604dc060c4150082c2f01670180d0080805838041c06035130082c02074701860008080591a069c060c4020b008058387018310540202165069c0603457008f20201675900d0540202016069c060c402020162701a70180d0556300808041c0605402020160e562715c1d0080805807069c3105402020162641a703408058501ec13069c0658415008080581a7
  | 7, 1, 7 => 0x180d054080596b069d6a07c0d054020201670180d054020941e069d6903415008080581a70183115c020201e069c0603415088081d0507018150080800007069c000341d008080781a6018310540202016279c0d055043a41604c1a7018150080805968069c0659c15008081d01a7035270080805813069c060545f020160e41a7034150800805813069c0603415009660581a7
  | 7, 1, 8 => 0x180d15c0202126069cbf03415008010581a721c0d2180805850069c0a0180d0540202016707c062d41500808059c06034150096d020167018154100205016069c0603527294081a81a70180d05402020165b1c0603402020bc0781a7008080587b0e413069c060c415088020582a70180d008f2020160e1c0603415008162282a701815008140b008059c0603415009240582a7
  | 7, 1, 9 => 0x18570080805901069c0603402020165c01a7018210542200808059c0d4d0020201604c1a70341510c080586a069c150201601c5004c1a70180d054020216f059c800180d054080585070180d0080807850069c0603415008eb020747018151805f02016069c0603457020161401a70180d09c0202016069c0605402020075b81a7018b01380202016069ca30c415008080581a7
  | 7, 1, 10 => 0xc4610542200808059c0603415008162982a701815008d847441069c06008d60201601c1a70180d5d00202074069c7607c0d0540202074701831180022f016069c06034152ac080585070181508802020740e5c0603415008085cc1a75c8060341500808059c0d0547c0201604c1a70183108802020161edc0603415008085c41670180d008080588a1edc2d0341500808058047
  | 7, 1, 11 => 0x7c06034571c408059c0633815008080001a707c060340202016311c0603513008160a81a701831054020208e059d7703402020161ec1a721c860080805839069c0605402020165d81a70180d3b80202074069d14398150082c0201670180d500020b008059c31054020200004c1a73d0060340902016069c06034150097502016701815008082f000069c0615c02058070a81a7
  | 7, 1, 12 => 0x18152ac02020160e5cbf0341500808058a6701802058070e02a069c000180d0081e0a81a60180d054e90597c069c065ec15008080581a70180d00808058a61edc060c4150097a0581a7019790080801c38069cbf07c0d05402020167018fe034020201e069c8001815008080583970185d0540209416069c060c402020160781a7018150080800050069c065e015008080581a7
  | 7, 1, 13 => 0x34156000805850069c7607cb005402020167034150080807813069c060344e008160a81a701815008084901601dc3105443008080581a70197f1800202016069c060545f020164681a7054022411d02016069c1f0181502016140397018150084b05807069c0d05486080080581a7480150080801c13069d43508020201604c1a70180d5f80202016069c0603415020165f41a7
  | 7, 1, 14 => 0x180d44c02020681d1c06034150080805983703415008080585a04dc0d164021601604c1a707c0d05402030081d1c060342200808058c1703457088020201604dc0603415608080581a70180d05402020101d1c060342c020160e0507034600080805813069c7603415008171e41a701831054020b0081d1d8103415008080581a70c41d0540202016069c0603408058502701a7
  | 7, 1, 15 => 0x180d008740a87b069c0603589008080581a70180d054220582a141c060c415008d80b01670180d0540202016621c0603415008f20207470180d054020201661dc06034570201e1401a70180d0558600808059c0603457009850201670180d054080589e141c06034153607c1041a70180d0540202184059c0001815008000a81a60183115c5f02016069c0605402020743fc397
  | 7, 2, 0 => 0x18020b008058380e5c060c41517cbc0581a70180d6300209416069c0001802020001ec1a60183117c0805838069c06008080589c0e41a701815088020582a405c00018020201e18c1a6018312d01500808059c06034150080862c16703422008080583804dc06034150098a020167018150080805807299c0603415294020201070180d0540214816069c060340908808058387
  | 7, 2, 1 => 0x180d030080e06a069c7607c0d054020582a701815088020582a0e5c1b03457008080581a70a406034020201e069c0615c020201e0e41a701815008080589e0e5c0d008080593504c1a70180d08808058501edc0603415008eb0582a70180d15d8d02016069c060342202016140c470180d008d80201e069c0644c020201601c1a70180d15c0202016369c06054024c8164681a7
  | 7, 2, 2 => 0x180d05504088e9059c312ec15008080581a70198f0540202016069c06138020201601c1a70180d3b8020582a069c0d054021b4080581370180d49c2200808059c06034e6008080781a707c31054020201604dc0603415088200201672212f0540202074069c06034150208e05850701815008081d101069c0d05402020161a013703415008900b008059c0603415638e90581a7
  | 7, 2, 3 => 0x18020503d02016069c0608802020161ec39701815008071d02a069c0603408058506441a707c0603457008081d1c451d80d0540202016707c063381500808059c06034150080805990701815008bc0591a069c0603542008250581a701815008d802000069c060c4c3054020201670180d0201607850069c0600808058384681a7018311d40202016069c0600808058000d41a7
  | 7, 2, 4 => 0x7c060341500817059c0603534088020201671145c0341500801059c06054220201601c5070180d0540245c08059c0d05443020161401a7018720540805850069c0603402094160e01a7018600085f02016069c062505b008080581a70341517c0805813069c06180024a4080581a7018150080805992069c5c0180d008080781a71d81f03402020161edc060c4571c4080581a7
  | 7, 2, 5 => 0x7c0622015008081d1c060c415158020201670183105402020681d1c06008080581e0e41a7018150201600050069c060341500808658167018150080805995069c0665015008080001a70180d0542c02074141c0603415008080599370180d054221f008059c0639815008080001a7018ce0540202007069c060080801c741ec1a707c0603402020381d1c06054020208e058397
  | 7, 2, 6 => 0x180d0540202016665c0622113008081d01a707c0d15c1d00808059c0603415008081f41a701920034020201e069c0d05402020164001a70180d0540202016661c06054023ac0805807701815008160a8ff0e5c060c41508802020007170060540202000069c1f034150080c0582a707c0615c7200808059c0603415008160402a70180d65c020208e059c0615c02050080581a7
  | 7, 2, 7 => 0x1802020161ecff0e5c061d415008080581a70180d05402614081d1c060345b008081d01a707c0d0080c020161edc06054020b0081d03970180d00808058101edc0652c150082c020167018310545f02074069c06034b405408058507018020500805838069c45034150080c0201670180d054023c8160a9c1510c02020160e41a703415088020207404dcf4034150880c020167
  | 7, 2, 8 => 0x18150099e02016069c0603415088020201e7019200540202000069c06034023c8080587b76740d054020219c069c0603409008080781a766c0d0540202016069c0603415008080599a701920054220080801dc1f0180d054020200070180d1380205c16069c0650d42088020201670180d054082d816141c060c415008080581970c461054020b008059c063b8020201601c1a7
  | 7, 2, 9 => 0x450e60080805838069c0605402020744681a70000603402020640699100c415008080581a707c06035a400808059c060345908802160167019a30540202016069c060c50e008080581a70180d0540268808059c0603457294081a81a70180d1802200808059c060c5a1008080581a701815088020201648dc06035a00081667c1a701831180020582a069c0603457008250781a7
  | 7, 2, 10 => 0x34950080805813069cbf03415020161401a70180d05402020166a1c1f05402030080580770180d008080587b69dc06054020b00801c417018150081405841069c06054020201601c1070180d15c0202173069c06034a5020381a81a7220150080805813069c06035a6008080581a707c063641500808059c06034150080869416706c0d0540202074069c06054020582a4041a7
  | 7, 2, 11 => 0x1d81f0341500817059c0603415080080581a707c0603402058380a9c0603402094160781a701802020070e06a069c0603415411033a41670185d15c0209416069c1f0180d5e4020203870180d08802020164d5c06054023c8080580771700d0542200801059c6103415020161401a701802020164047b069c0d15c020b0080581370180d0540209474069c060c457008081d01a7
  | 7, 2, 12 => 0x54940080805813069c060551d1f0080581a707c06034150084b059c0d0082c020160e013701831054022f074069c0615c71020160e41a70180d009ad0b008059c0603457008d81041a70180d055ac02016069c0603415009ab020167034020201627013069c060c415008170581a7019aa0540205901069c0603527008080581a76a4060341500808059c060081601c2a1ec1a7
  | 7, 2, 13 => 0x18310545f0582a069c0603402360381041a70341d0540209416069c0d05422008160a81370c4570740202016069c060341500808059af701815294940206a069c0605402050081d01a7184150080805839069c06035ae05402020167018720540209416069c060c40d008080781a71140603402020160e1c0603402348080781a72fc150080805839069c060542200808058697
  | 7, 2, 14 => 0x180d05402058da0a9c060c45f020161ec1a70180d4380805850069c060341500808059b170000a034150080805980d08802020161ec13707c0615c020201601dc06054026c0080581a70348f054020b008059c06035270082c0201670180d15c22020e9059c06034150802c0201670180d15c0202016011c06034151f0080581a70180d0252902016069c0605532020161401a7
  | 7, 2, 15 => 0xc4150201614013069c0605402020163fc6970341500808058136d5c1f018020201601c3870180d00808059b4069c0007c06034020201e60180d008080599a4d5c0603457008081981670180d0544b0586a069db30180d054020201670180d0551717c08059c06054140c0080581a70c4610545f02016069c060341500808059b27450e60540202074069c760c415008081e41a7
  | 7, 3, 0 => 0x180d15c02021ba059c066e402020160e41a701831008d602016069c0603415008080781a70180d00808058da1edc0603457020741401a70181500808059b8069c06034151f02c020167018ce0540805850069c06035340082c020167018cd0540805850069c064a81508929020167018150b00805807141c0d008080581e04c1a7019b715c0202016069c060341500808059b67
  | 7, 3, 1 => 0x180d44c021d02a069c060341502016141bd701815009850201601dc060c402058380a81a70185b0080805807069c060c579008080e01a72c0150080805813069c060341505c161401a718415008080591a069c0603457008080599076f00d15c0202016069c1f0180d054021d02a701831054020b008001c450180d00c02020167018154a408059bb069c060c457008160a81a7
  | 7, 3, 2 => 0x34570740805850069c0622015088020201670197b0540202074069c060c402020166fc1a7018150080805854069c06480150082c020077384310540202016069c060c4150084b0581a700006034020203804181f0180d008081d07b70183c0540202016069c0603415410166f81a701857008081d039069c0603402020000d41a70185752c0202016069c450180d05402020747
  | 7, 3, 3 => 0x6c150080805807069c3118415008bc0581a70180d1640209416069c0d05402020b60581372d4150080805813069c060c460008080001a70180d180020b008059c0650802020167041a70180d4380216016069c060349508802020167018150081705839069c0603402020164d41a70180d054020b008079c0605402050160a81a73c00d05402059c0069c060c41500808490167
  | 7, 3, 4 => 0x18570080801c41069c0668402020164681a7018150082505807069c0d05402240081d01a707c06034ee00808059c060341500808059c4715c1d0080805839069c060c4150082c00416707c060341570c08059c0603415008080595470180d008b702038069c060345700808058ff701802050080587b069c06034020201e0e41a70180d05402361c2069c0603415020001401a7
  | 7, 3, 5 => 0x180d054a51a82a069c060c415009c70581a70180d0080857038069c0603402020160e0ff70180d054020582a3bdc0603402020010781a70181500808059c6069c0d714020201604c1a70183144c0202016069c0d00808058c21ec1371d80d0547700808059c15008140dc080581a7018152502200808059c06034020201e04c1a71d80d0540202089069c0603402020166409c7
  | 7, 3, 6 => 0x1857008160a901069c064a8150086d0201670350e7280202016069c06035c9008080581a70180d05402020fc069c06034570582a1401a70180d008083a41e069c060350e008250581a70180d3580805850069c0644c02020071d01a7034571c40805813069c060c41500884020167018d90540805850069c0d00808058c404c1a7018150080805839721c0605402020000e41a7
  | 7, 3, 7 => 0x180d05402021cf069c06034160e02a1401a703415158020201604dc0d05402154080581370180d5e4080e050069c0615c02474080581a703415008081a07404dc0605402020010001a71140d054020209f059c0673815008080581a705408058500e413069c0673415008081981670181500808059cc069c06034a50206a1ec1a7018311380202016069c06035cb020161401a7
  | 7, 3, 8 => 0x180d15c0202103059c060c415088080585070180d008080e0f6069c00018210540202016607c0603402020381a9c0615c020582a0e41a7019d20540202016069c060341512c161401a7018023580805839069c060c415009d10581a701802058380a901069c06035d0008080581a70180d15c0202016309c061e015008080581a7034150082c0582a04dc0603415008b71041a7
  | 7, 3, 9 => 0x341d0542200808059cbf03415008d81041a70180d410e905838069c0603402360411ec1a7018150084b05839069c0603402021030583870180d00808059d4069c06008160e02a0e41a701979008080e039069c06500020201601c1a707c0d054020201674dd9b03402020162701a7034020b0080587b04dc0603457410e90581a70180d0880202016079c0603415008141041a7
  | 7, 3, 10 => 0x3d00d0540205c16069c1f018150081601c2a70183105402021d6069c0603415008081d0ff71d80d1b81500808059c0603513020161401a70180d05402058040a9c1f03415030080586a7018880540202016069c0603415008081d1987018150880202016001c060345b008081a81a701815008080011a069c0d0540c020167541a7018b00542200808059c7603415008080586b7
  | 7, 3, 11 => 0x1831054022f000069c0644c02020160e41a70180d0540202074769c060c402020000e01a701831054020210a069c060344e020161401a707c0600808058071edc062d415088020201670180d05402198160a9c0603402020c11d01a711406054020201601dc0603402020160107b70180d630020201e069c0d15c02020167641a70180d7600805850069c0603415009d7020167
  | 7, 3, 12 => 0x18150080805839771c88054020207404c1a70180d254020b008059c0615c020201648c1a701815008fb0b008059c0603402020660587b70180d508020201e069c1f0c4150080c0201670180d024020582a069c06054021d02a4041a70180d054026e8160a9c0d008080e07404c1a73d00d0300805838069c06220150082c020167019db0540202016069c06034151d02a1401a7
  | 7, 3, 13 => 0x180d05402021031d1c06008080583848c1a7054022400805807069c0652c15008160a81a70341500808059dd069c060c4020582a1ec1a70180d008086e8161edc1f0180d16c020201670184e0080805839069c060c402020160d41a70180d020741407b069c1f018310545f02016715c720080805813069c0d2ec1508802020167018150080800081069c06034155e8e90581a7
  | 7, 3, 14 => 0x1700d0080105838069c0603415020167841a70180d008080581e069c0617457008080581a707c0d0540202017059c06008081d07b0e41a70194b008080587b069c0603415008163541a7780060341500808059c0603415410e91d01a70180d05402059df069c61034150880202016701815250020b008059c0603415008081d1de70180d054021f808059c0603402020160e05a7
  | 7, 3, 15 => 0x180d15c5f02016069c0603402020160e06b701802020160e069069c0603402020382881a70180d00808058381a1cf007c0d054020582a7018b20540202016069c0603415008082c41670180d05402021e5059c06034150c0080581a701815008071042a069c06055e4008080581a701815008080583978dc0d055e208802020167034152180205c16069c1f0183115c02020167
  | 7, 4, 0 => 0x18b50540202103059c1f0181500814020167019435080202074069d100341508802020167035e70542200808059cca0180d054020201670194200808059e6069c060350e088020201670180d1b802020160e1cbf05402020071041a701802020071047b069c06034151dc02020747018310542c02016141c06034024a4080781a73d00d0540c02074069c06034021b408058387
  | 7, 4, 1 => 0x180d7a80202016069c060c415009850201670180d0540202074169c0603459008581d01a7018b0054020b008059c0603415009e9020167019e80540202016069c060540217c080001a7018150092902000069c0603460008081d01a70180d054020582a309c1f03415008081d19c7018b5055043a416069c062d415008080581a7018150091d0582a069c000186017c080581a6
  | 7, 4, 2 => 0x7c060345702016141c1b0c415008080581a707c0603415294081a9c061c815008080781a70180d054027b416069c57008080580704c1a70341500808058a604dc064a929020160e01a7200060345700808059c06035c5008080581a7019ec0341500808059c06034150083202016701802474080587b069c0650c0d008080781a703415008081e505069c0603415009eb020167
  | 7, 4, 3 => 0x7c0615c02020160e5c1f034157bc020201670180d1b815008081d1c060341500808059ee70180d054021b4081d1c0603415159043a41670180d05402020741adc06034e8080080581a7018310555102016069c062a415008080581a703402240d602016069c020201601c3804c1a70000d008080781306980618002020160001a701815008087591a069c0603402020744d41a7
  | 7, 4, 4 => 0x180d0558502016141c060542c020161403970180d024020206a069c3118415008080001a70180d008080e0da1a9df30180d054020201677c80d0540202016069c0603415008d8298417019270080805807069c06054200201601c1a70180d05402020167c5c06034150098412c1670341500808058137c1c7603415088020207970183144c0202074069c06034020b008058c47
  | 7, 4, 5 => 0x180d008080e074069c06034157d4020201670180d0542005c16069c0603521008080581a70180d0542505850069c0603459008080781a7018151dc020201601dc06034150080801c047018150080822407069df40180d008080781a71840d1800202016069c0605408058504681a7018315000202016069c760180d008080781a70180d0080805838279c0d164bb008580581a7
  | 7, 4, 6 => 0x1d80d0540202016065c0603409020381a81a77ec060341500808059dfa0180d054020201677e4610540202016069d310180d05402020167000061d4020201606980605402094160e41a7018590540202000069c0603495008081d01a70345710c0202016069c060341500808059f87018600080805807069c060341500808059f77034a815c0202016069c06034577d8080581a7
  | 7, 4, 7 => 0x180d05402020167fdc0603415008087f816707c060340202016305c800180d054020582a70180d05402020167f5c0603415158027f0167034150080105889069c000181508802020006450e60540805850069c0615c720082c020167018120080805838069c06054023a4071041a707c0d0540202016415c06034020b0080e07470182200808058070e1c000180d088020201e6
  | 7, 4, 8 => 0x18024c80805838069c000180d008080781a6034152400805850069c1f01802020161ec3970341d008080581e069c1f0180d055043a4167018310540245c08059c0d07415008081d01a75dc0d0540202016069c0d21802020168001a707c0603408058501edc0603415020161cc1a707c06054020582a405c06034020201e1d01a72000603402020161edc1f0180d054160a8507
  | 7, 4, 9 => 0x603415008080647470180d05456008081d1c7603415008080588a70180d15c0205c16069c1f01943508020201670180d05402020167c1c0603415008ea0581a707c0d054020207404dc0633857008080581a70180d0540202016119c1500890020160e41a70c4570080805813069c06034150080805a017
  | 8, 0, 0 => 0x603415008080581070180d81015008080581a8000060c4150082c0201670180d05402020164681a80180d05402058410a81a81700603415008081d01a801a030c415008080581a8018315e415008080581a80180d054020b0080041680180d055ef008080581a803415008081601604c1a80180d05402020164d41a80180d05408058741401a801a0203415008080581a80180d39815008081d01a80180d00808058501ec1a8
  | 8, 0, 1 => 0x603402020381a81a72fc0d05402020161041a80181500808058740e41a80180d00808058411ec1a80000603415008f20201670183103457008080581a811406034150082c0201680180d05402021c70581a80180d054a5020161401a83d07603415008080581a80180d05504008e90581a80000605402020163fc3970001f034150080c0201670180d054020b0083a41680180d05402080080581a821c0d054020201604c1a8
  | 8, 0, 2 => 0x181529402020160e41a8000060c460008080581a70180d05422009290201680180d05402020740a81a803415008080587b04c1a80183103402020160e01a80180d05607008080581a80180d054021f0080581a807c0603415410020201680192003415008081d01a80181500808058071401a80180d05402020168181a80180d68015008160a81a80180d05402814080581a80180d054020213a0581a800006034020582a1ec1a7
  | 8, 0, 3 => 0x605402058070a81a78280603415008080581a80180d05402020166f81a80001f0180d15c020201670181500808058071041a80181500808058391a41a83d00d05402030080581a80000605402020164041a70180d054860082c0201680180d054020b0080580480180d05402050080581a80180d63015008080581a80180d05402021d10581a88241f0180d054020201680181500808058398201a81d80d054020201604c1a8
  | 8, 0, 4 => 0x1700603415008160a81a80180d05402020167541a800006034150b0080585070000600808058071ec1a70001f0180d008080583870180d0560c008080581a80180d5e415020161401a8450060c415008080581a80180d2945b008080581a80180d39815008160a81a80183105402020161e41a80180d054020b0081981680194303415088020201680197f03415008080581a80180d82c57008080581a803459054020201604c1a8
  | 8, 0, 5 => 0x180d05529020e90581a80180d15c150082c0201683d00603457008080581a80180d05402020164141a8000060c41517c080581a71700603402020161ec1a80197905402020160e41a80000d0542200808058137018ce05402020161041a81d80d05486008080581a80180d054020220d0581a80183118415008080581a80180d39802020161ec1a80180d05422008710201680180d05402020163d81a807c0603415008080586a8
  | 8, 0, 6 => 0x180d054020b0080583883d00603402020160e01a80180d15c02020160e41a80183105504008080581a80180d05610008080581a80180d05462008080581a80180d05422008081601680180d83c15008080581a80183103415008081d01a80180d83815008080581a8200f40180d054020201680180d055420082c02016800006034150098502016701815008d80201601c1a8000060345b008080581a700006054020b008058397
  | 8, 0, 7 => 0x183105402020160001a8000060c457008080581a7019aa03415008160a81a80180d0540217c080581a80180d15c02020010581a88440603415008080581a80180d00808058380e41a80001b03415008080581a70180d008080582a1ec1a80180d15c15008080781a80180d15c020201604c1a80000605402020164681a70180d05422008080585a821c060341508802020168000060341500808058da75a80603415020161401a8
  | 8, 0, 8 => 0x60c415008bc0581a70000603513008081d01a7000060c402020160e01a707c06034150080805807801a1203415008080581a80180d00808004160e01a81d806034150880202016803415008080587404c1a80180d05422008080587b80180d05402020162241a80001f0180d054020207474500603415020161401a80180d008080583804c1a80180d05408058791401a80180d15c02020e90581a80000603415008250581a7
  | 8, 0, 9 => 0x1a1503415008080581a80180d16415088020201680341500808058138501a80000605402050080581a74500605402020160e41a801a1303415008080581a80181500808058790e41a80180d0540241c080581a80180d054220086d0201680180d05402020160781a80181500808058070a81a80192a054024a4080581a80183105402020161a81a803415294020201604c1a801920054020201601c1a80180d008083a4160e01a8
  | 8, 0, 10 => 0x180d05402020168601a80183103402020161ec1a80180d054023a4161041a80011439815008080581a70000603540008080581a707c0603415008080585080180d05402004161041a80180d05504020161401a80180d05402020744601a80180d05563088020201680180d05617008081d01a807c0603415008082f01680180d15c86008080581a80183103415008160a81a801a0203402020160e01a80180d85815008080581a8
  | 8, 0, 11 => 0x3579054020201604c1a80180d05402020162984180001f0180d054020582a70180d054021c42c0201680180d05402020011d01a80180d008d8358080581a80180d05402020167041a80192a03415088020201680180d05402020162881a80180d054020207404c1a80000603457020161401a70181541002020160e41a80180d00a05020160e01a80c46103415008080581a80000603415294081a81a70180d05402020740e41a8
  | 8, 0, 12 => 0x180d054020582a4041a80180d054220080805874821c06034150082c0201681d80603415080080581a801a1b03415008080581a80001f0180d008080587b70180d05402020071041a80180d15d42008080581a80180d86815008080581a80000615c02020160e41a701831054020201601c1a8000450180d054020201670341500808058138641a80180d05402020e91d01a8000060c415008081d01a70180d05402020166ec1a8
  | 8, 0, 13 => 0x4480603415008080581a80180d15c02020162701a80180d054020b0080587b80180d054027d8080581a83d00603402020161ec1a80180d054020582a0e41a80180d054a5088020201680183105402020161401a80000d05402240080581a70180d054020b0088741688700603415008080581a807c0603415008d80201683d00603415008160a81a80183105402020bc0581a80180d05545020161401a87d00603415008080581a8
  | 8, 0, 14 => 0x180d15c024a4080581a80180d43815008080581a80183105402020161041a80180d05402464080581a80000603415020741401a70180d0542200a210201680180d05402004160a81a81701f0180d054020201680180d008080587b0e41a88801f0180d054020201680180d054020582a04c1a8000060341500808198167018b505402020e90581a80180d054020201687c1a80180d05408058505101a80180d054020221e0581a8
  | 8, 0, 15 => 0x3118415008080581a70180d05542008081d01a80180d054020302c02016807c064800d054020201680180d008083a4161ec1a80000605402020740e41a70000652c15008080581a70180d05402020165481a80180d00929020160e01a83d006054020201601c1a80180d00808004161ec1a801815008080583988c1a80180d05622008080581a80180d05408058071401a80180d008080587b04c1a80180d054023a4160a81a8
  | 8, 1, 0 => 0xd15c020201604c1a74f406054020201601c1a80180d054024e8160a81a80194303402020160e01a8000060341500808058ff701815008080041601c1a80197952c15008080581a80180d05402360081041a8018571c815008080581a80183105402360080581a80180d05486008160a81a80180d05402020381d01a80194303457008080581a803415410020201604c1a80180d054082f0161401a80180d5e41508802020168
  | 8, 1, 1 => 0x7c060c40d054020201680181500808058410e41a80000603408058501ec1a70180d054024a4081d01a80180d05626008080581a803415008080586a04c1a88940603415008080581a80180d05402020165f01a80180d05402020168501a800006054020582a4041a70000d008080583804c1a701a2403415008080581a80180d15c02020580581a800006034150582a1401a70180d05408058411401a80000603402020163041a7
  | 8, 1, 2 => 0x6008080587b0e41a70180d15c02020161ec1a80180d15c02020250581a80180d054a50082c0201680183105402020160a81a80000603415410e90581a70180d89c15008080581a80000603527008080581a70000603415080080581a70180d054220080805879800006034150080840c16721c0603402020160e01a80183148015008080581a80180d05542008160a81a80180d15c15008160a81a801815218020201601c1a8
  | 8, 1, 3 => 0x1815008d8020160e41a8000060c415008080001a70180d054021c4081d01a80180d15c59008080581a81d80603402020160e01a80181500808058398a01a800006034151f0080581a701815008140201601c1a87d00603457008080581a80000603534008080581a70000605408058071401a70194303415008081d01a80180d05402020167981a80180d054d8020161401a81d80603457008080581a80180d0545608802020168
  | 8, 1, 4 => 0x180d05402020161a07480181500808058070e01a80180d054024a4160a81a80000603415008080781a700006480150080801c1a70180d054020582a7001a80000650d42008080581a70180d44c15008080581a803415008080580704c1a80180d15c02030080581a80180d16402020160e01a800006034151dc020201670000d054020207404c1a7000f403415030080581a70180d05504088020201680180d0558e008080581a8
  | 8, 1, 5 => 0x7c06034150080805839800006034220080805838703415008082f01604c1a801815008080582a4041a80180d00929020161ec1a80192a03457008080581a85a80603415008080581a80180d054080582a1401a80000603415008080585a70000603459008580581a70192003415020161401a80180d05402021410581a821c0603415008081d01a80180d05408058508a41a80000603460008080581a70180d5e4150082c020168
  | 8, 1, 6 => 0x180d16415008081d01a8000060346e0540202016707c0603415008083a41682fc0603415008080581a800006034150086d0201670194303402020161ec1a80000603415008080586b70000603415008080586870180d05402020168a81a80000603402020164d41a71d80603415008081d01a80194303415008160a81a80180d05422008080586a80192005402020160e41a80192a03402020160e01a803415008080585004c1a8
  | 8, 1, 7 => 0x603415088020207473d0060c415008080581a88b80603415008080581a80180d05402020168b41a80188805402020161d01a86740603415008080581a80180d05402020168b01a80180d00808058381d01a80180d05402020165601a80000d008080587b04c1a70180d05402160160a81a81d8062c015008080581a80181500808058398ac1a80180d15c02020161d01a81141f0180d054020201680000d054020582a04c1a7
  | 8, 1, 8 => 0x21c06054020201601c1a80180d05402020168c81a80180d16415008160a81a81700d054020201604c1a80000622015008080581a71d80603402020161ec1a80180d054020582a4e41a88c40603415008080581a80183105460008080581a8019cd034150082c0201681d80d05402020161e41a81d80603415008160a81a801a3003415008080581a80180d054020582a1ec1a80180d054028bc080581a801815008710201601c1a8
  | 8, 1, 9 => 0x180d0080c020161ec1a80180d054020b0080586a80180d05402020164c01a80180d054a5008081d01a80000605494008080581a70180d05402514080581a800006034020b0080583878cc0603415008080581a80180d05402030160a81a80180d16402020161ec1a807c0603415508020201680180d05402020700581a80180d054220080805850800006034570082c020167034592ec15008080581a80000603495008080581a7
  | 8, 1, 10 => 0xc40d054020201604c1a8000062c015008080581a70197f0c415008080581a80000d07415008080581a70180d00808058790e01a807c0603415009290201684500603457008080581a80000603402020160781a7000060c415020161401a70192a03402020161ec1a801a3403415088020201680180d05402020165101a803415008080581374c1a80192a03415008160a81a803415008d8240080581a80183105486008080581a8
  | 8, 1, 11 => 0x21c1f0180d054020201680180d05402020791d01a801815294020201601c1a80180d68015008080581a80000d2ec15008080581a70180d054020b0080585080001f03415008080581370180d41002020160e01a8000062d415008080581a707c0650c0d054020201681700603415088020201680180d44c15008081d01a80183105402020160e01a8018ce03415008080581a8018cd03415008080581a80180d054020b008058078
  | 8, 1, 12 => 0x1831054021c4080581a80181500808058380e41a80180d054d81f0080581a80199403415008080581a80180d05504008081d01a86740603415008081d01a81d81f0180d054020201680000603415008080581973d00d05402020010581a800006034020b0080587b70180d05408058381401a8018d903415008080581a800006034150082c0582a70000603415158020201670000603415008550201670000603415008081a0747
  | 8, 1, 13 => 0x181500871020160e41a807c0603415008080587488d80603415008080581a80180d05471020161401a80007603415008081e41a70180d05402020748d41a80180d15c15008250581a84500603402020161ec1a80180d054020206a1d01a817006034150082c0201680000603402020381d01a74500603415008160a81a80180d398150082c02016803415008083a41604c1a801979054020201601c1a807c060345905402020168
  | 8, 1, 14 => 0x7607c0d0540202016750c0d054020201604c1a80180d05402020746701a80180d05402020168e41a88e00603415008080581a80000600808058070e01a7000000180d008080781a60180d054a5020161a81a80180d15c02360080581a801831034150082c0201680000603415008080588a70180d054220080805813803415508020201604c1a80180d8dc15008080581a80180d00808058381041a80180d0545641002020168
  | 8, 1, 15 => 0x180d05402021033a4168
  | 9, 0, 0 => 0x603415088020201670180d05402030080581a80180d16415008080581a81d80603415008080581a80180d05402020161ec1a821c0603415008080581a80000d054020201604c1a70180d054021c4080581a80194303415008080581a80180d054024a4080581a80180d05402020160e01a80180d05542008080581a80000605402020160e41a70180d15c15008080581a80000603415020161401a70180d05486008080581a8
  | 9, 0, 1 => 0x180d05402020e90581a80180d054020201604c1a80001f0180d054020201671700603415008080581a80180d05402020161401a80000603415008081d01a70180d05402020161a81a80000603402020160e01a70000603457008080581a70180d05504008080581a80180d05402020161e41a80180d5e415008080581a80180d054a5008080581a80180d05402020161d01a8
  | 10, 0, 0 => 0x603415008080581a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5bb8503df92216ee140fef9047fffffe102041ffffff8482083ffffffffffffffffffffffffeb779f67bf7ef88c25596565d7f92fe27c57f0be4bf89ba26e1736f8ef9d7c7bcdbe3be2efcf6d71ebf081020b5c7afc041040b779f67bf7efadde7d9fdf7df
  | 0, 1 => 0xfffffffffffffffffffffffffadde7d9efdfbe230956595975fffe141ffe488fff8507ffe411cdbe3b840810736f8ee0208205bbcfb3dfbf7d6ef3ecfefbeffffffffffffffffffffeeefcf7fffffffffffffffffffffffff6b8f5fd6cdbbdae3d7f476df7
  | 0, 2 => 0xb5c7afeb66dded71ebfa3b6fbadde7d9efdfbeb779f67f7df7fe4bf89f15fc2f92fe27f89f85fffffffffffffffffffffffff0000003dfbf7c000000f6fbeffffc283ffc911fff0a0fffc822d71ebfad9b77b5c7afe8edbeeb779f67bf7efa14e0c9a9b71d
  | 0, 3 => 0xfffffffffffffffffff1904102dde7d9efdfbeb779f67f7df7fffffff081020ffffffc241040b779f67bf7efadde7d9fdf7dffffffff3af8f7ffffffcddf9effffffffffffe00000008000016ef3ecf7efdf5bbcfb0600001f25fc4f8afe17c97f13744dc2
  | 0, 4 => 0xfffffffe57f8bffffffff27f12dde7d98d5c3ab779f6666dc76d71ebfad9b77b5c7afe8edbeeb779f67bf7efadde7d9fdf7dfffffffffffffffffffffffffffffffffffffffcdbe3beaefcf7ffe141ffe488fff8507776411cdbe3be75f1ef36f8ef8bbf3d
  | 0, 5 => 0x1184ab2962d5c4612aca2b2eb80000000000000000000000003ffffffffffffffffffeeedbefffffffffffffdae3d7f676df75bbcfb3dfbf7d6ef3ecfefbefa51c280a4c9109470a02e24823ffffffffffffffffffffffffeb779f67bf7efadde7d8300000
  | 0, 6 => 0xffffffc204083ffffff0904107ffffffffffffffffffdddb7dd64b388f14fc2592ce23f88f84b779f67bf7efa14e0c9a9b71dfffffffffffffffffffbbb6fbfffffffffffffefbf7ffbffffffffffffffffffffffffffffffcdbe3be75f1ef36f8ef8bbf3d
  | 0, 7 => 0x5bbcfb3dfbf7d0a7064d4db8efffffffffffffefbf7ffbfffffe4bf89f15fc2f92fe27f89f85ffffffffffffffffffffffffffffffffffffffffffffdddf9eadde7d9efdfbeb779f66e6dc74001ebe001b770007af8001beeb259c478a7e12c96711fc47c2
  | 0, 8 => 0xe6df1df3af8f79b7c77c5df9eadde7d9efdfbea739767b7df7fffffffffffffffffffeeedbefcdbe3be75f1ef36f8ef8bbf3dffffffc204083ffffff0904107ffffffffffffffffffffffffc4612aca58b571184ab28acbaffffffffffffffffffff776df7
  | 0, 9 => 0xa44304c204083b9ed534d4d147c97f13e2bf85f25fc4ff13f0bfffffffff4a8ffffffffff4514886098408105221826020820b5c7afeb66dded71ebfa3b6fbfc97f13e2bf85f25fc4dd1370bffffff081020ffffffc241041fffffffffffffffffffbbbf3d
  | 0, 10 => 0xffffffffffffffffffffffffffffffffffffffefbf7ffbfffffffffffffffffe6d8107576410000f5f000dbb8003d7c000df7ffffffffffffd0a7064d4db8edae3d7f5b36ef6b8f5fd1db7dfdf7effefbf7ff7dfbff9ffffe3241c418a0e10c907107440c2
  | 0, 11 => 0xe6df1df3af8f79b7c77c5df9ed98bd93467695662f64d13772bfffffffffffffffffffffffffffffffd6cdbbfffffff576df7f92fe27c57f0be4bf89fe27e100000000000003241c4151030bf7bfbffddff7fdefefffedfef620f44d08da15883d13444dc2
  | 0, 12 => 0xfbbffb7dfff7feeffedfeffeffffc283ffc9116b8000d9d80016ef3ecf7efdf5bbcfb3fbefbf48860984081052218260208205bb8503df92216ee140fef9047befdffdf7effefbf7ff3fffffffffff081020ffffffc241041f25fc4f8afe17c97f13fc4fc2
  | 0, 13 => 0xf92fe27c57f0be4bf89fe27e17fffffffffffffff0a08c80003ffe141ffe488e6d8107576411ffffffffffffffffffe3208200000000000000000000e6fbefa14e0c98d5c3a853832626dc740012ac000b570004ab0000bafffffffffffffd221826220820
  | 0, 14 => 0xf92fe27c57f0be4bf891804007ffffffffffffffffffffffffffffffffffffffffffffffffff48860984081052218260208201920e20c507086483883a20617ffc283ffc911fff0a0fffc823803c01c01e00e00f007101e016b8f5fd6c8105ae3d7f476820
  | 0, 15 => 0xa6d31dc3ac0f69b4c7701dc1efddffdbefffbfc53e32ea6fc76910c13081020a44304c041041cdbe3be75f1ef36f8ef8bbf3d06d01d83a80f41b407601d81effffffe72a3c5ffffff9d923896ef3ec0000005bbcfb0200001fffffffffffffffffffffffff
  | 1, 0 => 0xfffffffe57f8bffffffff27f17c97f12002001f25fc48402003ffffffffffffb5c7afecedbeffffffffffffff36f8efabbf3d5bbcfb3dfbf7d6ef3ecfefbeffc97f120d603bf25fc4846e0750a7064c6ae1d429c193136e3bfffffffffffffffffffbbbf3d
  | 1, 1 => 0xffffffc204083f7bfbf0904107c97f13e2bf85620f44d91370be4bf89f15fc2f92fe27f89f85cdbe3be75f1ef36f8ef8bbf3de6df1df3af8f79b7c77c5df9effffffffffffeb779f60c000016ef3eca58b575bbcfb2aacbaffff6a9fffa547ffdaa7fffa28
  | 1, 2 => 0xffffffeb66ddfffffffabb6fbadde7d8000000b779f604000039b7c77cebe3de6df1df177e7bfff0a0fff2447ffc283fff20859aceb3d73f5d66b3acfeb3eb8003d7c0036ee000f5f00037dffffffffffffffffffffffffffffffff8408107fffffe120820
  | 1, 3 => 0xffffffc204082d71ebf01041000000000000009470a02624823933c37cc9e35e4cf0df165e6a000000000000000000000000000000000000000000002220617fffffffffffeb779f60c00000000000f7efdf0000003dbefbfffffffffffffffffffe320820
  | 1, 4 => 0xfffffffffffffffffffffffffffffffffffffe230956595975fffffffffffffffffffffffffe85383263570ea14e0c989b71dffffffc204083ffffff09041029ce5d9cf5ebea73976737df7c0000000000000000000000001ffffff8408107fffffe120820
  | 1, 5 => 0xfffffffffffffffffffbbb6fbdae3d7f5b36ef6b8f5fd1db7dd75b39af94fe25d6ce6bfc8fc56b8f5fd6cdbbdae3d7f476df7fffffffffffffe4bf891804007c97f13e2bf85f25fc4ff13f0beeffedf7ffdffbbffb7fbffbfffffff8408107fffffe120820
  | 1, 6 => 0xffffffffffffffffffffffffffffffffffffff6b8000d9d8003fffd77fffebdffff5dffffe7bfff0a0fff2447ffc282320000fd6fe6fe57f8bf5bf9bff27f17ffc283ffc911fff0a0fffc823ffffffffffffb5c7afecedbeffff0a0fff2447ffc283fff208
  | 1, 7 => 0xffffffeb66ddfffffffabb6fbadde7d9efdfbe230956595975fe4bf89f15fc2f92fe27f89f856b8000d6c0005ae0003476000fdefefc204083f7bfbf0904107ffffffffffff4886098882083ffffffad9b77ffffffeaedbeffff0a0fff2447ffc283bbb208
  | 1, 8 => 0xe6df1dce5478b9b7c773324717ffffffffffffffffff8cee0f7f7bfbffddff7fdefefffedfee3241c418a0e10c907107440c2fffffffffffffffffff1904107fffffffffffe0da03b08ec0f69b4c770eb03da6d31dc07707bfff6a9fffa547ffdaa7fffa28
  | 1, 9 => 0x7ffe7dbffdfbffff9f6fffdf7ffffffffff4a8ffffffffff450b779f67bf7efadde7d9fdf7dfffffffffffffffffffffffffffffffffffffffffffffdddb7dfffffff5a74a8ffffffd753451f259c4f8a7e17c96713fc47c2
  | 1, 10 => 0xfffffff3af8f7ffffffcddf9efc97f13e2bf85f25fc4ff13f0928e1405264884a38501712410b779f67bf7efadde7d9fdf7df5bbcfb00000016ef3ec0800007fffffffffffffffffffffffff803c01c01e00e00f007101e01cdbe3be75a14736f8ef8bba28
  | 1, 11 => 0xffffffffffffe910c131104107c97f13e2bf85f25fc4ff13f0bffffffffffffffffffffffffeb779f67bf7efadde7d9fdf7dffbbffb7dfff7feeffedfeffefffffffffffffe8538326a6dc77ffffc9ffffcafffff27ffff95fffffffffffffffffffffffff
  | 1, 12 => 0x4a3850149922128e1405c49047ffc282100001fff0a08480003fffffffff4a8e6df1df577451ffffe4ffffe57ffff93ffffca5bbcfb3dfbf7d6ef3ecfefbeffffffffffffffffffff8c82083ffffff081020ffffffc241041fffffffffffffffffff332d35
  | 1, 13 => 0x4a3850149922128e1401800007c96713e29f85f259c4ff11f096ef3ecf7efdf5bbcfb3fbefbfffffffffffff8000000200000f92fe27c57f0b803c01d407805ae3d7f5b36ef6b8f5fd1db7de931c378c9a35a4c70de065a6bfffffffffffffffffffffffff
  | 1, 14 => 0xffffffc204083ffffff0904105eb1f3672a3c57ac7cd9d9238bffffff081020ffffffc241041ffffffe75f1efffffff9bbf3d5318b218c95294c62c86669657ffffffffffffcdbe3b8882083ffe141ffe488fff8507ffe411ffffffad3a547fffffeba9a28
  | 1, 15 => 0xffffffffffffc001ebe1006fbfffe7dbffdfbffff9f6fffdf7fffffffffffffffffffc641beeb779f67bf7efadde7d9fdf7dffff8507ff9223ffe141fff90401480c80d403a052032006c076f58f9b3951e2bd63e6cec91c559ce9bce6d5ad673a6f332d35
  | 2, 0 => 0xffffffffffffffffffffffffffef7f7e102041fbdfdf84820800000000000000000000000001efbf7ff7dfbffbefdffcfffffffffffffffffe931c3791969afc9426fe2896bf2509bff108d528e1405264884a385017124100000007bf7ef8000001edf7df
  | 2, 1 => 0xfffffffffffffdf7efff7fffffef7f7ffbbfeffbdfdfffdbfdfffffffffffffa0030044010000000000000000000000889208fdefefff77fdf933c37d5979aadde7d9efdfbeb779f67f7df7fffffffffffffe6df1df577e7bcdbe3be75f1ef36f8ef8bbf3d
  | 2, 2 => 0xfffffffffffff9b7c77d5df9edae3d7f5b36ef6b8f5fd1db7dfffe1415a6488fff8505752411fffffffffa547fffffffffa28fd6fe6fe57f8bf5bf9bff27f17fffffff2bfc5ffffffff93f8ad71ebfad9b77b5c7afe8edbeffffebb8408107fffaee120820
  | 2, 3 => 0xffffffffffffffffd77ffff9eac96711e29f84b259c47f11f0bffe141ffe488fff8507ffe411ffffffffffffdae3d7f676df7ffffffffffffffffd77dddf9e80000000000000000000000002d71ebfad9b77b5c7afe8edbef4886098408105221826020820
  | 2, 4 => 0xfbbffb7dfff7feeffedfeffefd2218261020414886098082083fffffffffffffffffffffffffffffffffffffd883d13644dc2a447afc206dde911ebf0106fbffffffe146051ffffff84a60a3f5bf9bf95fe2fd6fe6ffc9fc5fff9f6fff7effffe7dbfff7df
  | 2, 5 => 0xfffb54c204083ffed530904107fffffffffffe0da03b08ec0f6d71ebfad9b77bde7efeaedbeffffffffffffff36f8efabbf3d5bbcfb3dfbf7c0a406410d80effffaeffffd7bfffebbffffcf79b6041cea408e6d81071764100000007ae7eb8000001ed67d7
  | 2, 6 => 0xfff8507ff9223ffe141fff904000006c00006a00001b00000d40a406406a01d029019003603bffffe4ffffe57ffff93ffffcaffffffffffffc0000001002ebdae3d7f5b36ef6b8f5fd1db7dfffffffffffffffffffc6410414886098408105221826020820
  | 2, 7 => 0xfffffffffffffffffffbbb6fba51c280a4c9109470a02e24823fffffffff4a8ffffffffff4516b8f5fd6cdbbdae3d7f476df7ffffffc206ddfffffff0906fbadde7d9efdfbeb779f67f7df7d28e1405264884a38501712410b779f60000002dde7d8100000
  | 2, 8 => 0xfffb54fffd2a3ffed53fffd147fffaeffffd7befbe3bfbffcf6f79fbfbddbf7bde7efeeedbee2201441080a108805104440c2fffff27ffff2bffffc9ffffe57c94203e28901f25080ff10802d712adad8b57b5c4ab68ecbaffffffffcaff17fffffffe4fe2
  | 2, 9 => 0x592ce23c53f0964b388fe23e12dde791efdf94b779e47f7df2bfffffffffffffffffffffffffffffffffffffa10c080a89208fbb8507df9223eee141fef9047fffffffffffe0da03b0880083fffffffffffff7df1dfdffe7bfff0a0fff2447ffc283fff208
  | 2, 10 => 0xe6df1df3af8f79b7c77c5df9e8000001efdfbe000000595975fffffffffffffffffffffffffe3241c418a0e108805106440c2b5c7afeb66dded71ebfa3b6fb800000000000000000000000039b7c77cebe3de6df1df177e7a0880090400100220024020020
  | 2, 11 => 0xa4400042000029100010100007fffffffffffffffffffffffffecffc9f37fcafb3ff27f9bf94b779f67bf7efadde7d9fdf7dfb5c7afeb66dded71ebfa3b6fbffffffe5222c5ffffff95923880000003141c20000000c88184b359d67ae7ebacd6759fd67d7
  | 2, 12 => 0xfffb507ffd223ffed41fffd045ae3d7f5b36ef6b8f5fd1db7dd6ef3ecf7efdf5bbcfb3fbefbfffffff8408107fffffe120820fffffffffffffffffffffffffadde7d9efdfbe000956080175fffffedffffdffffffb7ffffbffffffffffffffbefdffabbf3d
  | 2, 13 => 0xfffffffffd2a2d71ebfb3b41000018240020400006090002083ffffffffffffe6df1df577e7bffffffffffff80000002000001920e20c507086483883a20617fffffe72a3c5ffffff9d9238bffffffefbf7ffffffffbffffe23095652c5ab88c25594565d7
  | 2, 14 => 0xffffffc3ac0f7ffffff09dc1e8003d580036ae000f56000375fffffffffffffe6df1df577e7bfffffffffffffffffffffffff5bbcfb3dfbf7d6ef3ecfefbeffffffffffffffffffffeeee8a3ffffffffffffb5c70deceda6ab779f678a7e12dde7d9fc47c2
  | 2, 15 => 0xfffffffffffffffffffffffffffffffffbbfefffffffffdbfdc6483883141c21920e20e881841040800820400410200300000fffb54fffd2a3ffed53fffd147befdffdf7effefbf7ff3fffffeeffedf7ffdffbbffb7fbffbffffffffffffffffffffffffff
  | 3, 0 => 0xe6fbeffffffffffffffffffffeeefcf7ffffffffffffe00f007501e01ffffffffffffdae3d7f676df7ffffffffffffc084040104804736f8ef9d7c7bcdbe3be2efcf7ffffff4a3428ffffffd3534517bcfdf8408105ef3f7e120820
  | 3, 1 => 0xfff8507ff9223ffe141fff9047befdffdf7effefbf7ff3fffff8a7c65c6be1de29f197137e3bfffffffffffffffffffffffffffffffffffffed712adb3b2ebfffffffffffffffffffdddb7dfffffffffffeafffffffffffd5ffffffffffff88805106440c2
  | 3, 2 => 0xffffffffffffff7bfbfffb7fbfffffffffffff6b8f5fd9da0816ef164f7ee9d5bbc593fbee3bfffffffffffffffffffffffff5bbcfb3dfbf7d6ef3ecbab2eb8003d7c0036ee000f5f00037dc6483883141c21920e20e88185ffffffffffff8000000200000
  | 3, 3 => 0x482840141120120a1005c01007ddff93efff95f77fe4ff7ff2bffffff081020ffffffc2410414886098408105221826020820ffffffc204083ffffff0904107fffffffffffe052032086c076910c13081020bd63e6cac91c5ffffffffffffd221826220820
  | 3, 4 => 0xfff8507ff92201b404011d8047fffffffffffffffffffffffffffffffffffffb5c7a26cedb85f25fc4f8afe17c97f13fc4fc2fff854fff92a3ffe153fff9147ffffffffffffcdb832eaedc77e4bf89f15fc2f92fe27f89f85f67fe4f9bfe57d9ff93fcdfca
  | 3, 5 => 0x3b9ed534d4d147ffffffffffffffffffeeefcf7e4bf89f15fc2f92fe27f89f85cdbe3be75f1ef36f8ef8bbf3dfffffffffffff9b7c7791969afffc283ffc911fff0a0fffc823fffffffff4a8ffffffeeed040000000000000251c280989208
  | 3, 6 => 0xfff8507ff9223ffe141fff9047fffffffffffeb779f65d5975c000000f7efdf0000003536e3a0da03b07501e83680ec03b03dfffffffffffffffffffffffffffffffffffffe000f5f08037dfffffffffffff04c00d846406bfffebbffff5effffaefffff3d
  | 3, 7 => 0x6d01d83a80f41b407601d81ead9c790e6cb94b671e43f34b2bffffffffffff1920e20600001ffffff8408107fffffe1208200000a200005080002880000617ffffffffffff6b8f5f8882083e4bfbff15ff7f92fefff89fee0000000000000000000000000
  | 3, 8 => 0xb5c70deb668d6d71c37a3b69a8003d7c0036ee000f5f00037dfe4bf89f7ffdff92fe27fbffbfffffffffffff800006c200035e6df1df3af8f79b7c77c5df9ef73daa6b4e951dcf6a9aea68a16ef3c8f7efca5bbcf23fbef949470a0000000251c280100000
  | 3, 9 => 0x5bbcfb3dfbf7d6ef3ecfefbeffffc2efffc97bfff0bbfffc8f7ffffffffffffffffffffffffe0000000005ab80000000005d7b927e26c56f0ae49f89ba26e17ef7f7e102041fbdfdf8482083e4bf89f15fc2f92fe27f89f85ffffffffffff80025582005d7
  | 3, 10 => 0xfffffffffffffdf7efff7ffffadde7d9efdfbeb779f67f7df7c0000003141c20000000c88184042020011004010808000900800000031ab874000000c4db8efffffffffffffffffffffffffed71ebfa91b62b5c7afe8c9bc5f35fd6faefebfcd7f5bfd6fd7
  | 3, 11 => 0x4a3850149922128e1405c49047ffffffffffff4886098882080000000f7efdf0000003dbefbfffffffffffff800386c200d35ffffffffffffffffffffffffffc97f13e2bf854006008802000000000f7efdf0000003dbefbff251c4f8a2e17c94713fc42c2
  | 3, 12 => 0xffffffc204083ffffff090410000006c00006a00001b00000d7fffffff95fe2b5c7afecc9bc5fffffffffffffffffffffffffffffffffffffc001e881006e17fffffe102041ffffff84820806483883141c21920e20e88185fffffffffffffffffff332d35
  | 3, 13 => 0xfffffffffffffffffffffffffffffffffffffea739767b7df7ed71ebfad9b77b5c7afe8edbeffffebbffff5effffaefbbbf3dfffff27ffff2b9b7c41d5df847ffffffffffffffffffffffffffff3edffefdfe6dc197576e3bfff1e4fff2e57ffc793fff2ca
  | 3, 14 => 0x208100080000736f8839d7c11cdbe20e2efc23fffffffffffff7dfbffdfffffffffffffffffffffffffffffffffffffffffffffffffbbb4107ffffff19346bffffffc4cb4d7ffffffffffff0440048440041ffffffffffff8000001a9b71d
  | 3, 15 => 0x16ce3c86e69657ffffffffffff6b8f5fd99378bffffffffffff00000004000016b8f5fd6cdbbd26386f032d35fffffffffd2a3ffffffdddd147fffffe102041ffffff959238bffffffffffffffffffffffffeb779f67bf7ef8042049212515
  | 4, 0 => 0xf5cfaffb67ddfd73ebfe7b7fb80000014b16ae000000515975ff7bfbffddff7fdefefffedfeff779f6fbf7effdde7dbfdf7dfffffffffffffffffffffffffffffe793ffdf95fff9e4fffdf2bffffffffffff0084092424a2a00000003500e800000001b01d
  | 4, 1 => 0xf92fe27c57f0be4bf89fe27e17ef7f7ff2bfc5fbdfdfff93f8ad71ebf8c9a35b5c7afe065a6bffffffe75f1efffffff9bbf3dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000f5f0008100003d7c000820
  | 4, 2 => 0xe6df1df3af8f79b7c77c5df9efef7f7ffbbfeffbdfdfffdbfdfffffedffffdffffffb7ffffbe0000007bf7ef8000001edf7dfffffffeb66ddfffffffabb6fbffffa83fffd11fffea0ffffc23fffffff954a0ffffffffc9441f77ff6fbffeffddffdbfdffdf
  | 4, 3 => 0x2d5c0000000002ebd8c3d5b4b36af630f56d15b75f9b7c77cebe3da4c70de065a6bfffffffeeffbfffffffff6ff7fffff27ffd223ffffc9fffd047ffffffffffffffffffffffffc000000f7e4880000003dbe4103241c418a0e10c907107440c2
  | 4, 4 => 0xf9afeb7d77f5fe6bfadfeb7ebfbefdff5b36efefbf7fd1db7dfffffffffffffffffffffffffffff9f6fff7effffe7dbfff7df00070d80068d4001c3600069affffffffffffffffffffffffffffffff081020e6df1dc041041ffffffffffffffffffffffa28
  | 4, 5 => 0xfbbffb7dfff7feeffedfeffeffffffff5236c5ffffffd5937881300360c803504c00d806406a0da03b07501e83680ec03b03d0007af8006ddc001ebe0006fb822002410004008800900800806481003140801920400e88000000f44000da10003d10000dc2
  | 4, 6 => 0xfdefefeb66ddff7bfbfabb6fbfffffffdf7efffffffff7ffffe800c01001000a003004001001ffffffffffffffffaefffff3dfffffffffffabfffffffffff5004204909142a0108124049457ffffffc81e20fffffff341e41fff9f6fff2447ffe7dbfff208
  | 4, 7 => 0x16ef3ecf14fc25bbcfb3f88f85ffffffc64d1afffffff132d35
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b000007800006c0001e38007fffffc000001ffffff0000000c00601ac19303001806fe19600378f600f36780c0018006003f80fe07c07f03e03f81a0064063070e39c3c798c1c38e0e3cf0c7060e00000031c183800000003600600f00180d80183c7003
  | 0, 1 => 0x31c183eb664ccc7060fbfb65980063c0000d980000000000003ffc001ffe000fff0007ffe0018c1c3800000063070e0000000000c780001b300031e00001867fffffc03cd9fffffff0000c331839f1ce1efcc60e7c77f1ef8638307d6cc9998e0c1f436cb3
  | 0, 2 => 0x31c183806000cc7060e00300180de3d803cd9e0378f60f1cd3fe03f81f01fc0f80fe07f81f8063e307d6fc9998f8c1f7f7cb30000007fffffc000001ffffffe3000039c00018c0000efe00000000018c183000000060618600378f600f36780060c000030c
  | 0, 3 => 0xffffffffffffffffffe00000000063c0000d980018f00f00d33f83ff0000000fe0ffc000000000000000000000000003c0000ffffff8001833fffffe0001867fffffffffffe000000000000006f1ec01e6cf01bc7b0000001f01fc00003607c07f00000000
  | 0, 4 => 0xc60e7c0001b031839f01e01a000de3d8000c180378f60000c30c00601ac1930300180686196003000600c00180c00183c6003c60e1c73878f3183871dfc79e7ffffffffffff8c1c38e0e3cf3ffc001ffe000fff00070700018c1c3800030663070e000030c
  | 0, 5 => 0x67073e0a40d999c1cf82020d33fffffe01e6cfffffff800c007ffffffffffff98e0c1f436cb301b003007800c06c00c003001e71f3e0a4cd999c7cf82f24d33fffffe0006ccffffff87806980018f000036600063c0000000
  | 0, 6 => 0x31f1838000000c7c60e0000007f07fe0000d99fc1ff80000000000000000000000000078000003600600f001800000000000031f183eb7e4ccc7c60fa1b65998fefdf5bfffe639b37d0dbeffffc60ffff933fff183ffff966000000c60c180000003030c30
  | 0, 7 => 0xc780001b3000306000018618f8c1f5bf266638307d0db2ccc00601a019003001806f81901ffe30700f001fff8c1c3c7003ffffff807800ffffffe00000000de3d803cd9e0378f60000c30003ffe001fff000fff8001ffe0018c000036000063003c0340
  | 0, 8 => 0xc60e1c000000318387000000000de3d803cd9e0318360018c3fffffffffffffffffffe86d96600183000030600060c000030cc7be7f00000031ef9fc0000007f07fe3fc3ff9fc1ff8f0e3ef006000c018003018003000c007ffffff00f001ffffffc006003
  | 0, 9 => 0xfe4384ff864c3f9fff3ffcffe7c07f00000d81f01fc00f00d00c7c60e01e00031f183878e001fffffffffffffffffffc3ffff01800363660cc06000d81b619fc07f03e03f81f01fc00000003f80600000000fe018000000018f7cfee7ff7fe3df3fb838f3c
  | 0, 10 => 0xfe0ffc7f87ff3f83ff1ffc7fe7ffffffffffffef9f3ff0fbeffffffffffffffc600007070000001ff8000ffe0007fe0000ffcffffffffffffc00000000000000c0018030006030006001800f183871ce1e3cc60e1c7071e7873e3c718f0e19cf8f1c7c70c3
  | 0, 11 => 0xc6000073860c3180001c1c6181b18ce344f2186c6338d027233ffc601fff930fff1807fff961ffffffd6cc99fffffff436cb3c00e607007b03003981de07a0000000000000073e3c71f1c30fe73f8ffd9ff3f9cfe3ffedfe6600300d00c801800c03400c80
  | 0, 12 => 0xf80fe07c07f03e03f81fe07e07ff8003ffc000638000d0d800006f1ec01e6cf01b003078e007ffe70ffffc99fff9c3fc3fcb300000000000000000001e000063c70fb9f3c7f8f1c3ee0fbcffffc60e000000fff1838000001f00300f80c807c00c03fc0c80
  | 0, 13 => 0xf80de07c07f03e03781fe07e07ffffffffffffffe0000000003ffc001ffe000c600007070001fc1ff8ff0ffe7f07fe00000000000000000000000001ffffff80060c0000c180018300000c300031ec0006cf000c7b000069fffffffffffffff21c27c38cb0
  | 0, 14 => 0xf80fe07c07f03e03f800000007fffffc03cd9fffffff0f1cd3ff80601fe1930fe01807ff1961fc8709ff0c987f21c27c38cb039ffff8c79f3ce7fffe3e39e7ff00003fc0001fc0000ffe0003003801c01e00c00e007001e00638307d6c00018e0c1f436000
  | 0, 15 => 0xfffffffffffffffffffe1fffffcdffdbe3ff9f801c30e003c33f93ff3fe1ffcfe4ffcf871ff8001830c60f1e00060c3030f3c07f01f83f80fc1fc07e01f81fffffffc63c387ffffff101820c06f1ec00000001bc7b0000001ff8307ffcc99ffe0c1fffecb3
  | 1, 0 => 0xfffffffc07f03fffffffe07e07c07f00000001f01fc00000003ffffffffffff3001806861961ffe307fffc99e300003838c30000c600001b000031801e01a07c07f001fc07ff01fc000fc0fc0000000000000000000000001fffffffffffffffffff838f3c
  | 1, 1 => 0xffffff8000003e73f8e0000007c07f03e03f80600300d003203e03e01f01f00f80f807f81f018c1830e70f1e63060c3838f3cc60e0073878c3183801c1c7987fffffffffffe0378f6000000006f1ec01800301bc7b000c007ffe709fffc987ff9c27fffcb0
  | 1, 2 => 0x31fdfbeb664ccc7f7efa1b65980063c00000000018f000000031ff87fcffe3fc7fe1ff07fe7f8f6000e7f00063d8003bff000000c600001b000031801e01a000ffffc03fffe03ffff001ffff180001ce1830c6000077f186063fbf700000018fefdc000000
  | 1, 3 => 0xffffff8000000c7060e00000000000000000019c7cf82f24d33003801cc1e30c00e007061e6003e00700f00180f801c0070030000007f864c0000001fffe79ffffffffffffe0018f000000000039f1ffffff000e7c7fffffffffffffffffffff8c1c000000
  | 1, 4 => 0xfff183fffe4cfffc60fe1f659ffffffffffffe030006001800f1ef9fdcffeffc7be7f77ffefe709b311803861c26cc440038cfffdfb8000003fff7ee00000000c60d8030c1e0318360018c3c07f9fe01e6cf01fe7f800e69f8c1cf800000063073e0000000
  | 1, 5 => 0xfe0ffc7f87ff3f83ff1a1865818e0c1c00000063830700000001931920e06f0064c6487f06e0638307d60c9818e0c1f430cb0fffffffffffffe03f800000006007003803c01801c00ef03c03e6c60df1f903f9b1837f8f907ff9fff0000007fe7ffc000000
  | 1, 6 => 0x31fdfb8079b3cc7f7ee1e39a7ffffffffffffe638000d0d8003ffc001fff830fff0007fff861ffe000fff0007ff8000000000fe4ffcff87ff3f93ff3ffc7fe7ff801fffc007ffe007fffc00ff83ff1fe1ffc3001806861961ffe00000f0007ff80003c7000
  | 1, 7 => 0xffffff806000ffffffe00300180d801803c006030006001800fe03f80000000f80fe00780000638000d6c00018e0003436000f9cfe38000003e73f8e0000007fffffffffffffc9ff9f0e3ff3fffffe000000ffffff8000001ffe000fff0007ff8000000000
  | 1, 8 => 0xc60e1c0c7870f1838703e3861ffffffc03cd9fffffff001c03c0031818c1ef0000c6067e1ee07003c01800e01c00f007c00c0fff183fffe4cfffc60e0000007fffffffffffe0fe03f00fc0ffffce7ffff93ffff39ff87f97fffe70ffffc99fff9c3ffffcb3
  | 1, 9 => 0x39f1838c7840ce7c60e203841fff801bffc007ffe006fffc00fffc60fffe000fff183fffe0000378f600f36780de3d800630f300df86b07ff0c037e1bf87fe7ffffffffffffffffff001800ffffffe5266ccffffff9010619f00000f800007c00003fc0000
  | 1, 10 => 0xc60e7c73878f31839f1c1c79e1806f03403f80601bc0df03f0338f9f1fe7ffcce3e7c7ff3ff80378f600036600de3d83c034c01bc7b7f864c006f1ede1c65818e6fdf5b3ffe639bf7dfdbfff07f80fc1fe03c1fe03f00fe078c1c38e7000063070e3838000
  | 1, 11 => 0xfffffffffffffffce1fe1fe59fc07f03e03201f01fc0ff03203fffffe01e6cfffffff800c61e03600000f00000d80003c7000f801807c06403e00601fe06407fffffffffffe0018300000c33ffc601fff900fff1807fff90063fbf7d6ffff98fefdf7f7fff
  | 1, 12 => 0xce0e7c1481b333839f05e41a67ff8000000001ffe0000000003ffffffffe000c60e1c7070001fc0300ff0c807f00c03ff8c8001bc630079b0c06f18c1e39a1ffffffffffffffc1ff80000003fffffe0006ccffffff8000699ffffff00f367ffffffc000000
  | 1, 13 => 0xce3e7c1499b3338f9f00000007c06303e00d81f018c0ff00d0000306000060c000c180780619ffffffffffff80073e000034cf80fe07c07f03003801c0078018f8c1f5bf26663e307d0df2cc0000018c18300000006061861fc1ff8f80fe67f07fe3fc0fcc
  | 1, 14 => 0xffffe38000003ffff8e0000007ff9f3ffff3e7ffe7cfffff3cf1ef87c000000c7be1f0000001ffffffe70f1e7ffffff838f3cf7cf9f98e1c3fdf3e7e6071c7fffffffffffff8c1c380000003ff0001ff8000ffc0007ffc001ffffff2933667fffffcbc934c
  | 1, 15 => 0xffffffffffffc003ffe0007fffffe3c3ffcd99fff8f0fffcd33fffffe01e6cfffffff800069e0318f600c36780c63d83c634ffff0007ff8000c7c001bfb80000d801803c006036006001c00f1ec99dcff8f3c7b26777ff8e61060c0ce3c7804183033f1c70
  | 2, 0 => 0x1bc7b637fbfc06f1ed9fbfbf98e6f1c000000639bc70000000000001fe19300000007871961ef9f3ff7cf9ffbe7cffc3efbfffffffffffffc0000018186187c000ffe0007ff0003fff000ff38c000526000ce30001792000000000fffc998000003fffcb3
  | 2, 1 => 0xfe0ffc7f87ff3d83e71e1c7de7c07f03f83fe1f01fc0ffc3fc3fffffffffffff8038078019000000000000000000000bc934cf9cfe3ff67fcf003801c1879800de3d803c0060378f60f1c00ffffffffffffffe4f9cf871f798f7c3ee7ff1fe3df0fb83ff3f
  | 2, 2 => 0xfffffffffffff180001c1c61818c0c1b5b3266630306d0db2cfffc000526000fff0001792001fffffffff0007fffffffff000fe4fe4ff87fc3f93f93ffc7f87fffffc000d81ffffff0f00d00c7060fad800331c183e86c007fffc380000007fff0e0000000
  | 2, 3 => 0xfff183fffe4cfffc001fffe181c06f00600f80701bc01f00f00c7c001ade00031f0006fee001ffffffffffffffe1c3fc3ecb3ffffffffffffffff871c1c79e00073e0000d98001cf80000d33ff0e1fff9933ffc387f87d966608301d60c981820c07430cb0
  | 2, 4 => 0xf80ff87c07f33e03fe1fe07e67f01c23fc3261fc0708f0e32c3e03fe1fc1ffcf80ff87fe1ff9ffffffffffff9800c03400c80fe4fffff87ffff93fffe1c7ffffffffc04c019ffffff0024033e13f83fc1ff0f84fe0ffe1fe1fff8f6fff367fffe3dbfff34f
  | 2, 5 => 0xfff3848000003ffce120000007fffffffffffe0c003800e00f0c7060fad993339f1e3efef9e7ffffffffffffe3070e000030c01bc7b0079b3c06c06c003807ffff0e3fffc79fffc38ffffcf3180001ce0000c600007070000000000fecff98000003ff6ff3
  | 2, 6 => 0xfff0007ff8003f80001ffc00000f80fc03c07e03e03f001c0fc06c06c01e00f01b01b000e01ffc1fc0ff0fe07f07f03ff8fc0ffffffffffffc0000000007ff98e7fff5b3ffe639fffd0dbffffffffffffffffffffff8719618c0408e70c186301023838c30
  | 2, 7 => 0xfffffffffffffffc60fa1b659e7ff3fca7cd9f9ffcff2f3cd3ffffffe01e000ffffff878e000638307d6cc999800c03430cb0ffffff8001b3ffffffe0001a7e7df3f8a7cd9f9f7cfe2f3cd3c00f1e00066cc003c78078269803600600000000d8018000000
  | 2, 8 => 0xfff384fff8003ffce13fff8007fff0e3fffc79ef9c38f0fbcf0e7c78fbdf9f339f1e3efef9e663830710c08198e0c1c406083ffffe07ffff03ffff81ffffe07c00003e00001f00000ff00000c7000dad800331c003686c007fc1ff8f80fe07f07fe3fc0fc0
  | 2, 9 => 0xc80e601401b032039805e01a000d800003c0000360000f1c003f83f81fe1ff0fe0fe07ff1fe1ffffffffffffe3070e080830cf9b0007c78003e6c001fe38007fffffffffffe0fe03f0000003fffffffffffff7ce1c787de79ffe301fff0807ff8c07fff080
  | 2, 10 => 0xc60e1c63078f318387181879e0000003fffffe000000d0db2cff83e71fe1f3cfe0f9c7ff1f7873e3c718f0e198e0c1c40608331c183eb664cc06000d81b6199c20c046002007083011000203183871ce1830c60e1c70718600fe00f07f01983f803c03f033
  | 2, 11 => 0xfe40007f80003f90001e1c0007ffffe3fffff9fffff8ffffff3f83ff1f21fccfe0ffc7f91f9873fbf718f3e79cfefdc7c73cf31c183ffe64ccc7060fe1f659ffffffc430207ffffff101820c000001fff9f30000007fff9e60318c600c36180c63183c6343
  | 2, 12 => 0xfff3807ffe403ffce01fffe4018e0c035b3260638300d0db2c006f06c01e60f01bc1b078e61fffffff2900007fffffc808000fffffffffffff1ef9fddfffbf80de3d803cd9e0018f60000d3fffc60dfff903fff1837fff907fffffffffffffbe7cff838f3c
  | 2, 13 => 0xfffffffff8000c7060fa1b0000001c2400326000070900032c3fffffe01e6cfc60e1c0000619ffffffffffffe701020808000fff3e79cf870fffcf9e7e7861ffffffc63c387ffffff1f1c30ffffffe01860fffffff800c61e0318f600c36780c63d800634f
  | 2, 14 => 0xffffff807803ffffffe0038078007fd8003f9e001ff60003f3cc7f7efadffff000c186061e79fc9ff9ff0ffe7f27fe7ff8ffc01bc780079b3006f1e01e39a67ffffffffffffffffffe0e0003ffffffffffff31c000686d8600018f000036000063c03c0340
  | 2, 15 => 0xffffe3fffffcfffff8ffffff9ff07fe3f83fe1fc1ff8ffc3fc0e7c60e31e10339f1838f8e1061060c008306004183003c1040fff180fffe4c3ffc603fffe5818e6cdf5b3e7e639b37d0dbeffe6ffedf1ffcff9bffb7f8ff9fffe70ffffc99fff9c3ffffcb3
  | 3, 0 => 0x1e39a7fffffffffffff8f7cfee0e3cf3ffffffffffffc00e007001e01ffffffffffff80c001b036c33ffffffffffffc18c07000480667070e3bc3c799c1c38e0e3cf3fffffe42060cffffff901061873e3c70000001cf8f1c000000
  | 3, 1 => 0xfff2047ff8003ffc811fff8007be0c1fdf3267ef8307f0fb2cf003861c01e0cc00e187001e19ff9fffffcfffffe7fffffefffffffffffffffcc7000da1b00198fefdf5bfffe63fbf7d0db2cff83ff1fe1fc0fe0ffc7ff1f81ffffffffffff98e0c1c406083
  | 3, 2 => 0xfffffffffffffe73f8fffb7f9ffffffffffffe638307d0d800006c00001e00001b000078e001fffbf7fffffffffefdfffffff01bc7b0079b3c06f1ec00300180073f8003dfe001cfe0003dfc0001800000c00000600780081ffffffffffff80f801c007003
  | 3, 3 => 0xc80e601401b032039805e01a018d8c0343f200636300df1f203fffffffe1930fffffff871961fc87090000007f21c24000000ffffff807800ffffffe003801ffffffffffffe036036001c03ff90e13fe1930fff3e7ffff9e7ffffffffffff9820c07430cb0
  | 3, 4 => 0xfff0007ff80001fc00001f8007f07fe39c3df9fc1ff8efe3df3ffffffffffff31c180686d901f01fc0f80fe07c07f003c0340fff004fff80c3ffc013fff8187ffffffffffff8c1830e0e0c33e03ff1f01fccf80ffc7f81f99fc7ff8f93fe67f1ffe3fc9fcc
  | 3, 5 => 0x3f9fff3ffcffe7f07fe3fc3ff9fc1ff8e0e3cf3e03f81f01fc0300de06f81f81801c30e60f1e60070c3830f3cfffffffffffff1838718186187fff3e3ffcd99fffcf8fffcd33ffffffffe000ffffffe86c000000000000000001e3c03c134c
  | 3, 6 => 0xfff0007f80003ffc001ffc0007fffffffffffe0378f6001800c000001ffffff0000007071e780f603e07f01f83d80f803f03ffffffffffffffffffffe1f7dfffffffffffffe00030700032cfffffffffffff01c003806c066036000c6fc1800d80033f7c30
  | 3, 7 => 0x7f00383f80cc1fc00e01f819ffffffce7cf9fffffff3f3cf3fffffffffffff39f1e38000001fffff80000007ffffe00000000001e3800070c00078e000061ffffffffffffe6383070000003e03ff1f01ffcf80ffc7f81ff80018f000036600063c000034c
  | 3, 8 => 0x31c0006b660c0c70001a1b6180007ffc000d9e001fff0000d3fe03f81fe1ffcf80fe07ff1ff9ffffffffffff80000fc00003fc60e1c73878f31838700001867f3ffe7fcfff9fcfff9ffe7ff006f18001e6c001bc60078e6819c7cf8000000671f3e0000000
  | 3, 9 => 0x1fc7b8079b3c07f1ee1e39a7fff801fffc067ffe007fffc0cffffffffffffffff183ffff966001cf8000fff80073e0000fff3801e06c06700e00781be06607c07f00000001f01fc00000003e03f81fe1ff0f80fe07ff1fe1ffffffffffff80063d800034f
  | 3, 10 => 0xffffffffffffcc7366fa1b7df80df3f803cd9e037cfe0f1cd3c00000031e1c30000000f8e1860fe03f01f00783f80fc00f00f00000073878f0000001c1c79e7ff8c1fffc007ffe307fffc00cc7060fa0190031c183e801901f01fc0f80fe07c07f03fc0fc0
  | 3, 11 => 0xc63e7c1099b3318f9f05e49a67fffffffffffffc87090000000000001cffeff00000077ffeffffffffffffff80070e0000f3cf9f183ff7e4cfe7c60fffbe59fc07f03e03f81f00700f003200000001fe1ffc0000007ff1ff9f003c0f800e07c00f03fc00c0
  | 3, 12 => 0xffffff8000003f83ff000000000000fc00007e00003f00000fffffffff01fc031c183e8019018f6006e7fc19e3d801bbffc33ffffffffffffc003f800007e07fffffc0000018f7cfe0000000e7c78e01e0c339f1e3878e087fffffffffffffffffff030c30
  | 3, 13 => 0xc7be7f0079b3f1ef9fc1e39a7ffffffffffffe0318360018c3cc7060fa1990331c183e80d907fffc38ffff1e7fff0e3838f3cffffe07ffff03183801c1c7807b07fe3dc3ff9ec1ff8ffe3ff3fff1edffe6cfc60c187070619ffe307fff081fff8c1ffff083
  | 3, 14 => 0x20c1801e082063070039c3c018c1c00e0e3c03fffffffffffff60f9c7871f79ffffffff0ffe7ffffffff8ffcfffffffffffffffffffa1b0007fffffc000001ffffff0000003ffffffffffff0640048070061ffffffffffff8000003838f3c
  | 3, 15 => 0x3fffffe7e79e7ffffffffffffe638307d003203ffffffffffff0000007871960638307d6cc998000003030c30fffffffff8003ffffffc1c0007fffffc000001ffffff1f1c30ffffffffff933ffffffffff9660378f600f3678000000000000
  | 4, 0 => 0xf1cf83fb67ccfc73e0fe1b7d980000035b3266000000d0db2ccc7378fad9ff331cde3efedfe7f378f6f8f367fcde3dbfc734fffff9fffffcfffffe7fffffdffffe303ffcd81fff8c0fffcd03ffffffffffff000000000000000000007f01f800000003f03f
  | 4, 1 => 0xf9ffe3fc7ff0fe7ff8ffe3fe1fce7f1fe03f81f39fc7ff03f00c7060f8c183031c183e0618618f7cfee70f1e63df3fb838f3cffbfff7fffffffefffdfffffffffffff5bffffffffffdfdffffffffffffffffffffff878e69e001fff0000000007ffc000000
  | 4, 2 => 0xfe4f9cff87cf3f93e73e1c7de7ce0c1ffb3267f38307ffdb2cfffffedffffcffffffb7ffff9e00000000f36780000003c734ffff183eb664cfffc60fa1b659ffff003fffc01fffc00ffffc03fffffff00000ffffffff80001837cf6e0ff67e0df3dbbc7f4f
  | 4, 3 => 0x7ffc0000000007ff98c0c1b433206630306d01b20f183871ce1e3c0000006061861fffffffecff9fffffffff6ff3ffffe07ff8003ffff81fff8007cfffdffbfffff3fff7ffdfffc000001ffe0000000007ffe0000360c600f06180d83183c7043
  | 4, 4 => 0xf98fe37c67f0fe63f8dfe37e1fbe7cff5b3267ef9f3fd0db2cfffffffffe6cffffffffffe69ffff8f600f367fffe3d83c734f000e1c00078f000387000079e7bfffffdfffffefffffffffffffffffe000000c60e1c0000001ffffffffffffffffffffff000
  | 4, 5 => 0x31bdfb687ff3cc6f7edbe3fe7fffffff403201ffffffd00320007000e0d803301c003806c0660c003807001e03000e003803c00018380064cc00060e00065983200241c00600c800900e00c0e7c00031e00039f0000f8e000001fc0000fe00007f00000fc0
  | 4, 6 => 0xf9cfe3eb664cfe73f8fa1b659fffffffdf3e7ffffffff0fbeffe00e01f01900f803807801901ffffffffffffffff0e3ffff3cfffffffffff03ffffffffffe000000000000000000000000003ffffffc01e00fffffff001e01fff8f6fff0007ffe3dbfff000
  | 4, 7 => 0x6f1ec0006c001bc7b0780681ffffffc60c187ffffff030c30
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 570 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 570 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 570 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 570 then wireAt i else 0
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
  | 5 => 11
  | 6 => 165
  | 7 => 768
  | 8 => 364
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb98d6120b0d56790a126167b84e1ca097c0fec0973d004786e3b5b616c5f08e7449801d6365ca5100d9d6c09
  | 6, 0 => 0x3086f0ce2f040a6f2e62ccce2e3caba12e36a0452c8b7cf32be9c13d2bb0892f2af78a82298df52428a9bd0c254905692548410d245090b22398a7c922e82c6a229ecec322987186222d553e21f1e920217111c220bc17241de3dab51d8d81c71cbb52841cb46ef41c38d95e1c381fbb1b896f60198709b9187d0897186e4e1016bad5a01573fe0a155d4b0314afe84c12a23e2c12401eaa1228d79211f8c9f411e1d4220f9a80d30e3616750dff3da50dde4ab50c859ed20c6db93d0ad5710c09e1711108b119c407fd559006f2da8f06cf5e5b06653e2105812d9303ed7acc03eb6c3903eb64a70383704d0234172b01f526d90180184c00a31bbe0035c7f7
  | 6, 1 => 0x87a4b4fc860f296b857d51f1855d20f183c21e7f79ea325b785e0f0776dd037e74e09bed736784e47123f3bc6e0b257e6d3ba6ef6ce385b56be4d0396aff7c4466f3730965fd591862bdf13b627f5a3b614fee7a5ed3009d5dea83835d87c63c5b8262435b4247f8590cd4bf55c1463154c5455f53c662eb53a419535253e8c0509762ad4ee985ed4d97ad604cb781704c738fbf499eb332499cd3f9495b7f6346ff238a43a1b1bf40b926ac407cbdb03facb0a03ea1ff4d3d50cb893c3941333bd37eaf3b6177333b09d5723b0016ea3ac3adee3a42a056394e5f4538e711a0356f2fe434bd1a3133988f31332e01de3241fc2f321936c231c5017230da2b89
  | 6, 2 => 0xf0eb9f65f02b0832e01215e8d8f20241cbb9b662c8b2a691c67c2b17c62ac353c5fe980dbfb693cbbe923343b6e36d91b49cef9fb37eec82b07e6dc4ae944562ae5fedffad2594b3acc1bcf7ab3210beaac55e02a9ff7aeca862ec8ca5cf8ad3a5739d5aa5718ec7a4466b2a9fb87f059f748d549b9f0a209ab31ea599569cf2988e071391fd7b458e56d6978afdd44189e69c2c
  | 7, 0 => 0xd0c48db0ce8c8fc0cbde4070c837a510c7630880c51f0e90c50b1400c46134b0b1c73410ada9bba0a846d930a756ecc0a54219e08af03340850ea5c08479907082562f907a31bb80754c317071f70ce071d588d0706cc2a06fb22e606f20f9f06e682930686c7d90668dce60654ef760627f6d8060680b005f00a9805eed7b905e3e99d05d6b1d205b2248e05af99e50587632c0442b3180403415803d3683203bff9d403ab2eb503a65240038efa670307533202e2264602dcd4bb02c3a51a0289ad850284d8230279795e02608f560233eb6d0223bbc90220a75201f7827101c0a2e7019b0ddb0170ae5b0164527900ef0bbb00bbfb5a0061b6b90013caee
  | 7, 1 => 0x18de9e0718c8680518a974001899af99186cf8a11811a86b17e67a6017d3959d17d13fbb17ca855417b64a1a178461181720c066171fe5ec1700d23a16e27af316a275c1167371761622eb0215ff9013155816a015506ccf14d616cd14ca6c7d146ac20b14445eca141844ef13ee706013eb55f313a7e8da137fd1a6132b672812f0a6e212e27198129fd57512942db3127e3685127d7552122f385d1227a3eb1212276e120ec4f8120d0f3e11088fed10ffd79210ffcc9c10e7d60010d8cf63103c9300100a20cb1004adcd0fd628640fc5525d0fac48fb0f473c2e0ef758200ed8e1360eccfaba0ebad7550e9c783a0e470e660db707c50d7a5c7c0d1c909a
  | 7, 2 => 0x2460eddc244f18fe23ec17cd23eb263e23daaaca23aa27612398168023283cb8231151c222b6e41b2282bc8121af3d44219441182179cdc22174f911215c1ba8213bbbe82126facb211c5a1e20b647de20904bbc206a95232022f7f52014f6c61fe9cd091fadc5b81fac3a821fa05fb21f84e77c1f3b29621ed7b4ba1ebb6f221eb71d371e4675d81e2997161dc8ef4d1dc784f71d8d81c71d85e8be1d85a3a91d703a0e1cc80a0d1cc2cd331c39af881becb5601bd746fc1bc284e21b9c6abd1b94bf121b5af7461b57ed601b2390681b1a39cd1b1296781ad7edd61a8e83b71a8af6b41a64ce491a04d41419f6988819a67448199cc2f119793f5a195bc1fb
  | 7, 3 => 0x31fd4f5831d9ae5c31d099fe312a56533128586e30e2f8b830be6335305d900f304c1ebc2f89bf642f817f762f1646cc2e5f87492e50538c2e36586b2e1ab8db2dd621082dbfa0fd2d9d91822d6203c12d4a46662ce3f1ff2cbd13f22c6e6e9a2c5edd722c5a52702c59084e2c2d5c962c2cda052bcfc2fa2ba14e5f2b7caa832b47ab332b3f0dcf2acb97062ac460ee2a4d2dfa2a3f4afd2a3bebea2a11350a2a1111a82a10c49f29e6048129cea10f29bca1ca2953de4f27612f0a2703c4cb26e219202656d66d2656cf0c2632174b2606d52025de164a25d0c4c525ab56a82593567c2509914825018efc24ae412224a340dd24a1ae6b249b1c8a247b9446
  | 7, 4 => 0x40f13c8c406ff8b64062af31405479234001315e3fc732ad3f2839c23f0ec0c43ece0e933e5784fc3e4abdcb3e02b9c43dda4dfa3dab0aa53cd0fa103ccf24f93c6b3f993c36f7a03c26095c3bf15eaf3bdd40a63bdb4f3c3bcb07e53bc5a08c3b94d43b3b3fc5323b2dfa0f3b03403f3aebae903acbca7e3a7700e93a3c10bf39f652f339cd456f39cb3c173947952838ae67c73868cd533857c83f383f92aa383f350d37d56d433732a89d3709181336abe18536987643366f70bd36276278360fe99035e6fea8357b20a1354541af34a481ec33a194f23388432b3319f4f833079e4232fa9ebb32b5dfc63299c5483283629332824d30325efb903243d6de
  | 7, 5 => 0x4e88d74c4e6bd6c34e2db7b74e1296dc4dc6c8ac4dacb3844d6bad4a4d21f0954ce7ac624ca853ad4ca174f34c8d340f4c761c6b4c0fd03b4be721194bbe4e724bb8176e4b9db92d4b6241c44b57b1614b004a094ac5b9a74a8940464a7f52a84a5f063f4a287b4f49fc03e649e376e449dd75b74994005249760394491f79bd491a161b48d1af4748b5931048b25daf48a6f8554896ed0a48471d16483e998a47c5c90a4775063a47690df2474052eb473d2f16472878c5463c977845b4270445936d1745553f8845483c1f44fcbe08448f6a414481bf7b442d4923435ef7c64303a7a043028fb8428bfec142890576421ce4bb41e127b141b9896e40f555e2
  | 7, 6 => 0x5d81b6995d514b225d2e25535d2a089a5d1d49095c53f19a5ba1b5935b4309005b28e2615b26608e5b16e0d65b0829275aed46e85aa1e56e5a7c5bdc5a6bbe755a56edbf5a25d2055a206e6359ea3ab95969da7b5940d0c25926e5ae592102925897aee45888e75558753f38573ac32c571c0e9656a74fd5562564d956167e7d55e323db55d730b655c962ed55c46f8655c1463155a0715a558aab1a5561def5554f41b655416825553be2d354e63cc454ac58c2549072755476faa35465500e53f7af89538cfcff5378400652588d2b52313ac051e1d90951a5f80d5158d78250984c77507de87a506e1bf9504801d45043b8ba50068e5d4fb4f9624f0792e5
  | 7, 7 => 0x7115f52170e28eb7704e81566e9d68526e5bf4db6e50717d6e33bcc96e1219f96d5e882d6d53d52f6d069cc06d035f566caebc0f6c591f526c0a6d8e6bd6b6e86b7def1f6adb2ea16a92bb126a725b0d695fc0e768d49d9f687688d5686e0eae6810395f67f6b66767a635d26763c300674d8cfe671cdb04664bf569662f67c7662b2c4165f7a47865cc1b06659b0385653b971b6434bec063ede77363e8d39563e0daa3638a46fc635e2fdb62d725f9625839b3621c3cdc61c56d4a61a09091615ac55560d8711c60b45d5660a8653d609f99ef6082fb855ff3424a5fbcb2695fb2a2345f722f0b5ebc5bb65e790a525e5433055e1597525e0501665dd1373a
  | 7, 8 => 0x8982f6e287d8f01a8750769e8717a5f185a3ed95856ed5b285516362845849ea840acbf5840328a083e9d2f583d8973a83c1538f83c05f4483adc45383abaf398323c83582d5c4a080fba28a80e2a19480c1cf88802d20f9800dd8db7f962de77f59b9347f1d50387f0ab6a87efbbc937eed86c67eb7bd647e9e284e7e3f97697dc0c5337d5f779a7d59a4627d4c2e8a7d30faa97d11c2347ced7c1e7ca6707b7c55630c7bf0e1537ba6b1a07b92d5907b0a9fac7951cb4877f3cade77dab3ce779110357787a428768b247076139fe775f9ddf475b5fd837516e62d747acb5773b7457373914951736600f4735dacb9733a1d107307d94c72882a8771f93285
  | 7, 9 => 0xa15a5326a11191f4a000a7f39df63ebb9d75028f9cfc2f4c9c94fde79c542b6c9c0f5a179bf924159adddd159a9a9c9d9a5ced4f9a552cae99a96ef6999bd2069906f04998c4220c983266ba9805368397431f8a96f80db6963ad88e95ae3162955ff46d95519d4a954d96bb951e7bb994b41c9b949be5a19425c31e93c5aa7593c2083993b1bee39380978593771c3b91c827d09185352090af81a9906192ff904d4caa900b39ac8feea0178fe67b148fc8ee0a8f37f5358ee7d42a8ebf99038e40b9f28e27c3208dfc33d78d9ed34a8d86bf6a8d4c79568cec35268cd964bb8cd2c4468c94964d8c28a32f8b58c5d48abfe65b89e30b4a89c5d39089a4f14a
  | 7, 10 => 0xbe31eb63bc785138bc2492bebbfcbba2bbe8538dbb675b88bb3c7b0cbaf17c84bad9d0e0b9e8a325b9c93253b92198a4b804af12b678c9cab5f71899b54fecc7b5422f97b53b018cb4cd11d0b3b1a0d7b3540f91b2dc8055b2998481b285fa20b23fc7a6b13094eab0f42113b023b70cafb30629af8f6a00aee6cad0add66610ad87e9d2ace009d8ac970a52ac484c9dabcdaf93aaab3f85aa6898b7aa0014baa9ff7aeca9a55355a9750a5ca920f00ca8e14650a8de8f5ca8d2b317a7fb8958a7360e85a71e3005a70b66daa659c14ca60f0056a598706ea5450fd7a449947fa4466b2aa3b15d10a35d7311a32ca2e7a2dcf692a27a91eba25d1dcda2421de8
  | 7, 11 => 0xf9edf692f982b92ff65f8ae5f16567ecf0e25828f0804fb8ee5d5774ebb37600e8cc06c2e77c9626e7589123e5b77519e575d4bfe47579c2e3e3e743e38016cee36cade1e05d5a38e049e7b2e0287a1ddefc51c3dedfcd84dda7b50cdc58bf9fdbdf69a9d9ec8cf9d9c5b538d8f52b96d8f20241d74b9fccd72631afd5669d3bd43ee6d4d43c0254d356bc8cd15acd80d1154594d09e0dcdd02b0a51cfb82fdbcf5701f0cf007eb0cecd2289cd679067cd5d77fbc94815a8c945605bc7a46839c7483a8cc6cb47d6c6884f55c653f241c6454784c61e73d1c56630fac3936b41c2c1de76c2836af4c257190bc14a3a8ebffec577bfac6c37bf1129d9be3a7953
  | 8, 0 => 0x1b676a4e1b3c53961aea0a4d1a8a871e1a23b76719cec221194af0fa191da05117beeb92179e9253173498bd17200d3a170c7d6a16c6f83815ecdf7b15c9f8f4145fd9fd143b447a1430f74d13741cbf127e08431203cd3d11f56dd81133706110fb98ac104e869c102591bf0fc3b1df0f06994d0ebc67fb0dd52f760dadfa5a0c773f860bfe0a830bec28f30b22bf1c0b1b9e2c0af405bf0a944c7d0a6e173a09b19a3509362f2507ed17e507116f4206e0688e069324130674480d05d2f04f056d361b04dcbd2404cbd7cb046acab203c0853b0335e21d02c99fc80262d47702364b0c0207384501f7827101dbcf080177affb01203cb500e490f200a224cf
  | 8, 1 => 0x3bbd06593ba10b093b7a38d33b26574a3ae9984b3ab903833a2319be3991ba1438b59803378e462f370701ce362acaa0357573b8351f28e734f2412833eafd3e33c8c07d3376bc3432c1978b326090e231e4c1ee31aa01863011811f2fb62c572eefab222ecb0af82e8161812d5bffcb2d0eeffb2c54b4db2b6edaf12adb030f2a6313172a4383fa29cf5f9a299e18fb299a107d28e43b1e28c93b4a27700177276d1af32753ef952629e4ba2617efd525050bbd234f5f792287bfa0224ab559224177ba2197367120d44a1520b83af51f6c42e51f54e0291f1de2f31da88e9b1d6846c41d4ba48b1cf51ab41cefb7121cd5a4781cca14431c4f9d401bfa5e07
  | 8, 2 => 0x5e10b92b5d220a4f5d17cb925b24a1305ab1743c5a3189ca5a126cd758f33c3358d9d41758afec95586e33b0586cdc5d5843cc145783654a57420ab3573356b75709eed656cab3625600d7d555eec6f4555817c954e37b6a5497707f53af9a6d53a138d5536d36bc52f4ce405259d3f6524063bc51e8ca485146eedb50a5f51e4fd860234ef8d9b44d654bd94beff0934b4e74fa4a13c5714a0491af48dc8e6448b8799548729a874824c61847ece3eb4729fcca4693eb184603968e44fa1db3431145a443007ac4426ce24242210011419325d240c7e707402ec0493f9f9cd63f3c68383f20088e3eaffdf93e8e344a3e70b6583dcb64ed3d421e443c1a0eb1
  | 8, 3 => 0x7d502ff17d23de617c987b027c5139427bf5a68f7be224367b82b3777a0189a879bacece79026b7678b5e48578684b4e781f357677b1e1af7761408c775fe21d7656ba3b7588bd35758352767546e97a7506df3b74b531aa7323a8cc72f0848b7276fc046ffb47d66fdeeb236db13d6a6d7021b16c7230226be59fe46ba28d866b4ae0fa6ad4c2396a5537a669a268666990f250698745fb6905f1de68cac957687be4eb6867b91d6822534b6731f4e2670c27f9669636966633c4bb661c891c657e3cb1650d018564fe0ced64720474644ccdc163e0daa3632cf89862e4a82462c0d36d6256236e615fcb7161437d3a6067bfc35e76f40d5e48a0085e46c38d
  | 8, 4 => 0xb94a71c2b8d96746b6c6f64cb4fa3f4db4f34ed4b34f9867b270e6dfb23fc7a6b1fbc708af8570ebadfd6214ad3efc7bac905a35ac857047aba72f48ab623f55aaaa1b96aa8f5ebaa995736ea9167427a7451c10a7325707a5b90342a54897d8a4050625a32ca2e7a22ad984a1893cd7a025d6c4a01ea3699f7083209e2ebeaa9a6fb1559a1ae87b99f3538199563c29991d9b8b970b4b0395f6170295beaa3695bd160093ef512a92251e7691da7f838fd5b8278d9ed34a8d7050208bd5dd3d8a80765f898adeb087d44ae6878f7c0086c9be12869920c385618e7784ea278a82912c5381825f167f4e6f717eb1fcf27eb028c67e439ce07e29734e7df89e58
  | 8, 5 => 0xff30cd78ff12e046fa6618c0f7e6f7f4f5d284e5f523c883ef463ff4ec49cb77e83dbd95e7b46f4be6b6c017e54a75efe4f1973be474394ae052c65fe04e20c1df995cf2db9cc1d4d8a178c2d85ec19bd64f1a55d4950c5cd3c19d67cdfdc547cd75390eca5ab8dac9d4a6e3c93813c2c74fc98cc6c7a70fc4c59ecec28895cfc25a6ca3c23db30dc1c961a3c15abd81bf932072be7b3d42bd501a59bd29a123bd24942abc6ee0c6bc493651bbec2fc5
  | 9, 0 => 0xd292fa8ecd3d5fe9aa83b7fa904481bd63e0daa3506e1bf93f2081f131caa44b1bc284e219d9378513753dcd0ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x801d8414c94000005d60105300001c041441300870c960105400870c9601054000015c600c930000141600c9300801d8414c9400801d8414c9400801d8414c9400801d8414c9400
  | 6, 0 => 0x20018c6010530000184600c93000001e600c9300001d8414c93000018d6010530000012600c930000059101003000000030141200001016010530000099200c0300000003254120000000000000020018036105300001c03240a300000c06010530000180404c930000188561053000000000000002000c9601053000000000000001000000000000200180604c930000012600c93000000a60105300000000000000100000000000020018c621053000000000000001000000000000300180400c930000105600c9300
  | 6, 1 => 0x5d600c9300001c03240a300001c0414063000000000000001000c96010530000080264c030000099200c030000016600c930000000641412000001e60105300001c0324063000000000000003000c960105300000000000000200184600c9300000005040220000016600c9300000000000000000180564c93000014d6010530000000000000010001e6010530000180560c9300001c036480300000005014120000180460c93000014d600c930000000564c02000018860105300000dc6010530000000264c02000018c62105300
  | 6, 2 => 0xe6010530000000611412000000056406200001c03240a300000dc601053000000a60105300001d8414c93000001e600c930000006600c9300000dc6010530000180301053000000660105300000000000000200000000000010011c600c930000158600c93000010d600c9300001d8414c930000180460c9300000dc600c930000006600c930000180460c9300000005000e200000416010530000000019412000000a601053000000000000003001c0324413000018003905300001c0414c03000011c600c930000180058c9300
  | 6, 3 => 0xc06010530000000000000020001e601053000000032480200000c96010530000100600c930000000300802000018005905300000000000000100000600c920000016600c930000016601053000000000000000000c060105300000dd601053000018c60105300001883610530000000000000010015d6010530000158600c930000190600c930000016600c930000180614c930000000264c02000004016500300001586010530000190610c9300001c0364803000018c60105300000000000000000100600c93000015860105300
  | 6, 4 => 0x1c0325413000005d601053000001e600c9300001c03240a3000018860105300001d8414c930000184600c930000105600c93000005910100300001c0415093000011c600c9300001c04140a300000dd600c93000015862105300001c04140630000109600c9300001c016500300000dc6010530000180058c930000012600c93000000a60105300001c036480300001c03240a300000dc601053000018c6210530000158600c930000184460c930000180610c9300000c96010530000105600c93000000000000002001d8414c9300
  | 6, 5 => 0x10c600c930000000000000020000000000003001c03648030000012600c9300
  | 7, 0 => 0x200000038062000000000000000000003041220000000000000000000000012100000004608120000000600c92000000000000000000000000000100000610c92000000000080100000003440620000000264c0200000000290020000000049512000000041406200000000000000200000058c020000000000000010000030006200000000000000300000460812000000000006100000000000000100000000000020000000000003000000080a20000000048c520000000068c920000000039002000000000000001
  | 7, 1 => 0x59412000000000000001000004140a20000000000000020000006905200000000080a2000000020402200000000000000200000000000040000010100200000000000000200000361052000000000000002000000000000000000400022000000000000000000005610520000000300c9200000000000000400000008122000000000000000000001050020000000000000010000036081200000004340e2000000000000001000000390520000000000000010000000140100000006210520000000000000020000060105200
  | 7, 2 => 0x56081200000000000000100000000000030000000000000000006414120000000560c92000000000000003000000380620000000600c9200000000480220000000068c0200000005608120000000460c920000000058c9200000004300a200000000000000400000610c92000000036548200000001010020000000414c92000000034500200000000000000100000068c9200000003010020000000000000040000000000001000004000620000000000000040000046006200000005648020000000600c9200
  | 7, 3 => 0x4644820000000600c92000000032402200000004600620000000405052000000000000000000000000000400000064062000000060105200000000380a200000000000000200000000000040000000000004000000000000000000000000020000016500200000003600a20000000000000000000000000002000003640620000000361052000000046006200000006010520000000058c02000000000000001000004150420000000000000010000036402200000000280620000000414c0200000000081620000000000c9100
  | 7, 4 => 0x3900200000003610520000000560c520000000460c9200000000000000400000600c92000000054550200000000381220000000365482000000000000002000000000a100000000000000000000120492000000030002200000000000000000000364802000000002900200000006214120000000600c92000000000000001000006010520000000365052000000001900200000000000000400000000000000000000000001000000000000400000000000010000004806200000000000000400000621052000000036101200
  | 7, 5 => 0x30416200000000000000200000601052000000000000001000000480a20000000405002000000000000002000000000000400000000000020000003881200000004600a200000005455020000000000000000000062041200000005441620000000000000020000056440200000003240a20000000000000020000036508200000004000a20000000560c9200000004140a20000000324c820000000460062000000026406200000003600a20000000058c5200000002008120000000460c920000000204062000000000000002
  | 7, 6 => 0x3610520000000000000040000006905200000004154d2000000000000001000003240620000000164122000000000000000000000000000200000600c92000000003816200000004040a20000000000000020000000000002000003640220000000600c920000000048c9200000003240a20000000000000010000000000003000000580620000000414122000000005802200000005254820000000460c120000000028c0200000000000000000000414022000000000000004000000000000000000000000000000036480200
  | 7, 7 => 0x301052000000000000000000004654420000000059052000000000000004000000000000400000058062000000000000000000000000000400000404122000000000000002000005604120000000610c920000000324c82000000000000002000003250520000000000061000000000000000000000000000300000000000000000062105200000000000000200000000000020000000000004000000000000100000000000000000000000000000000000000300000310c5200000005648020000000000000010000020500200
  | 7, 8 => 0x1451000000000000000000000000000000000460c9200000000000000100000000000040000005806200000004640220000000000000000000032500200000000000000100000325052000000000000001000003000220000000611412000000000000001000000280220000000060122000000026500200000000590c200000000000000200000464482000000000000001000004604120000000600c9200000000600e200000003240220000000415042000000046440200000000000000300000515442000000036402200
  | 7, 9 => 0x3240220000000000000020000050141200000000000000000000059002000000062141200000000080620000000400c92000000000000001000006010520000000000000010000000000004000002008120000000000000040000056105200000000000000300000000000010000003816200000005340a2000000000000001000000000000100000545502000000004802200000003654820000000460c1200000000080a200000000000000300000400c020000000414c0200000000000000400000560c92000000005905200
  | 7, 10 => 0x48c020000000304c0200000000000000100000560c92000000000000000000000180a20000000048162000000000000002000000000000100000001041000000042109200000000000000000000100412000000000000001000000000000100000068c020000000058c92000000000000004000003650820000000059002000000005905200000001010020000000464c4200000003000a20000000414022000000000000000000000580a20000000000000040000000000001000000494d20000000414412000000000000000
  | 7, 11 => 0x400000424c020000000000000000000036105200000000180a2000000000000002000005604120000000000000040000000000004000006108120000000000000030000061141200000000380a2000000000000004000000000000200000360412000000000000000000000580a200000002640e2000000000000001000000001610000000610812000000032509200000000000000200000345052000000000000001000004600620000000000000040000000000002000004640220000000058c020000000018c0200
  | 7, 12 => 0x264c02000000000000004000000000000000000400c020000000600c920000000264c020000000414062000000036508200000000000000200000264c020000000029002000000000000004000000480a20000000000000020000000000004000000080a20000000400022000000036402200000003240620000000600c920000000038122000000032500200000000380a20000000048162000000021085200000003600a200000000000000000000364802000000056105200000006214120000000000000020000000000002
  | 7, 13 => 0x1000004050020000000000000040000000000001000004350c200000000000000200000600c9200000004140a2000000000000001000005610520000000600c92000000000000001000003000a20000000000000040000005802200000004000a20000000525482000000000806200000000480220000000460c1200000004140e2000000000000001000000000000100000000000000000060105200000006010520000000000000010000000000001000000000000200000610c920000000620412000000000012100
  | 7, 14 => 0x600620000000464c02000000000000000000000000000100000361012000000060105200000000000000400000058c920000000000000000000060105200000000000000300000101002000000003905200000000000000400000000000000000000000003000006010520000000310c520000000560c920000000048c020000000000000020000000000001000003610520000000000000010000000000001000000090920000000600c9200000004140620000000019002000000000000002000000380220000000600c9200
  | 7, 15 => 0x56105200000000381620000000200c020000000364802000000062141200000000014c10000000000000020000000000004000004141620000000000000010000060105200000000580620000000560c52000000030141200000006010520000000564c02000000000000002000000000000000000364022000000046041200000000000000200000000000020000032541200000000000000000000000000020000000000002000000600e200000004644820000000600c9200000000000000000000000000000000041481200
  | 7, 16 => 0x2100000005040220000000561092000000004881200000000390020000000600c920000000000000010000000000003000003648420000000000000000000040500200000000000000100000324c5200000000190020000000360162000000000000001000002040a200000000584120000000000000020000046006200000000000210000000414c0200000004350c2000000062041200000003650820000000029002000000000000001000000580a2000000000000004000000000000100000325052000000042406200
  | 7, 17 => 0x464062000000000000000000000000000100000028c0200000003608120000000641412000000046081200000000000000300000601052000000000000000000003240a20000000561092000000036081200000005650520000000304c02000000000000001000001004120000000621052000000000016100000000000000000000544c02000000043416200000002640e200000000000000000000058c02000000005806200000000000000200000000000040000000000001000000010810000000401092000000046402200
  | 7, 18 => 0x324062000000016500200000000000000100000360412000000000951200000000000000100000324d0200000000000000100000600c92000000000000001000004140a20000000019412000000000000003000000580e20000000501412000000000000002000004050020000000000000030000000000002000000000210000000000000020000062105200000000000000100000610c920000000048c020000000414c9200000003240a200000000580620000000000000040000000000002000000000000400000048c9200
  | 7, 19 => 0x560c520000000048022000000000000004000003240a2000000000000002000006010520000000464022000000020081200000004644820000000600c92000000000000001000000000000400000000000040000054550200000000000000000000264c0200000004140620000000000000020000000000002000000000000000000600c920000000564062000000062105200000006414120000000560c920000000000000040000062505200000004140a2000000030402200000001650020000000060162000000003941200
  | 7, 20 => 0x404c02000000000000000000000000000200000000000010000046006200000000000000200000028062000000060105200000006010520000000404c9200000003600a2000000000000002000000000e10000000000000030000000000004000000000000000000641412000000063141200000000480a20000000038c52000000000000003000000090c20000000604c920000000400c020000000600c920000000048c920000000000000010000000016100000003600a200000003140620000000600c920000000068c9200
  | 7, 21 => 0x400000460c92000000000000001000003254d200000000000000400000000000030000000085100000000000210000000000000010000000000001000003000220000000000021000000000000002000000000000200000000000030000040002200000000000000400000000000030000000000004000003640220000000501412000000000000004000000000000000000560812000000000000000000000000000400000401512000000004806200000000000e100000000000000400000000000000000040105200
  | 7, 22 => 0x3240220000000465442000000000000000000004040620000000058c92000000000000001000000000000100000058c020000000038122000000000000001000002108520000000601052000000000000000000000380a20000000600c9200000000000000000000460062000000036105200000000000000000000058c02000000000000004000000180a2000000050141200000005644020000000068c020000000361052000000000140100000004350c200000000014110000000038062000000000000001
  | 7, 23 => 0x10000000000004000003640220000000434022000000000000004000000000000400000601052000000000000000000000000000400000000000000000000000002000000600e20000000000000030000000000000000005340620000000058022000000000000002000000000000400000414c0200000000000000400000310c520000000000000010000000000004000004350c200000004640220000000400c020000000600c9200000000580220000000525482000000000000000
  | 8, 0 => 0x100100000000001610000000001091000000000000002000000000000100000000c01000000000000002000000000210000000000000040000000000004000000000000300000000c91000000000100100000000008410000000000000020000000105100000000010910000000000411000000000000001000000014410000000000c91000000000000000000000001610000000000c0100000000000000400000000000040000000006100000000000000200000000c0100000000001610000000000000010000000105100
  | 8, 1 => 0x610000000000c810000000000000040000000000000000000014110000000000000020000000000001000000001210000000000121000000000000000000000000a100000000010d100000000010c1000000000000000000000000a100000000000000000000000000040000000000004000000008110000000001041000000000002100000000000a1000000000006100000000000000400000000000010000000002100000000014c10000000000021000000000108100000000000000200000000000000000000144100
  | 8, 2 => 0x1411000000000041100000000000e10000000000000020000000100100000000000e1000000000000002000000004110000000000000020000000105100000000000e10000000000841000000000006100000000014d10000000000c1100000000000610000000000000000000000000004000000000e10000000000c01000000000000004000000000000200000000000040000000105100000000010c10000000000161000000000006100000000001210000000000c9100000000000210000000000401000000000002100
  | 8, 3 => 0xc910000000000161000000000000002000000010010000000000c01000000000000000000000000000100000000c8100000000000a100000000000000100000000c91000000000100100000000010d1000000000101100000000000000400000001481000000000151100000000014010000000000c9100000000000e10000000000000020000000100100000000000000400000000c510000000001001000000000145100000000000610000000001081000000000000001000000015010000000000000000000000101100
  | 8, 4 => 0x149100000000014d10000000000000040000000002100000000000000300000000000040000000080100000000008110000000001411000000000000004000000000e10000000000c01000000000105100000000000000400000000c0100000000000210000000001501000000000000000000000000000200000000c910000000001051000000000002100000000000000000000000c0100000000000000200000000c41000000000000001000000000000000000000121000000000049100000000000e1000000000000001
  | 8, 5 => 0xe1000000000016100000000000000100000000c01000000000000001000000000610000000000c9100000000000210000000000000010000000012100000000010910000000000021000000000000002000000000000000000000c910000000000c11000000000002100000000000000200000001001000000000000002000000010c10000000001001000000000000000000000000000200000000000020000000000002000000000a10000000000000040000000148100000000000000200000000000020000000002100
  | 8, 6 => 0xc01000000000040100000000001610000000001051000000000006100000000000a100000000000000400000000000020000000000000000000000000000000001401000000000081100000000000e100000000014d10000000000161000000000000001000000000000100000000841000000000000002000000000a10000000001051000000000000000000000000610000000001441000000000000004000000000e100000000000000100000000161000000000000001000000000610000000000c11000000000012100
  | 8, 7 => 0x145100000000000000400000000c010000000000021000000000000004000000010c1000000000000004000000010d1000000000000002000000014410000000000c91000000000000004000000010010000000000000000000000016100000000000e100000000000000000000000c11000000000000000000000000000000000000000010000000000004000000010010000000001041000000000085100000000000000400000000000040000000000000000000000e100000000000000200000000000020000000000002
  | 8, 8 => 0x1000000001610000000000c51000000000000000000000000a10000000000c91000000000000001000000000000100000000c0100000000010d100000000000e10000000000c91000000000000004000000000210000000000000040000000108100000000000000200000000c91000000000000001000000014110000000001511000000000105100000000000e1000000000006100000000000e1000000000006100000000000000400000000061000000000080100000000008510000000001081000000000002100
  | 8, 9 => 0x6100000000000000100000000000040000000104100000000000000300000000000000000000000004000000000000000000001451000000000150100000000010010000000000c0100000000000a10000000000c51000000000016100000000004010000000000000000000000000000000000014910000000000000020000000000004000000014110000000001401000000000000001000000000e1000000000016100000000001610000000001051000000000006100000000014d10000000000161000000000000004
  | 8, 10 => 0x140100000000001610000000000161000000000000004000000000000000000000161000000000000001000000000000000000000000000000000000000000000000000400000000161000000000002100000000010510000000000c91000000000000000000000000000400000000c910000000000000030000000000004000000000e100000000000610000000000021000000000000002000000000000000000000061000000000141100000000000e100000000014c10000000000c010000000000000000000000000001
  | 8, 11 => 0x4000000010c10000000000000040000000016100000000010d100000000000e100000000008510000000000000040000000084100000000000210000000000161000000000000001
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 453 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 448 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 453 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 497 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 497 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (28075869664421890321538654550542481279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95431__k11_aux

theorem PEqualNP.Outside.V_meta_95431__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28075869664421890321538654550542481279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28075869664421890321538654550542481279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95431__k11_aux.upper, PEqualNP.Outside.V_meta_95431__k11_aux.lower⟩
