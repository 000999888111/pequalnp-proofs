import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128924__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x2266226622662266226622662266226622662266226622662266226622662266
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x5555666655556666555566665555666655556666555566665555666655556666
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xccccffffcccc0000ccccffffcccc0000ccccffffcccc0000ccccffffcccc
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f0f0f0ffff0000f0f0f0f0ffff0000f0f0f0f0ffff0000f0f0f0f0ffff0000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xaaaa5555aaaa0000aaaa5555aaaa0000aaaa5555aaaa0000aaaa5555aaaa
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x7676767666666666767676766666666676767676666666667676767666666666
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x666655556666000066665555666600006666555566660000666655556666
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5050fafa5555aaaa5050fafa5555aaaa5050fafa5555aaaa5050fafa5555aaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0fcfcffffccccf0f0fcfcffffccccf0f0fcfcffffccccf0f0fcfcffffcccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5050767655556666505076765555666650507676555566665050767655556666
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x50327600552266005032760055226600503276005522660050327600552266
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (3, 1), (3, 2), (10, 2), (8, 9), (11, 9)]
def r1sG : List Nat := [0, 0, 3, 3, 10, 8, 11]
def r2sG : List Nat := [1, 2, 1, 2, 2, 9, 9]
def mpG : Nat := 0x7f
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xab27ae
  | 3, 0 => 0xce116a8eb4d3d6e8767389af21e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000f505f00a0a303e0ac0c
  | 0, 1 => 0xf0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x803307330363405340334323
  | 4, 0, 0 => 0x4033
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa03d9f0988ee5c
  | 0, 1 => 0x7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7cd60cb9729a
  | 0, 1 => 0x65
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 16), (3, 1), (17, 1), (3, 2), (17, 16), (19, 18)]
def r1sG : List Nat := [0, 0, 0, 3, 17, 3, 17, 19]
def r2sG : List Nat := [1, 2, 16, 1, 1, 2, 16, 18]
def mpG : Nat := 0xff
def pool6G : List Nat := [20972644139265]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfeefd21458a9797d34dc2ea8
  | 3, 0 => 0xee7bbcbb60146b7a34dc2ea82468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000c000c0000f5000500003f000ca000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb208882
  | 3, 0, 0 => 0x1ab3381820b507443
  | 4, 0, 0 => 0x1a83
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd0a82f0707f8f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc4a23be619e619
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_50
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (48, 16), (50, 18), (32, 34), (50, 34)]
def r1sG : List Nat := [0, 0, 48, 50, 32, 50]
def r2sG : List Nat := [2, 16, 16, 18, 34, 34]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55191168745986]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x140014000000028000000280004000400040004
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3cb28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x303b9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 4 := S_50.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(0, 16), (4, 20), (4, 36), (48, 16), (32, 36), (48, 52)]
def r1sG : List Nat := [0, 4, 4, 48, 32, 48]
def r2sG : List Nat := [16, 20, 36, 16, 36, 52]
def mpG : Nat := 0x3f
def pool6G : List Nat := [52983522922512]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4400440000000220000002200010001000100010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52 goal_52 := by
    have h0 : isConstB dom_52 goal_52 = false := by decide +kernel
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

end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 4 := S_52.noCircuit

def isoMv_49 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_49 : Lower dom_49 roots_49 goal_49 5 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (3, 1), (3, 2), (4, 5), (4, 6), (4, 36), (7, 5), (7, 6), (32, 33), (32, 34), (32, 36), (35, 33), (35, 34), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 0, 3, 3, 4, 4, 4, 7, 7, 32, 32, 32, 35, 35, 39, 39]
def r2sG : List Nat := [1, 2, 1, 2, 5, 6, 36, 5, 6, 33, 34, 36, 33, 34, 37, 38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdf0051366c41c9db4291e96332a4306b0375e5d4
  | 4, 0 => 0xdf005136bac9b47c9b5b931976e5fe7b3ebe612c3e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0f000000fffc00000000fa000000aaaa000000aaf000000000cc000000cc5500000055
  | 0, 1 => 0xff00000000ff000000aaf0000000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21331363513341332103
  | 4, 0, 0 => 0x213382134a8104a81349813481374
  | 5, 0, 0 => 0xa8134
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff3ffff000f18cf18cc000f18c0e73
  | 0, 1 => 0xfe00ff8cc1f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bf37bfec40dad55295c840a52aad6a
  | 0, 1 => 0xfe40fed5c9f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 16), (3, 1), (17, 1), (3, 2), (17, 16), (48, 16), (19, 18), (50, 18), (32, 33), (32, 34), (35, 33), (49, 33), (35, 34), (50, 34)]
def r1sG : List Nat := [0, 0, 0, 3, 17, 3, 17, 48, 19, 50, 32, 32, 35, 49, 35, 50]
def r2sG : List Nat := [1, 2, 16, 1, 1, 2, 16, 16, 18, 18, 33, 34, 33, 33, 34, 34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [20972644139265]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 3
  | 4 => 12
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa42dfc39040eb9f3022f20c9
  | 4, 0 => 0xd3f648d2d3b84b4bb54abcdc75b726bb73d78d916aa1c5d95ff5eb8b5a23b5013bb6269238483f671ffa3c380a65194a
  | 5, 0 => 0xdc4a32a1bba845a3459eb59a4213af5941d5b1d223682363
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00000000300000003c000c000c000cf000f000a000af000a000f000af000c000f000cf0000000a0000a000a000a000a
  | 0, 1 => 0x5000550005000500050000f0000000ff000f0000000ff000f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x315342332103
  | 4, 0, 0 => 0x820a442704827b4437547150482304750c4450a485ba4950a49750487064
  | 5, 0, 0 => 0x8375050827048750a50850a40475040875b4
  | 6, 0, 0 => 0x87504
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa3d00c07d328fff8f3f8f3f8a3d07178
  | 0, 1 => 0x78e875c2ffeaffe80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c43419cb22fc1937ddcbe600003419
  | 0, 1 => 0x3e6cbe6fc3bfc3bfc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 2 => 1
  | 3 => 4
  | 4 => 19
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x35d1bf0d
  | 3, 0 => 0xe9c9debcc2defde3a77a2bd517f95a51
  | 4, 0 => 0xfc4a9d94e48ad369ccc78cebcc90d529c93c86aac5df4773b6e75c00b6a95e799ef224f5983bd00a8c2565d073d762a15e1f69b35b724b845332f6a13b78290b34876aab29c5ac2a0645f5a0
  | 5, 0 => 0xe49a92e5cc3cd03aa20b34f19e9958d19e4f78d69c3a66817edf20c877ee626857b2db944b5405dd4ae3d7b63ae4f3722e5ade2929c5ac2a26366b0818e3986409463f3009277e36
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x811010000840400061010002840000000020000840000000010021440214812008500880000000000e2148021408200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x4321
  | 4, 0 => 0x795857ac5ba65298765
  | 5, 0 => 0x628668226622666226
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 2 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (17, 1), (4, 5), (4, 20), (4, 36), (21, 5), (17, 16), (48, 16), (21, 20), (32, 33), (32, 36), (49, 33), (53, 37), (48, 52), (53, 52)]
def r1sG : List Nat := [0, 0, 17, 4, 4, 4, 21, 17, 48, 21, 32, 32, 49, 53, 48, 53]
def r2sG : List Nat := [1, 16, 1, 5, 20, 36, 5, 16, 16, 20, 33, 36, 33, 37, 52, 52]
def mpG : Nat := 0xffff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 13
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc3d1acae97cfdf2f9736108a846e67337f01aa97701ec6ec63010277541d31b52f79f19627819591274efb8f108fb55208c271e7
  | 5, 0 => 0xc718bdfc9f0353f58c308bbb77ec0a576f7e33ba5a3351de4b506e3343ca2f9142547b2634e74be62f4ed8fc
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c32003200320032040004000400073003300000000cc000000cc00030003000330033880088008800880000000330033
  | 0, 1 => 0x88008800cc00cd1001100110011c800c8000000033003300220022000000004400440003300000033cc00cc00cc00033000000000000
  | 0, 2 => 0x33002200330022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x21dca419de1419dc0420da1461c2a438540419c2b42182a44a0e1419820420c25420c414188204
  | 5, 0, 0 => 0x106838540419dc8480ce15010e152248338540c19c28019c204610670a90670a94833840a020cc14
  | 6, 0, 0 => 0x20ce14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa278b2fc4d03fd00f3c4a2ffb2c402ff
  | 0, 1 => 0xb2ff4d3bb000ffc4003b0c3bffc4f100
  | 0, 2 => 0xf3c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xea78fe7d0182fc20c392ebff344d03df
  | 0, 1 => 0x37dfcbb2fc20fc6d03923c6dffb2c000
  | 0, 2 => 0xf7df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 20
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbba17ddea0d9de9de015f64d8c4c0e3d3e49c80cf1e7bb9b3399fb6ae8fcc90a77a2c50a618f4359a46348f83b4ec797b347b53732eeaf155763278531db19e46934ecd40f5afb83664793c22d1617b
  | 5, 0 => 0xefae9e0ce28df28bd6ebbf24a9f456bea7355e989c09c6a78ae29d82531db19e4e6092384e565e09327f83aa218c661015d5e500
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841010610181101000010a1010000002101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xae608c641363448
  | 5, 0 => 0x12db6db6d9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (4, 6), (4, 20), (4, 36), (48, 16), (50, 18), (32, 34), (32, 36), (50, 34), (48, 52), (50, 54)]
def r1sG : List Nat := [0, 0, 4, 4, 4, 48, 50, 32, 32, 50, 48, 50]
def r2sG : List Nat := [2, 16, 6, 20, 36, 16, 18, 34, 36, 34, 52, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [55191168745986]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd19745bbbe7077e50ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x15400000156a802a8000000055004400550044aa000000aa000140014001400142200220022002200000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa8e4b1a46884
  | 5, 0, 0 => 0xad14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19ffe0e60e6001ca4001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x395f90eefc6ad1cac506f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5222b9686e9c2f87bb06986359d7af4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 16), (3, 1), (17, 1), (3, 2), (4, 5), (4, 6), (4, 20), (4, 36), (7, 5), (21, 5), (7, 6), (17, 16), (48, 16), (19, 18), (50, 18), (21, 20), (23, 22), (32, 33), (32, 34), (32, 36), (35, 33), (49, 33), (35, 34), (50, 34), (39, 37), (53, 37), (39, 38), (48, 52), (50, 54), (53, 52), (55, 54)]
def r1sG : List Nat := [0, 0, 0, 3, 17, 3, 4, 4, 4, 4, 7, 21, 7, 17, 48, 19, 50, 21, 23, 32, 32, 32, 35, 49, 35, 50, 39, 53, 39, 48, 50, 53, 55]
def r2sG : List Nat := [1, 2, 16, 1, 1, 2, 5, 6, 20, 36, 5, 5, 6, 16, 16, 18, 18, 20, 22, 33, 34, 36, 33, 33, 34, 34, 37, 37, 38, 52, 54, 52, 54]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 117
  | 5 => 1151
  | 6 => 1365
  | 7 => 322
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x84628de8844ab5bc82669ab28252f951818595917d9379647cdd80387ac8e3c37aa4dc417948a2f17786b75e77186fd176e5bea570b3f12f7002aaf7676df1d764efde8c5ef898bf5e83fd8a5e37c6985e09a3da59a7e2f5585c8b8756ee77c752821c6a525e7f64514f06b4513c7dac506d7ff55049e2ef5038590d4df7ee7e4dcde7144d2be07b49b9e4c947e176f544ecf1733c5ce8d63b6b63063a47dbf93a4782fc3952db2838bec09d362897cb349d873d3479ea37338aa30632c7cc312f28e2212a876a9629e44a9f29897f862814013126bd7cd8234ee640229169561b1f48c417344bae1123baac0db71bf80b6fe93f08c0865408970a3606aaa6a8
  | 4, 1 => 0xfd95005dfc92480cf9b9b943f816106ff70008dff66a2ab6f5310196ee57a345e33c09bae199f1d6e196edc3dfd28f7ddaabbbe0d97e1996d365aad5d35c2002d285c18bd1d1356ad1510e60d147838dceccb433ce9b343acb2c9da2c7f5f174c44ab9cbbfc13dd4beda511dbddc4407bcc4eb43b8a7f48bb646ce5cb49bf114b39fe69fb1ca2b93b0ccb1bcb02682bfae01b71dad6d1791a8e6aa01a87706b2a7bb1d76a458861aa44c86dea115dab096b6893d9592f4a88fd104a58f7280298d65db438cf67c6b8ca4037187bd069e87996998
  | 5, 0 => 0xd5236c80d18c17d0cfdd3280cb2b6950cb298c00c92fed40c8522bd0c7fa86d0c7193a40c6e4e100c4bfa8d0c12ad160be8eac80b19ac530b0ed5540ae581e40ad4d2180ac230290aa9671a0a630dcc0a3ebd980a3aaa610a34b28d0a1b2092099e10fe0993e07b090bb33108f96f7a08f17f8c08925cee0850b1c3083f57660812d603079f7e94073aa1bc06ed5f39068fdb3c06736c41065d261106170e2c05f7103405db9c2305b8525b0577a91c046f919a044df78d0415b4e60408507403f041c803c7b1fe032c8b17030dc726027eeff40268088a024dd4e50233e7d201f68c7101e40072018045de01697adb016233090129974a007c25f400386f0b
  | 5, 1 => 0x1c69e48f1bf1b0021ba45fed1b5e8e731b3467ca1b0ce9d91ad0f5021acc30a61a5215c7195c97e018ab6c5a1879fb65184a099117f176b817b564561768d3ce1764db7e17646463175381211730cf3f173090f81727801d16e33fd016c5b3d7166ae8be1633492f151c32ca14a302831491a8c2147116c414496901141f6aee13f96c9b13f8573c137d6000137ca246136f839f135181b4132cdf911325f3b212ff5a4b12cb86e012c87a8e12ba067e128e787c11e406c111e16a5911a3bcf6115a1dc51136a03111335ec410d7f7ea106ef8de0ff75c4c0fe232a80f9d98e20f8a83f50f214b900efdae8a0ec2353e0e89cddd0e7711800deae5d60d848c3e
  | 5, 2 => 0x2c0b35b82bf6a7832ba96e332b61a63d2b5926ed2b06f5c72ab9231f2aaa59442a7ff2352a0321d429cd67c829c980122966592d295f85082913fe9628e7fd9228de765e28a3bd45284b505d28484dd527cac4f3274a1f2e2723f5bc27125e05261ae81d25dc334c25a16e0025a029d52563a5d9255703532512c87b24eff4b824d9cf5124c7bd4324a8d1c7249c2f4123bd5ccb23b27c18235f57fe2307f8c922dbf3b52286c9672263de0b225adad3224e4a12217ef075217e95822156978d214f8053212ff40c20ebc33920dc8c5120d18f9420a985ca202c50d61fae8ca61fa935691ed93ef21e9547481e73e4f71e59b1521e4856f51d224fb31cce7375
  | 5, 3 => 0x3a92dc163a5394463a4f5d0f3a22305a39f682d739ea705a399c5df6398b42683972196b3926bc7238d2db7a38afebd938544e613843a14837f10fb237e07ec4378bce7f3763fb223731b76936afe42136a857ea36a2559f367443cd36655c79365ea1ac3612385f35d759e73555335d3526c78d350dbb3434e56d4234da2915345eddf33407510b33ed1d6633aec2343395fc8c331a3fbd32fea36b32fad86b32f2c3da3225c5c93210937631995c5a316f0a1b310390493077b27130665dd0305a9cf730213d8c2ffd24522fd196502f562f382f43588c2f4082082f2d89762f1e2d372ee10b172e987b6f2d4ac4d02d4132aa2d08c75d2ccba53d2c599ef4
  | 5, 4 => 0x493af1974934ddc3493269fd489eb207482f971747f93ba64792e874478df78f473b8f5c4738ea8d46c34c4c46c30b8b469aa68a463483f545f8cd3a45e3d5cc45c7ce80450e88c3450e2d2844ae6f1644acb85e4441aa1843e6433e42f8fc39425c0fda41e3556641dc86134045609940334cbe402b101f40270cd14011c3873f7a30763f6385a23f5a45e13f3415803ed8197a3ec5a5df3e957b1a3e9463333e7d3e4f3e7d340f3e5c5a8b3e4997b43e4149783e1de6e43e14869e3ddc169e3dcbb32d3da8898c3d4ee92d3d4d08ec3d32f6b93d296be63cc4b6263cb602353c753da33c739e863c668ea63c406faa3b88c1133ae7169a3ac745ab3aa123b5
  | 5, 5 => 0x54e61bc754ce4e8b541c8d4f53fa144253517919532014505317b5595312f069529e78a2527eaa4d526d4b035253175e5241bd0152393db15230c348520d264251e78a465182304b5167fca65156a249513c7dac510ec69a50e3389850c5353d506944735057e529503db1844fbe8d224fa9b0174f4ce2604f3b26ab4f08f7514ef37c8d4ebc36144eb5d3374eb2ab414e99dc1d4dcde7144d9c73224d8a73d74d39d4884d12006e4cad12c64c8184c44c6bb9734c53598b4c1d6ab54c1411bb4c04399c4bff333e4b6566c24b3b19694b0fd3264aef72944abe20de4aba73a44a973ae64a9292dc4a6afcc44a6166904a3f6ec249f3784949eed3c249667f99
  | 5, 6 => 0x641add07635efd7b63437adc632eecad630b8814630b6fa662dfe1a46275d04f62647a8c6251a3e062291433621e2e0f61d620ef614997a16111f20360a34b2f608b5ea8604b37226049ac8d60022f725fda780a5f780f445f19810c5efe4d7a5ef8eb0b5ec5907c5e3446b35dc310f45db2239b5d69d1855d4c0b045cfb96de5ce4142f5be8d6ae5bcec3cd5bb3f5be5b5699295a86f03e5a604a245a5ec3265a52097159e4984359b95df359a7e2f559674d28591736ea5861fa38585040ba57cf326957b4349d575f98bf56e3b46556b439c056afa226563c19cb5621b4f95617879955ecff5955cd06be55909278558f3e975580e7ec552b252354ff4000
  | 5, 7 => 0x718b89a371484777712c1ef470d9fe8170b27e2970962d4f6fc092136fa856386f913dd06f8e0af26f82271f6f4803ea6f3462896e9a89c16e1ba6206dd7e7d06d9b753a6d81a4ec6d61df9a6d45b4946cc18fab6c889d696bb85d246bb605c86b8ccf226b331b396b10488c6aefb68e6ab0c11a6a4b3ef76a41025b69ae28f36968d01568fa556768dce22e68a38425687fe71f6861912c677079be675646196744ebbc671c814067187df266fb9c6866eabcca66dca85f667b5bb5666f5b226665eaa7665f9a1e663a5ca5660846d265e9388b656e4b9665202489651df9a26513f50b64d832ce64cbce4b648b36296472128264682096643e7a0d64307325
  | 5, 8 => 0x80aacf14805b2ee1805a657c805295f9804c07927f536b597f404db27f225d0f7e91e34f7e36a1b87dc8bef87db9988a7d9284d87d794bf17cdd80387cd8ab847cc70d2d7cbe77df7cad1d827c9987e77c53e9617c2029f27c02712c7bfdf5bf7bd7cfea7b43812f7b2a41677ac8e3c37ab759e17a386ce17a09267a79d7e5a379d197a079a8baf079856ca9795f142c7930f733790a79da7905693178e27dd57873a16c7848136a77c7bcbe777e2550777ca395774f21bb77355e3c772033db771d172676fad11876994f8d762d2c7074fb376774fb0e5574a902f074992f8f7481b2d2746b26a573d8eb34730b977a72df4a027255c0cb722c8a8a720419f1
  | 5, 9 => 0x8e878aa28e61eadf8e413a4e8e365cdd8dee54bf8de7c8198de5e94e8dd1e4458dbaf5c58d937c3c8d3fcb008d1ad3a98cf606b28bbc7e6b8b95e5d18b6b4ced8b65af478b18c1308b15f4178b027b008add7dbd8a85f0d58a776ee68a6de4138a6bbd308a63295b8a4262b98a1cfe0b8959e4108955e7138944915089431501893a3a4988cd394087eda9e587abb2fb86d93cc186bc7d4f86895561867b82a886582608860e265b860af22d85af1098859968a985217ae384ddc3fa843c3b2983876727837ba17a8367708a82ca116082c034ee82aeda91829a7697826fcb568246aaa182455c528230ac3581be0878815c6c618151bb458112655e80fe91ff
  | 5, 10 => 0x9d07ebf79ce24c379ce204dc9c466e4a9bbcf71d9b9144939a5b0ebd9a4e80c99a31a59999f4ca9398dd862898daafa498b85ad3987cfac4985eff1f982e6fdd981c3fbf9770dbcf96c7e69b967f5858964631c7963837a39619d36896025edd95c73d24958b1f1f957d4cd9952fc1ee94fbd3d994ed8aad94d26fbc949cb13b949c86ae947de4ba945350bb9449d35093df201793c61b2c93c32d4393678a2d933e2cd29335f7c692eeb94392ec94ba92bf0f74927dc08e926948459257be63912df0169124fd5c91138ea190f1f96290be235890bb8a46908e3fb79068395f905368e0901afdc08ffb4f288ff3803a8f979cc18f7a15ff8f53024d8f2b1ee7
  | 5, 11 => 0xaa321251a9e3e384a9cd7a5aa951eb12a94d76b6a8c06e49a8a297b5a80af308a7e0d5c0a7aeb43aa7913e2aa77d74b4a738c0dca72c1e56a6e73688a6d684f3a6bc514ea6aa0446a6693d9ea65ee3c2a60bcccda5ed9556a5895dc3a5680edaa562d579a54edab9a4df0984a4ccc0d7a4ba3019a441af9da41527dda3da7c3ba37e93e1a3117eeba2d3b6c4a2c9410ba2b7e6aea2b4db7aa2b0a228a27ea0cda261b760a22a93f4a19770a5a136de5da129f174a119c65ba10f397ea0e9a067a0b1ae64a00e7169a003e3629ffc7b8c9f7e0bbb9f7185959f5751f09f4609119f41a25c9f2bd0509ec6a8789eae84809e9bb3109e9b1a769dae1af49da1c99c
  | 5, 12 => 0xb789e7b9b73f4de8b71cd466b6ecc049b633f8f6b6145f0ab5c45f4cb51edd3ab4f251dfb4d75a6fb4d40c0db4c7deddb489a030b45b4d5fb4553ff1b452a222b41773e3b3f64358b3f51e77b37cc765b363d4b0b2f47775b2d98135b2ccf3a6b238dfa3b2186a6cb20a3251b1ceeedeb1b19684b15e07c4b1286a84b0b78dccaf2e7546aef5b633aeb8ddd7ae74401eae6c92cbae4dd233ae32d467ade7c35cadcaade2adbb4a8aadb95385ad8d5281ad491234aceda2c4acb4e5c6ac8c4004ac6b3b94abb54808ab6c8544ab1bcfb9aae3933faae1503eaa9e039daa9b2d19aa9a78ffaa8f988eaa8aeee9aa78d848aa64059faa63f9cbaa5b864faa55d5ba
  | 5, 13 => 0xc6b6562cc662f6b6c64a1da5c63deebec63768b4c626f602c5ef8835c45f68f2c456879ac3f95d18c3f476dcc384eb16c37ec5dfc3621eb9c2eb0906c271081cc1fc27d4c135aca5c0e5c499c0ce3aaec0a0aec3c09fbf3cc0760607c068d839c03d893abfbbe295bf3a14a3bf0e86a1beb8d4d4be309757be28ecc5bddf5f37bd783069bd3be6b4bd0cbe15bcfbf2a3bcf9ea2cbccf8bd3bcc12e25bcbc319dbc80ba81bc4f684ebc07789fbbed44fabbdbea9dbbae1d6bbb9ec453bb8df7cfbb7c9d72bb3cef95bb0bb9debaa8894cbaa631f0b96f31afb937d527b926ee51b8a7b3fdb854c0b9b81f6137b80e06dab804396fb7c8376bb7aab58ab7a9191f
  | 5, 14 => 0xd4e30673d44b5001d3f7ebbbd3bca549d365aad5d359e071d348568fd31451b3d30ac6e0d2cda099d29d608bd289dbb1d23db1c1d1b61ed6d17c600ad144108fd0f8ae7ad0b966aad01d72f2d00e898dcfbbcf90cf28d9a9ceeb09ccce7b5b0ece51a4b4cdd8a7a9cdc7f614cd9c6812cd7970e2cd695a11ccfa3b7accf92b17cce0b834ccb3f8b5cc9ca64dcc53f3c7cc2b602ccbebd17ccbe0a63fcbd1c953cb896dcbcb68a13bcb607126cb3ffb79cb0192a0cabd2b0eca8ce8ebca6d236fca55dfdfca52efcaca1d23b1ca1aa604ca1a2474c9f195afc9d6077ac9ce56a9c9b8ceeec9ad4ce1c92644aec91996b1c8d58878c88b982dc848f5c4c7b8f0cf
  | 5, 15 => 0xe4f779a7e4a71902e3fe2f36e3b33b75e38d958be377d2d2e35b3d8fe35a3116e2aa6919e27edb17e2564779e247fde5e2126acee1af930de1a0ebcde19bd53ae166d9eee1540342e1442a77e0cce47be0594aaddffbee18dfc3311adf408548df38cfa9deb9a88cde8637fbde73abfcde1ee773de061146ddfb4a6dddac4ef1dd6f5289dcfa2272dc492c67dba5e233db8868d9dad1232fda925448da43eb74d9fbd59bd9ef87d4d98ab4d3d91c54bbd90461c2d8c1e23ed8af4bffd81e6608d7ffef20d764599ad761046dd6b03ae4d68cdf35d5ef64dfd5eb8618d5cf2f45d5b00365d579b4c6d56e7ce6d53f4354d531d0b0d5214396d50e9962d4e80b6c
  | 5, 16 => 0xf527ce42f4f328ccf4dfa874f4b2eeccf44970d5f42c03b1f3e990e9f3b72ba7f2dd429df27adeecf26e5315f2047d27f1be49c7f0b9d036f0a430c4f0736a5df0510caaf04ea160efe12d3eefd87028efb59f3cef7d094eef62d07feea46a5cee484c39ee393b86ee0f4425edcaba3bed15cf16ecf4dd9eecc4d191ec45dceeebce4c4debae61b8eb709991eb64b59ceb060f57eadfb213eadcd230e9e753f7e9e686c9e9910f6de982935de97d87bde97a6bc7e905eb2be8ed98f5e8dba617e8b08855e8013d9ae7be4a0be7a4c036e7752d6ee7638b45e6f1e1c4e6cf6ecae6ce6922e6bb5191e6aacc1ce65bf829e58e374ce5220878e5187da5e508d404
  | 5, 17 => 0xffbf4535ffbd7a01ff4e66f4ff268b9bff177a75fefaf8acfef8bd4ffef028e8fed64c8bfe76ec8ffe614219fe36ded7fe0fddf4fe0523e4fdd64c22fdbc187dfdaabe20fd7e5056fd57d873fcd52d86fc396359fc27e205fc1f71bdfc168275fbfed867fbfdcbeefbe8b84dfbbe5e61fba6b2a3fb75c4f5fb039081fad8027ffabf2af8fa62e7b9fa39c7b0fa3754cafa286d53f9e86614f9b9b943f971420af94c3a12f945b408f85cf2e1f8515277f84adb99f7e7cdd1f7b401f4f7b2f57bf7b114c9f7a87dccf799ce4ff7684031f75d1c3df73d341cf6bdcabaf690344ef684a629f64cb085f5bf4bf5f59baeeff57f5370f578736ef557edb2
  | 6, 0 => 0xd8f55f90d20f7f60cfbac450cdbe6c00c8ccfdc0c6141da0bf730850be5dac20bd304160baf19150b9f8e450b93f9ec0a7d98fa0a4b576e0913b97608f96f7a08cb67c808b13423089fd9c6087a4b4108737b8b085d5414082957be0815d10207d32e3707c453220736b9b6067cf71405e4ac1705a28d4f058cd592055024030536c5c305274a7c051c921e050b37c104f882dd04e6af2504d7f95f04bbf4cb03e4113903e1aa5a03ae20d103623ab1035385280314b26702f39b3e02e6d67902bc616302927cec0291707301e35a6e01b24c24012320c70108ed2200fd529700f792c500d1709f00befecf00929ca3007c0a9900609678005f8c3b004ae7cc
  | 6, 1 => 0x183a902517face1417ea053417d00ec6179a8c571785adda1721a7d116eecb7616e33fd016bc180e16ba2a6d167c7240166b8c96166b17e315fa36f615bfdf9615bbd796154efe89152cb9951517936a14b95add14a4c49314a30283149f2738148dccdb147cded8146b847b13ff061513b6041c137a3b15135aa6eb132f892912fb559512f7772312a3f503129b309212786701120a05141207f80c11e2f16211bb388911a9267b117d9879117036e6111779b710fd93bc10f1d9f410e9f47110d7a64f10c64bf210c257b21093e5501040c1360ffb8b630f5d690f0f3f5ceb0f2fb34a0e5993040e3447020e0e3cfd0e0c965f0de625890dd4aeaf0db2f8cc
  | 6, 2 => 0x25570353255648bd254e3225250e8fe224f8a68624f49c0d24d278ea24a932f72441c5152438ba1723e3e97923cb3ae62398215023863f442384637a2383bed7237dedab23736898236c934e2358ff322346c5b122f3a19722c049a522b257692286c9672275b3f7221e5adf220830c521ed8b3f21e7410521bf53af2143995821404896213c63e820da15cc203dd58c201aafc31fe6b5b11fe232891fdc41a31f8f83e11ed65d5f1ec857371ebc29ba1e37fce31d5c41431d57a5c21d505f851cf088851cb2f15d1c3798701c31e89a1c0ef2ae1b7e535b1b0ce9d91ae3feaa1a5b5eb71a20e1ae1983bef01966ede9191c95421904315018f7372b18807dbd
  | 6, 3 => 0x318fd84e318df80d3142d1e930a7eb2f309a4b87305a9cf7300d6fca2ec4be9e2e23982f2d6b83d12d5236fa2d2df2b22d2b31972d2b1c2e2d26c9d12d117dc02d08c75d2cf679262cf32cbf2c8f97762c6968362c5ac7182c599ef42c3e4a742bbd0ca52ba428fd2b56689e2b2b00ec2b1853252acfedab2a7a319c2a613c952a4887162a1df22e29ff020229cd67c829aa82a92999284c2956a6db294c406328a8706c28a3bd45288edec8282c4941280ec88127fd934f27f4cbf127e2f7c327a9310f2780eeb727723c182768319b274a1f2e2739e16c2730c64726f07dea26e1fec126cbd992267dc72e26572aef25c1ca7325acfae12571b4e225593020
  | 6, 4 => 0x3c8ce9b83c4f2ad53c2171963c09048b3bff20c43bf7aa2e3bea60893bdaf3293bd9b31c3bd91e993bc9c16c3bbf7f773bae251a3b973c6f3b6b9f683b428e203b37a3123aff7c4b3afa70d03aaf504c3a6bdd0f3a2cd1e83a2c6c8439ecc6b639e241bd39db6c5939cd5e3039b45b923987a587397caf5e38fed3ed38e09c76381706aa37ef04dd379f8a16378a706b3773fc143769284f37688db2374c65fc37323257373168f73720d7fa3716c63236fd3f8036cafb61362d27c43629c2723613d335356a32e5349a21663480c71a34776d12345eddf3341cf894341a53c533f61f2e33ef444933a474c3336b10d432fef10a326dc51531eff1fb31a73326
  | 6, 5 => 0x4cbff9c04c991b384c92df214c3a85e84bed4f5d4bda54434bbc2b314aface004aab51aa4a938cd34a4b3abd4a2d743c4a17e8ce494dec4048f2e5cb48d8b22648c7862c48c757c9484808ae481c7aac48035cba47fb01794768597647543def46c34c4c46894c2d4671b2694648b66045f8173944f30fec44d8dc474440d86e43fa037643e2b15f43910b5e435286ff431d830342dc291342a6d289420c8e5b40d40a47402f434a4024898f3faf2d033f9b339e3f6733c83f44f6f13f3480963f1aa6e93f122c803f10a9963f0efa7c3f0e3c033edb76553eca1bf83e7d340f3e7b0acb3e65c49e3e1de6e43d57f3fa3d477b623cf994a23cb1e2633c9ff65a
  | 6, 6 => 0x587f692e586e0ed15864941157cf32695750106957495dcc573b98205730eea2572ca82f57296ff957226b9356e53caf56ddd8f0564c945e55b7b7ce5567cb5d55557d3b5525b8bb54fbd69354e7dfe454cd9f03549fb457540c4f1f54042a0753e55a0153be11975306abf052e8e6a952b8392952a434205265cc1751f63a59518c533e5152adb651443bce51415359511fe345511d13e05111dc5d510aa6c8510a82ca50f0732350df18c6508ece46508a996d5081d236506896be5057e529503db184502c57275024e4144ff441a44fecf14c4feb110b4f6ef58c4f45e3c44f098cd14eb93d4d4e725fd84e6c6c5c4e6b5fe34e1190224dd094ae4ce2dedf
  | 6, 7 => 0x668e1e4b66795c28663f03fa6607c1e765fb8cb365ebe31265e1895965c0ab98659bc70a6520248964de448764cecb67649956e0648343616476d7706416c77463fe805e63b004c363a896db634ab0e4633a00a662cb243d629f963b629df16c6283f106624bb62c623ded9b62291433614997a1610b47ef60ee9b7d60934a4d607bccb6607916a86067bc4b603c3e06602887c15fd20d975fc0b33a5f3a15e25f03f5745eb4915e5d36dd0e5d24b0085cee8f9a5ce534e65ce473465ca1fb4b5c513ac75bb6bbc05b7bf2f95b25076f5b0c97635afd0f585a630e245a612aac5a5d6efa5a3bd4ed5a271dcc59a2f8e3598100db591c232b58d015c758999cd3
  | 6, 8 => 0x78015b4077e7279b7781290d7744929376f6b5d176eaba4776dc822c76cb27cf764af6e9763754e57625fa8876247e39756d31b275193133750ace0174c71c527485996872c56bf172ad9c52729c41f5720cf863717f9e8771723e4e70be07a9709a761c6f6a38ad6f2f9de06e8a1b9e6e0d22846df3ce966dccc5d76d8db57c6d6cc1456d3ab7d86d2194316d1a38066ce9b7ad6c8104156c6922936c34d4916c21b6ea6b85be836b82f6286b7d880a6b734c876b2551fe6a2511866a02f0ca69d946b569bee97069b1595f693182bc691f7ffd68bff5186822968367b1f78d67afbafc67aa4cfb67a86cba6798c3196715fab0670f5a0e6704a05367046a82
  | 6, 9 => 0x804c0792800e3f6b7fed98397fdbba8d7fcd1dba7fb02c8b7f651c9b7f5605327f48d13c7e9f278b7e6c312f7e5bb52f7e41818a7e36a1b87e30272d7df4f7d97dd8325f7dd3629a7dac29637da826697d794bf17d3e057f7d11aa5c7cfc66f87cc9b6c57cc0890b7c8c27167c7905f97c5c37947c4c31b37c4215b07c19a9e07c0e698c7c01311f7bee1de47bed47b47be6fd7a7bd5a31d7bbf10247bbb19297badb5c77baa4fd47b8edbec7b418c447b22a3867ae6aee57ac064df7a9c5efd7a96af277a5451187a42b52a7a3a1d737a30a6247a29bd647a28b0eb7a1d055779f48b6f79da57ca79d197a079c8fd6d79a9aa4a78c89333784d2369783b6062
  | 6, 10 => 0x8ae0a0d88aa3bb4e8a9a07fc8a8987a989d8032889c1e70d89ad5ce5897d4e4e8977d4188944915089433c4c8933c0d189035b5688ed1526889e6055889e160d888cc99c887421cf880798318797c5db872daf278722762486855aab866f45aa860eb65185d3026f85ae421185a6027f8594a822852e19fe850fd91584ddc3fa84c3d6e784a19f468473ef8784269100841843a383bb0f4a8399efdf8398dc3783901d8a8333e6158319a0db830c150982fb3ca082a82ce182a68ba28296d2848287a9fe827449ea82498a19821e7234821b26c5821aab5982112b2681d3b814817ab7b08179ab37811fdb7680a78464809c91f8807eb3f8805ee410805251cc
  | 6, 11 => 0x9491b8bc94710bb194465c9e942d9811942c8b98942c28f9941ace9c93fe26d593df87c093db28ce93a195a1938761fc9376079f9367e6ff9323f48f92fee7f392ed360592e058eb92cefe8e92874b6192429e089239170a9230f6c49216c31f920568c291ca21e691c9156d91a844fd90e4eb7b90b95d7990562db19046e2498ff3803a8ff1588b8fc35c1d8f920b608f6486ec8f5bf80f8f4d67a78f0f97828eff12148eee91c18e99dddb8e8b1ec98e8a343a8e7f9cbc8e78d9dd8e46a0338e0b5aac8e01ad318df5dba38de481468db0d2218d7345408d5972ec8d5689128d13416f8cdde4c48cd92be78c38bb288b816ea18b4123388b224c038b0003ca
  | 6, 12 => 0xa1a07ba3a169aed4a1692e07a136a929a11c7584a0e9a067a0e4f5d2a0b1ae64a028835a9ffd8ab59f5d15779f58c82f9f3e948a9f2d3a2d9f00b3a69ef2cc619eeb9b899ec73e5f9ec1d7af9e84a8039e5d26c49e344f029e1f9ccd9d9c8c1a9d99e2699d5c1fbb9d41ec169c7e287c9bbd77df9b9a470f9b98809d9b21c72f9aac171a9a677ab69a40ccc19a3ee28699f4ca9399964efe996da93c992233c798aa125e98913311988985a99873d7e6984032e6982c304c97ec6c1497c2b97697aea3ed975e33b097456303972f164d9705811d9701a2dc96880d3c967bcd37967b4bd09642fdeb95d8781095c73d24958f4960957b8cbf952fc1ee94bb8870
  | 6, 13 => 0xabb54808aba3edabab77eca7ab33ac5aab1cd5a9aad83ceaaa9f4c75aa9bc250aa818eabaa70344eaa552fb4aa20f1bea9db5364a9639bf7a96223b9a9493c55a91720a8a8c598eda8865c76a8854ffda8802d8ba86c28d1a85ace74a859c1fba81e58cda8114c97a7fff23aa7ce71a2a798f585a793e4bca7913e2aa7879b28a757ac58a753a14ba73d78b3a72c1e56a701bacea6a6eb1fa63a425da5f3b462a5bbe7a6a5aa8d49a5a9423ba5440c8aa52812d9a516b87ca48ed4b1a4031b7da3f1c120a3cc52fda3a39ea2a3617ea9a357d679a33da2d4a33d7230a33c4e58a32c4877a2f2a240a2cd9a48a2c7143ea2c2b085a23de934a1cc09a5a1b1d600
  | 6, 14 => 0xbb01e32bba9f6ac3ba9306c2ba6dfecaba6b54a7ba6778c0ba5ada1aba4ac349b9c2216cb9c06fafb9ade163b9853ea7b9261c09b88a04e9b84d1557b7345902b72842dbb721a390b7072b5cb6e8805eb6d396feb6a7278bb69099a2b67d0c7bb64c8815b59fecddb557d56db4e11ff4b4128657b3f30cd6b3445feeb318d1ecb2e19400b2dd6c68b2c338c3b2bdbc1db28d1367b272dfc2b2618565b1d08686b14dad36b0ba74b7b0aee1d4b090576fb066544eaff4cc77afd21823aefb2d1aaee698c3ae705840ae4fd798ae4cbba2ad67a1a6ad491234ad2fade2ad0c653cad02d6c3ace8a31eacd748c1acd132e9acd02670ac7656afac1b7ddbabefefd9
  | 6, 15 => 0xc4e976b6c4c9524cc4692fd1c4655ee0c4525a82c44d90dcc4426da5c42202dac3d15635c3cb0d2ac36d5518c33391f4c3211a7fc2cd69edc2c91ca5c2aee900c29d8ea3c26a4363c180a3b0c1470886c136c48cc11f9581c0ae597ac08b1b67c064d466c05ba242c05025cec047140dc03b8aa3bff5baebbff3b26dbfec3018bf9b837fbf7ec9c3bf6b44e9bf31a2acbef810dabef1bb84bee0e5c1bedddd35becc82d8beb83786be921ba5be5a9e55be4f6e8cbe36d424be2624c9be2579c7bdf68c99bdb12137bd63e7e7bd49a6bdbd3b319cbc9459ccbc8364a4bc23f1a7bc1b317dbc0420a4bbd78746bbbc1b21bb62ca8fbb330decbb113e04bb106a39
  | 6, 16 => 0xd1010882d0e33094d0bfeb3ed092a44cd07cb9b2d0593c0ad025cef9d0167266cfaac634cfa5afb1cfa1ef83cf95ba4fcf8bd251cf7bb6f5cf65d7dbcf60444fcf22ce36ceed706dcee348a0cec87eabcea400d0ce9428b1ce90fc45ce73fb80cde5185ccda047c1cd94646dcd3668d5cce0b834ccb6212fcca49a52cc9bfe6acc381f08cc1a38e1cbdc3b09cbd81b37cb7efe93cb68a13bcb622b17cb5fefc1cb45bc1ccb0050abcad0e089cac3f5c1caac69c1ca88c919ca50bbc1ca0b0550c97e3136c95a07ecc92f5a55c91dfff8c86b4abcc83d89f0c719f47bc7089a1ec6dd3ed3c690ef04c6763253c5f71b03c5eb6863c5e4f2fec56203b6c550e95c
  | 6, 17 => 0xdac4321fdab91b22da84f07fda177c01d9f71eead97bbcadd9252b6cd923f0cdd8e9930dd8d7290ed8cbbc76d8b1d53bd88fcaf0d85202c9d8461ed4d83f1e57d82dc3fad7d31f0fd7d27529d7c6197dd7abe5d8d79d2005d79a8b7bd71dfc60d71166d1d7000c74d6b6569cd6a4f1d8d66ed3f7d5a7f562d5851998d5488ec2d54148b9d52fee5cd51d23c4d50e9962d4e30673d4da8723d486296ed4794f23d477fa28d477795bd463244dd444f47dd43e5af9d42ac0d8d3f7ebbbd3f447e4d3cffe65d3c8b9e2d317b4c7d305618ed2cda099d2ca9954d263e949d25fd694d24b0bb4d23fe7c0d20371b0d1f9e6ddd1654eafd143e37fd1429a56d11262df
  | 6, 18 => 0xe6eada15e6dda139e6ce6922e6aacc1ce652ab42e6271d40e5bb41dce59b5ebbe5812b16e56fd0b9e52f8550e52c44d1e515a1c7e4f9378ce4dbb9e0e4811cb6e480dc81e4776286e3fb6fdde3ee7eb4e3d44b0fe3b5fb10e3660f61e30ca29ee30317cbe2ce9343e29a75eae2094816e1fda2c4e1d58dfee1c111ace1bfc302e19bd53ae1882e67e1626cf8e15637c4e13c346ae090e36de076afc8e065556be031f0c8dfddf8c1df8b85f3de4ab7d8de43e4d3de2b20fdddf89c7dddef4868dde6883eddb2cc51dd9b8f6fdd9898acdd873e4fdd8599fcdd3275e2dcfad1b0dcef37c5dc8003a1dc5e7286dc54c554dc49468edc10eff0dba725ffdb238c7b
  | 6, 19 => 0xf3960b73f38bb46cf3714474f369ed96f325df4af25160e2f225d2e0f1107970f0e9b9acf0de015ef0bcef92f05239bdf00df44ff00db6b1ef8b011fef486fadeede5515eeca6675ee4ae413ee2e1894ede9486eedc30a4eedc0be9cedadb617ed8b6db7ed67a374ecca5c62ecc8ef3becaefde4eca0ae6dec9ee339ec836af5ec7aeba5ec459850ec425a7dec3d173aec310020ebdc61e4ebbb4f9feb98503deb42ab51eac64bb3ea9d81b5ea5fb98ee9f6972ae9e6352ee9b696bee9a86d07e975e829e95bb484e94a5a27e9094b3de8ff4a37e8dba617e869ec45e8395527e7f005d3e793b512e770792ce76821e3e744eb2ae72ada89e718be02e6f42e03
  | 6, 20 => 0xfde3848ffdd74ff1fdb93c9ffd506216fd2bd448fd269e3cfcd1ef96fca7d0d6fc99158ffc8c7c8afc6bed2dfc5995e8fc4869a4fc3954a8fc267dfcfbc0e648fba6b2a3fb9bee81fb955846fb839eeefb68ea7cfb5810ecfb437385fb36659efb0ad79cfb039081fae95cdcfadca9d4fad8027ffacc4f0efabfc7acfa140641f9f9d29cf9e00b0ff9db829df96e662cf96c7141f9693218f9646195f952fcdcf93c39bcf8d9fe5ef8340b77f80ebf75f7fb158bf75bdc30f752f141f7447704f7304e2ef7161bc5f6f0b6aef69c3755f68adcf8f64159f6f62bb3bdf5aefc29f5809374f573c626f4bc799ff472a363f4495663f4303fb4f3e23296f3cec871
  | 6, 21 => 0xffecb5cbffe0c383ffce7561ff9b6fb6ff813c11ff72eeb4ff6fe1b4ff4e66f4ff326ea2ff2976fcfeb7f09ffe8e9126fe7facb9fe7d7af6fe76ec8ffe6ecda4fe4b309efe3a3ee9fe180969fdf90c4dfdf17d95
  | 7, 0 => 0x27b801ee269ef6b426930a9225dd97ca25cd91e92582915525685db02557035324b9db402441c51523ac64992352f7d623419d7923415b6d22166f9821ce839f2182bb76216887d121572d741fe4139a1fd1db2b1e286fb21cdd36261cd880781c29bcc419f1da7f194ad16e180b7bd416bdbeac16bc180e166b17e31617511115ef63bb1570480014a6b234146a710a141b4aa413c367f913a671bc135aa6eb12bc9db911d605451129ccf0111a234f110cd5c310aca41e1085cab81065ccb2105f56e30ffabc5e0effc4170e8112ae0d29f7110d1976be09bd9e3c0835f19405c2aad805381bf6029d40ce025175fd01e5f4470138461700d1709f003c1023
  | 7, 1 => 0x56baafed568436f9566a03545658a8f754e58f1d53d161ef53a251f453206d325246f9235245951b52018dc151b0349f511544f24f3d47dc4f2bed7f4dd5ab314bbf496a4ae1062c4acd790549a9e39047bdbdb246dd7ff146c34c4c46b1f1ef4560d266453ed81544b1e242439cd636422b729441ebf2ed416dcc4a40ea8d6a40c6c3393e3416ee3d22f5d73d08c2323cf767d53c61b9213c505ec43abf37753974e070378cbae235ba1b5e355327d83502ced733531ba13284bb8c31c0a4732f7892332e5c7c902e45371d2dcbb22c2d117dc02c7c9cd62c2660292afc17e62afb0b6d2aa13bac2a6e16e52a28e49a29cd67c82911a7e128ca3172284bd6bb
  | 7, 2 => 0x8092c7078086db7780816caa80055dc77f3410367e36a1b87df95a5e7df8d9917dc654b37dac210e7d9ac6b17d794bf17d4fb6c17c89c1b17be4219c7b7b47137ac3fa8c7a847ae579ebcb4579d197a079c03d43792c266a783eeb3e7824b7997806679a7625fa8874e14ff774c71c5274b5c1f57342a81b7171fa216ff792896f8996196f719c506ed249926c14b6a06beba39969e6349c696d904e68c866b268111a2b67d0cec2671b86ab66643a2465e65ebd659306e063f25c0d63e626d963bdeb64635fadec63069edd62b8a4db60888b92602887c15f214d135ed935a35d7bdf545acf0d6c5a3bd4ed59a155e6588af1ec582448a857f475df57d137ce
  | 7, 3 => 0xbd073831bca28e85bc7cb5cbbc45387bbac38cb1ba81b0f9ba7ef3f2b9c2216cb9a6b547b944f33eb843944fb710b62fb437223bb19cac3db014fb2cafec2b2daecf7acfac3a71beab3c078dab33ac5aaa8d91b7aa84bb06aa8483f1a7f84cc5a60ddcc0a542467ea52812d9a516b87ca14c18cfa0dd3c66a0b1ae649b8726409ae7da40990c6155984bc6ab972f164d970ccded9519b073944bf0cc941ee1eb93bb1ec89379e3869367956492cde78090e9821990aa02728fd40b788fa87d768f1cbef18f028b4c8ef130ef8c8478018c5f2bff8b412338895fdb3b890ce62987ac81338555411e8398dc3782112b268202ddc98186991e811e803b80df900d
  | 7, 4 => 0xfe7d36c9fe76ec8ffe51a01efe4eff39fcca0c88fc6a46dffc6186b5fa7716b0fa111822f96c7141f8c743faf7570b67f56c9b62f55bb479f53d8b67f208b3b4f08f8a09ed2c5104ecb5009bea8085d1e9b0a380e9a5e9c5e91abde0e7aa854de55b1352e540dfade52f8550e4ecff9ee4b90348e30905bde261fcacdd9e58cadb0f5843dacab1a6d8a77292d7a7b4ebd6949a0bd3e29ccbd3806238d32be2dfd31a8882d2cda099d2103efed1024eedcf4fe8d5ce7d3e72cd4c9b1ccb68a13bcabdc41ec9533b61c94d6c4fc768cb5cc5933e73c229f7fac224e873c222b1f1c1bbf05bc16b656ac1070e10bf413fccbeadd278be98f3a0be4f6e8cbe254cb7
  | 7, 5 => 0xffcdf494fee96144
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269d1cd36f1c9533b61bf98b147bef1a836ba2e0454a7f84cc5a5e2e6eba3f876e6963660d167d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d623419d791249c6e811927a610f1467160ed4e76f0322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00cc00ff00ccff00aa00000000f000f00000000055005500550055ff000000ff0000fa00fa00ff00aacc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xfa00f000fa00f0fa00fa00fa00fa00000500ff00ffff00000000000005000500550055fa00fa00aa00aa550055000000000000ff000000ff
  | 0, 2 => 0xff00fa00aa00aa00003300000033ff000000aa0000f000f000a00080ff00fa00000000f000f000f000f000000500550055ff00f000000000
  | 0, 3 => 0xff003300000033ff00ff00000000ff00aa00ff00aaaf00af00aa00aaf000f000a000a005000500050005f000f300f000f3ff00f000aa00a0
  | 0, 4 => 0xaa008800aa0088aa00aa0055005533003300330033f000f000f000c0f000f000ff00ccf000f000ff00aaaf00aa00af00aafa00fa00fa00c8
  | 0, 5 => 0xf000f000f500f5ff00cc0000003355005000000000fa00f800fa00f8ff00aa00aa00aafa00fa000500050f000f000000fffa00c800fa00c8
  | 0, 6 => 0xf000f000f000fff000000aa0055f000f000550000ff000000ff0055aa005500aa0055ff00f800000000ff000000fa0000fa00fa00000000
  | 0, 7 => 0xaa00af00aa00afff008800aa008800000f0055005f00005500550055fa00fa00c800c8f000f000ff000000000000ff00fffa000500fa0005
  | 0, 8 => 0xff00f000aa0080ff00000000003355005000550050aa00aa00ff00aaaa009900aa0099ff0000000000fff000f000f500a0aa00a000aa00a0
  | 0, 9 => 0xff00f800aa0088f500f000000000ff00ee00ff00eef000f000f50000f000f000f000e0f000f000e000e0fa00f800aa0088f000f000f000ff
  | 0, 10 => 0x550055ff00ff00aa00aaff00cc00ee00ccff00ff00cc00ccf000f000ff00ffff00ff00aa0088fa00fa00f500f5f000f000c000c0
  | 0, 11 => 0xff00fa00ff00fafa000000fa0000ff00ff00ff00aaff00ff00fa0000ff003300ff0000aa00aa00ff00ff0f000f000a000aaa00a800aa00a8
  | 0, 12 => 0xee00ee00ee00eeff00ff00aa0000ff00ff00ff00000f000f00000000f000f000f100f1ee00cc00ee00cc000000000000ff55000000550000
  | 0, 13 => 0xf000f000f00000ff00f000fa00f00000cc000000ccff00ff0000000faa00aa00aa0000f000f000a00000000000005500ffaf00af00ae00ae
  | 0, 14 => 0x33cc00cc00dd00cccc00cc00dd00ddff00cc00cc00ccf000f200f000f200000000ff00f0cc00cc00ff00ccf000f000f000f5
  | 0, 15 => 0x50005000500050fa00fa00fa00f0ff00f000ff00f0ff00ff000000330f000f000c000c00005500000055fa00fa00ea00eaff00cc00000000
  | 1, 0 => 0xf000f000e000eff002200ff0022ff00fe00aa00aa00003300330033050000000500005000500055005505000f0005000ffa00fa00fa0000
  | 1, 1 => 0x330033ff000000cc00000000ff000000001100330011003333003300000033f000f000fa00fa05000700050007ff00ff00ee00ee
  | 1, 2 => 0x50005000000000550044005500440f000f000f000c00000f0000000ff000f000550055f000f000f000a0f000f000f300f3aa00aa00880088
  | 1, 3 => 0xff00ff00000022f000fa00f000facd00cc00cd00ccf000fa00000000ff00ff00ff00eef000f000ff00f0aa00aa00000000f000f000f500ff
  | 1, 4 => 0xf000f0000000ff00000000000055f000f000ff00fa00000000550000ff00ff00fa00faf000f500f000f5f500f000f500f0ff00ff00000055
  | 1, 5 => 0xaa00aa00bb00bbaa000000aa0000f000f000ff00fcee000000ee0000fa00fa00fa00aaff008800ff0088ff00fe00000000000055000000ff
  | 1, 6 => 0xfa00fa00f000f0ff00ff00aa00a8fa00fa00ff00fa550055004400440000000005000505000500000000ff00cc00aa0088ff00fa00ff0000
  | 1, 7 => 0xff00fa00ff00aaf000f000330033ff00fc00000000000000005500500f000f000f0000fa00fa00f800f8fa00f800f800f800000500000005
  | 1, 8 => 0xff00ff00ff00cc00000000ff000000000000ff00fa0f000f000a0000ff00ff00aa00a00f000f00050005ff000000ff00aaf000f000f000f3
  | 1, 9 => 0xff00fa00fa00faff00ff00fa00c8ff000000ff003300002200000022ff00ff00880088aa00bb00aa00bb00000000ff0055ff00f000cc00c0
  | 1, 10 => 0xff00ff00000005ff00cc00fe00cccc00cc00cc00ff00000000ff00fcfe00cc00fe00ccfa00f000000000dd00cc00dd00cc0000ff000000aa
  | 1, 11 => 0xff00ccfa00fa00fa00eafa00fa00fb00fbaa00ff00aa00aa000055000000000000aa00ff00ff0f000f000f000a00000000ff00aa
  | 1, 12 => 0xaf00af00af00aafa00fa00fa00f8ff000000ee0000ff00ff000000eef000fa000000aaff00ee00aa00aaf000f0000000a0aa00aa00aa0088
  | 1, 13 => 0xaa00aa00aa00ff00003300000000ff00ff0000000300000000550077fa00f000aa0000ff00c800ff00c8f000f000f500f0ff00fc00ff00fc
  | 1, 14 => 0xff00aa00ff000005000500050000fa00f8000000000f0005000f0005ff00ee0000000000001100000011ff00ee00ee00eeaa008800880088
  | 1, 15 => 0x1003300010033ff00fe00ff00fe000000000500fffa00fa00fa00fff000f00000003005000500040004ff00ff00aa00afaa008800ff00ff
  | 2, 0 => 0xaa00aa00ff00fafe000000fe0000ff00aa00cc008822003300220033aa000000ff00fffa00fa00ff00ff00003300110033ff00ff000000aa
  | 2, 1 => 0xaf000f00aa0000ff00fc00aa00a8f000fe00f000fe550055005500000f000f0000000f0000ff000000ccff00f800ff00f8f000f000fe00fe
  | 2, 2 => 0xaa000000aaff00ff00ff00f0ff00ff00fc00fcfe00fc00fe00fcff00ff00ff00fcff00ff00f000f0fe00fe00fe00feff00aa00ff0088
  | 2, 3 => 0xee00ee00000000cc00dd00cc00ddff00ee00ff00ccfc00fc00fc00fcff00ff00fa00f0dd00dd00cc00cc00000000aa00aacc00ee00cc00ee
  | 2, 4 => 0xff00ff00fe00feff005500ff000000000000fa00fa01000100010001000000000300030000fa000000fa1100110011001100000000ee00ee
  | 2, 5 => 0xffe00fe00cc00cccc00cf00cc00cfff00ff0055000000000000110011ff00ff00ee00ccee00ee00cc00ccff00ff00ff00fa
  | 2, 6 => 0x300000003cc00cc00ee00eecc00ff00cc00cc0000ee000000eefe00fe00ee00ee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x9838001640f01c3a1c403854360440801c001a40801c320040c048001640b8480016403854280040981c1400403848001140801c1e00403838000d403830000b40500412084038180a0440180802004
  | 4, 0, 1 => 0xb81c24004090044c08401804002940981c5000403830142740380c46004018484c25403854480040188c0200401888020040f01c421a40383040004038301404406014081640f814001640981c24044
  | 4, 0, 2 => 0xf014023341901c58004038c460004018bc022640387c0a0040981c1c0041700c2400403848002d403854140040a814001640801c580040c01c24004038ac1400415814001640804808164018a802004
  | 4, 0, 3 => 0x38f80a00403848003d403814003c40383076004018e8020440900466394038540a004038ac0a0040f0e0020040f00466374038546000408038001641b04802004018d402004038d05e0040f04866254
  | 4, 0, 4 => 0x3848082d40a86c001641d004000840c01c240440f00c244340b81c240442104802044018e80025401904020040801c500040b81c244040380c140940f01c1c3f40b81c1400403818140040301400164
  | 4, 0, 5 => 0xc01c1c0040b81c1c00421038020040383092004211200200403918240042381c2400423048020040f01c1c45421048002540b81c24274060280016409848001640f01c1c2140981c1c0440182802444
  | 4, 0, 6 => 0x81342427403854a00042781c240040801c1c4040981c001a4038ac0a2740393824044268300a27401930020040385436004038540a04403854960040380c24264038ac36004038ac0a0440385494004
  | 4, 0, 7 => 0x806400164019440226408048001640801c1c0440182812254
  | 5, 0, 0 => 0x2f97802001ca8780e03020694ba070304800a5c01838002550f01cb6120029480e03000dd4a4070900010a1200968080852b00c02042ca95894010002143c070e848b0a1e03854360050194c02042ba958aa1d090014a8530080010a520900400085
  | 5, 0, 1 => 0x2e830240135a80cd401001a543c03009a000a1e0394000085038300a670029580a010202143c3b0080010a66018004a3753281c060032280c245a000594ac033180400a1e00800b20850194cc4001ca80ca60100185406120080022a0709000c0395
  | 5, 0, 2 => 0x3281c0c1200280c7601000e540c03028004aa1e03874de0052b01c060a0029740653008014ac6e0384800a5601814001652b00c240912a8781400041b54ac03020946ea6c01848020052b04808250429580e1b00021424012d020aea0307004b4575
  | 5, 0, 3 => 0xf1d0060e02295806530009543c0302810daa1e019cc00165018bc02041ca81c0605020254ca420900400a120080010725038740c0500280c1c01001c94ac1d090002ca1e01848e204508038020004297c0e0e000e54d8070184800a56019c002005
  | 5, 0, 4 => 0x804802000b2878be07000694ac0300800f6a5600800c80850381400081ca86c02000415d4ac0317804b4a1e09004667a50f01c681200281cf003050014f003028002ca1e3c804000853c00c24003ba95806123b00143c07090fc00a03179d402005
  | 5, 0, 5 => 0x3e01c06050029940e0329801406010020472a1e0380c1c5850801c24000b2958aa03000dd43c0701a0000a562a80c1c0050f01c087f042878fc01000214fa10090002ca070e8006e395038741c001ca9f006050080143c030087008a030500400575
  | 5, 0, 6 => 0x9168002504281c06043f8e54060e2d0004aa1e0a84800165019f802001ca95806001296543c030009434a030a86c020450800c02000d28780e000d20d43c2b090002ca0307804003950f00c007f0b28780601002094ba0300800b2a1e0380c000b5
  | 5, 0, 7 => 0x301402000429940601001654ac050009410a5609004120854401c181200287806480080143c03008010ea56008106e0852400400081ca80c5e012d15d43c070e80034a1e43048001654281c061200280c24760015d43c030901108a1e0e80c021c5
  | 5, 0, 8 => 0x32830240412a95806120089940e03020246ea03090011639503848080904287914010002143c0c070002ca0302800122550980c2401022958a601000214a4070a84800a56018006e1652b04800080b2958060e0005943c070192000a1e0380c00895
  | 5, 0, 9 => 0x2b01c2a1b00281c0037040e54a600041b472a07070001039501804006447a8780e8e0901143c0709010f4a1e03838008d50f01c3e120028380200040e540612000242ca5d0a848020450801c246700280c180a0081143c030280118a1e018106e6d5
  | 5, 0, 10 => 0x2a01c181202287802000d02143c070ea4800a5628004000850f00c360412a87806910080140e034500072a1e01870002550f000fe250429580e030924140612021b472a1e01804421a50f00ca60036a8780e030700143c070189008a1e3e83800165
  | 5, 0, 11 => 0x2b00cde0012a80c2a1b0009543a150d80400a0701848085750f01c24044a2800063a0080103c070006810a03090044c57501800fe251ca9942a120081140e030900072a1e01a4c020053e84800161ca8780e034880141c012d00010a5600800b2085
  | 5, 0, 12 => 0x380c245a0029980698008014ac00128dc10a56070004a0852b17c0e120029580e031800140e03020252ea5f0981c240050380c001a1ca8780e030025543c3000020daa1e03874249650184802902ba80c02000d0e543c03008012aa030918800395
  | 5, 0, 13 => 0xf00c5e0100280c0009128dd424000489410a1e038484e7a501804b4000d2a6c0e0c090014ca0c0700408a56038d0240050f00c1c7100287806041299143c550186c00a1e090044e7a502804000904280d3401020e54ac030d800daa562a80c24995
  | 5, 0, 14 => 0x2e854240012a80d3c01000e543c07019cc00a030602800255018c002002ba84c0e1d0900143c07018bc00a1e03a380a0050f00d3a000d28780e05001e943c03002306ea1e01804381a5361f40e120029742a050080143c9c0080010a130184800255
  | 5, 0, 15 => 0x5180c600012a95806001286943c075104800a0309001183950f01c3a240028780ea10901143c07090008aa1e0d804080852a00c5e01002a8006050080143c010e00010a9f018480016501814006d1ca8792401000214d8070900128a651883802005
  | 5, 1, 0 => 0x2b1bc0200042878fa0714001456030500400a1e0380c140450f00c36000b287806050205942e070184800a650a81402005038d024002ba854240100299406050080148a01001fc103952b00c24990b287806a500801468120080148a560a84800165
  | 5, 1, 1 => 0xf2a824000b280c2a0a0080143c1d090102ca650a848002550f01c0620002878e8030006943c030700108aa90380c1c0052b00c900100280c24001295d4069800800d2a1e0384800a852b00c020043a86006120080140e0302800aea1e01a9c02005
  | 5, 1, 2 => 0x80012370428780e055600143c0701aac00a54038ac240052b048080836a8780601021ed43c010219010a1e03a182400501800129712a8780e05021814069a00800e4a070e848005750c01c0612002950f0030901143c03298104aa100384800945
  | 5, 1, 3 => 0x2e8541c010028780e3e0900143cb00383800a130380c1c005328301c0012a8780e03568014ac03090055ea1e01800c81652b01c18120228780e12000f14ac120080010a54038542400509848020004280d3400128e543c1d00ab8c8a1e01ab402005
  | 5, 1, 4 => 0xf01c4800042958fa0709011406311800400a560186c082550f17802004a28780e03002c943c07470006ea5601a44020050010824010020780e8e0700143c07000dcf4a545880c240050f01c1c003d295806920009543c240080010a5d0a80400375
  | 5, 1, 5 => 0x18c0020059a87836001282140e12001e872a1e028104a08532830fc010028002e070900103c07018284ea1e2f81c244052b00d2601002958249912821406001b9b472a0307000da3950f01824000b2a8c6001000214ac071884800a560080034085
  | 5, 1, 6 => 0xf14c020404287806041b85943c12020202ca1e0183808165000600e120021942a01000dd4ca150700400a1e0e8155c2550f0b0020004280c02001b95d4240100020aea54038301c0050f07424270b299406010e0014ac030900568a074704800395
  | 5, 1, 7 => 0xf00d6e000b280c5801000e54020004a5c10a1e0e94c02ae55b01c0612002848b400041b5406050209472a1e01ad4020050f00c001a36a8780e2c0002140e03000dcaea0709000105750380c1c002ba8780e0e0025143c070e82800a1e0e81400165
  | 5, 1, 8 => 0x2b00c5e010028782400300594ac0500020daa07018b00039501a4c02002ba81c24004a0e543c07021806ea1e0380c00bb50f074240119a879740100021406120205872a1e3a00d720050f00ca6000b2958aa030d80143c070900170a1e0387424405
  | 5, 1, 9 => 0x1a00c5e0100287806be0080157a070184808a5649004000850f140020404281c2404300e54ca0300810c8a52018480016501ae802001ca9580e031780157a030900408a000981c1c0040f01d58001ba87800253202140e032981072a030900400bc5
  | 5, 1, 10 => 0x3300c0200622b0c0e030900143c0701b0000a0300801843950f01d82120029b006120081143c03378104aa1e01940001650001c1805022078be0e0005943c036000400a5401a68020050384958001ca8797e070500140e0c0280008a560d80408085
  | 5, 1, 11 => 0xf01400080b281c062f0015d43cc80384800a9f0380c240052b01c561200287808251b82143c0e0209410ac706048020450f17c0e120228780e031801143c0a0080010a030280408c650f000fe0836a80c5e010015d4060e008018aa560186c00165
  | 5, 1, 12 => 0xf07400370b29d006120015d43c1d070002cacb3a00c240050f07424ca0b285c0e12008014ac070a84800a1e0eab84a3753300cd40012a8140204040e5424010002192ac703830240453283002000d280c2a300080143c070500010a100384800405
  | 5, 1, 13 => 0xe8495c251ca878061265331430070900400a0701828003950181400161ca99406530081140604128dc72a1202094103950183808251ca950f0120002143c530009410a1e0380c1c4050e81402ae1ca85cfa07090014ba150900532a1e5b8004a085
  | 5, 1, 14 => 0x38300a0013a8780e120034143c030209434a070e94c003950f33c0e0e002b380e03090014ac001b820daa5d0304802ae52b038000836a87802003d82143c03021fc2ca1e01804088250e84800161ca9f430070900143c076684800a100380c24045
  | 5, 1, 15 => 0xf00c900102284c0e0e0080140612008007aa1e37804080855e81c3a1200287824671382143c5f038c000a1200024106d53280c002532287806d20009540e0309264aea0302804003c501830760100281c2a120015d4ac070603800a1e01815a2005
  | 5, 2, 0 => 0x2f8400e120029f40e120002540e0c0280408a03028101225501848ce271ca8740c0500ab94d803090004aa1e01988006450f00cde000b281c0612003514ac03050004aa0c09354020052b1f40e0e00280c2401003514ac1b0009410a036984800395
  | 5, 2, 1 => 0xf048020404280c0a010036142e030500400ad70184802005008106e081ca8400e120001141c010202072a0309010121650f0006e080b28781c00040594acd60184800a1e2f81c500052b00c02005da80c0a0012b1943c070e8c000a540380c00645
  | 5, 2, 2 => 0xf00d000012a84800080b0e54060e0005872a1e021fc4a0850b80c2401202958069a008014ac0701848d6a540381824005639e0061202287402ae1b8e543c12002342ca00038ac0a004000400e1202200c24003695d40a001282072a1e01838023f5
  | 5, 2, 3 => 0x5e8480200042b1c0e2b0900158e150900400a03078004a3950380c24041ca81ca600040e543c180384800a1e00810340850801c3a1200280c2401020e543c034880408a1e018004a0b53280ca60012a878061200059400070a81400803000dc2c395
  | 5, 2, 4 => 0x1804081a1ca9580e030916940612009acaea1e01800341655e81c2400042af40e030700143c032998800ac703854240054400c5e0100284802000436943c03688006ea5300800106150f00c02006ca99402003202140e0c090011ea03021fc4a395
  | 5, 2, 5 => 0xf01c24dc0029582499041b540a010202410a1e0981c1c0050380c245a0228780648000954ac070192800a0309344003953600c1c01002b1d62030900143c6f0009410a5c01848002552b02802000429500e03298014a4070184800a1e0384800db5
  | 5, 2, 6 => 0xf01c06de0029580e030281143c036e80400a1e0380c760050f00c5e0102280c0809128dd43c1b00020daa1e02810106d5090101225042b0cfa07090014ac070192c00a1e0380c005950801c240013ab1c180e0080143c5f0383800a1e038c000085
  | 5, 2, 7 => 0xf20002000428004a37040e543c070700106a0e00094103950192802002ba80c2471020e54f0030280408a070181400df52f81c24001ca9340e0c028014ac0701849c0a5401804005950380c245a2ba80c0a010037d4ba150d80400ac7038301c005
  | 5, 2, 8 => 0xb80c240102281c0612001c943c7d0383880a560384800d0501a2800251cab1cf01d09001420070183800a1e0387424ca57101c06050028780e120211540e780181408a1e3a00c240454401c2a120028780200058214ca530080010a1e7080400085
  | 5, 2, 9 => 0xc00c240102281c2a050080143c001286810a03028040069501804000b1ca9f42007090114a4070185000a1e0380cf2005328543601002a216203090014061b0080148a03400040039500810fe081ca80c0a010215d40e2b0280400a100384802045
  | 5, 2, 10 => 0x5880c0a010028780e033f0014061200094d2a1e0380dcc0050180400821ca9580ee50900143c071584808ae409004000852b154061200280c0a62000e54ac0701800c8a070e848003950184808252ba879c6010002143c0032020daa070186c00575
  | 5, 2, 11 => 0x980c1c0102280c02003215d406480080072a01020246e08503874245a0028780601738014ac070304800a0309004082d503ac4060500280c245a000954ac03180004aa03020252e255018004a1a1ca8789001000214f003090011ea1e0385424045
  | 5, 2, 12 => 0xf0380200042878062f000954ac070184812a56038740a0050f134181213a9580e03020dd4ac070901010a5601ba4020052a80c24002ba84c3a1200ab943c041b820daa1e4f0004a0850f01402ae3d28781c04041b543c030700442a1e7400c50005
  | 5, 2, 13 => 0x2b01c06530028480808368e543c5300020daac73c04800085639e0060e0028791c12000594ac180384800a8a00800103950f048007a0b28796e00041b540010038380085609005200850f01c180e02287824ae129e940e060181400a560184800165
  | 5, 2, 14 => 0x900408082ba87806eb0009543c07158484ea1701848002550f01c620e002878fa070701143c03070048aa9b0a848020052f84cbc010028780e034500140e780e81400a560180400d950f2440200042878fa4d0909d43c03120002ca1e03ba81c005
  | 5, 2, 15 => 0x2901c181200280cc4001b8e543003090004aa102681c240050380c240076280dd2010015d40601000dcd2a0c09004086152a03024000b280c0a001295d43c7d090002ca9b03854240050194c006d1ca81c060e000e543c03050104aa03008106e575
  | 5, 3, 0 => 0x7681c0612002848025a0002143c7d0c8002ca9b5880c240050194c02002ba8780e15028014ac300080010a01020252e0853e00c2400772878062c0005943c030081176a0100068103950184800162ba9f40e12020e543c120005928aed0184802005
  | 5, 3, 1 => 0xf00d3401022948fa070900143c074714000a1e7880c24f050f00c1c9d002958062f0081143c12021802ca560d800106d503848b400042958061200bbd40e030716800a560380c005950f01c06000d29580e03280014ac5f0383800a5f0981c1c005
  | 5, 3, 2 => 0xf00400f4042bcc0e030280143c7d2f0004aa7d08178020052b1d0061202287802ae1b9e94ba310900400ac70380c006450980c1c0012a8000e06028010ac070280010a1e17804000850f00c242779287824ac0005943c0318000daac70180400645
  | 5, 3, 3 => 0x18300a0412a84802ae3d0e543cf7090002ca073c01400085018bc02001ca81c06050002540a00041b472a1e0180400f650180400592ba9e00a010002153c010002072a03071c4003950f00c00255928780e037a8014ac070e8006ea032800400575
  | 5, 3, 4 => 0xc00c1c010029f40e12001c943c037d8002ca1e0180400fa53e8400e0e00281402000415d420070700400a1e01a60020050f0280204042878087f041b542e120080010a1701838020057c80c240100280c5e010215d58e070304800a070184800f85
  | 5, 3, 5 => 0xf01c061c0028302400129854060a0081072a1e01bf0020050f01c560e00280dd601000e54062f0096800a0352804003950f01c007f042878060a0005940600128dcaea1200094105750183800252ba80c2a4a008014ac070a84808a180900400085
  | 5, 3, 6 => 0x194c08251caaa40e030900140e03001fc72ac70380ca60052e80c5e010029580612009114a8030087000a1e5580400085018540a01022878060012aed43c070a8006ea1e038541c0056380ca6010028780e030d811456030280408a880180400645
  | 5, 3, 7 => 0x6120020030a9580e001b82143c01002c810a5606048001652b01c1c000428480809041b542a1200800c2a1e01a68002550f00c0ad102284c1c010002143c070e848d6a070a848003952b00c5e0012a879fc03140014060e00801faa560380cde005
  | 5, 3, 8 => 0x32831000100281c24000482140037041b472a7d2f004003950184802442ba8380008368e54066f00800aea0701ab400395038180a01002c000a010002143c0307001fea5603848008d50f15406120228780e03021914ca031780400a035680400395
  | 5, 3, 9 => 0xf01c24003d280c9c1200811426070704800b007080400085800480025042878063002095510032980400a0381004005752a00c02043229580e030900143c5e0080170a130380c240052b1f424000b29580612004054ca153780400a070180012375
  | 5, 3, 10 => 0x5181c06300029580e0300069420030700480a1e00068106d50000c240113200c2400818954180e00800c2a1301804001a52b01c2a05002878140012821402001b820aea0e00800105753e81c240404a8780e060901143c070192400a03178004a575
  | 5, 3, 11 => 0x380c24002ba99418480080143c03090102ca5300810103950001c2a1b0020ac06050009542003090104aa1e03874360050f01c3a0502280c24010015d43c070600034a1e0383800b850182800251ca879ac030700143c01002ec10a7d0383800395
  | 5, 3, 12 => 0xf16c24000b280ca6000b0e543c7d0380034a0302804880050f01c0653022a2006010016543c7d0386400a1d298055c39501848b40036a87806120241140615028004aa5617804000850f01c3a127028742a050080143c07018b000a035a80400395
  | 5, 3, 13 => 0xf01c3a0032280c24d1020e54001303848008c309004000850f1540605002af406120005943c0701ae800a563a00c1c0050f01e0a120029580605001b54a8032980408a03092644a5752b00c247100281c060004a5d43c03688106ea030080034575
  | 5, 3, 14 => 0xf17c24000b28780630000594060a008018ca5d0aa48020052b01c06920028780e032801143c5f0383808a03090060e0050f01e0c0e0028bc02000415d43c0300810b2a1e25004000850001c180a00240002001b8214000c028002c81e1800408085
  | 5, 3, 15 => 0x800c1c01022958061200211414010002072a030900400c556383024000b29580e124c82143c4d018144ea1e038740a2752b01c2a001ba9580e150700143c0e0090010a1e0198c0200501854a00100281d8212000e54ac070186c08a1e03bdc24005
  | 5, 4, 0 => 0x800c24000b280c0200858e54069200800aea1e03848010a50f00ce0010028780e1d020dd4cc0300800c8a1e8481c580050f01c060a00280c1c01200e543c03028002ca0384004003950184802043928780e1b0002143c070281010a100900408085
  | 5, 4, 1 => 0x3aa824001ca81c3a12020e543c070e94c00a1e038140060503854360100287a1a0100021424014c820aeace0380c1c0052b00c02043228780601003114ac030900618a0701814083953e00c0a000b280c36010215d4a6001282072a1e0e84800165
  | 5, 4, 2 => 0x2b01c24003d2c380e030900143c55018006ea1e0380c007b50f154060e0028780e0032021406d30700072ab10186c020052b00c003736ac380612008014a4070181400a1e2f978002552b00c245a12a994063a00801406010220872a562a80c24045
  | 5, 4, 3 => 0x604802003ba99806530080143c070e94000a5601814082550f01c0c0e0029540612000e5426070900400a1e018004a5950f0c000250429500200320214ac031780532a560380c480053300c0a0012a81d62030d8014ac074704800a030916808255
  | 5, 4, 4 => 0xf01c3a271ba81c18050005942400041b4aea1e268484e0852b00c24040b295824013582140e0c09000eead7018380200501848b4252ba9580e1d0d8014060100190c2a0706028020050601402000b28780e033781140c030280408a133e81c24005
  | 5, 4, 5 => 0xf00c1c000b280c2400129c943c07060b000a10090004a0850383024002ba840060e0009543a120089c72a0008048001640f01c083704287818120205943c070701010a1e0f8480016501830020005a9580e12002514ac032980408a1e2680c4e375
  | 5, 4, 6 => 0x384808081ca81c060e020e543c072980010a1e018004a8150f01d6e0004297406010019143c07090111aa1e03c40240050f00c030f0029340612138e540e1d0909c72a03178053257500078240119a0480204040e543c745504800a1e018006e165
  | 5, 4, 7 => 0x1580e150926543c07001806ea03090002c3950f1f40e2c0029580600129914fa0709000aea562a80c0a00521048020030a95824012d02143c070184808a070e814003950186c00252ba878fa1202059420030780400a07018106e395
  | 6, 0, 0 => 0x32c4806120009583c4d01848001660f01c3a1200059800070194c00395000780601020694ba5601804003762e95824010002183c4d0e84802ae62e958060e0080183c0309004005760f01c06120024183c0701c441c0060f07424010005983c07018140016644158064a008018a81e03a3824006
  | 6, 0, 1 => 0xf00c02001ba3d8a81e3e81c240060f04802000423d83c0307004008f644158061b008018ca1e01aac0200600078a001000215461e01848002560f01c060e140018006501804006450f01c3a0e090018a8073c00c240064407806500080183c03008003483601c442401000e583c070184800576
  | 6, 0, 2 => 0x329580601000dd8ca56090040008632958060e0080180000038300a004890780601000698ac07060480200600158060a008015100306048020060f00c606700801a241e01848c40060f00c1c0012869800560d804000852a00c24010015d83c070184800cc60f074060100069800bd0380c24005
  | 6, 0, 3 => 0x2b078061b008118ac7d03848020060000c24040489543c0701848ce2760007800251b8214001e070004a0850031c1812008014001e2f81c24005000780e031800158e1e019bc020060000c0a01003194a81e01ae8020060000c0a0102025624540380c240060f00d22010023d8006c0184802005
  | 6, 0, 4 => 0x480025040e540003070004a3952e8780612009ad83c0347048020460f00c2401021e9a261e0380c240060f00e28120080183c0701814ce0060800c2467008018000500800103950180400ae1b8e58ca0c09004006b60031c0e0c090016261e01848020060f3c4e80309001806120081012086
  | 6, 0, 5 => 0x519580612008118065e09004003960f00c02001b859a2a1e0380c240060f00c1c01000598001e01804000b50f1f40e1200101800650194c020052b00c2a1b0080180601000dc10396018380200040e583c070e848ce006000780680008014a81e01940020460000c00251b8e54001e00810fe085
  | 6, 0, 6 => 0xf01c1c12000218000300810fe3950f074069200801a2c1e01848020460f01c06001b85983c0309004089660000c1e01000e543c0709000101660f01c060e000598cb12090040008632c48060e0080183c038a048c4006000780605310014ca0c0900400616000780e1d09001400100380c24005
  | 6, 0, 7 => 0xf00c24010225183c128c004000860f00c2404128e58a81e01828020060f00c02000d02183c7d0380c240460184802008b8e580612008002c3960007806001286958e1e0380c240060f01c0612022599461e09004000860f00c24004c8599461e0183802006328780601002ed8a8030604802046
  | 6, 0, 8 => 0x5e81c06120080183c030c848020062b17c0612008018ac1e09000106d62f84c0612008019465401838020060007806480080143c0309004090c600078de010002140e0307048003960380ca601000e58ba6506048020060f00c2401002cd80e03090002c3960f03802000d0219461e0380c1c006
  | 6, 0, 9 => 0xf3a00612000598001e09010106d52a0780601001ed83c0701848001a60001c1805008014061200094731962e878061b008018ac3401848020060f0480004041b58000300810123750f01c0619090018001200810120852e958061200a658060e0080034396018480244000e58ba560a84802006
  | 6, 0, 10 => 0xf01c24670002183c07018c0020060f01c060e3380183c0701849940060f00d1c050080183c0302804007a62b078061b0009580001000dc10395000380200040e543c03090055e0060f01c1812000118d87d01848020062b00e220e00801800560380c240452b01cf0030900183c030900594006
  | 6, 0, 11 => 0x780e03070014ac0307048002562ea8c061200801800034500400395329582a120080183c5f3e81c240063600c2401002518ac030900400a462b00c24010015d800000801c24004440780e03090018001e03830240450f01c0667000dd83c5f03848020062b078fa07090018261d0184802006
  | 6, 0, 12 => 0x8d9980612008018ca1e01814020460184a3401020258cc1e019a8020060007806910080143c070e848007a60f00d44120080183c030900408c660f1f40e120001183c0350848020460f00c2401001158ac0701848005762b01c3a030900198e0706048020060f00c2400129e9800c73c00c24005
  | 6, 0, 13 => 0x8b07806120009583c030900400b46328780612020958000701848003950f0480204040e583c0307004083961a00c24010015d800030900408575891580e03090018001e008003408500078fa0709011546560184800256000780662000dd6241e09000106d60f04800991282180e030919c00396
  | 6, 0, 14 => 0xc02000d0e54caa301848020060800c24010025183d1d0380c240060f1f40e1d090018061233804b40060000c2462000e54fa100380c240060f0742401570e583c0309478020060f00c0a620080183c030900400a860000c2401001a54200701848020060f47406120080183c0701c7024046
  | 6, 0, 15 => 0x2a0ac0612008018a81e0380c240460f00c2404300958061200800732062b00c0a67008018000701848b40058900c24010015d83c0302804086060184802002ba9183c03090004a9460f00c24000b0e580056018c0020050f04a3e01000218000300810129750e80c24010015d83c4d0380c24006
  | 6, 1, 0 => 0xf2c0060e008018001e090055c7a5001580e03028014ac1e0d804000860f01c0612004658001e018bc020052b00c18120081183c0309004003c68a9580612008018001e02800106d52a00c2a12008018ac1200800108d6000793c010002143c0706048002760f00c0aac00801824010002073196
  | 6, 1, 1 => 0x639580612008018a81e28004000860f00d1c01000dd83c7401848ce0060f00d1c0e0080180003091c4003950f01c06120048583c03008006e7a60f0480200041e983c7d03848002760f00c1c01001e98ac0e0900400086360780612008018005603874240052b078060a008018ba1e0e84802ae6
  | 6, 1, 2 => 0x78060a0081143c0309010122560007806eb008014001701848020050f17c06120090183cf70184800256639580e0309001946560900400086638791c12008019465601838020060f0740c1200ab99361e01848020062b01c061200811800073c00c0a0052b00c6212008018ac7d0184802046
  | 6, 1, 3 => 0x2b00c2401002cd83c1200800112260f00c240012b19a2c1e09004000860000c0a010015d62c1e018380200601a382401000e58ca5601848026b6328780601020dd8001003848020054d8780e03090018ca1e090040808632878060e008118061200800f43960f01c18120081198e1e0189002006
  | 6, 1, 4 => 0xf00c1c010025183c1d0182802006000780e03001fd58e073c00c240066395018120080183c1200094103960f00c1c00128e580003090004a5750f00c24010036183c7d0380c1c0060006006120080158e1e0380c48006001f420070900158e780184802006328780605000958a8030603802006
  | 6, 1, 5 => 0x1848c401000e598f1201848020060184802004a0e58ba560186c020060f00c0204300dd8fa0701848003960f00c1e01000e583c030900400b8663878fa070900183c7d03848020463280c2401020e583c033100400376000780e2b090014ca1e01848001660f01c3b1c09001806120080010576
  | 6, 1, 6 => 0x3300e381200801800560380c1c005000780037041b54001e07000106d50f01c062c0900180e0309004b4006018480204300e5910560380c24006001582401000214001301838020052a0780e1d0900183c03560040037663c480e03090018ac0333804003762b048ce01000218a81e0380c0a006
  | 6, 1, 7 => 0xf04802040482183c030900401236000480008368e54ac0701814020060f3dc2401000218000306014020452b00e3812008118ca560186c02006000780e0c070014061256004003960f2fc060a008018060c02804000460f00e385e008018ac030604800256001580e03000dd400560384800085
  | 6, 1, 8 => 0x4802000415d4000307004005750f3200612008018a86601848020062b0ac0612008018ac1e0380c2404600078fa070700143c5f018480204601848e201000e5910030900400576328780a01000218ac4d01848020062b01c3a12008018ac7d01848002560f00c1c0100319800070184800095
  | 6, 1, 9 => 0x3024010018543c078e048000860f00cde010018583c0701c701c0060f00c14010002180e7801814020060800c2401001018ca1e018004a376892200612008018ca1e090004a08632878060e0009583c030900400df60f0380200040e58ac4d0380c2400600078060a0009540003008006e575
  | 6, 1, 10 => 0x3280c2400128e583ce20380c240060f00e220e008118fa1003848020060f01cf00309011806530080008396000780601002ed4060e0080073256001f40e12000e542e7d01848020060f00c1c01004918a85601848020460f1e006120081183c070184800df60f1340e0c0900183c1200800110a6
  | 6, 1, 11 => 0x2a0780e12000218a81e0380c1c0060f00c1c120209580056018bc020050f00c24010215d8ca1e019f8020060f01c5612008018ba1e019bc020063e86006120080183c7d2681c240060f33406120080183c0701848006b62a158061200a418000329804083950380e3812000e58ca1e01804087f6
  | 6, 1, 12 => 0xf01c061200185a241e0380c240460185424010015d8001e01849a20450f00c02000d0e58ac0306038020060f00c2401003418a81e01a44020060f00c2462000e583c0309004006160e80ca601000e583ccf01838020060900400081c98583c0309004006960f01c3a03090118a81e0380c00376
  | 6, 1, 13 => 0x4002401000214ac0709004000862b01c060e008018001e018c0020452e8780612008018ac7d09004000862b1f4060e00801936560380c240060f01d620309001a24540184802046328302467008019365601848020060f2c4061200801800563a00c240052a01c0612000e583c5f018c002006
  | 6, 1, 14 => 0x2f84006120080183c1200264106d60f00c0a670081183c1200800800863280c2401020258ca1e008006e086328781c01000218ac1e0380c0a0060f00c2401003c983c0706038020062e8780e03090018001e05004000850000c5e010015d400030601400255328780e03378018ac070180400376
  | 6, 1, 15 => 0xc1401000e543c1200810108d60f17c0e1d09001800560380c249950f01c0605000118200309004000460f01c0c030900183c03070c0002562a1580605008018005603854240059300c2401020258ac1e03874240060f01c0612003c980e0309004000960f17c06120009583c1d018c002006
  | 6, 2, 0 => 0x780e1d09011400030a814020050f01cf01d0900183c0328004008f60f01c3a030909d80653008015c3960f01c0612003818001e0380c36005018480200200e58002b0181402005000780e0302811400100184802045328480200040e583c7d03838020063280c1c01000e5a2a1e0184802046
  | 6, 2, 1 => 0xc24014c95d58e1e0380c24046328780601000698ace8018480200651878060e0081183c03090004a5760f1d00612002118065300800103960f0600612008018fa0709004003960f01c3a030280180003298004a3950807406120080198e1e01848020460f03824010202183c030280400576
  | 6, 2, 2 => 0x2b1d006120080183c0309344020462b4702401000218ac038e03802006000780e030019143cfe0380c240060f00c1e12000958005601848006d5890780e1d0900183cfe01848020062b3a00e03090018060e09004083960f00cce01001918060c09004008f60f00c1c12000598001e01b4c1c005
  | 6, 2, 3 => 0xf00cce01020dd83c1233804080860f0386001000219867d01848020062b0780e03000dd8001e03818240052b0780e12000218ac1e0380c1c0060f01c06050009d83c5f09004000860f17c060e0080183c031800400086000780630000954ba1e01a4802006001500601001914ac1e0900400086
  | 6, 2, 4 => 0xf0480008368e583c0701800083760f3c406120080183c0709000080860f00c1c5e000958001e2680c24275000780e1d0909d6246601848020062a1580601000dd8a8560900400086000782401020214a85601838020060f1e024010002183cf30380c240064407806120081183c5f0380c1c006
  | 6, 2, 5 => 0xf00ca667008018001e0380c083750f01402000445d83d110700400086000780e12020214001e0380c1c0450f01cf0120002183c0309354020060f01cf0030700183c1200094108d60f00c2467000598ac0701848003960f00c1c010020d83c0701848000962b00c24010215d8be030900400396
  | 6, 2, 6 => 0x638780605008018ac030900400d062b00c2401001858ac070184802996000780612000594005300800103958915806120081183c030900408456000400612000954ac070a84802006000780e1d02801510030a848020060f00c18120209580612338040839644078061200a4183c120080120086
  | 6, 2, 7 => 0x1c0612020e54001e0380ca6005638780e030280183c070e80c003769387806120080183c070e80c1c006000780e035b80143c0e090004a0860f01c06050081180e0309000083960f04800250445d83c03008006e5760f04802000415d8000309004083950f00c1c010015d83c7d0183802406
  | 6, 2, 8 => 0xf00c251a008118ac075880c2400632958066f0080198e1e038742400600078be5e008015461e01838002560e80c2401000e5a501e01848020060f13406120081183c070e848020460f1f40612020958fa1001848020460f00c2401022d18061200801203962b2c4061200801807110700400396
  | 6, 2, 9 => 0xc24012d0116541e018480200600158064a0080140e1d01848003960f01c0612948018060e090004a3960f1d00612003c18ba5601848020060f1340e030901183c0701c44240062b00dca1200801800540194c020050f0ac061200811a241e03848000860184802001c95da241e0380c1c006
  | 6, 2, 10 => 0x19806120009543c12008004e086000780601001654060f0900400396000786001000214ac030d99c020060f01c06280900183c0388804001a6001980605008014ac1e018bc020062e9580e0309001a2454090040008689150060e0080183c0369838020060f00c2a1200811800520380c24005
  | 6, 2, 11 => 0xc24012d15d43c07018004e3760f014ce010002183c07090004e0860f00c24001286983c0701848008f60f01c0601001918001e0380ca00058900c2401001858001e2f81c1c00595078061231001806120096800576001580605008114001e018ec020050e80c24012d00183c0309005de006
  | 6, 2, 12 => 0xf00c180e0081183c0324048020068a878240100021a2a1e01838020060f0480204041e98ac0302804005760f0380200042358ca560380c240062e80c24010015d8ac1d0181402006018480200138e58ac030900408086001580612020954ca560184802006001580e030d8015101e0181402006
  | 6, 2, 13 => 0x78e803090114ac03090004a5760f0742401571e98ac1801848020062ec480612008018ac1d01848002560f00c5e010015d80003090040072501814ce01000e580e03090004e396000780e050002143c070304802006000402401000216001e090040008600040060e0080143c740184800046
  | 6, 2, 14 => 0xf00c620e0080183c7d09004080860f1f4060e00811800030d80400575891580612000958ca073c00c24006638780601000dd98e1e090040008663878060e0080183c4d01848022760f01c3a120089d8001e0180400815000780e1d000dd4001e038741c00501838bc01000e583c01000dc11176
  | 6, 2, 15 => 0x900400088b8e583c070184800586638780e03000dd83c4d01814020060f01c3a050080198e1e0384800086638780e03070018ca1e3e81c240060f1340e030909d9461e07004000860f01c0601020dd83c0709004080860f01c060e008118005601804006452b0780e1509001800070181400395
  | 6, 3, 0 => 0xf01c0653008018005c01838020053e80c2401020e583c0701848001660f01c06b70080183c03090002cee60f1f406120005998e0309004003960f00c1c01002cd83c4d0380c0a0063e840061200095800562a80c24005000780e03021fd41c1200800103960001c3a12000e54ca030900400576
  | 6, 3, 1 => 0x1848025a000218006601804003750f00c2a120009583c0348848020060000c245a000954ac5f01838020062f84c060e008018cb120380c240062a07806050081198e0701848003962e95806920080183c4d03874240065180c1c01000e583c2b01848002560380c2401020e583c030a81402006
  | 6, 3, 2 => 0x2b00c0a010002183c0e33804000862b0780612001b583c030280401216518780601000698005601814002555195006120080183c0701838001a68d878060f00801800560180408375001582401020214a40701848020064415806120081183c0347140020060f04802000d0219461e0380c24006
  | 6, 3, 3 => 0x2b00c1c010015d8ac03090004a086001580653008014ac1d01804003762b0742401000218005601848001650f17c0e0e008018001e07004000850f3a00612008118061200800343960f00c2401004ad9101e0180400376440782401000219101e0183802006000780e033780143c67008006e086
  | 6, 3, 4 => 0x89158060e008018001e01848086d54400c2401000e58000701848080950199c02001b8e58246700800103969395806120080183c03060380025601838ce01000e58001e038006e085000781812000594001e03838000852b01c061b0080183ce80380c240462b00c02001b95d8ac120080010576
  | 6, 3, 5 => 0x1c06001b8e543c0317848020060001c2400040e5400070183800395742f40612008018ca1e01828020060f01c0a010002183c9e09004000860f47024010202183c038e03802046000780e1200235650560184802006000480200040e54000307004003952b00e221200801a24560900400086
  | 6, 3, 6 => 0x742f40e0309001806120081072c660f1340601000dd83c070e804003762b00c2a120081183c4d09004000860f134060e0080183c070e838020063e80c2401001c983c7d090004a0860f1f4060e0009583c1d8e04802ae63e84024010002183c74018480204600078fa12000594fa100183802006
  | 6, 3, 7 => 0x48025a000214000307004b4005001580601001654001e01804001a52b00c24010023d8005601940020050380c0a01000e583c4d0380c003760f1340e120002183c4d0380c1c00632a8c060e008018071c09004083960f0ac060e0080183c038e048001660f00c02003f82183c0333804001a6
  | 6, 3, 8 => 0x2681c0612000e59105601814020060f01c0612020e58f81e01848001662b1540612008018001e0380c001a50f01c0601021fd83c03091d4020062a0780601020dd8a81e09004080862a078060e0081189a030900400396038742401000e58fa03090004a3960f00c2a01000dd83c030a83802006
  | 6, 3, 9 => 0x290780e030900183c0300802423760f0480200908218ac031780400576001580600128dd40056090004a08500158060e0009543c070184a3e0062a00c2401020e583c0309004086168d8780612008018a81e0184800166018542401000e58005602804000850f0480200044658a81e0e84802ae6
  | 6, 3, 10 => 0x18480200908e583ce803874240062b078060500811a240309004008f600078e803070014ba1e0184802046330780612000958000309000122550380c24001cc6580065060480204532878066f008119d0100184802006330780605008018ca0c09004000462b00c02001b8218ac030700400086
  | 6, 3, 11 => 0x380c2401020258ac0701848001660f01c02001b82183c0c09004001660007802003f82143c0707004000863e80c24010202583c0601848020460f00c2401001e983c7d07004000860f0380200044898ac1e01848082562b0780e030d8018ac03090040016600078061200231406120080012086
  | 6, 3, 12 => 0x184800251cb198ac030a848002562b0742a120080183c0709004008d60f00c252d008018a81e0380ca00060f01c1812000598a8560186c0200600078061b008114a81e018ec020060f01c0612001e98ac0701838240060007806010e0014ac030a814020060f0382400041b5a581e0184802046
  | 6, 3, 13 => 0x2a0780a010002183c0306004001a60f00c1c01002e183c7d09004001660380c02001b8e583c0397038020062b00c24014c95d80e1200800103960380c1c01000e583c038e03c02006519580e030900183c070900132086328780612008118fa1200800103960f00c2401002598fa030700400396
  | 6, 3, 14 => 0x44158060e0080183c1d01848082560f01c0612003b983c7d03848001660007806120021143c030080034b268b0780e030900183c030d80400576328780e030901180056019bc020050184802001cb61800030a86c020050f01c06120025983c1d0186c020060f49806120081183c1d0181402046
  | 6, 3, 15 => 0xf01c06010006983c0300800086462a07806790080183c0309004010c60f01c3aaa0900180056008006e0850f1f40601000698005607004000850f01c0612002518ac1e2a80c240060f00c0a010018583c070e848003960183824010015d8ac0309004012b6441580601000dd910560900400086
  | 6, 4, 0 => 0x2b01c0612338018ba1e01814020060f3a00e120002183ce80380c1c006330780601000dd8001200800120850f3a024010002183ce801838020060f4140612008018a81e01804087f6000780601021915460309004005760f00c2400129858a81e0183c020062e078060e00801a241e0184808256
  | 6, 4, 1 => 0x2b07806050009583c038303802006001742a12008014ba1e01848002567400c2401000e5800560380c240050f01c1812338018ac1e01804083762b078240102021800030602802005001941812000954ac03178480200600078060e001b54ca1e019bc002560f07406010019183c0309004012f6
  | 6, 4, 2 => 0xc2400368e54ac1e01848001660028c06300080143c5f0e84802ae6001580601000694001e0380c480056080c2401000e583c740183802006639941812008018ba1e03874240067401c0612000e58071c0900408096000780e12001e94cc0309004003960f17c060e0081183d1c0700400086
  | 6, 4, 3 => 0x1c701c01000e58061233804005760f00c24010029983c077b80c240062b00c2475008018ac0309005320860f1f40e12338018cc0309004006962b00c2401020e58060e0080072c660015806124c89543c0302800082562b00c2a01000dd83c0601848002560f00c9001001858ac030a83802006
  | 6, 4, 4 => 0xf1e00612000598a81e0700400086328780e03028018ca1e01a00020060000c24010015d43c0329804000460184802001cb7d8005403830240050f00c24000205983c1200800d60860f00c36010002183c0302804080860f01c06120202583c070e8182400600078060502095638120080010396
  | 6, 4, 5 => 0xf01c2400040e583c0701838003960f0740605000958001e0380c580050001c06120015d4001e03848009450f00c24010042980e030900072df60f00c2404128218001e0194c020452a00c24010202583c1d0180408376018bc24010015d83c1d0900408086000780612020594a81e008006e086
  | 6, 4, 6 => 0x2a00c1c01000e583c120080010d060f07406120005983c03008006e6160f04802000418583c0388848020460f00c1c010018583c038e004001a689078240102021a241e01838020463e0780612008018061200800d63960f00e38123100183c0309004012462a00c2401003198ca1e0387424006
  | 6, 4, 7 => 0xf00c240030095a241e01848001660000d3401000e54ba56018480204601848ea010015d8ac1e01804005960184802041c95da241e0e84802ae60f00c02005719183c0309004008463e0780e03090018001e03848086050e80c2401020e583c1d0194c020060f00c0a01001818a8120080010396
  | 6, 4, 8 => 0x780650008114ba1e01804003762a0780612310018ba1e09004000862e878060e008018ac0347048020062b00c2401001e98ca1e019200200644078064a008018006506038020050f00c0200320218ac0309004b457632878de01000218061200800726160007806001299143c03090002ccc6
  | 6, 4, 9 => 0x780ef7090015101e0186c020060015824014c82143c0500800080860f0182401000218ac1e018004a3762b0782400128218ac1e01838002560f00e600a0080191056018480299600158061b008114a81e01804001a60015806920080143c0309004088f62b0780a01000218a8560194002006
  | 6, 4, 10 => 0xf00c2400048958ac7d0380c240062b00c36010015d83c03000104a3760f04800041282183c03028015c2562b074061b008018001e0d80400085000780a010202143c030519c020060f00c240013859a2c5601848020062e80c2401000e583c5f01838002560f0740650008018ca560184802046
  | 6, 4, 11 => 0xf00ca601002b983c1d0280400086000780e03050014001e01814001650f00c02041b82183c030700408086018140200020e58001e018104a375000782404128214001e018380825532878060e008018ac030900400946000783a0500ab943c03888c0020062b00c2400128e583c0709004007a6
  | 6, 4, 12 => 0xf0740600128dd83c1d090004a0860f074060e0009583c0309004088d60007806b7000954001e0e848001650f0480200044c580612000104a3960f01c0612001018001e0e8495c255328780e03000dd800030280408395328780e030700183c03028004a0860183024010015d946880184802006
  | 6, 4, 13 => 0xf01c2401002518061299804003968907824001282198e1e018480016689078060e000958fa0309004005763281c0612000e583c0309004081660e80c0a01000e5a2c1e3e81c24006018480204040e583c0329804000860f04a64010002180003090104a3950f00d6e01000218001e0194c00255
  | 6, 4, 14 => 0xf3f80e030700183c0701838240460f00c2a1b008018005609000106d50f1f40e12002518001e01804007b50e80c2400128e583c07018480816632c480612008118001e00800c80852e95806050080183cfe01838020060f01c062c008018ac030a848029960f00c0200300dd80e030900400576
  | 6, 4, 15 => 0xf17c1c010002183c1200b7000086018300a67008018001e019bc020450f01c0612004d18ac1e008006e0862b0781c010002183c030900401346018480200300e583c0302804008f6001580e0c0900143c0709004086062e818061200801a241e0183c02006518780612008118ba560184800256
  | 6, 5, 0 => 0x781c01020214ac6e0184802006329580612000958ac1200800103962b00c1c01000e583c1200800120866387806500080183c01000106e08600158fa07090014ac030d8040008600158061b000954ca5601814020060f00c3212000598ac030900400a662b00c24010031983c032800400086
  | 6, 5, 1 => 0x90040004040e58ba1e0a84802006018140200570e58001e0e8055c3752b0780e030900183c03889780200600198066a0080143a0601814020060f01dee120080183c030932800166000780a001282143c03002b84a3762f80c1c01000e58001e008106e0852b01c071c0900183c1d019bc02006
  | 6, 5, 2 => 0x480204040e56546601848020060000c1c01020e543c03000946e08600078a6010002143c03070004a0862b04802000434183c1d008006e0860f0741c01000218001e018006e1650007824000405943c5f0380c2400600078060e0005943c03090047e006000796e010002140601000106e396
  | 6, 5, 3 => 0x194cce01000e583c030900400776000742401570e540605008001039693878060e0080183c0309000da3960f00cbc12000958ac1e01804001a60000c0a00128e543c0701848ce0460f0d006120080180612002b84a3960f00e280f0080183c5f03838240060f01c060e1800180003008106e395
  | 6, 5, 4 => 0xf04a52010002183a0307004003960000c24000b0e56501e01838020060007806043f8954071c09004005760f4442401000218a8560380c2400600078060f000954001e0380c240450f01c060a0080183c0302804001660f00c240012a3583c5f01804001a650078061200801a241e0700400086
  | 6, 5, 5 => 0x3c0701848007760f00c02043f8218061200094103960e80c02001b8e583a120080010396
  | 7, 0, 0 => 0xf00c24670080010e000f04802000423583c030604802000238003c0307178020060007806053380400c000f01c06120009d800000f00c60010028022454018480200600078060f0900400c00890780e030900183c030704802000438003c070e80c2400600078060e090004ad120f00c246700801c001e0184802002bb0003c1d0184802006
  | 7, 0, 1 => 0xf01cf0030900400e000f1f4061200811800c70f00c24010030780e0309004000470f074061200800f4e1e3e80c240100011c001e070480200043000001e0387424005000782401000222ec1e2f9f4061200801c00000f01c0605002800001001848020052b0780e030900400e000f00c181200811801150f00c24010031583c7d0184802007
  | 7, 0, 2 => 0x780667008006ec000f048ce01000218001e01838ce010032203c030919c0200700000ac030900408a000f00c240100069800003300c2401002c483c07018480200732878061200800c2e1e03874061200801c3c7d0e80c2401003800060e090040039632878061200800d6e00638780e0309001800a30f00c1c010030003c070184802046
  | 7, 0, 3 => 0x6120080072a1e01c70240100011c01122b00c24010030003c0306048002560000c24670080072c00000780e03000dd400000f01c2400042800001e0380c1c0050f01c0612008004ee002b00c24010015d800560e80c2401003000001e0900400085000003c030700400a560f00e381200801cba650f00c2401003801101e0184802006
  | 7, 0, 4 => 0x1503c030900408cc70f01c061200801c000001848025a0029503c030900400047000789a070184800c000f0ac06120080183c1d01c7024010038003c4d0184802006000780e1d0900400c000f1f40612000958a8560f00c2401003800fa100184802006000000e030900072a1e2680c246700801c001e0380c0a010030003c038e04802046
  | 7, 0, 5 => 0x1f406120080072c1e01c70240100021c001e0380c02001bb0003c070900400086000780e030700400c000f1f42401000218001e3e80c1c01003078071c0900400ae7000003c740184800a000f00c180e00801800560184802000430003c03090040121600000ac03090004aa540f074061200801c00002b00c0a010029503c030900400907
  | 7, 0, 6 => 0x79d0070184800c00330780612008018000001848020004a8003ce80184802006639503c030900400e00001580601000dd400002b0480200042800005601838020052a07806120080010e004415806120080183c4d0380c2401003c54a81e0184802007001503c030280400c540f00c2401002b9c00070184802001cb0003c070184800996
  | 7, 0, 7 => 0x783a030900408c002a0780601000dd800540f0480200043000a81e0183802006441503c030900400e1e01848ce01000e5c00038e04802001cb078be1d01848020070000c2401000e58cc560f00c24010015dc00560185424010031583c1d018480200700078e8030900400c000f4702401000218001e01c701c01003000ac1e0184802046
  | 7, 0, 8 => 0x2b07806120080010e1e7401c061200801c00560f00c240012b079d07d0184802007001583c030280400c002e87806120080180000328302401002800ca1e019bc02006890783a030900400e002a00c2401000e58001e01848020030b002241e01848020460f01c06120080132e650f00c1c1200801e241e0184802000238003c070184800396
  | 7, 0, 9 => 0x8907806120080010e1e0380c2401000e5c01120f00c240012b4483c030900400ae7000783a03090004ac00328780e03090018001e0e80c0a010030003c030900408086000003c03090104aa003287806120080183c030900400040438003c0309000082563287806123380400e0000078060500811400002b00c24014ca8003c030280400046
  | 7, 0, 10 => 0x3c03028004aa000f00c240057095800000f00c02041ba800001e0900408085000003c030700408a002b00c2401000e58001e0180400041bb0003c120080008086000780605008015cc000f17c060e00801800560f00c02001bb000ac1e0900400086001583c030700400c882b078061200801c3c03888382401003800001e0180400645
  | 7, 0, 11 => 0x4483c120080010d1632878061200801c01120f00c1c010031583c030a848020070f00e22123380400e000000c2401020e54001e018480025043000001e0194c02005000783a03008006ec000f0742401000218001e0e80c1c01003000001e0184800165000003c035b80400a00018480200020e5800000f07424015728003c030280400086
  | 7, 0, 12 => 0x3c03000946ea0000078240012821400000f00c1c0012a800001e0280400085000780601002b86ec00329580612008019461e01838240100380000560186c02005000780612008011ec1e26874061200801c005d2b00c24010030003a0309004003960007806129480400c650f01c061200801c001e01c4424010031943c7d0184802007
  | 7, 0, 13 => 0x329503c030900400e00518780612008018001e0380c1c120030003c0701848001660019624030900400c000f00c24010005983c0307048ce010038000612008001039632878071c0900400e00000780601021fd400000184800251ca800001e0183c020050000006050080072a00018480200570e58001e0180400370430003c030700400086
  | 7, 0, 14 => 0xf01c0612008002ce000f00c2401020e583c03090040099043800001e01804001a50f00c24010001072e000f00c24004c895800000f00c2462002800001e0380c24005000780e030919c00c000000c02001b8e5400000900400081ca800000307004003950000006120081012a000007802001b821400000f03802000428003c0307004001a6
  | 7, 0, 15 => 0xf1f406123380400e650f00c240100011c00a32b00c24010030003c1200801320862a0780612008011ee5d0f074061200801c00540f00ca0010030003c0309004007a600158060e0900400c652b078061200801c3c0306048ce01003800ac1e0186c020060000c2401000e632c5d2b078061200801c3c1d0184802001cb8780e030704802007
  | 7, 1, 0 => 0x3c1200020daa00001580612008014a81e018382401003800ac030919c0200600078061200810c0c650f074061200801c001e01848c401003078061200800103970007806120080128c000f00c2400128e58001e3e81c0612003000a80306048020060f00c2401002b872e008b078061200801800650f00c24010230783a060184802007
  | 7, 1, 1 => 0x1503c070184800c1e3e80c240100251c3c7d0380c2401003c583c7d0184802007639943c030900400e000f01c071c09001800650f00c240012b0003c12008001039600078060e0080072c000000c24010015d400000f1f40e12002800ca1e01814020060007806120081012c000f3dc061200801800000f01c181200280000560380c24005
  | 7, 1, 2 => 0xf074060e0900400e540f00d1c1200801c001e01838240102328cac1e018480200700078fa070900400c003280c2401000e583c5f0183824010039583c030704802007001943c03008006ec0032878240100021800650f00c1c010030003c070604802006000003c030500400a002b01c061200801800563e80c2401003000ac030604802006
  | 7, 1, 3 => 0x7807110700400c00000780e030901143c1d01848ce010038003c073c00c24006000780e030900008c002a158061200801800000f00c24010228003c030919c0204600078060e1800400c002b0780e03090018001e2f80c2401003000ac1e01848020062b07806123380400e000000c1805008014005601c7024010031503c7d0184802007
  | 7, 1, 4 => 0x194c02001ca878fa030900400407
  | 8, 0, 0 => 0x7806120080143c030919c020060f00c1c12008018ca1e01848020060f00c2401000e583c0309004009960000c2401000e54001e0180400375000782401000214001e01838020050f00c2401000218001e01848002550007806050080143c030900400ae68907806120080183c1d0184802006
  | 8, 0, 1 => 0x7806120081143c0309004000462b0780612008018a81e01848020060f00e3812008018005601848020050f01c06120080183c7d01848020060f00c1812008018001e0380c24005
  | 9, 0, 0 => 0x1e0184802005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe3fe1c7ff05000338000000623943c7f543f4086771af0e2ae8b28519dc6bc38
  | 0, 1 => 0xce435fe86771affe0007d7fffea814000311ca1e3e771af0e0c4728000157817ef
  | 0, 2 => 0xffe3fe1c000e00f1fd50fd0219c061c00ffe0a000670187f000070078ffe814000
  | 0, 3 => 0xf55ca1e3fffe50003ff8ff871fffffc38ce030e00188e5001f387c3f8ffe87fc10
  | 0, 4 => 0xcee35e1c677000f1d5174d7af9c061c00ce035e1c6701af0e3ff8ff8719dc6bc38
  | 0, 5 => 0xce030fe3fff050f1cc40280019dc6bff8ffe3fe1c67700001cc7f2afdf9dc6bc38
  | 0, 6 => 0x31fcf01ffaa1faf5f38000001ea87ebd7c45f55ebfff050003d50fd0219dc00000
  | 0, 7 => 0xceff5e1ffff1ff0e002f007de003803c7cee24a146701aa040000d7fff88bea817
  | 0, 8 => 0xff43fe087aa050f1cc40287819dc6bc38ceff5ffffaa055fbf380c38019c86bc10
  | 0, 9 => 0xffe3fe1c7f8050003ff8ff8719c060800ce030e006701870033b8d78719c061fef
  | 0, 10 => 0x1e3ffffff0e3ff8ff871fffdd428ce035fffffffff0e33b8c3f8f9c041400
  | 0, 11 => 0xffe3fffc6221aa043fffff871ffffe810f55ff4086771afffcc7f3c0719dc6bc38
  | 0, 12 => 0xefe3de1c7ffffa043ffffd02063f94000ce030fe3f7f1ef0e000002fde62014000
  | 0, 13 => 0xce0304007fa1fff402a802851fff9402fcee3540867018200000002fdffffffc38
  | 0, 14 => 0x1e3d5d1650a2ae8b2fdfffc5d428ce030fe00001aff42ae8f78719c061fc7
  | 0, 15 => 0x1e06771aff43fd0fffa1fff943c731fce014000e00f1f3b8d7871ffc14000
  | 1, 0 => 0x31fcf01c7aa1fa043ff8ff870003a2bd73100a000000000f1cc6f2805f9dc6a810
  | 1, 1 => 0x115ebfaa1700002af00000203843c7545c21e3e701affe0c472800ffffffc38
  | 1, 2 => 0x188050000c7f3c0700178002fce0001e3e70187003380c7faf9dc49428
  | 1, 3 => 0xfffca000675187fa2ee8ba8519d400000fffffe1c6701aff433b8000019c061fef
  | 1, 4 => 0xce000bf7800000f1f380d7ff000000000fffffffc670f87f1ffc0ebf81fff943c7
  | 1, 5 => 0xcee35fffe221aa043380d7ff1ca87a810cee35e1c7ff1ff0e3ff828000003817ef
  | 1, 6 => 0xcee30fe07fffff0e33b8d7ff06239400000000003988e50003ff8ff871ffc7e810
  | 1, 7 => 0xffe3fe1c67008af5fff828000000003c031fcf0086771a7fa33b8d3fd000380007
  | 1, 8 => 0xfffffe1c0001aa040000d7ff063f9e010fffffe0818fe5001fd50ff8719c061fc7
  | 1, 9 => 0xffe3fffc7fffff0e3d50fd7ae00000000fffeea14677fafffc000d57affe85d400
  | 1, 10 => 0xfffca003fff1ff0e2ae8b2fde0006bff8efe3de1c672000002ee8ba85015781428
  | 1, 11 => 0x35e1c6771af0e33b8d7fff9dfebc38001c00000551afffcc7f3c0700006bc38
  | 1, 12 => 0xfffffe1c6771affe3d50fd021fff95428cea00a147ff1ff0e3380028019dc6bc38
  | 1, 13 => 0xcee35fff800e00003fff2800e000003c7ce4354087ff1ff0e3380c3f81ffc7fff8
  | 1, 14 => 0xffe3f408188e500033b80000062b9e017ffe0a000000e00f1fff8ff8719dc49428
  | 1, 15 => 0x101c21e3fff1fffe000002fdf9dc6bfffce0001e0188e50003fffff87f9dc6bfff
  | 2, 0 => 0xcee35ffc72a1ea043ff8ba85088ba2bd7c4435fffe771afffc0070078ffff95428
  | 2, 1 => 0xf5fff4087ff1ff0e33a8c3fd06239400031fca017855e050a3ff8ffff19c06bff8
  | 2, 2 => 0xaa00a147ffffff43ffffbfd1dfc7bff8fffffffc7fffd7f03bf8f7ff1ffc7fc38
  | 2, 3 => 0xefe0800055df65fbfff8ff871df479fe8ffffffe85ddf750a0000d787157459428
  | 2, 4 => 0xfffffffc7aaffa040000d7ff0203840070000100b855005fa04070878e0006bc38
  | 2, 5 => 0x17f7f1650a2aefb285ffff94000000001e3ffffff0e3bf8b2851fffffff8
  | 2, 6 => 0x380007aba3de1c55df650a02a802851dfc7bc38
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf98bf8d37b3200003f8400401f337f3a6f003f0827f3bfbd76a62b21440cc80c59
  | 0, 1 => 0xfe130fe07f3b87f64062ffbffe0000000018bf8d37f3a03967e66004001ff81efb
  | 0, 2 => 0xfe74072c833a03967c0000001fc200200fe7401007f0987f00062fe34dfc200200
  | 0, 3 => 0xf674072cfffe00803d99fdaba0fd80c59fe10072000c47809bf9dc3fb3fc200e40
  | 0, 4 => 0x333fc69959d4debbfc261380fe13f9d37f09fbd741993d8bbfcee1380
  | 0, 5 => 0xfe13fff37cc403167e0400401fc261fc0f664062cff3a7889807b039f7f0061180
  | 0, 6 => 0x1ecf01ff8000428bf84fc609e007f1a6099809517f0800803c00c0201fce80200
  | 0, 7 => 0x7ec063df8000000007bfe37e1337f3a6fe7609407f09f8c10000ffbffe3160122
  | 0, 8 => 0xfe100100780003167e04fe7080ccfed5d001001007800073eff84fde880c000c40
  | 0, 9 => 0xfe1001007f0800803ffbffbfffc27e304fe130fe07f0907b03f8400401fc261ffb
  | 0, 10 => 0x3f8d37ffe03967e62b2145fffd92a2fe13fffffffe00803f9dfffcdfc241280
  | 0, 11 => 0xfe77ffeef80180403ffffdebbfffe0300f677f1820333ff7fc07b000320c000c40
  | 0, 12 => 0xafeece7dfffe00803ffffc60803d80000fe133fe254c564288000039f7e007e104
  | 0, 13 => 0xfe1301807f0987f0026202145fff8023b066400007f0800800000ffbfe0fd98c7b
  | 0, 14 => 0x62cd4c5fc69aa62fe34df31590a2fe770fec8001ff712a62fe34dfc261fe2
  | 0, 15 => 0xf81309c07f3b87f03f84fff89fff80e5901ecc01104cc04a8bf9d83db3f3100000
  | 1, 0 => 0x1ecc01dfb33fb577fff01cb20cea6f5d0000f0027c09fce9807b3c07ffcee0300
  | 1, 1 => 0x136aef801600003ff00400acea6f5d5674072cff0987f6407b3c07ffffd9efb
  | 1, 2 => 0xf81001007cc5fc69807b3c04c03d8003bfe13f9d37f0983d03f84cffba0cc80000
  | 1, 3 => 0xfffc072cff3b87f66a62be14dfce80200ffffffffff09fff1019900001fc27ffff
  | 1, 4 => 0xfe100f7d80000428bf84fffba0007e104ffff0fecffcd87f8bf84fff89fff812a2
  | 1, 5 => 0x66536ae800000003f84fffcd40058000fe7707acf801f8413fff0040013301efb
  | 1, 6 => 0xfe770fe07ffe03903f9dfffbbf33592a20000f01300c400003e6200001fcefe304
  | 1, 7 => 0xfe77f7aeff089bd77fe6004000007f18401ecf0027f3b87f03f84c3f8003100022
  | 1, 8 => 0xfffff9d30001f8410000ffbba03d80000fffc072000f67809bc00fdabbfc261fd9
  | 1, 9 => 0xfe770fecffff84e03c00fdaba0cc80c59fffc0100033a03964000fe34dfc259280
  | 1, 10 => 0xfffc01117cc5e468aa62b39f60007fde6f98bc8d17f0800803e62fe34c1ff80e59
  | 1, 11 => 0x3f8d37f3b87f67f9dcffba1ff80e59099801000333ff7fc07b3c03a0007ed5d
  | 1, 12 => 0x7ecf62eff3b87f03c00b0001fff81efbfe74072cfff603167f8401c800cc80000
  | 1, 13 => 0x6640e7d833a00803fff004320007fdfffe1001007c01fc613f84fff89ff37ffe6
  | 1, 14 => 0xf667f08200c478013f84004000311e026ffec0000000800803ffbb39f600000000
  | 1, 15 => 0x674372effffffffc0003f9fffcee1ffbfe10072000c46008bfff01cf60007fdff
  | 2, 0 => 0x667feeef801e0403d99b00000ce80e590003feffff3bffffc19d4debbfff80e59
  | 2, 1 => 0x1ec00007fcc03903fffc3ff7f337e30401ec001d87fe04a8bf84fff89fc279ffb
  | 2, 2 => 0x664062cfffffff13ffff3fc5ff379fe2fffffff37fff87f03ffff3ff7eccfe104
  | 2, 3 => 0xafec000054cd64a8bffbfe34dff379fe2ffff0fe07ccd64a88000018b35fdd9cfb
  | 2, 4 => 0xffffcffdfccdf8c10000c3bb2000060040000300e873a07b654044c60800059cfb
  | 2, 5 => 0x1dffff64a8aa7bb2177ffffe304000130827fff64a8abfbb2145ffffffdd
  | 2, 6 => 0xc80019a98ace7dd7ff64a883fb039f7fffd9efb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 309 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 309 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 309 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 309 then wireAt i else 0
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
  | 4 => 133
  | 5 => 2029
  | 6 => 3100
  | 7 => 563
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe69323ec9f2346fe
  | 4, 0 => 0x6ec833816e50e05f6c3c43ea6bd231236a9e0d8a6a7390226322520362eb396e61fa3cb061aa17365ff5c83e5f0275de5ef8eb0b5e228c945dd793b35a697f3c5a54c19d59d370f759a22231589ef6e7564ecbcb5493de44506c4b324fc075b84fbb64db4d461420457aac9241ba1dd3419fa1c740f8b3ed4023e3b83fef51223d8a1d553ccfff753c5eab7938333f843483750a2f51356d2f3f3f082d1c5ba12b27ce752a6bebca29fe4523289ca97f2539c068246da3732438ba1721da5f0f1e463aae1c6346cc17a9a89a13b4f5d411cfb6b210f628740e2bb03d0d8791dc0ca3b2390be15cfa0ab466ee0a7d5de20977287408a09509087a4b41001844b0
  | 4, 1 => 0xeccfd1c1ec38446ce975ef84e632a5bfe3e8da0ce0930450df1bc4a6def827a0de1ee773ddfb4a6dda77c6f7d8a48193d8607076d74c6c69d69d687bd3748d24d32ed1e3cf6eaa94cec6c23ccec2d51acc0562a8cb582ba4c8217f76c3f1cf4ac12cd229bd2ccb37bb5116e8bb0888e5ba6dfdd7ba62f101b6ff673fb58115a8b3d8b04bae2e345facc1a192ababcbb0a38bca93a3587136a1cc5a01a0b4ed24a004e9df9e8046fd9c836bf49c19354d9b65a62e984c2d47977e755592d587fe9058656a8f757a588c04b0368ab8087e85cfd53782b62d9882344aa881a66e3f80cdcc9f7f1aa4127aec433d787a38d97743fdd375721ae970dd995b6f82c62d
  | 4, 2 => 0xf9eea29ff8419e71f75b5e3bf4aab03ef31c6521
  | 5, 0 => 0x648c56b0624a49c061e86e905fcda8705eb802a05dc4b3205c3d08205c2178d05b1e9b705b0bd3005b09aff054bcefb053f3572052964430526d020050c29b004e110a604d54b6704cd143104a667a5048b11d2047a2a9f044671ce043f2d5d03e1aa5a03de777c03d50b9703ce6b8903a2dd87038bb81f037ec73c0349cb41032f169303264abe032382670318e41c030ed74602ff976602ebbf6a02b16948028ceffa025ad9a5024e1b77023c7a8802228d75020ada2101e35a6e01d5579801b24c24018d5bb50156dcb4014c13d2013a379e010323bb00f1a38600965f0c00882454007e9981005f2f42005efd9a004ed98a00454eb7002b772b000f9989
  | 5, 1 => 0xf10a2f90f0973920ef3214c0edac2660ecbb5210ec3d8cf0e639fe10e59f9d50e2e1b740e24f7a50e0c965f0de909a70dd2911b0db4f41f0d7dc4ca0d6391250d54919b0d4ab5470d2287690d0be5b60d075dfb0cfbac450cf40db80c99dc120c6f9ead0c6141da0c2b86080c22b7790c1478ca0bff1a730bf730850be5dac20bd304160b5d28550b5269510b3ec5960b0667470b0409880a96a31b0a7d98fa0a4cfc6d0a15a51709dcb33409bfd16509bd9e3c097728740909bb280902ca2a08f9933308e0252f08ce05310885f63d087a4b4108708f9d086ae568082957be0800b1fc07e698fe07e5c2bc07d4a189072d394a071ffdb306d9bb7e067cf714
  | 5, 2 => 0x160a25a615e6de1715e6cb4715ca2b30157e12b715764263154efe8914e6c83314e224a314dd951314d9619114ce449b14c2411b14b7c1ff14b4ead814b0c1f4148c33fd1451a0f2140ff3ad13f5c00813f5027313f4f05813e59d0713e465ab13b6041c13711f4e13647285135aa6eb13374e0f131671f5129b5c1a1248a1c9123f16f6121b29a011e2f16211c89b3d11b9503c118e0fea11703e8c11673c6c115bb97411523027114f0cab1129ccf0111a234f111779b710fbab8110e9f47110e283c010e23a7010d7a64f10c64bf210c2be5510a2da4610a13d82103df86b103a5d7f0fff6d400f97c7b00f81f41d0f7f1af50f1fc2450f1855e80f146716
  | 5, 3 => 0x1f4490681f2711781f1310331ef29c001ed65d5f1ed16d081ebe676d1ebc29ba1ea11e8a1e301c221dc245dd1d7146c21d42a4401d18d2041cdebaa21cdd36261ccb14b41c9edfae1c8e683e1c70c4911c5720901c3b4e321bdc33b81b78c2181b53d1831b50b4a61b488ed71b308ad21b3037b21af9e1f91ac8bfc41ac3e6e91aa0a2a41a56b2fa19ff7d2219fa932419f1178119d590ec193e6ba918fff75418f7065f18cc961c1874f7ee184b1509180937ad18083c1817d78ba1177f0f231772672c17625ed1174d5502174c7d3416eec76b16e5b45f16dfae5b16da420c16ba265d16b8685d16b1c289169670da1687d060164b8970163543dd1623e980
  | 5, 4 => 0x26294575260d818d25dff1a225d12aa625c51cfd25c16caf25b720bb25a9c7f72597e0192582915525685db02562a4702561e86a2559302025437ace2522a09a251b82ba250d2dc424c8181924ba830924b0b27a24a2b54b246da37324665fd323cf83b823cb3ae623af6f7d2352f7d623419d79233386cb22fd62a122e36bab22d1908222cd97f422ccc40322b2576922ae1f5422a5ecc12299cb722255337a221a304b21edcf6c21e7410521dff6fe21c4c9b82141be33213c63e8212b098b21178cf62110521620d5cea920c0353720bc2aa82067f31f205839932057ded8204c8d0b201aafc31fd1db2b1fd0b12a1fad11dc1f6bd2d71f6a63731f504291
  | 5, 5 => 0x2e31bc112e30eb002e30b2e82de7afd12dda1d252db893ee2d7280eb2d6451862d2df2b22d2db8ff2d2b1c2e2d266c0d2d1615bd2d054cf02d03b1a32cf228f92ce0b57a2cd7a1f12cd4f84c2cd0ba5a2ccdbc532ca22e512c7d70e02bfb4ca72bf57cf92b9bc5112b9554da2b8d392c2b348d922af00f852ac522a32ab8b1442aaf66932aa4725a2a7d29402a6b868d2a6844b72a478f1b29b168ad2979fd59295ec5b1294c4063294c25b2293f8c9828f4ed1728ad163f288edec82820cae7280ec88127f4a1de27f494dc27e33a7f27bd894927b801ee27836e1b277e5d3e27700aa22750a06327495fd72728c5ee270bdd0b26893892268323d3267bc5ad
  | 5, 6 => 0x377f98bf3769284f3726589237242c473704956c36cafb6136b7b2193632eb3335f5008235eaf64f35d8e01d35bd264235abcbe5357a598a356a32e53502ced734ed161834e3a2ec34de125434da7ac834cc0dea34c2849d34a8724b349a21663487ce2d345a48e73443a7e93425e6843413f88a340c66eb340260b433ef444933dbc30933d75024332a316d331a76a732fef10a32e8389332e6d42332d1277632930c713284bb8c327086ba325ba862321080aa31cc499a31bea3d331855893317b1fd53159c5a4312ff3173127526d3111038330ecffdd306eaaec305f9f092fae6ac02f705d652f68163c2eec3f022ed2b4bc2e9b870b2e59809b2e45371d
  | 5, 7 => 0x3df04c803db799ec3db724f83db6fe5d3d812c693d7c64be3d7491bd3d4db46a3d477b623d37e5923d0fd6aa3cfb43bc3cf943c33ceec6cc3ce51f0b3cc2b3a03ca8ab603ca1def03c9cce133c7efd593c7ce9ac3c7043133c6d870a3c2aa1e93c0e07f53bff20c43ba7cd783b9dcc643b9323b23b9156bf3b8f38d93b7e2a9a3b35e27f3b31443e3b0f03413ae4afce3aaf504c3a79db7a3a364e7c3a1497053a138a8c3a0bcfeb39e1485c39a6b61a39a603a5397a80e43974e070396d8d333968c4c0393f84e0393c6c5b39097c0d3900776438d96a5a38d36fae38d21bd638d1b17138a8b2013883d7803849b607381a750437d6e06d37b87563379d95a3
  | 5, 8 => 0x48d8b22648d8768448c757c948b6e5174894ba1f488bc07e487061964860a5a4485b2519484b4d56484808ae481c7aac47a3a5554777c1bc474ae874473c0e7846dd7ff146b1f1ef46894c2d46838b6946786f4c465a6e2d46170d53459c407e45383de744d9911b448890c04456728d44433e9e43d5427143cfe0ff43a190424345285343218b4d430bdf8f4304c77f42f8c74e42f203474208ff7241d4fded41d2a44841afd013419df7944175477c414a29234148241b411fe6684089267a4070f388405378e23ff6164f3fed2a2c3fe9a4f03f9b339e3f7dea013f2c95593f10a9963ec1091c3ea9528f3ea6d5773e8674b63e2c93f83e0c074e3df65d7e
  | 5, 9 => 0x50cfbf12506943b4506896be502c572750230a1d501e93525003bb3b500091dd4fea1b244fe65e384fe3015f4fd503db4f7122594f2fb34e4eda8f1b4ed6f7514e8f12e14e8c720b4e6384df4e58f6e94e53ddda4e12bf8a4df944f04defba1d4ded48324d8dada94d4db3334d2c34134d1aebb64d00a6114ce2dedf4cd731764cb849ae4c92df214c8d92d84c647de54c44e4634bf50c0c4be3df164ba82edd4b870d484b7f1cf74acd79054acd55654ac0f4d94ab8fceb4aad7e774aab51aa4a9a4ba04a93ed234a5af0db4a324e4b49fd257f49e9034349b775cd49975de249961bb44931e662492282ff491e48c4491a1c6d491870fa48f2e5cb48da0cba
  | 5, 10 => 0x59729dc4593bbf26593b43f3591dad22591bcce158ef1bd558da875b58afd57c584fa738583f19ce583b58825829412c58260c1857f5016a57f20f5e57a3327e577a4fb25754f95a574fc595574ec1b0570f3499570e282056babb6f568b08cb566f4580564c945e563f59e556348e0b5611d01b56108bc95601eb3b55a2ed885595ecfc5588b9e355775f8655232d3254fc1ac0548378c6544a4567540c4f1f5409b63f53e55a0153a1b918537a86a253763e73532d25cc5321402c52ddf08052a4431952893071527ea81652697fe95264cbb35214a45651d2d29c51b693c451aa226551a53967518c533e5156ba30513e6776513de3705112556e50f00dc5
  | 5, 11 => 0x5fc322925fbba3415fb2329a5fb1c8355f323d3d5f2619ca5f214d135f0e20da5f0275de5efa8bc85eecb1885ee2584f5ed0ffbd5ed0fdb55ec123865eb2139f5ea7f7885e924a305e8e044d5e88768a5e6ac5465e5a199f5e35d1485e269a5f5e103a325e0422b15dfd43445df6068d5de4ac305ddbe71b5da828505d91131e5d871cfa5d7c41025d6923255ce8d22b5ce534e65ce484e35cd9c98d5cca513e5cb8f6e15c579c8f5c44e3ef5c17f8565c0ff1025bd5140d5bcb515b5bc526255bb47f155bb352835b9453645b8ba0a95b8b56e55b6c00b15b3249975b25076f5ade9fdd5a76da335a728f305a3b71f25a37114259ee6fbd599783e6598e6bec
  | 5, 12 => 0x69289bcf68ae1035688f68b56888a4de685ca61d6849c347682edb0d68111a2b6802a88867cdac7567c4e63667b1f78d67aa4cfb67a86cba679619816736b4e5671426ce670b26e366d20e4366947170668e1e4b66897db966691bc46607c1e7659f4431659c91b3659306e0655ba21165288377651c765d650e4fd264f26ba064e1bda164bca86964b05ee5647ddd82646d6e5b6464f7ed63f25c0d639350116370f03d632b4374631900eb62fe11b462d374796280fe0c6257d626625384216227b8e26210f8306208252261ff676861ed2de561da191b61c6e3346180b149616800c66136b2ed6105c3976093ce11607bccb6603c3e06603a1e25601e2a46
  | 5, 13 => 0x707898eb7068b567702415c07011fd26700f25aa6ff887be6ff792896fe41b4a6fd028a66fca320c6fc49bb16fbd0b736fb926b66fb88d486fa6485a6f9825516f6e49f16f5db6f96f3cbe776f15b3e06effb5ac6edc6efb6ec833816e87d7776e81a42e6e7082526e4734226e26b2d26dff873d6daf35d76da3c0dc6da1598f6d8db57c6d890b1b6d74fc8a6d6cc1456d1b537a6cbc7a596c85ed066c6fafab6c4a61306c48cafa6c3c68516c3757a86bd44f4a6bb5df776b8ae0906b7d880a6b60c46d6b58015b6b21a24d6ad4653a6a97ed996a71dce46a34a3e669f9314a69d946b569d7082b69bfb2d569bee970699e9c92697359ea695425f56943217c
  | 5, 14 => 0x7a76bb7d7a3ad81c7a29bd647a28b0eb7a0a462a79f960ff79ed0b5279ebcb4579c03d4379b38a3b79842fc879620b7578e3057f78cc186978257242780ab0a67809f9c277cd21b877a6c3fb77821678773e168a773aca727725c66676eaba4776d4728076b9559e76a2da60769c5ad97660942e762bb1a67611abc575f2dbf575acde93756d31b27568bf76753f08997528b0b075175aed750ace01749e6fd6746eec33742ef1bd7411f68573c8a297739771ce735bd5f0730ad80472ec887d72c7e32d72b13e6f72a007c47256e8ae72544b8672372d36722aefa5720cf863720abd3970f5723370c549b170be07a970b060f470a9833570878cd57084d2f2
  | 5, 15 => 0x81e542a581cfef5181c700b781afd136819fd77a8196f2ef816d89ce816ceb9381663ba08155bf148140dbe18134e70b812882638117280680cdcc9f809974b78088f507807b89a2805eb6e9805a7b7d8041a233800e3f6b800d3e027ff93ac17fa582d37f6b4b1f7f651c9b7f185e427efbab5b7ec4b9637e8d684b7e5e00367e1872227df987767df8d9917df71bc07df373447de4e52f7ddc68327dda34737dc7ffa17dbeea757db55fa27d9c67557d4fb6c17d3e057f7d0b4cea7cfea0217caf53897c94e2af7c8c27167c6109547c2867c17c01311f7bed8be17be6fd7a7be4219c7bd5a31d7b8d2fac7b17f32d7ae17e437ac3fa8c7abc26ec7a78d6fc
  | 5, 16 => 0x8a5a62d38a55efee89c932f889817515897d90d489701f528964d52c89565008894bc1df890f9f30890ce62989035b5688ed1526889ba8f8888cc99c88568b0488408a14882cfcdf88241c2b8807983187d46b8287c5355387c414408767e874872daf2786e9b3b086dd393186ad14628683b40a86698065864a522f860eb65185bf05a885bd28ff85b3927f858d8c7b8577cb3d856fbbde8548010985340fee852d967f84edff1f8480cd568472481a845fde8d84308c9f83f30fa383e4c99283cb3aae83c5f36f83ac927c833f787c832e47a3830c150982f980fb82da689382d83ebe82d11a5882c85e208299ecd88267a29282333571821b26c581e8da6f
  | 5, 17 => 0x9179109a915224539146c591912615079110e09790fe09f290e9821990e4eb7b90d4cb0e90c8794c90b9cdb990b95d79909f9a149095684e908682e0903f9a3c901fb4209004d9fb8fa7af298fa5611d8f783d318f5b9a4b8f1cbef18f14012c8f1171cd8f0f97828f028b4c8ef130ef8edb48228ecbca5f8ebf1d968eadc3398e8ab04b8e5d09048e52212d8da81f198d96565c8d6a3a428d6985c08d4aa7428d499b2b8d40b77d8d2aba9b8d0645e48cfcbb118cf84d9d8cd15c288cbb15d08c8478018c6bbe1e8c23cf908c09857a8bca43398bae9f318b96daef8b7f106d8b5df4468b541fe68b5075698b2a65268b224c038ae0a0d88ab10ed28a6ffc45
  | 5, 18 => 0x99a30aca998c1d22997eb6809973998a989073f898547fb098503ccc980aca3297cae08497bbf91a97a560759776b748976950a6976146ba975e33b0974d746b974468d4973a33ac96edf6b896e46be596ae7c94969ddf3f9680030a967b0e1e9671cf8d965ea52b9655bced965131f7963ca7079615937b960c5d0895f36e8f95c05ded958f4960955b75f59552d3399519aa5294e34d5a94c4c40293cd5f4e93bdaad79379e386937122a79367e6ff9367956493546fc0933a3c1b9330d4779328e1be92fc856092f9b2a492f8f34d92e6534e92cde78092bbb62c92874b619277e60a92352c97922ff8159213136e91cd08ed91c9e9c691c05ef3918f8518
  | 5, 19 => 0xa2627ee0a1c51661a1c2fea7a1b557aba169dbeca1692e07a1682c9ea1557f76a1542532a1511202a14c18cfa1258400a11c17c0a0fc757fa0dd3c66a0c00b37a024146da01fa7ffa002be219fab4a5c9f8a41369f892a0a9f58ac849f5476129f45f7939f13eb1b9eeded079ee70fa59edbe8229ec42acb9e8743b49e344f029e2c3b939df769709db03e059d9a11da9d9905619d717dc09d6e37499d4f97c19d41ec169ceb4dcc9c82662f9c7ce0909c3079ba9c1bc4ea9c1ae0489c17bc1b9c0aedac9be2950b9b9db4099b91e2349b839f879b7d02f39af5ca1d9ad3318a9aab311f9aa316949a7af4799a7788929a677ab69a4d47119a3becb499dce568
  | 5, 20 => 0xa805ef7ea7f84cc5a7b50ca5a788b20fa77ee2faa768e2c0a757ac58a750280aa74f670fa7445a39a7400a01a73efd88a73d78b3a70ebf59a6aaf6f1a69cde3ea685cd7da678fb8da6781559a6192358a60a70afa5e2e6eba5da66d0a5bc5b83a5ae5318a5a055e9a58b7b3ba57ed96ca56f6f88a569a4fca5628dc2a542467ea53e16faa53b7ab4a52812d9a5228764a516b87ca50a9ec4a4b970c2a4b96af2a4afae54a4aa10b9a4a930dda46fe613a4140916a3fa4b1da3e0d077a3cc52fda3ca777ba3b19b88a36a3632a3617ea9a34be279a33974dfa3340c87a310e517a3087e85a2e374b0a2d57111a2cd9a48a2c8786aa2c7143ea2a6609ba2a498e2
  | 5, 21 => 0xaf9561c9af31fb35af227e2faee8a525aed19ca5ae42e3a4ae32e1d1adefc997ade4e187adb11ecead7ffbefad3f55a8ad3bbddeacd33f4bacbf19d8aca925c0aca853beac6bae94ac648220ac5d699cac57e201ac42c5a7ac0b97f6abf5f552abda63bdabcf7badabc82641abc37d00abb0de8aaba3edabab9bb8f4ab77eca7ab33ac5aab2af296aad27004aaa9b3feaa8483f1aa7303bcaa36ecf4aa0e346fa9f5b7aea9e08f78a9deadaca9d141efa9c9afdfa9c6aeeda9b85582a999a4e6a98c9eb1a98b5df9a9599e10a92f5a1ea91f3a31a91ac0f7a8e3bffca8cedb4aa8ccb3c9a8bb29e7a8aad732a8886410a87709b3a8727418a8328020a8324d02
  | 5, 22 => 0xb83994dcb8291451b7caee24b7b993c7b7b552b7b793728cb7823adbb74430beb6ff2500b6fa6c80b6e4f15bb6ddb60eb6d396feb69cca10b67f335eb67d0c7bb669ae52b65750e4b64bfb67b63e3bf6b5d4868bb5a68723b59fecddb59cce8db5940d4cb593b345b58ee01fb575ede6b5550819b53a3e3cb5189973b50da68eb4f36cdfb4db7614b4d9393ab4c278c9b436958db429b1efb3fef930b3fb4ed6b3e4d81db3d93d99b3aca948b397054db3954087b380c343b33a9f1bb338e395b2c8e973b2aad5a1b272dfc2b209f6afb1f4c00bb1e0dd7eb1d030bcb1a61185b0d33882b0d0b8acb0769a5ab0694bdcb047c129b03666ccb02e9b9eaff4cc77
  | 5, 23 => 0xc0930057c077d114c0649d34c0637e0dc05ba242c032c91fbfa73b99bf8932d8bf5732d5bf2046cbbefcf866befb3f93bed05ebfbe869d4bbe626b3abe327798bdd5dd06bda8afddbd8873d2bd53459dbd25782ebcfdce29bcef0af6bce8f637bccbc445bc6e8258bc442dd9bbebe387bbea4396bbddb5cdbba82b74bba4dac6bb9c54a3bb6d97b6bb62ca8fbb49fb73bb3ddfc3bb204149bae397b7bad9a51cbad3905dbad1bff2babdd369baba3df9ba9483e8ba81c836ba6b54a7ba452af6ba1e4546ba0cdefeb9b9e231b9b9222db9b8e1e1b9636329b954456fb8ff9dd6b8f15501b8d89d79b8d12201b8cf3cceb8b94d79b8748182b86a81bbb8453905
  | 5, 24 => 0xcabdc41ecaaf27bdcaad9187caac69c1ca6fc960ca683318ca41956dc9c6a690c9c264c9c96f8da4c953f001c9533b61c94a652ec918a5dfc8d486ecc8b5cd00c857bd95c83d89f0c83201fec82c2f93c7ffb6bcc7cd135ec79274b7c7539614c73ca773c7042b31c6f42f42c6763253c662bb14c648876fc6372d12c5ed790ac5e4a702c541d9aec52c5eb4c4fdb88fc496bd64c464a920c45501fdc4540a54c44d90dcc42dd5a1c42202dac41f2bebc40c5546c3bbe1b4c3183538c2e34344c2b5fa7dc2a86631c27e8118c25c79e7c257641bc20af72bc1e7108bc1d9476ac1c62affc1b3484ec17aca59c1704ea1c162d841c13a0968c11e4431c0da3b11
  | 5, 25 => 0xd32df353d32ab175d3165948d3140ef7d2f93388d2f51f91d2b94a06d2789dd5d25fd694d2492d86d2103efed1f73936d1edae63d1d21cabd17b4379d1760214d16f9e91d16a1c0dd13edf8fd11b3742d1154b9bd104ce51d0ca4344d0b8e6cbd095ca04d08d3d41d0353603cf9b40abcf6649c8cf394212cf22ce36cf1697ceceff71d9cee348a0cea400d0cea18c20ce9f0d86ce9428b1ce8b4e47ce83b794ce49784fce3cb2d1cdfc24a9cdf4d867cdf1a0e3cd50e3eecd4c9b1ccd15b685ccf2197fccdf33f8ccaac65ecc8e69dccc806cadcc7cd871cc673ec8cc4aa006cbfd2ddecbe2c88ecbdc3b09cbd7caa3cbcdbdbccb3171decb0050abcad7f7c3
  | 5, 26 => 0xdba725ffdb7c1249db611e6ddb5c63c4daf28f51dadabe53da6f7976da69ebbada69bd52da5545d1da3a544ad9ced8c3d9c88221d9b13af9d97d83dfd94644d0d944ad65d8fb67d0d8f00fa2d8db820ad8b1d53bd899c68fd895185ad88224a2d87cee6ed877f050d84c624ed82a01dad81e2c43d7ebf38fd7e8f655d7d45eded7b85c0dd7b31c47d7889b89d730def6d6d6044ad6cb4926d6ac7c64d6a07c95d69e4170d68901eed65be8b3d64f7754d63d241bd613eeebd5e3bc65d5e16a22d5ce6f3ed5bfb823d599e7e4d583d5f8d55c97e9d51b8a1fd5166647d4e54166d48bb327d47eb5a7d477795bd47677f2d3ce568bd384820ad383ec3dd35cb3c7
  | 5, 27 => 0xe3667875e3602240e31e8b7de30ca29ee30bbbcbe30317cbe2e56296e2d8b614e2815170e2115909e1edee6de1626cf8e154832be144cb3ce13e2ea8e11225aee1038ac3e0cc691fe0ba6177e0a6a25fe0a56c23e07a68fce04f6084e022352ce01c3a72dffdce59dffbb562dff0d355dfe4e083dfbed8eddf6c4dc8df6bb4f0df6602ebdf44d74fdf0b6966ded31f05dec0f77ddea5de27dea08ed8de95697bde7b58dade5f728ade43e4d3de393eb0de05ea33dddba91dddda8344dd850b84dd7ce0d4dd7b13b5dd6071e8dd16c3efdd1494b4dcc4248bdcc2c6c3dc9a5659dc96e0eedc8d561bdc84fe9cdc8003a1dc675f07dc3da572dbdbdbccdbbd69cd
  | 5, 28 => 0xeb07b76aeafdc667eaf705d5eacb77d3eac776c1eaa43d34ea97bbcbea7ecd6bea0f8f88ea056196ea046438e9e6352ee9b8e673e9b73ecde9a86d07e9a76b9ee9871290e95aa04ee95a46bbe94c874ae91048bae8ff4a37e8e9971ee85ee6ffe838a500e826e4c7e7f5ac72e7effbbce7990b34e797c99be78375dae757e7d8e744e0e1e737fd43e72efa5be72b07a1e71b5e00e70ead7de708f37ee67c75b6e626a1eee5fb36f0e5f1ac00e5bf923de59c9ec8e58c178ae58abab2e5812b16e56e1000e54281fee53cc9b5e539aa06e52307a9e51e4cc3e51a5de6e4b90348e4687781e4661004e404825be3d505b8e3920677e380783ae37a2ad0e37554d8
  | 5, 29 => 0xf3f01d8af3e87708f3e21366f3d34122f3c28ff7f392973ff38e7da5f376fc4df369ed96f32ea468f326a743f299d130f26134d5f259d6baf23d6440f238454df21a5179f2060891f1b9ccc5f1b9364df1a543a9f19f02a8f18da84bf18386cdf133f5aff0e61a80f0dcac97f0bcef92f0401e20f02efeeef02382fdeffd564aefef174defda0f99efc7a913ef75a724ef62d91def43d2bceebba87fee3a0aa7ee2e1894ee1cbe37ee19a5d0ee0c75b6edfee1e5edf55712eddcd37aedc30a4eedc3089eedbda71bed7c320eed67a374ed542c35ed289e33ed044ee7ecd8456feca1c913ec77a27fec7755a1ec5a3dc1ebdc91f9ebc5b664eb5730a8eb1f46c2
  | 5, 30 => 0xfb2ac723fb23ed37fb2370bdfb0d1975fae95cdcfabfc7acfa988530fa68fb14fa53fb55fa1f6474f9fd517ff9f21e35f9edab68f9e1c980f9b52bfcf9851b71f97ada87f941d5eef9250065f8c2c632f8bfd54af8ac1aeaf895e87af87eedd8f826423ef7bbb465f7aa9c29f795d026f78873f2f7876779f7774fe2f7711a53f75ec71af75bdc30f74bc1e0f7424cb5f73e26fbf7304e2ef723f356f6f9a075f6e70b1ff65891acf639a9e4f637bcfcf59d8fa1f596f30df595832df581fe41f5809374f57fc45df572019ff56b650bf565af6ff55bb479f5193e09f50c5a44f4d1a545f4b0f6c3f4a0cecef49ca89cf499bd02f474fed7f46aac44f4122103
  | 5, 31 => 0xfff8d2c7ffd83ddaffcea279ffcdf494ffccf32bffb72f48ff58eb5aff4d5d0eff2976fcfef113e2fef08030fec4f22efeb11feafe846e8cfe7d7af6fe6237affe1a9b2cfe12e355fe100332fdd791acfdd027dcfdc553cbfdb93c9ffd605f98fd12ee6cfcedd855fcdb5c0afcc834dffc89f706fc6186b5fc372d76fc2229b1fc160240fc1213a6fbfd7d7bfbf0f921fbc0e648fbbac202fba21103fb955846fb83cc06fb79c76ffb68ea7cfb583e04fb42874a
  | 6, 0 => 0x318e41c02faf5b502d38adc02c2307f02bfbc4c02b7d74902b4c9e202b01e1502acf73802a36f85029d2d170295b300028316990267e20a025a5548025687ad02524f20025175fd024021a3023ef854023de180022ec746021182490200437101d0fbc601ceab5f01b37bfa01af335a01992b37018ea13301885210018699b0017d46d601733b76016f3ed7016d9d35016af39d0151c718014f39870148d1890138de810133993d0131c0f6011778a5010370c601035ad0010326a5010323bb00fc204400d6599000c943e900aee6f4009faeb90099ec3e0097915e008e641c00804d26007a1d530063a69a005b512a003c1023001e5f3600141c5000056c1d
  | 6, 1 => 0x93d78f9093d0377091fa41f08e9d32e08e0223e08d0b8f3089ae14208840cb808748adf0811f40a07d90c7207d810b207cd543607ccfd6307c7b21507c5a52807c3c96307ab71830790ff9c07658a980719d3fa06a4f423066ea6de065b29c30639c076061c78fe0612dd6905f3ab4b05d6849305ce7d16058d58cb057c0eb9055869790547c13e05381bf6052e3160052c7e410513e7b405105b8f04e9a55004ddad29049d08550484d892042a54d80429b46c0410afd7040f80c703fd126803de777c03d9aed303d7f8cc03d030a303c71d9703c11eb903b8717803ace9f2039b8f95038d2775038165340362a7fd03597b3a03574388033abe290322b61c
  | 6, 2 => 0xe926d0b0e89c5a80e8112ae0e753b800e5fa4bd0e1a135d0e08b9000e0315ab0df1bb4e0de82dcd0de4a5f30dc7bc530dbfd07f0d943a760d8586aa0d84ae370d5e10590d5c3e0e0d59f8a80d49c5820d495c570d357d8a0d30b00c0d2df6430d1976be0ccb26cc0cbb60dc0c5cde210c4f9b8c0c4bebe70c47b4d90c2a4b9e0c107b9b0c0fa1160c0803910bb055120b6b61cb0b6898050b52e2f00b4ecc3e0b0410e40ab5c2050aaf61a90aa9465e0aa3af150a9320ff0a8d54960a89d50e0a83d3a70a5f70130a5e13fe0a53ab1a0a4f53280a4e15b60a3a35b209fa3b3c09cf3cea09bd9e3c09bd739109a3aee809819c360962b23b095157de094af46f
  | 6, 3 => 0x12d6d15e12ca0f3e12c3ee3b12c3d84512c209f812c1725812bc9db912b293de12ab435c129b6c74128b312f1289c15e1249c6e8124458521210223811f576fe11d05d1d11a9815111927a61115bb9741156e99b114f0cab1142bc12112ba981112b33e11129ccf01129125a1117b2e7110fa48e10ea4d4910aca41e10967888106642801060e4031050e313103df86b103332fa10255511101dec7e1014f0030ffabc5e0fe962010fe011240fd46ff90fd06be30faed96d0fa5adea0f8070a30f7964290f663cfe0f54e2a10f51ba1d0f4f573f0f3d146a0f23f76d0f1c1b7b0f1467160f117ed50f08354b0f01e7d60ef08d790ed4e76f0ecf6e900ea1970c
  | 6, 4 => 0x1728e25d1720b4531708e27a16eeaed516eb63ee16eb1a3616dd547816dabe0e16d62f7e16d29dd016c9db7e16c963b116a2e9a31696a5e51641f7661635af2f162d8eea161ddf781617511115e7659815e6de1715d60b3b15ca2b3015c99284159b23f3158e7f7715704800156bf1e9156a1d251550495614f4359e14d9619114d9541514d60b1614d2039314c0c9a414aae80714a6b2341498032b1497127d1488cf281464d753145fc676145f2cc2145df15f14397a111425acde13d1ffbe13b63b3113af8ddd13a671bc13a21e8213a1a215139d012013768475136c4f7513665c52135868611352313c1344dbbd1311a6fa130c148f12fe080012de0bea
  | 6, 5 => 0x1d18d2041d0f49b31cfc4fc41cf4bd0f1cdd36261cb44aaf1cb1a2c91c8fd3f81c80c3171c7682881c719a5f1c497f741bf6f4e81bdd5d0a1bcf0ee81bcd5fb81ba8a5fd1b9f9a8a1b974ba01b87f9fe1b53b8ed1b3fc8261af2c6211ae17c581ad14ed31a7fddc41a61ca931a5d71ed1a4c6fb01a46a9e71a3d91991a13ed381a10389d19ff145119e51adb199851b619764334197571e3194d91c2193e6ba9192327d0191b49bd19138eca18eca0d718dd5ed618dcb5df18a3883d187d0d751869743c18575d40184f4097183de63a183709d6183175cc1815f6ca181497f5180b7bd418080cfc17fcb75317b0405b1760dd5a175de69517530e961728f853
  | 6, 6 => 0x23419d792301cc6722e98fcf22e6135b22d8357222cc5f8722afdb2822acb5b4228caf92228159f9226896ed2266b9882226e0be222315ef2219ed6b22082c8c220237a021ff26ce21f3503321e2aaac21ce839f21c30d0c216887d121572d742128a2a120edd02320e240dd20bc2aa82083d69c203a60fe200db0151fddea591fd1db2b1fd07d921fa9edd51f804df41f3d119a1ef29c001ec43f051ec0bf981ec068cf1eab9a841eaacf5d1e99ac8a1e98b1031e758f841e719cb11e3b2edc1e2da31e1e24fb241e0dac9b1e08bba51deffa851de76b261dcd00421dbe0bd71dacb17a1d816c981d7dcd411d6e3bd41d68a2661d552e001d29a0d81d297d58
  | 6, 7 => 0x280eff9628025d7a27f494dc27e3719427e33a7f27df606c27ca73cb27b801ee27a5c454279f605c278a8f20278a798a275fe89d27495fd72736bfd8273564282717b7b426da74fd269d1cb726930a922682e91226718eb5266b4a2b262e876825f3950e25ed428b25e043e425dff1a225cd91e925baa75525af4cca25ae35f625a9c7f7259f0716258dacb9258291552581d6bf2576b8a62574ea5925685db0256540b82516ed5624fbde3c249c10c724804aeb246101f72456bf2d244c97b8242d345e24054e822401a65c23f81bb323f8108623f0a19c23ea71c923e5580c23de2f3423d2b7f323c6cd7223ac649923ac06d523a34d90236d2b7b2352f7d6
  | 6, 8 => 0x2dd1c49a2dd1a26a2dc853b52d8742992d86e4872d6017ff2d45653c2d3db0672d28a1ca2d19d73a2cce93642cbe81932c8eda412c7c9cd62c59d6092c1b4d0e2c0434fa2c03917c2bfb18102bc028252bb8449a2baaa0972b66a2db2b5bf8922b0220f82afc17e62afb782e2afb0b6d2af8cce32af0d3422aee4bc92aed70862ae7f32a2ac23c172a9ce5952a9867952a8c6a4d2a65573f2a5f2d352a5dcdf62a5cebc92a388e3b2a28e49a29f3e85829defb5429d0300429c85a5629c4b64e29c2f9982998aaf72995caff294d174d2932ff4e290d979628c26ce728b1128a28923e7628780ad12872bff72866f1722866b074284bd6bb283f0ffc28174bb7
  | 6, 9 => 0x3353f409335342873350659a333bd765332caa8a3323789c33185ed232e5001232d7b03e32a114d13284bb8c32798afa3262073832453be53244541131f78c7d31f1672431e57a6031c5221731c1ea4a31c166cb31c1311c3195d8c931903baf3186520a317f2745314b9077313f26a9313e8e2f3128538f30ee27fb30d2d2b930ce64cf30b8edaa30a69f2530a103d830a0eeab3089cb343082f97a3026918b2fe72a742fa2c17e2f95c6212f7892332f500e2f2f0ff4d52efb9da92ef92b732ee013912ed8a2292ed5186f2ebe6e842eb53a842ead14272e9202b02e91394b2e83a4522e74655a2e7014b02e45371d2e199ad42df2fc7d2de469622dd47be9
  | 6, 10 => 0x39fb008b39cf7d0b39cdaebe39a3ef0939a220bc399e8c80398ac30b3974e07039698e96396619d1392d86a038f99d6738e5d13238dcc86a38bec40338adfd32389c43b5389af272389904e73889981538816900386475a038362e1337cf813837aebe9d379323e6378cbae2378556713767498437660e6237425434373ed7c0373c5a133730f9d73713b783371349be36a95e2936930082367e1b47365afc053657f3fc364936703640c860363442b1362cf22f35fb85a535ebf77135ce07a035ba1b5e35b4acc835a7ee42357e9a3235761ae2354485b13502ced734c1389734b93686349cc1f0345aa1bf3420cbf63415e35133bd52de339ed2bb33605b90
  | 6, 11 => 0x3f3d9e983f36bb893f2f575b3f2c01463f1c104f3f0767eb3ef97e1d3ef60d8e3ef5a9fa3ee8828b3ed527903e9152a03e771efb3e4f57b63e4624383e4436ad3e3823683e2682603e1a537e3e1885313e08f9213dd209733dccd5d63dc40ef13da12d193d4a2c793d141cf63d0473553cfffc8a3cfb43bc3cf767d53cd7638a3cd4a9ba3ccb845c3cb150b73c65f63c3c5d630a3c593fc33c540ef53c3dd0783c2338303c111c863c1066653c07a11e3bbfa11d3b89ae333b7b7fab3b707c193b6ddb433b5f2be33b5648743b4c80ed3b44ee173b41bf293b3ad8373b20f2eb3b1e36373b023f823ad7c5de3aa5d2783a5add393a2fc35b3a16c8843a06fa5b
  | 6, 12 => 0x452c6b5b45208306451f143f450091fa44c781ea448b570744849bb644708d34445491c0445293054440e88144375dae44312ecd4425ecff43cdfb3643a5bbd0439461734376c496436c7203435e88354352ce8f43034f5e42f1f50142c8d91542b461ce42aea570429d4b134287af7d42796b1f422b7294422a66cf422919094210332a41e0a93841d80bf841afd0134198c428418c2a684188ec09416dcc4a415c38674133592f40ea8d6a40d45cfa40c942bc40c6c33940832250406e0ea34065cc1b4057a7ab401252eb3fe6c1683fe1eed53fc9c1c63f9fe19f3f94f95e3f92e0d83f8dbd3e3f839f013f7fc4ee3f73862f3f5ae55d3f4ae9213f4634eb
  | 6, 13 => 0x4a0d712d49f33d8849eb808d49e47ad249e1e32b49cdb59c49ca2f9e49b3c09f49b1555149a9e39049a574a349a13fbc49841e57495766454955d04b49264d2749022ce848e3090048da0cba48d8768448786fe4486d09e1485d9e3648458b01482dc50a47cf14f847ac06ec4791d34747839132478078ea477f15a4476c3cb3475d45564753f868474fa251472ed4d2472b967d4713af8846de753746dd7ff146cfd8f546b9204046b1f1ef46998ff5469707db467a9ac94675f5bc46753d42466fd5244667f8df464f8fd14637751b4630f9ed462e82bb46202f9e461d285e461cad2b4605c57345f1ae6f45b7e77b459eca23458e524b454d86b4453ed815
  | 6, 14 => 0x4fa054fb4f9a838e4f99a5eb4f74c6f94f6c13a74f4ac8024f3d47dc4f2fb34e4f21b61f4f0d04124ee73b734ecb40f34ebffaae4ebb82534eb899334e67560a4e644afb4e4969fe4e1e7fc94e181c254de1ef0b4dd713ec4dd5ab314dc38f594dbffdd94dbdef234dab03cc4da73f0b4d79b3d74d4db3334cf66c064cdeb3ac4cda2d654cb2fff24cae9f634ca333594c6993d84c66f30c4c09e5af4c0783024bf6dd5f4bf1870b4be3df164bdf95784bdbf5004bd83db64bbf496a4baf64724b9682884b937cd74b8fa8cb4b63432e4b3b82d74b0803974ae228234ae1062c4adeac7c4ad6dfac4acd79054aa7bd6e4aa5547e4a6886324a4604474a459e6d
  | 6, 15 => 0x553a8fde552b2c7f552838bf55277538551da39f5510444554cfd6d554c3138b54bbcf5754a64f6e547855a8547163f55466fb4b546272de545c5efd5445d5f3541f316a5416f39b53e6510753de725f53bdbaba53a251f4537ece32536ae6f1535d0026534494d6532aaacc53083dc553061a9752e223ab52d769f052d3395152bd0412529df5e05287333b5283a1bb5280494b5246f923523c8a1d52018dc151fbebb951efa6a451ca9d7851b72d0651afd6db51a7f7de518a336f516ce15b514b81b3514661255143bdc4514219105138a82b512503d8510f05c350db4b9650b6276f509c9314508fb7ec50525975502d81ff4fec79c64fe572994fb4ddb1
  | 6, 16 => 0x5a2f87235a1f1d145a1e1bab59a155e6599f8f7459852fc05979957f596afc1b5959a1be5957387d595118e3595034955943879a5940cbb959281da3591dd18958f0005c58dd5fc058d42e5258cd2ab158c60c1d58c37c4e589faf2958902213586c49c8580a651f5806309d57d137ce57b8a32957b2390757adc6a0578e130c577129cd571bd6775706670756feecf056ea332556da9a8256baafed56b10e185692bc1a5679c317566a03545658a8f75629b3f4561d9891561c27335613db52560a0507560165f655f7db2355f00b9955e680c655e3307255d25bae55bbd1f455bb0108559afae6558f964755889b57556036f6555bc3f3555987005558d2bb
  | 6, 17 => 0x5f1f35ef5f192b0c5f18966e5f157ec35f12804e5ef74e1c5ef32aa95ee0d3b95ed935a35ed6a2bf5ec8352e5ec0b6b75ea031945e9ec8ac5e8f5dff5e8325c35e733aaa5e6f0b925e5e6cfd5e4db4fd5e4444f25e2a114d5e18b6f05e141b225dd006335dc946b55dae20ab5da6b2e95d68cb145d628fba5d56fffd5cf08ee25ce6035e5cbf78c15cab9b445c9d305f5c975b335c87b1925c56f1565c4907235c414aa25c3e13b85bf4f6425bf40d8f5ba866b65b8e33115b8b56e55b7cd8b45b5e55255b4bd73e5b31c2b85b2eec345b289d5a5b0e69b55b0c830a5aedabc05ae0f0755ac5be6a5aa854365a8e20915a82c2c75a7cc6345a66700e5a5ce53b
  | 6, 18 => 0x656b198a655f3076653329ac652d66c364ffb27864e6368e64e0e46064cf7c706466cd97645bf5f1645ae1e0645ad83f643343a363f25c0d63e626d963dc3a5063cc237f63c285f863be3b6963b221ae63a4733163981688637e0c0a637dc411637946336341fd666339568763069edd62e99f1f628f1b65628e47cb628c004b6277442e62457c066207ec0861f8c42561f81f8461e2ae8161c2947661bc0a1561aedb276182b0ae615c429b615568a7613a1f2d6136b2ed6127e628612482d9610874d861039b1160ed1edd60888b92601e2a46601ba6245fec413c5fe86d305fe0a0845fc386855fbcdf2e5fa94c655f8170fc5f7e30ee5f4afebb5f214d13
  | 6, 19 => 0x6a2cca3f6a29269f69f9314a69e64a3269e6349c69dcee9f69935443699035ef6979c7c1696d904e6967c64169428e05693b3d83691bd7f06909d0f968f049ee68e593c268df5ef768cf223168cc82ef68c866b268528870684ac469682c66ae6819da5568111a2b6808fb4067eee85b67e3cb7067e1643367db192067d8fdf367d0e45867d0cec267bff07c67b13cf767aa494b6783373667807f64676f7b7a6768ed13673ae810673373f067302e5567224d49670a1a2366fd6d6d66db712966d017d066c21aa1666845a666643a24665eb0ee663edbc16626aa26660d30a965b9d90b65a37404659c91b3659306e06589d5e96581c43865758648656ba3cc
  | 6, 20 => 0x6ef42b036ebff4bb6eb5a9a06eaf2bbc6ea947a16e98fec86e913a6e6e8fa6f96e7e90fd6e699c216e5dadd46e515aa26df853d96df80d266ddf7d246dde2ab66db48b046daf35d76da330a76da08c216d80e2086d6c0bea6d66ae636d5cf2da6d5ab18d6d5554066d3310fe6d097e846d02cd6f6cf056886ceea73a6cb204806c8bebee6c7bf11a6c726bc86c6329846c5924ed6c4a227a6c49f43e6c379b826c375ab36c2fe09c6beba3996bca44136bc6e0a66bbfe13e6bbc48866b56a6106b4b4b686b3f696e6b28cecf6b1774726b0eaf3b6b07bbb56b027fa36af9db5a6addcc8c6adaf0ae6acbee926ac64e676a8eab5e6a7dd08d6a509f886a3f452b
  | 6, 21 => 0x74366c777435910f742ef1bd742b5d2273f3ac3e73e5850a73cb1ce873ac3a4073a32292737247e4735bd5f07332d73f7325903172dbea2872cbc56472c7cff772c31f7b72c2b7ec72af9ec072908bda728e1042726ea0ab7259347572512516724cd04b722b93f77224bead721e3a5471d1160271be67f071aef5e9719707dd714b49907130524f712a0483711da461711397c17111f5d770f01f9870dab67c70d55a9570c4919670914bbb708de7f5707435e170561bff7036e84f70308b557020e1b470124f3a6ff792896ff4e2fe6fe41b4a6fc9e7a56fbbb0286fb88d486f8dd8e76f7fd89b6f524f406f38ff686f149ea96f118e4f6f0c54766f079194
  | 6, 22 => 0x79b2c56079984fed7971ba6c7960600f79408f0c79380339792c3c89792c266a78e6e9d878d98a8778d7176f78d1490b78c9273178b39ca478abac71789968ff78900869788d6d6d78880ea27886a019787ef923787cdd5d787bd0e478402b4b783eeb3e78300e5e782572427824b79978135d3c78134b11780cae7d7807026477d759c877d5cd3e77d25d3377ccbcb777bb625a779cfe5c77365f5e77338f4f76d33ad476b7c90b76b32d5976aa9c307697b29e768e420776666b0a7651888a7648e557762d2b17760ba08475d73ba375cefa1875b8886c753af60b75312fac74e14ff774d81dc674b5c1f574a70f7c74a69e8b748d1c33746947af74615002
  | 6, 23 => 0x7df249cf7df05e117de484837ddf03b47dc654b37dac210e7dab43ed7d9ac6b17d9503077d90aced7d81034c7d76d1867d725c527d4fb6c17d2586257d067d117d011d587cfe73177cd87af27cd7f1e77cc178347caf53897cac72297ca804a07c9b17cc7c89c1b17c86ca557c7b11aa7c4ca76f7c36f0b57c3660937c355e2e7c33dd857c31c6cf7c084f837bf56a647be633257be4219c7bd943c97bbcb15a7b94e0de7b8fa49a7b7b47137b6f0e997b6546bc7b1e1b167a92d2517a8e15df7a5a879b7a4ba37a7a3741957a2b04637a28c3167a1bcd747a0c23d379f9b19779ed0b5279ebcb4579e36cd479de244979c3ddef79c03d4379b74ae379b3e26b
  | 6, 24 => 0x82c26086829da8e58282d4c4826cac61826a125a825ce2408255682982408e48823335718208a1c08203270381fe2b5881f9508681f18adc81e92a0781d2760381cdc28481c6e48781a4f73c819995cc81788eaa81663ba0814e565c8139bc43811e803b8111c80481117c4180f1761f80ed3c3280aec8868092c7078085bea2806b06a08064beb18059ac43805645aa802b286e80241a3c7ff327847fc186e87fbd10297fb95b997fb17ead7f9023447f8e2fbf7f8193347f7038d77f5823f47f525c0f7f3bf0eb7eede0cc7ec7c76e7eab52fe7ea1c82b7e8c320c7e7381b17e3ac4a57e3954d47e0eb4627e0d5cb57df987767df95a5e7df8d9917df7d828
  | 6, 25 => 0x88e0a70288b4d5b688a48009888e55748862c772885e6c2b88523ee1885206a28843c1e188408a148807fcec87bcca8c87b49ac2878a28218784056b8778dfcb875a1ed18759efdd87567b4f873c77f58714c7a7871085f6870d36f986e5769286aac77486a7f61686a5269b8693aa0d8661dfde864426f9863cd90785cf36aa85c0362485a4927c858d86bf8540f0a384e26eb384d7b4ba84d010b884c2d9848498240a8486c9ad8482123b84714851846ff4d184507ccc845064648442aff2842d83fa841e9048840c3d0f83e6eee783e69d4c83deb7c983cd5d6c834cef6883478b548336ac3f8332bbc383216166831dec8c8316f6e0831070d0830252cc
  | 6, 26 => 0x8e6caaae8e4b45248e4903d78e36e8ae8e1cb5098e1534ce8e100f488dc4f90e8dbc656a8d8500ee8d7e17158d50220f8d3ec7b28d324eec8d27fdf38d251d198d2310148d181b478d0d96348d0c5e4b8d06c0ea8cbf682a8cababf58c8cb3948c8478018c7e61618c50c6728c4d14e18c459b858c3cd7658c38faa48c351d678c339dfd8c2c90108bf123998bd1c7a28bc0ed918bbd515a8baf93348b92b93f8b7f76988b6f4ea38b61cc398b4c175f8b0b9d198ae904ec8ab9d66d8a9a18e28a782d4c8a76b5698a68fb878a3b60988a20eeb189fdbe6889d48e9a89d1b03e899ceb2b89883cf18969aa9389441623892a7287890ce62988fd2e2288edadfe
  | 6, 27 => 0x91cfd76191cd037f91cb20b791c4695a91bde35091b52c27919f92b5919ad42a9191d6eb9191178c918f7381918b79f19186e1b9917d56e6917d255f917d16399172370c915446ed914fd19a9130b64c9122667691225c209100c90590f630b690e3777b90dd504e90c6411790c512e090aa02729096935d9093ee04909304c09076b20f9070db0e906280309025f7a99023b1309022a4c9901b544790177f6f901575bf9010b6ba8ffb421a8fe9e7bd8fde160a8fdcac138fd40b788fcb92e48fad12ff8fa87d768f8803a08f3a898b8f3a82f38f0f17f58f04c5028f028b4c8ef130ef8ed1f2268ec6fa868eb5a0298ea467df8ea0b1208e96c0e38e7491d9
  | 6, 28 => 0x957ee0a1955b6de19553dd50954c8cce954b9f7894f2e2e794e758b694e34d5a94d890de94d0ee4594cf060b9499093e9491ee519479c4e8946a1b4794604c3294493f51941ee1eb941aa68f940b91ed93fb6a3193e2695993d2bbd793d19b2893ce09a893b2085193b0ee0093a8602a93a73cc59379e3869373dbfb93679564935a64c593597e919339a36f9337c1fa93222604930f731b92fa8c9092dba6f192d1273f92cde78092bf684c92adb9a792a7c532929c5f4a928fbc50928aab739281bf2192645f0e925ba5d7925ae5bb9250d8c0924daa3d924b0e3492485c909243f6fa923858919230da8f921f80329210a7f49209533e91f62c1391e97152
  | 6, 29 => 0x9b00ddc79adf2fac9ad7fdd79ac5675c9a4eda889a4d47119a3e232f9a3becb49a3b12ed9a02564199f3937199d399f399a1041e9999b50899815810997eb680996e2706995b6fcf994aa59699394b399935f85d991a2328990c615598da20c598ca0cb698c532f298b39d3198afd91198a98f7998a4e638989e7eb4987754ad9854e2cc984bc6ab98262324982578219803533a97f73cbf97b3c870979aac6a9776b748976950a697692d34973737a1971b7d61970ccded9709678b96b4afa196abab5c96aa9ee396a0ca2d9685af1d9673218f963b0748963660d1963447c595fc2a2f95e1e5d295ae1d0195a71ac1959c931f9599ebf89595c064958b36a6
  | 6, 30 => 0xa0c64155a0c00b37a0973221a08e1280a076a9bfa04dfaeca048cf68a046b7b4a02d2e1ea022b60aa01fdf86a00937389ff97eb89ff26b249fcaea4a9f9f38c89f8c3ed99f797d319f61a8ca9f5a91189f5476129ef9d3a49ee70fa59e7de89b9e5b66339e3a46d59e1cfa8f9e119aae9df4cf5b9dee7d889de48b7b9de30f219db6ff6f9da7960b9d614c9b9d5803929d542a639d3091b99cf495869ceb4dcc9c764aa59c6ae93f9c419d819c25da099bf6f48f9bd42f549bcc267e9bb58a959bb4d83c9bb2b4429baf3fb49ba1cf6a9b950c0f9b9403c49b8726409b83f6a99b83b1b29b8012fd9b76bc109b70914b9b2825a99b0c3c239b04e7039b038bd9
  | 6, 31 => 0xa7c0affca7b7b271a7b3292aa7b2b2cda78ee4bea74266c5a726942ea724fb4da71904e9a6e407a1a6bd2373a6a2efcea69b4b69a69a4b19a6919571a6872764a5e2e6eba5df51eda5dbc06da5d61b4ba5cdf790a5a1cebaa593394ca58b8886a5797ee4a573323fa56dbc47a542467ea526a23da51c9ea7a51bafb9a496bbefa4943c8aa46842a7a43e9da3a425a2e3a41d4f22a3f876e6a3ec7154a3c9ec13a39b7ce4a367dc5aa350ef73a34da8b5a321d323a3176e09a30e9e07a2afdee1a2a6609ba266e0f4a258f19fa232c1c3a21f72f6a21ba774a1f06101a1b49ea2a15fa5f6a151b45ba14c18cfa10b1b27a1059daba102bb4ea0dd3c66a0cf956a
  | 6, 32 => 0xad67c1d6ad1d5fc0ad0d1855acf79ed2ac88a4d1ac83b1dcac7172b6ac4ce790ac3a71beac014a36abea683cabdca8cbabcf7badabc43c6aab9bb8c1ab5938f8ab58ad04ab4e769fab41d585ab283e01ab07f9e6aaf09f0daacd86cbaab7463eaaad0435aa8d8264aa8a1915aa8483f1aa7c0b73aa69dd0aaa445c05aa1c0d95aa06e166a9fff9b7a9ecadc1a9d50262a9c6aeeda9bc9208a9ad2d7da986dd8fa97445e5a972de9fa962eb88a912d827a9108defa8db3933a8da4b90a8d3ce67a8d2894da8cd4cbfa8b855a8a8b50d6da8aad732a8a6fb4ba89a13eca8727418a83b4733a836089ba82ef62ba82b803ca80d4836a7f84cc5a7f0db58a7c500ef
  | 6, 33 => 0xb36b9690b35a8f73b2f85816b2db63bbb2c7a6edb2b1de66b2a54b85b2828096b280734bb277bf8db2056ceeb1d84fe2b1952f15b18db02fb178269cb16ba556b15f6a55b11f1b02b10fe50fb1009523b0fbd451b0ee6b8bb0d5e014b0c34451b09cb72db096edd5b095718fb066c23fb0659774b05fb39eb014c865afcf8075afc4ac7cafc0bdc6afbb20acafb98465afb54cd0afa775e7afa604d2afa3f273af6a0ba6af62f5c6af5fea50af5dab68af4377c3af321d66af1fe7aaaef3e41caed2d02caebc2b5aae94b186ae6dc639ae53ef3bae51b7d9ae368281ae26139fae2366cfadffad69ade83529addb060aadbf038cadabb50eada11da5ad7e729e
  | 6, 34 => 0xb975d9d4b9733042b9731ea9b96fd314b961d5e5b8e470deb8ddec2eb8d61126b8d0b775b8c431c6b8bce144b86ec807b860bf69b813d797b7fe2bf0b7f6baefb783ae10b76c65d9b76a69ddb76588a6b7624c2fb7499c50b7261a46b710b62fb6ff2500b6f53a3bb6ea37fcb6e9a900b6e4f15bb6a3e79fb6a11828b67f335eb660a07db655d6a8b63e3bf6b63414ccb6181962b5faffe9b5fa0f17b5d4b384b5cf76cbb5b5f024b5a15a81b5973638b56e4836b5597706b52859cfb4fccbcdb4f7362fb4f0c995b492b096b480edc0b44b3aa3b447f6ffb447be91b437223bb4196f14b40814b7b3fef930b3fcfd5fb3bf7989b3b3557db3835d26b36f9c8b
  | 6, 35 => 0xbe4e9922be4b8545be4943f8be2048c7be015700bde63789bdcc9f60bdcba304bdc82e19bda01502bd9a5003bd0ff28abceef260bcdb0199bcc4d868bcb645d6bc8e0440bc7cb5cbbc7ca9e3bc78e1afbc713771bc45387bbc436a2ebc33de1ebc2aab60bbe7a923bbced012bbc0772cbb887df1bb78794ebb6cb77fbb6520ccbb5adf1dbb49fb73bb3ccc06bb2ae187bb024887baecdb52badb80f5bad9a51cbad3905dbad30a1bbac6905bbac4576abab5e309ba700d75ba46c51dba2eba83ba2e0454ba276a01ba2312fbba154586b9ebfdb1b9ebd4adb9d24349b9c7af9bb9c09d30b9b49330b9afd168b9a6b547b9968945b9812d71b97e0f85b97a764b
  | 6, 36 => 0xc2f55823c2f4aca5c2d2d611c2d21151c2bfa86dc2aa6df2c29ca9f3c28f46e6c281578ac27b511cc275af14c26963e0c263b8e4c23cf4a8c233ca6fc21996cac2083c6dc1d545dac1d0a0cdc1cc753fc1c6aa9ec1bf4670c1bbdc6bc1a8e988c19aa5cec16bb705c16b656ac156a5a6c1070e10c102b7f9c0e8521bc0cddd6ac07f6a4bc066b4a7c03e1cffc012d89abffb9d63bfd688c9bf98b147bf750e20bf6b3dd6bf64338cbf51e56abf413fccbf36c286bef77ab6bef1a836beed521fbedf19eabed8a26ebed05ebfbecfa15abecf179bbeb7d13bbeb385e3be98f3a0be7595d4be74d1fabe665036be6003fdbe5dad1fbe576b4cbe5107c9be4f8422
  | 6, 37 => 0xc8e6da34c8d59dd2c8d35419c8be71d0c8bd4504c857bd95c852cd3ec8511717c850874bc84b10bfc83fbcbac82c2f93c80c901ec7f89a99c7a8a44dc768cb5cc753fa5fc74b54f2c7466954c73a4089c7342820c728e62cc71ec00ec71bbd82c6fe0feac6e3dc45c6d281e8c6b61cd3c6b58819c6a355a6c67ea0e2c65cf3cdc63a4ff2c5c844b6c5a24943c5933e73c580917fc57cfa2bc5595988c53f25e3c53e9485c52dcb86c5179e92c50e6bb0c50e46c3c499c545c48d8b60c4897f23c4808260c43a4e4dc417d6cec4008d97c4003a4cc3e606a7c3d4e4c9c3d4ac4ac3be4f62c3acbcdac3a4deb1c3a23958c39ed30cc393453cc38cbe16c34ca881
  | 6, 38 => 0xcec2b072ceb87d08ce9f8982ce989277ce8555ddce850764ce7d3e72ce49784fce1f97e0ce1d70fdcdf50f7ccdf4d867cd80acdfcd600ed6cd584618cd50e3eecd4c9b1ccd33dc4ecd242b7bcd23dc38cd04505fccfda3aaccdd1e9accd5f35cccc78c6ccc832c9dcc7ec2d7cc7d14fdcc6b46b7cc372836cc286e7ccc274cf7cc262de7cbf24d8ecbca2610cbb97ae9cbab8613cba260b5cb76fc31cb76d2b3cb446d42cb3461bfcb1eb467cb1aa7e8cad7f7c3cad3d7aacac213c4cabdc41eca805c24ca724c08ca65ed25ca2d77e9ca21c25cca134444ca01e9e7c9a42ffbc97375c8c96667d4c9533b61c9498dfac94157b6c92a959fc91e774cc908b709
  | 6, 39 => 0xd40c70d9d4000b47d3f85e69d3ea5cb6d3ce568bd3cdd285d3b39ee0d3a24483d384820ad3806238d35ddeeed3461684d331015ed32be2dfd32b7522d31a8882d3080b26d2ea5ff5d2c5a08ed2b5907fd2a75d87d28d29e2d28743fad27bcf85d2764d4dd2672115d25a1b65d22f2aa9d22f0f04d22e8d63d2217684d220f27ed21e32edd2103efed206bed9d1fc39c6d1f5647cd1ecb60cd1ec1174d1cd36f1d19a9facd184089bd14c2529d12c9684d1203439d1109463d104ce51d1031aafd1026483d1024eedd0f39c4ed0784eb0d071de20d002594acfed79d9cfd13db3cfb70a0ecf719eaccf6cfe0dcf4fe8d5cf1a5b43cf0ace5fcf06cd57cec3db3d
  | 6, 40 => 0xd9cab8f1d9b9180ed9a7bdb1d98f109ad96cd9c1d968687ad9590bb7d958bed9d91daa97d8f9f269d8dc0cf0d8a1bf30d891550bd887ca38d8817d93d86d1c1ad85951fcd844979cd82ae9fbd818a8f8d803c9bdd7f28967d7f20644d7f174e6d7e8c1d0d7ca7ef3d7a8dff9d79d4208d76385b6d74e8f35d73362c1d72b9a76d71572a2d7063986d704f534d6f4df29d6f233fad6c129ced6bbeb17d6ac7c64d6a9c838d6a57379d68a8424d68187d7d66bc8f1d5fd91d5d5f1b1f2d5cb0056d592d5bdd57c7846d55b7c5ed52de4f5d50c7d2ed4dd58c8d4beb20fd4b5edc8d48f16dfd48167f6d47a746cd474e88dd44aadc3d44682d9d43a117ad419667b
  | 6, 41 => 0xe0338800e02e9a7ee02a458ae0012ed3dfcfc096dfb58cf1dfb3bea4dfa43294df984150df5a4053df429e0ddf41650fdf337580dee771c9dedb4edddecb1dfddec3709ade9b35fdde724b62de66f858de650322de421236de3b75c3de1e2226dde6ab5cdddea5ecdd9e58cadd617b6edd4747c9dd35ed6cdd24e7a6dd1e0fa6dcd4a2bddccb1691dcbb78d1dcab91a3dc829139dc7136dcdc57105cdc444255dc39a837dbf43817dbe219bbdbdd0898dbc3e589dbc358c1db9a4eeedb994275db9018d5db7670e9db6b439edb5cbef0db4eb082db1b73dfdad195badaa6bae5da9f1053da9d3012da8f85f2da6f8831da48923eda224ee1d9f29893d9f00b22
  | 6, 42 => 0xe540dfade52f9ae6e51bd1b0e5137591e507ab76e4f9c1a8e4ee0802e4ecff9ee4ca511fe4b90348e4815f35e479f0aae4738e7ae469504ae463e96fe44f9b41e4420bfce3cc8569e3c4527ce3c2f0b2e3be3b3be3ad3381e3a3bce3e36dfef2e368c1c0e329e9f6e32763dbe30905bde2ddcbc9e2cf663ce2c39824e2ad50a0e29495b8e2785c45e271450be271411ae261fcace25e28a0e25da695e2537c0ce25311a7e24cce43e23956eae22e32fee202c936e1fc54ece190a042e17ca09de170a577e156680fe151129be12eb7c1e12ada0de114841ce10329bfe0e79b51e0ba0062e0b4aa5ae0ae50a6e0a3f92fe085f5a2e071d88be06fe6dde0586585
  | 6, 43 => 0xea964fd2ea93aa79ea84f575ea746120ea623ca5ea500066ea003b16e9feedf3e9f1c5a3e9e02beee9c44732e9baf31de9ac7055e9a5e9c5e96b603ee95ca899e94dcb79e94c874ae90392e9e8f76b78e8e2fed8e8dd7522e8b55c9ee8aee8fbe8a532d3e8837a3be879aeaae865353ee861f50ae839a73ce81656ede7f9d399e7c596e3e7a0fbeae79fa743e79e3ee7e771acb6e7564587e7425405e728a23ce6cf14a0e6c332b8e6969534e679e1e4e66b4c75e65b5c67e64cb55ae641b745e63ff3d8e63c4bf0e6348d33e6233f26e5f15ee0e5e9dcd1e5e6d50be5da9ff9e5bb02fee5a13e82e5953ce9e5798e34e574521de55b28e8e55b1352e540f543
  | 6, 44 => 0xeefb59eaeef8b491eef5f477eeec4359eec746bdee9f1adeee5f7248ee1e758dee0190e3ede7f070edd30cbeedc4af13edc12cdfedb2713feda6f93aed959edded9216d2ed5bdda7ed4066d2ed2bc113ed2710b8ed1a66b6ece08e9decd42ec5ecce13b1ecbe1cbcecb9a712ecb00bb1ecad9808ecaa7892ec8fddf3ec84af94ec5c8e22ec56524aec4acaa9ec4a394bec3b1069ec3005a6ec2ec646ec234358ec1f3ca7ec090fb3ec014b59ebf7b556ebd27d1aebcdfef6ebcb2c98ebb96c76eb919360eb8c2726eb8b3666eb803903eb72fefdeb71f381eb6e3707eb609924eb540362eb4f8e0feb42a905eb3e33b2eb345df4eb1f57caeaa6d617eaa6bd03
  | 6, 45 => 0xf3341342f332952df3261c64f319df9df3088540f30302c3f2def737f2de70d7f2ce1ae3f2c03d4bf2b34698f299d130f288322bf259dff3f259d6baf23caf36f231540cf20c0352f20acc41f205c60af1fee6adf1ed92e8f1ccad8cf1c279def1bd0d8ff1b384e5f1a22a88f1906fa4f1890e82f18808eaf17eca20f1793c5df14a9113f12d6722f11c4b2bf113337df1130d67f104f168f0b9b2b7f0afd4c1f0a76495f095a11cf0950fbef08446bff06e19cbf059e8f8f0331ef4f032c8d7f0216e7af007f65af004eb9feffd3db4effbfaffeff69d78eff0407eefef4268efe94cedefd6fd99efd0f007efb90d7aefb49827ef80ea6eef6e5932ef00b6d5
  | 6, 46 => 0xf86c3985f8265a24f804dedaf7f51099f7f48bd0f7e33173f7c18625f7b63b50f795f823f7815b18f77ee9b5f7711a53f768b2dff7570b67f7547f7df72e65a5f6faa4d5f6ef1eaef6cc9ab6f6b66afaf6a81424f6a13a9df69e9975f683d2a7f65b8d9bf65891acf6569d44f642e26cf6188efdf6050223f600d861f5f21234f5eaf40ef59ff830f5836e27f57ee119f5783d95f5767885f55ed5b2f53d8b67f50fea1df4fd1371f4ee1cc4f4e43a9bf4c72bf4f4c6081ff4c59815f4c285dcf4b734dcf4b08deaf471771cf460b242f3d18cc9f3c14eaff3be8eddf3b5a580f3b49907f3a5d57ef397ec04f36ce0c3f35c14a9f355baccf3478a81f3375a94
  | 6, 47 => 0xfe7e0cf9fe7d36c9fe4eff39fe1d0b97fe170f5bfdfa8f04fdf0402efdd4cf9cfdc3ecf8fdb56cfefda5bf89fda2ed5afd9b3959fd89defcfd86809efd7c96f5fd3bc33dfd218f98fd10353bfd036571fcf79ea9fce718a6fcca0c88fc84b646fc7211a6fc6a46dffc6186b5fc5b15d9fc39995ffc0c5c98fc01a981fbf8a86dfbf81eaefbe1d87efbbfe804fbbc2b9efbaad590fba54207fb76d8edfb62c847fb591646fb54b3f4fb354d6cfb27ac3efaedff97fac35716fab4a6aefaa6640efa789933fa488bddfa373180fa22727ffa111822f9e8783ff97e5facf942d82af936eb22f92cc245f90420b1f90379a9f8d4b08ff8c743faf88edcd3f87cd1a4
  | 6, 48 => 0xffff520effcdf494ffbd6cdaffaec873ff9dbde6ff95ce55ff9177f1ff8d2259ff861ce4ff793b59ff6b3fa6ff619457ff59d8fdff5643b4ff3ea369ff34c77dff341994ff24d1c4ff1c5b1cff0b00bfff089e57fee92b93fead95f5fea998f5fea8c4cbfe9d5738fe8be800fe854785
  | 7, 0 => 0x1bd8c2d11b3fc8261afb6b131af51e6e19d0e52b198658c9183709d617a9b9cb176dd3851760dd5a16ad550e1641f766153da8bc14c0c9a414872d8c145f2cc213d1ffbe13c0a5611376847512c3ee3b128b312f1249c6e811927a611156e99b10ea4d490fe011240fa80a5c0f1467160ed4e76f0e7be9980e50dca60cea776a0c21f22c0ba228d00b063f8a0b0410e40aa9465e0a5f36790893e08408922b2d079c5f810728131f0713c31a06f5567006a9707f066ea6de064e77b9059b929704e4426f04c1c6d7046f0bf603de45710322b61c02faf5b502f294c302c8ced002709e6e0231b28e0211824901babd4d01b36ccb00c30f670087c73d00804d26
  | 7, 1 => 0x3c7becc63c701abe3c111c863c031f573baaec023afeb71c3aa4f8913aa3c6ac3a2dca3e39f23b4437b848e4379e153f36a95e293639c19a362910ed34b409c8347e308a3368b7d33312632532abd2bd3270de8f3262073832453be531e2157731d366d83135faf8300f6a4c2f542f782f28a1762f0d06222e91394b2dd1c49a2d73b74a2c0434fa2bff91442b5888332b4844bd2b16e8f72a0579872932dee3288ab1cb286f41022823286127e3a8ba27486ede26f831bc2694e4512659db28246f6b23246780ac236d2b7b235f847f232004d82249aae021c2b7f921a2a1cf20fda0a31e24fb241dfa6d7e1d3ac5341cdefded1c3177671c0f70781bda94ab
  | 7, 2 => 0x5a81f5595a4d75225a4275b25a0805005996289b5970e6a658abad4b584fd6aa582cb4a057e3e8db57227ddb56d895a956438df555bbd1f4551d2ee9551d18f7550dcfe654cfd6d55496da985496adee532044f953083dc552442b2e4f577b814e90445f4e181c254dbffdd94d4db3334ca333594c28cb2a4ba99e664b26645649ca2f9e4973cb5a4943982c483fbe5d47cf14f8479e5ac54675f5bc463ad9dc462234f1460f4bda4581186144a985df446534ef44608fe243f7124542e8a93f42c499aa42b854e842761fdd4241a02e4219104540c7ba3f400fa5843f689c733f5ab9a13f1df3553ed527903e5066413d7dfc4c3d7cca673cfb43bc3ceab78b
  | 7, 3 => 0x72c2b7ec727d77ed725ca45471ec330e7185e108704adfe87036e84f6fbbb0286f149ea96edab9be6eca933f6ec086196ebff4bb6eb4ab5c6eaf2bbc6e98fec86e2182756e1b257b6e01e2966de3f2776ddf7d246dc599e96d263ee76d23998e6d05db7a6cf22bba6ca2f0206c5436476c3712706c329d1d6b6d9b446b56a6106b454bb36adaf0ae6abf77966a06ef5d692e10a7685077d167d0e458676f7f17663d229665d3afb5659c91b36560625b6553873964ee17b564ad2e2f63cc237f63a6a73263a4733162ed09bc62457c0660769a7160490beb5fd736de5f12804e5e74fc5b5e165a3e5db7552b5d6f512d5d65a0475c49ea615c4907235ad9765e
  | 7, 4 => 0x8ffb421a8f4bdbac8dfb50e08d251d198cef5f288c44f85a8c339dfd8bf2a1508baf93348a68fb878a42b5d38a3b60988936babe88d2dd7287e8588e87d74cd18767e874873043c086d8d5ca86b568b9869f6fdc8672ae14863cd9078603f16f85f2971285cf36aa856379f18544b8f784f7d11f84d010b8841e90488399aa59838c081b826c9fde82092a6e81ac4a3181a621fa8175d60680b3046080acfaac804ac929802b286e801eba697fb17ead7ef2112c7e049ea67cd87af27cb261947c1bec2b7b3bc76c7b2b9aeb7aa7035f7a374195791a63dc78d1490b78135d3c77cdffa477779b6075a9ceb27594339674fac081744373fa73a3229273259031
  | 7, 5 => 0xad08d041ab525bfcab07f9e6aaad0c3caa817e3aa912d827a82ef62ba806a7bba7c72814a72ff670a6bd2373a6a2efcea6919571a5e2e6eba5797ee4a3f876e6a3c9ec13a3b891b6a2103d09a1a05f13a1862129a13b8999a1388df3a1296037a0c687f2a04dfaec9f9f38c89f1b11719eb9b91a9e3895129dbf802e9ceb4dcc9c14f6c19bbef4ca9b17ebb99adf2fac9a0bd27b997e9dea996aad2399324fa5992e50c8987754ad976950a6970843d39661eed3965447d7963f7cf2963660d195d4b45e9599bee09553dd509553c75a954c8cce94777ece93a6e75392c0bb25928aab7392645f0e9224df6791f62c1391cd037f9191d6eb91225c2090494c0c
  | 7, 6 => 0xc874e255c7af0354c6d401cbc635aae5c53e9485c5109df3c5095a34c4a0223fc3e65e6cc391b47ec2f34238c24c3ed9c2251f88c220b0d7c1ead472c1d0a0cdc1bf4670c1975700c1896d32c0df46cbc0aa4293c053fe06bfb70f65bf98b147bf95a6f1bf4c1bcdbef1a836beed521fbde63789bdae4142bc5f6c20bc436a2ebc33de1ebb2ae187ba2e0454ba154586b9d24349b9b49330b8d9af2eb8d0b775b86ccb8db7ee5f6eb52035ecb4d44326b3d306b0b33e5d05b2fba125b2d3e0beb14e5d99b1452999b12f08fdb0c76fdfb017b92faff00714afd47cfcafbb20acaf70b01eaf45221caeadde77adf37a74add0b0a7adc9bb53ad92100dad529066
  | 7, 7 => 0xeb33ae96eb20c6baeb082094eafb2af2eadbf83ce9d907e1e847c2ffe7d6134fe618545ae5da9ff9e2a34922e25e28a0e23af241e1a3ef14e114841ce0ba0062e096023fdfe6ef12df4f67d6df48f99fdf0d205bde3a0f0bde1e2226dd52d087dd1e0fa6dcae0ac0dc6253a6dbfaeb30db712f9fdaffdec5daa6184bda886272d90bc9ecd8f9f269d891550bd887ca38d75302a0d71382f9d70f8264d70844bdd6daea31d632c631d437aebfd3e3ceb0d37d4eead3461684d33cc59fd1cdf8fbd1cd36f1d154f7b2d0c2cf46d071de20d00b532ecfe2c6eccf75fef0cf6ea2c1cda308cecc832c9dcb6151a6ca81c85bca21c25cc978fa51c8be71d0c87aabad
  | 7, 8 => 0xfffa4457ff793b59ff67e0fcff53ef57ff3c613eff2f633bff286155ff1c5b1cfef18b70fea998f5fea4568cfe24254afd51f139fc39995ffc01a981fbbfe804fb295814fab4a6aefa86fca3fa5cabccf8e75a6af8ca36a9f64c3086f4397aebf3a1be04f3763002f365db08f2afbcc5f259d6baf150752ef0ed9ce9f0bb180bf0447a19effbfaffeff69d78ef660529eeae1299ee700a6bee132a2eede69525edb8bde4ed450fd2ece08e9dec090fb3ebfc2520ebfa7e6aebea078febabc705eb919360eb83014deb803903
  | 8, 0 => 0xf150752eede695259661eed382092a6e6e21827544608fe22932dee32659db280893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6809240600504c8008c000000190621010000020485201000000000000200000c1214804000010a20900800003200620300000000042020034085204c0000000000508080000404c8203000000710a4020032101214c00004298240980000000008510100000428144020000000000008000000000001800002140220100000841824060021508304c000042a026418000000320022030010a6410260000000c830480c00001a040901800003200e20300000429024020032012214c000042990011805048532002400
  | 1 => 0x42902400000010830480000000006488000000000c4104000004000c400000000603880800000820710100000000c8103000006290a40000000c5028800000000c01100000002140e200000004098840400000000384100000182209010000000002100000000000000a00000512008080000000408820000030406200000000100c40000000c1008800000010a6410000000000000000000000012208000000001840400429a04098000000304c8203000006010a40200000c802880c00000000000200000204c8203
  | 2 => 0x14206000008532480000001a24010000000310c120200000428824040000085008800000000001081800002000e2020000062804400000000000001c00001a00110100000000c5103000006401440000000c9320808000000000003000000080e20000000090824040000080018808000000c05101000001040a2020000040900404000009003880000001820510000000000c1103000000000c206000000000841000000040310100000304c8202000000101440400000410088080000004051000000014480200
  | 3 => 0x2800440400000123048080000202621010000000006104000004081c4040000000028410000018801101000002000e200000006401440400000c4028808000019001100000002140a200000004080c40400000c1204800000008240901000000000e103000006281440400000c510480800001a0209010000000081103000006810a4000000081200800000018203101000003040a202000002098240400000850388080000014071010000034485200000000010a20000000c93048000000024429000000000049101
  | 4 => 0x6810a40400000d120080800000004088380000304c420200000821824040000090104808006a90a641800000032002202000006280440400000c9018800000000407101000001440a2020000008814404000005103880800002126090000000048c1200000006800440000000c8214800000010a0110100000404c8200000008298240400000c1008808000000c0510000000414c12000000042982400000005002880000001a2051000000020485200000000501c40000000c90088000000210629018000034006202
  | 5 => 0x4801c4040000085304808000010a629000000034081200000004281440400000c530480000001222090100000000c1100000006090240400000110388080000182601010000030485200000000000420e0000081028808000002005100000000000a107000008010a40000000513008080000182649000000000085103000002099040400000060388000000120011010000034441202000006400c40000000c002880800000000508100000304c5200000006481440000000c5038808000018207101000003100e202
  | 6 => 0x18a204000000020040800000002088000000000411020000000180204000000000840800000000708000000000851020000000014200000000001840000000000708100000000c1102000000000c20400000c9038808000010a2090000000000c81000000000100200000008021480000001904090000000310c8203000006210040400214c5320c0000001a00510100000404852000000000092206000000020440800000000308380000000c81020010a60990600000000031040800001020110100000420c1202
  | 7 => 0x6480440400000c0018800000018a60901000000400a202000004800440000000c9304808000019207100000002040e200000002081c4000000081028800000008205100000003140e2000000060990400000010432480800001020310000000214c0200000006081c4000000081008800000008201100000000400e2000000068014400000010930480800000000288000000000c5100000000801c40400000c1300800000018220900000000440e2000000082990400000000032440800000004088000000324c8200
  | 8 => 0x18020000000c901880800001920510100000104c9202000006498840400000c121480800001800510000000314c8200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x482428100983024040080c220b0803c040e06830140b0082814090401c0c050200c0401
  | 4, 1 => 0xd82812180180410020d858100b06068061901858181809814020c0785c2c0f0a8280603
  | 4, 2 => 0xb88c06230b05820221085c40170980c121f0185c3c100604020010e808180a01040201c
  | 4, 3 => 0x4054040c0088428180804c4c1306030141e0480814130b0242a2508090021705028120c
  | 4, 4 => 0x130084c2610
  | 5, 0 => 0x1b09820351a0405228198c82e2d190402031180bc5e2e080845a0b160ac5429058205027
  | 5, 1 => 0xd908904723114884313108822f17100782d1f86c5e2d1f04c641b1e8f0763a1c85c7037
  | 5, 2 => 0x814420501c1184c3c01940364f0d8e09c1526918983c080402e3c0d920204b2506c8249
  | 5, 3 => 0x2f150ae0f230b4ba5c2a96ca85a248102e592c06cae1b2b154a84a2313090102984ca43f
  | 5, 4 => 0x2086c36170a8a49221180bc3634298bc784106840ca393085cc80d31988c2523006cbe28
  | 5, 5 => 0x34084c26805860a0150d9b4826c358a45034149a8d268140a45e6717968200d24090cc49
  | 5, 6 => 0x3d1e41a78141dca0411f194ec5a3a978be260a95836173a1cce42f389c02e212e084de6e
  | 5, 7 => 0x3f00c360d3e05c5c7a0d9e870473e838f8210706c52380a85c641b1a010527b1906c2010
  | 5, 8 => 0x821508830da088c7a409185a05320e086511c1b0202d0d841001306874421b141b4fe2f
  | 5, 9 => 0x4421c426c17840420d428d01a8617840a47c30858b2510984c200e150308c651c83c5e1b
  | 5, 10 => 0x328402a8c131c1188b080c8701545034b426179641a2109994180f4492436870b8b0ac0e
  | 5, 11 => 0x4122468911f14d201b1e1c11e172606c52610821d161b269304c102f0c91c2d469ac542a
  | 5, 12 => 0x231682e1b360b4641b0824036510d875242e1c9f8fa102d25086930800cd6103b06d2432
  | 5, 13 => 0x2c840784f4a8b48e241c0411447230bcf47e2f1082e74150bc2087179e8d8101b0404c76
  | 5, 14 => 0x2c9a820510d8b4202d169e82a2f150c81a9b070d13490162644c984b86c524916a583604
  | 5, 15 => 0xb840169d2b0405a751486c702826040ec2f0d85c361b0e8405e2d08241383c17840360e
  | 5, 16 => 0x3e9d84c1b141005e1b0e8351405501d83668168bc589f160348c2f2d0993c471086ce860
  | 5, 17 => 0x2410c5a510aa7028641305c9a4c36288365648084361717828367a508c8c2830b85c3634
  | 5, 18 => 0xb995486c49040166c179f042102486c20100b8541a100d98540a33c96442032410d0e1b
  | 5, 19 => 0x3c840ac32149c010690829878670803cd02c08034200e0d8bc16080da941c26079185a08
  | 5, 20 => 0x219472a323231201b178d0e047062a04c1b2b1c14e103a16c4c49248a0e05f3d1349802
  | 5, 21 => 0x401441a8c2d0bcf40d340e13e563a1c07ca9269d4204c168b4c2663d05d366d448b4363a
  | 5, 22 => 0x438985e7e0d9a42e68338bc1c6a1e130ec65130f09e033b0387c2d072a820742d0405648
  | 5, 23 => 0x3785d566e2e8401a3c080b42a7030840f4871e0508c211e24842101d2a01e651c85c369f
  | 5, 24 => 0xa8a0f44357030421508218ac871c0b4501b0dab43087490353e4b560347835240f0720d
  | 5, 25 => 0x2d0c8d030309b452950805c88870d9685e1b1486cac0e0d8745e2d080a0a03e22abc8646
  | 5, 26 => 0x178380a320d8bd4e740da285283120bc1c260b90464265806c780e169e4703805a553c7c
  | 5, 27 => 0x489f09a6c01930504d070b50250081313e1b2412c2a1b30ac8367535ac4206a1f874200e
  | 5, 28 => 0x80985e17080fd001b329943604218850e380685c200d208310a10130bd6668179f4ec21
  | 5, 29 => 0x150b45a2d2b2d4425010a0042170dad0429c2e8a0a45d0805c5e101c140201006208362d
  | 5, 30 => 0x288b4361723840702f0b82c102d108546a260d8547e292c9688e59108b4643243a816c0e
  | 5, 31 => 0x15948500d190c820750d838547c3a0a0201b4484504472a040e89110850203c4e040f88a
  | 5, 32 => 0x1406c36340621c702f0daa8a234461b036170a90078293f06d206b1905c4250188b4d843
  | 5, 33 => 0x2316820103d0fc408204811202a179aca2211506c701b1b8fc36760a8a4361542a14ec2f
  | 5, 34 => 0x823c2610110a45a1b168387010060bd6c0b41898ac2f0e834205a262dc36214385cd626
  | 5, 35 => 0x1e0a07e384e0bd063f179d8522d1c16848280804058290b89874381e06cca391c1042a1b
  | 5, 36 => 0x17968422f3e834b21d2f940f8b8329a4d0503384124260c084a4904397d36704321cb446
  | 5, 37 => 0xd840b46c1485c9050550c8ac1b140405e612aa010e5a41a9ce08e160405e3832a1cb41d
  | 5, 38 => 0xa86c962d16959241b3d0a08c5f0aac0f410201688652109a09a9815935364c178344290
  | 5, 39 => 0xbae452291686c920c0d8bc42210a84106210b86d2a2d409502e2116a6cca1b2b0bd2c2c
  | 5, 40 => 0x33a49069e0d8a42a104fa1c4c052306d184323834f82d10884be21360405a131e1b0365d
  | 5, 41 => 0x4f838649f3805c68a31f0f85a2d38118647c098a4205a13038781d060305e5f241a42083
  | 5, 42 => 0x178b5201b108b57624238a05eba38010642935a0caaba49040943208030fe70191d0ea49
  | 5, 43 => 0x16904200e081e8fc5a080a442655503820170b904f42f081d82a872d06c7e0e150c852b8
  | 5, 44 => 0x30204e02f5f0b51e9c080f070505e93d24153d03cd0791e06c20285e14020b5518a12449
  | 5, 45 => 0x460bc2a212c8985e170d9e81a560d964ec550a9190e213d0a4b2880686c42421321cf838
  | 5, 46 => 0xb85d701b5fa3c182a140a42a3c1f03482293685452561f8a4362d0b9b4267a1b8a0702d
  | 5, 47 => 0x148b4641b3123cb44c2006c5e0d28041821b3a0418010081d10e565ba010c343a8387c6c
  | 5, 48 => 0x806d1e6b3a0bc70902485cf47917838aa0d158a56a0b0da80ac261c2ad3e101a0a41a70
  | 5, 49 => 0x3286d2a4c490e05aae080a4162104178520c479e8f821148f0aa102886cca172290c84c2
  | 5, 50 => 0x4786cf838291588680069781e21242401a140c0303610080c8d8680a12090102386c364d
  | 5, 51 => 0xb958621b108fcd813620e068c3008385e0d1a0b420a719840ea1d2886c201043840ca15
  | 5, 52 => 0x2d0a0503417a411e4b0b9a90e87178a45a1b071a01a9b632d45e0f071182e41108358a54
  | 5, 53 => 0x2b0bcaa2d17ad0363f36120203e2f0201c34639d85e50168bcb21b10914842130a4160a9
  | 5, 54 => 0x3d0b88cb82fad8c06c0c06c360d599e8f4103627940c81c06d2a70178f1246c2615d5c46
  | 5, 55 => 0x169445e4910905381b4805c867a4f0bcec1b0d8e5002f07038c83c0186c207f1c0f0102f
  | 5, 56 => 0x468b448381c02c200e0829c92c8288b4ac43399c50e283a9c07028071599246080bc6028
  | 5, 57 => 0x131b02e32168c8362a14190fa952c0f12489080f0b4211f8997226081f136284d8bcac2d
  | 5, 58 => 0xdb058aa00825d240334144acaa0d85c5e562a824c01526931142f481d13e212e8bc5481
  | 5, 59 => 0x158402051650bc7e10412e050a52d0384e51029fc903a5f99472790d9f0684816835365a
  | 5, 60 => 0x29044226349e8d05a08010366c17934f41b438bc424c0b8746a6b0db2cec6d3f00c1a17
  | 5, 61 => 0x2386cc43e52854368c53854702f14994a208070402ecd01990ec2d5f14c9e06168b45ecc
  | 5, 62 => 0xd9445e8f149f07c64670c8d04a600502a564a86c5a381627d1e50140fc645f1c0545a1b
  | 5, 63 => 0x262a9c036834e10ca22b2c86c3675
  | 6, 0 => 0x318545ad017b4588920686ce8cf239196c2128b414a2157084368a1403820cf10ae0507c
  | 6, 1 => 0x6b3542a1b6a0ed8a3c08158c63f06854361b070342ad45c06da6d24b8bd8830681d01a95
  | 6, 2 => 0x6b838c646181c02028108bc9021229e4868f0d8fc36d73986c50b23888506d73e2e03628
  | 6, 3 => 0x686c981b6d8f0ac5a4a9ed060d14369b27c181e81a0e58310601b28b55b034081a01c90
  | 6, 4 => 0x190381c3f26b60a0466f0c836631c1e9ba0e0db14500d071594a0e2f86db27a6aa95b821
  | 6, 5 => 0x6b54d8800d9c0640d360a060d56b308be396a174d80d0d900420d16b7c369b52838364b
  | 6, 6 => 0x7380540d2c884fc1b0686c50761d0c0421b24054422e109e8da69140e03668338841c1b
  | 6, 7 => 0x17885ae7a2ca18f46c10b841aa506a701a5e381641c305c06c1a215c18c58210d8b4b26c
  | 6, 8 => 0x69641ad406b88203d1805c360d0da80f8d71335dae3227b54428707308362e06954f47c
  | 6, 9 => 0x1933cf87a0686c42656a0c0fe3945ae042301c0b9b4741098da80e718346017070a566d7
  | 6, 10 => 0x7086da07e1685c36d96a0849e1b3c06c42a5228b486426cb891ad96c8c0501b180c02070
  | 6, 11 => 0x71e82ad610a54f81b6d2481c1b5286d4aae3a0ac503019354421b4830896d61a034c663
  | 6, 12 => 0x1086c36d728835c8100da9842d40d920367e6d084361b068857474318bdb0630db545e7c
  | 6, 13 => 0x1422892385c06c1ce5248a0f40e6e0d042c61e0f0c6286a1554adc2606c421b550b46863
  | 6, 14 => 0x6994726316054700d68034425523164b2e62688498b8319c9a8d91408442210d840500d
  | 6, 15 => 0x133741a4610b507a1b068c9361b2906c70e70d91cd2b83419c36c2640c036216aae1a8b8
  | 6, 16 => 0x50ae04c9d0837cc61b0d98da0e31506c3617288a04c1b1098cde6e1d19436101cb681c59
  | 6, 17 => 0xd9e450211090436bf0d86d3eb06b0344cd95c358aa210d93dac323b319bcc661311a0d7
  | 6, 18 => 0x6a3581ade108b5b27d080a050da318a8500d1eb4d4aa56bb701a0d27884781b43b8836de
  | 6, 19 => 0x80f0c43e18355a81b1436d70da10885067f1786ca0280d8c4641b143705c1b0d8348c21
  | 6, 20 => 0x6ae0366c6c834207c14038f4483d1201ada2427036906b985a8630705c5a0d529e9d028
  | 6, 21 => 0x8054be7a36084780d2918c361b0d90c6821380345e6c0b88500480d964d80d0d834925f
  | 6, 22 => 0xd86ca8dd0a884362f1e86c2063191c0c61b068842a8f0d98c8e216b0357032108b4c6b8
  | 6, 23 => 0xd85498d7142edae5b1306c426306b5c1a302f8402a70190347cd72b034c6d0380a1b81b
  | 6, 24 => 0x21884360d17b64c8d5610405a0e0eb64e01b3185c421b6a154500d6f8a042d41413436d7
  | 6, 25 => 0x610e14a30108f5521b070a0582b0d9f1a8651c884ccd90b964427c6c9e842596bb088ad9
  | 6, 26 => 0x6306c36b86d0c9b2b80d8bc420d6e1681c952418cf2922b035a85106b1120a5072b842d4
  | 6, 27 => 0x349a078da33899a86327b60368f6ab70360e6f08436da1086dac0d74b68f87a108845017
  | 6, 28 => 0xbb1842d42306c5e1b1906c36d4108bcc6ea6b2e0ec0e4906db0210d8404221632e0701b
  | 6, 29 => 0x7018dbe1b483714a10080a0a2b10d835a80e0dab0200d068a042c406b60780d0d8381ad7
  | 6, 30 => 0x6835b00d151c020485c06c42630db68a2634d86db21b4885c50570ab105e1b0698cf438
  | 6, 31 => 0x1c1b4421b16b404276069118ae610b40e0210d9201aeb07354361d081f81a215c18c3654
  | 6, 32 => 0x3186c60ee2b03842561806d4adc0d9f9702114124822818350421b76905d8266c0a0600d
  | 6, 33 => 0xdb65ae3030b4c2ea56e0f5ae0d31b6940d0072c0366c5c145882b071a8c6102385c5021
  | 6, 34 => 0xda9442266127c421b1092c1c260d855841b1fb7836170d9205cda70b108a4307109de50
  | 6, 35 => 0x36158361b183712a511e8858ca50d97c78d9362e020383e1e842d46a86c50b3072e1ae1b
  | 6, 36 => 0x808442e1380bc70d96f884360d10834b4d56d0a1a8b806ae1704d72184980d0d8396a0d
  | 6, 37 => 0xd86d701b17884ba42180345ac232884601b0d8a05e56528b4c61b0d86c42d4380c83663
  | 6, 38 => 0x6a035702c10b7420461698c5e1b5a88436c50804042da41041b4210683850307406cd8d0
  | 6, 39 => 0x6e0841cd406840bede67b84d8593d134b24c1406c429b2cbc13c2d6a368fa210706c5e30
  | 6, 40 => 0xd8c81a6a2e86c1a216b3c58cc40d8c842d70822912d65c37420512c885121b620848230
  | 6, 41 => 0x67884a0dc0d8341a216998c2a21308fc60700a86c42c21d1d0ca72318e54a6a0d835ae0e
  | 6, 42 => 0x3f1201a1b081b1a6dd16b7150d8490a01c6368158502d69a95b2dc55085b0c21098c4263
  | 6, 43 => 0x3f8bdaa1b10b7da0546d13c42e26ab6470b86f364780e6d0bc2eb8571b5b82b1a2544228
  | 6, 44 => 0xd8844236140bc42f20d86c361b6e14442e1722307e63308b5aad55c04042307086c1ad7
  | 6, 45 => 0x5b06c92b8178382a1b06b081a212434c3aa506b51b8b8068b45a2118034427a108841cd4
  | 6, 46 => 0x17bd042380d884203857a59ae2910ae1e62d4eb404221168e07021108c05e170d885d0d4
  | 6, 47 => 0x4e3d83628708347821190e0703047884202c0db55b4d70d86dea3c140c9a0d71686d70df
  | 6, 48 => 0xa83836e2070401a0d0706db4152ea25ac1b2b0c1b410140c0524723a94360d06a9436d7
  | 6, 49 => 0x319b0541b14365f00e069545e5669918200e6e3687a0e7186d06636e035ee8313075ae21
  | 6, 50 => 0x7408588c26206daad90695820a0178c02e1b0d98c5eb85510460cf6a1f41a21490c88c9e
  | 6, 51 => 0x10838502f109a01cda280c0c6284c09842102b0c0781b2415420102018db430073541c21
  | 6, 52 => 0x10b18d8da26159b81b07294d8db0d86c1adb1686db2210698c8c1071318500d182e16038
  | 6, 53 => 0xd8845a172c8f5d0dc06855a8a31434ca00d10a94da0d6e1e81a216b8d05a1b1426c20a5
  | 6, 54 => 0xd8c170390d9b0f4282fb4c1a6c0706dae1b071b01c1b06898aca56e08492b868371a05f
  | 6, 55 => 0xa8c11e47363e4421b6a27c42b8140c1aa1b6a35042d76d33cf8e41086c1cdc19351380d
  | 6, 56 => 0x6806d4a0d180a4600e47884e0156b0842e0d0bb08421b240c0d2d40d86cd06706920425f
  | 6, 57 => 0x6e8a1ae21190353e0d141e860700db093e70109c0ac106d0b5acc6069e8367a6a0c01ad5
  | 6, 58 => 0x3198c42280d944581b0d8a05a32068f4361b63319cc0e1795450700db3c36830b835b2c4
  | 6, 59 => 0x2b36842de6c03436211406c1a0d1eb4c4c636e0381a1b1935170631d038ac65708387263
  | 6, 60 => 0x5c085b61b4f085b4286fa9442e35c06c420d070c0f80e3d0b45ee21083878176d1f98440
  | 6, 61 => 0xd885c4381418d141b4f06d1ee86e3685e210d88442cb1086c360e6b29460512306daad0
  | 6, 62 => 0x28b5cb2635c03878a57d0981c4745034363c0d83554d528ae0502d108a0422127b69ae38
  | 6, 63 => 0x13351a02643b3da0e006a19a6a5680a1b886072941a306e359ae0d5c08436d9109245e59
  | 6, 64 => 0xdb581ad81c0356e21248a5700e070854a1b69b654a9d2b370420d36b61aad60d8384217
  | 6, 65 => 0x7354367d18034d62d0b834c60d0d8a1b48f5c0842a0e6a8b44cd706958362107301aa10
  | 6, 66 => 0x6885b61b3d3081c210db516ad352b70ce9028ad956281086cc60e6d835f6c26a084ea8f
  | 6, 67 => 0x2418da8630b94584286c06cb4c65b0c9ae692518c367907350426363084361b07274567c
  | 6, 68 => 0x31b68421b6a86c509c10b407a1710b60be6c5c18c5ed931b55c43241b64360e10939be0e
  | 6, 69 => 0x141c14a1b0d85c1ae81092042d70da94b07d16854c60d6b8e064b80d8c04234068a0ac56
  | 6, 70 => 0x4f06d0c0d0da95b8b814120d6324d9c0360d62034b2c46bb1170470ba9570b80d854360d
  | 6, 71 => 0x610845a1b1786dba29610403ad710a8588d70aae036d50d9e81a2106a1c36d70d86c8680
  | 6, 72 => 0x28834a80d083841cc20d8c1aac4178bc50d917bcc360d3a9181c3d2b04170170d835b28a
  | 6, 73 => 0x6818c60a70829442636b8347a6331b19a6a56e1054a630db7036b41406daa54318401a0d
  | 6, 74 => 0x283f052215c1848a4310908b2d7108c1700e6d0345e1b69a945edc43839b479318341a90
  | 6, 75 => 0x528a14ade5706c360d14354422149098b2d416b841c68318c4c61b69a95b8dc6d399aae2
  | 6, 76 => 0x6b06c42ac0d97c786c2a884d80d2b03456a574084c6696d1a0ce956ca4842630b86dc0c2
  | 6, 77 => 0x7eb7036d4068f0420d3b1548c211403442b8068344c1b1686c36386bb5050d7190b5b428
  | 6, 78 => 0x5c18d4a6d6e3f9b80e6118cacd931ae020464e0f4367a06958a21b3812036211698c1a21
  | 6, 79 => 0x1c29c501b10b4d4adc06b881cd90b854361b0d86c421769a941adc0706c5ed41788442d3
  | 6, 80 => 0x612245ad66ab5db41b7f86c8e6a6a9f9c2b96a954200d140c9a80e2888536306f0a17021
  | 6, 81 => 0x6b054364631b09ae9f2b03836d6140c0423d0dbbc82d56b310ec3c068e04228143898430
  | 6, 82 => 0x1e06d821b208c1401b17b642e0d10acd8cc66b85d54c60b86d9e8746168364623884a2a5
  | 6, 83 => 0x80bcc2d83e1e8902129350602f6d1fd840d319204c30073a05c1b6b8f090d352b7090da
  | 6, 84 => 0x6934a4da5c294360e0713036420d98d4a1b6206c425f0da94d8501094437006a8a1c21b
  | 6, 85 => 0x699d3c40812e042c4648a1004552ad436b810835704669c042eb31e03570d43e0b4f4dc
  | 6, 86 => 0x180bc42da0d8356a3268194a259238357021288a0ac1b6d0348ccf0686c42705c1a47a68
  | 6, 87 => 0x529d9b8526bb75882d0d91daee80d86cad030d88442383cae1ae2108385705f130859ed4
  | 6, 88 => 0x6b0389a7c181e8a25f260341a6c2c8f4422152b4daedc23295a6dc529e9b8210db504228
  | 6, 89 => 0x6aa80b41b6ca48360d0d8c042d869b6d4adc10a25a08310b64601b6e0c0aa7007084420d
  | 6, 90 => 0xd9f0a87a13084603a131946439380bc36150d884362131b55b2dc4ab54f2d5190fc663c
  | 6, 91 => 0x6983842a56e0417021740841aa5200401c2818355d02f1e08436e117a25aca50d8bc8c21
  | 6, 92 => 0x231b4f4cf190e050d4178bce0300d8387adc2d1fdbc3d0db8820c663295ac3c6aa490030
  | 6, 93 => 0xdb54943023918f81b10b69aa3844085c61b6a308b41b5293d88b60d8e0369a5537c36de
  | 6, 94 => 0x150bc421b238841a0d242e11e1b2a270421b1090c84150d8c83621080e0365d13384602f
  | 6, 95 => 0x17b7020d74398d4aa506c184c5182c1170462290c84540806c5a0d1bb50424b620c97021
  | 6, 96 => 0x5c06caccf14159141b0db5da82110885b40d2586dae280806d2adb6eb742e3c
  | 7, 0 => 0xd86c1c2131b6050df31835b6286e8c1c4c4070c01cd91406cacd710b41ac0d0686c5028
  | 7, 1 => 0xdb560e2114371b21b0d885b82110b501a0d6b8a0420d068341cb8068a01c28108bc1c21
  | 7, 2 => 0x742e01a0d07085700e06838500d070a01a0e07038501b0698c422874085aa0e680a01c0d
  | 7, 3 => 0x14158361b740a1880e6d8a0360d6c86c1cdc14144ac281088442d907039c507108a01a1b
  | 7, 4 => 0x6a039aae16d0a01cd96d06d880e180387a0e6a0c01cd8710341cd85c06c4228620385021
  | 7, 5 => 0x6135dbcb86b039883d0d86c50cf0706c1c0e10884360e0d8841c286f8341a0e6a0858c28
  | 7, 6 => 0x14034361b10b41a821140a0500d10839b21b10835c221140841c306e0394ad81803836e1
  | 7, 7 => 0xd86c501b678381cd906b4c36a510885b80d070a01c0e1086c1cc20d8a01a2807085a0d7
  | 7, 8 => 0x6331050280d8bd8c280d839bada06b69b41b06835b4d41086c36216a0381c566bb5842d5
  | 7, 9 => 0x6b79a61b2b034420e6e365b6211086c500e143620e280737c1cd71408436560d86cc6df
  | 7, 10 => 0xd98c50da070841cda1098c50281434050286a2941a2110b7442a50db09bc1b10b501a21
  | 7, 11 => 0x2b039aad00d839aa1b1086da6a56e039700e52b7050df838381cd50d98c42de630a1b228
  | 7, 12 => 0x108341a0d5c034ac216c98dd02810b88361b070a0aca5318a07a1b140a050282883584de
  | 7, 13 => 0x10838a2d51086c50da10885b4286d8a1a6a56e03850280d8a0500e6a36c501b0d838360d
  | 7, 14 => 0x6a8385030613781c21183541a0d5c06c1a3d072941a0d068381a2810b51be3d10ba01ac6
  | 7, 15 => 0x1838842cf1406dc4b80d88436a50db701a21630a01c28108a036db6d0a1c20e6d035b0a5
  | 7, 16 => 0x140a0421b6a8a0500e070381c1b7086cc6d50706daed714358363006b74421b69a941cdc
  | 7, 17 => 0x33dae28678a20e216b83442dc06b7436b81083842d4
  | 8, 0 => 0xe140a0500e070381c28
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 5 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 6 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 7 => checkCutEntry dom_49 roots_49 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 117 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 117 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1151 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 1136 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1151 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560)))))) (range_split (range_split (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))))) (range_split (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992)))) (range_split (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)) (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1365 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1360 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1365 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672)))))) (range_split (range_split (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 (range_split z6_736 z6_752))) (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832)))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 (range_split z6_896 z6_912))) (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split z6_976 (range_split z6_992 z6_1008))))) (range_split (range_split (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088))) (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split z6_1152 (range_split z6_1168 z6_1184)))) (range_split (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264))) (range_split (range_split z6_1280 (range_split z6_1296 z6_1312)) (range_split z6_1328 (range_split z6_1344 z6_1360)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 322 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 322 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 2, 10)] (by decide +kernel) (by decide +kernel) low_55

def target (x : Fin 6 → Bool) : Bool := (22573480529961574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128924__k11_aux

theorem PEqualNP.Outside.V_meta_128924__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22573480529961574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22573480529961574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128924__k11_aux.upper, PEqualNP.Outside.V_meta_128924__k11_aux.lower⟩
