import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129389__k11_aux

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
def goal_11 : Nat := 0x4477447744774477447744774477447744774477447744774477447744774477
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xcccccccc77777777cccccccc77777777cccccccc77777777cccccccc77777777
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xff774477ff774477ff774477ff774477ff774477ff774477ff774477ff774477
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x44cc44cc4477447744cc44cc4477447744cc44cc4477447744cc44cc44774477
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffffcccc77777777ffffcccc77777777ffffcccc77777777ffffcccc77777777
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffff44ccff774477ffff44ccff774477ffff44ccff774477ffff44ccff774477
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffff50f0ff5f505fffff50f0ff5f505fffff50f0ff5f505fffff50f0ff5f505f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffff54fcff575457ffff54fcff575457ffff54fcff575457ffff54fcff575457
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (9, 1), (3, 2), (8, 10), (11, 10)]
def r1sG : List Nat := [8, 3, 9, 3, 8, 11]
def r2sG : List Nat := [0, 1, 1, 2, 10, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca3f1d53767389af7041ed5921e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800ff0c505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x13e6ce3ac9a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa8afd1ab5b95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe39e30187
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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

namespace S_35
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (3, 35), (32, 34), (33, 35)]
def r1sG : List Nat := [32, 3, 33, 3, 3, 32, 33]
def r2sG : List Nat := [0, 1, 1, 2, 35, 34, 35]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3f0904ed
  | 3, 0 => 0xfdd58100f5c548dda048987536d64f1e1f74f14905f836e5
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500000005300000003a0000000a00000000ff0000000ac0000000cf00000000c00000008
  | 0, 1 => 0x800000008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x128312731253156325433123
  | 4, 0, 0 => 0x1253
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4396f1afe6b29a
  | 0, 1 => 0x1a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x521eb0fede3870
  | 0, 1 => 0x50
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (9, 1), (3, 2), (8, 10), (8, 24), (9, 25), (11, 10), (11, 27), (19, 17), (19, 18), (19, 27)]
def r1sG : List Nat := [8, 3, 9, 3, 8, 8, 9, 11, 11, 19, 19, 19]
def r2sG : List Nat := [0, 1, 1, 2, 10, 24, 25, 10, 27, 17, 18, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 18
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf72357e0f68cf4d7f27bfa63d720a190d1d6f1dccb9141e8c4171feeae28ec0e97c95da98debeb8486753f205854dc5a53f91fdd49f520c83734731c21e530410d9cccbc09e861d3
  | 5, 0 => 0xfe59022bc60a764cc0b3abc79dfa85c57ca810b76a603d986a5fbd6e551e2d114dec4760256ff9442543baa60650cdc405d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808083030303f0f0000a080a08f0f000ff000f00c0c0c0ca0a0a0a
  | 0, 1 => 0xf000f5050505b0b0b0bf0c0f0cc000c00e0e0e0ef0a0f0aa000a00
  | 0, 2 => 0x40404047070707c080c08e0c0e0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x285cf41840f4289674280cf428832428a20428a004284ef4289c64289a642b16042894742a4284288e64288244188204
  | 4, 0, 1 => 0x2882d4288334
  | 5, 0, 0 => 0x288064289410280a209d0a2080ca51040f5288207280a103d0ac1040a51056052a4410280a20b90a20810a5104075
  | 6, 0, 0 => 0x288204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8a075e00fcee0a1f5f8afce
  | 0, 1 => 0xe0a031ffffff180fcefff1c4
  | 0, 2 => 0x75f8afce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x900267f60940f6f9f0d98b46
  | 0, 1 => 0x60f4b9b67df8990fdebf6940
  | 0, 2 => 0x4986ff990dd8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 13
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xda11f9f8d8d7dd0cc1bc9e2a9d277db19ad1e5af83be0b9f5d2c8f4b5c3427f93ea208d7216cf876205d852e17b7505c06d8a0f2
  | 5, 0 => 0xe0c836d4dfc18511de06fcd5b685cbe29d824dfa9d277db17ce430df5ca6efbe39a061351a9db4f6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x85100021004010000000061000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x35110ec688
  | 5, 0 => 0x12492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (3, 1), (9, 1), (33, 1), (3, 2), (3, 35), (8, 10), (11, 10), (32, 34), (33, 35), (43, 35), (40, 42), (43, 42)]
def r1sG : List Nat := [8, 32, 3, 9, 33, 3, 3, 8, 11, 32, 33, 43, 40, 43]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 35, 10, 10, 34, 35, 35, 42, 42]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 7
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe3443c2bd27c8c12a3d018117da013c740002ab52906bf9c256ffa8a
  | 5, 0 => 0xc26cf6d0bda03d2ab4f5a5f5b1a546b75e0d94a04f517d914d45e487
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080000080840400000404b0b00000b0b30300000303f0f00000000f0000000f00c0c00000c0c70700000707
  | 0, 1 => 0xa0a00000a0a50500000505e0e00000e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32744329443215432874321643254432104
  | 5, 0, 0 => 0x321a75032a44321a45321a950321743281a5032194
  | 6, 0, 0 => 0x321a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa590000fffd69bf84b989a59169b
  | 0, 1 => 0x2d7c4a0ed7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31033a0317c01ff903180ff833bf
  | 0, 1 => 0xc5cce8fffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 10
  | 5 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xef6d2fa1e1b2107cdea57f88d0ea6063bbba077a5c275ef04effd82b4b5faed74144b9063869959f
  | 5, 0 => 0xf14aad25de0dcf38c9c930a0bc0e117bbaa424b4b9e75b0ca82f04c788bebc24859934fd7b039cff54429f0f4c77250b3869959f36835fef1ecaff54126ce0d7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3004041080c01000c20008400308080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2655c688
  | 5, 0 => 0x1c71f81c0038
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_35

namespace S_59
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (3, 1), (9, 1), (33, 1), (3, 2), (3, 35), (8, 10), (8, 24), (9, 25), (11, 10), (11, 27), (19, 17), (19, 18), (19, 27), (19, 51), (32, 34), (32, 48), (33, 35), (33, 49), (43, 35), (40, 42), (40, 56), (41, 57), (43, 42), (43, 59)]
def r1sG : List Nat := [8, 32, 3, 9, 33, 3, 3, 8, 8, 9, 11, 11, 19, 19, 19, 19, 32, 32, 33, 33, 43, 40, 40, 41, 43, 43]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 35, 10, 24, 25, 10, 27, 17, 18, 27, 51, 34, 48, 35, 49, 35, 42, 56, 57, 42, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 2
  | 4 => 143
  | 5 => 1272
  | 6 => 1704
  | 7 => 369
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3180bb1b1701455a
  | 4, 0 => 0x682418ee66f3e99c65173adb63bc92f760c790d35fd52c425ee39afd5c6ef64a5aff20855a4af6f5594ebc04571e1d00544042b4540cad6b53d3145052b1f8f7518642744ffcc69049af39bc4927f304482608144678067746646bd1443b853f432a0f97431a23a94083e6fe3f8f98453e8030d33dd815103a70ebf53a442c1038e93aba35cd8da33445d1d533fde8b731745b282eec1a962ee744072acf4b0229ce7325268734e024f8c1ee23e4d67823b5be332260012222274b4120e1e7001b0953751828b4f517059c5316f4e4cc14e329400e6fdad50e1a4a510df2cc710c5e52f508adc95e08861aa6076cbc890536f3dd04c1b024036bbac50089c036
  | 4, 1 => 0xd7067232d61e31f4d5b2b550d56f7867d4349b2ed3c9f46bd1ffe559d0deb973ce34ac3ccb39778dc9d9f0f3c318c005c30221d4bfe99999bf9e79cbbda17605bd30c640bc66cb59bc1f9694bafabf43ba5f4f93b85f676cb81d676db75d13d8b5dbf32cb4ef58a1b3d5faf4b253a0e4b24eca55b21de1f4acf8c91eaccd8979a9d04f26a92bc1e2a3606e5f9fefd16a9e62df1a9da1629999e908c8997c82ff95d53ed6950b170394a6fa2f944a6a7893ed375e9311b7a392d869db9240719b8e57c8cd8c5dae4f8c3ce4178be83ca289bb390f898b130584cb6071802cba207e15d21d75cb3c22732b9163729e9dd77299c748704944396ecca4896dd38b73
  | 4, 2 => 0xfeae90e5fd326f92fc42e415f794d324f5e3bd60f4a45baeeedc7606e99cf8d5e9001664e76488a7e1e6b0cbe171179fdcf5f2aadc3eaf4bd976a9c7
  | 5, 0 => 0xe532f1f0e499cb10d36d8550cc3bf270c6a495b0c3c915a0c3c20f60c3b27230c37bacb0bc5bfd90ba23e0c0b3ddead0b08bb8c0abb516c0ab67add0a04690b09d22e50098c8be2096b1aad096aaa490967a9f80966441e0954f4fd08f8e67308e168e80878eb64081309bf07a95cda078e53e007283ac206f7557b067b4133061dd5d405fbd01405d9359a05925d90057942d305746c44055c340a05363fbc0531a8410521ffb404bc57ab0459b6e404523c0304290c140424358503fd196a03de4e2e03d9779f035a984b032b64680325d2c6030439a402d0fb26025da5da0221eea701e3f7e5016982ef016914d801382c5300ed86c200a20d9f0002904a
  | 5, 1 => 0x1894015a1864230f1810a5fb180b8852180a5d091805867a17c1889817772bd61755a4b116efc5c71626786a1587df791586cc3315614d5c155dc6f41559bc5b1553a7801552a666154c1bea14dac1cf14b3698914786f46147719b113ec67fd13e7916e13e21c5b13c9118b13c8244c13c34dbd1382dfff13368806131ad0ff130e97da12f6e0d212eceb0512a3dedc1266466c1217ee5111c105a811c0dd2e11ac635711586a2c112f4d6310e23b8410db91d81096ae63107efefc107705a110635ab50fc45bdf0faefe830f5b74760f4677a40f384b600f3374d10f21cfc70ee1bbed0ea9b8910e9736860e85414a0e637f320e5dd6b60e5d6ef60e5805ae
  | 5, 2 => 0x2443edb5243f1726243829a323b5be33235afbed232965fb2299de56226a66772246f9cd224361a42232fadd221ddefa220ab23d21f79d2b21d9cd6721a499e521727708216da0792146b072212e381a20a378a6209500c42032f6ea1fdf40361f7e8ae71f4c684d1f4585661eeae5781e8ce9f01e554b581e25a2931e20cc041db3168f1cfc163c1cb154771c9dd31d1c9c4ec51c961a261c8628611c7d3f161c6894b61c46f2f31c31d4601bc6f5eb1bbc008e1bacab3b1b7f15aa1b7a3f1b1b6887031b66409c1b616a0d1b4956ba1af0e8511ae01d091ab805561a94b4ff1a1cd0681a0a59b419dcb7bb19d454ed1978871a194adb57191a58d21917d1cb
  | 5, 3 => 0x2f253e0c2f0085e82f0011a72ef792862ef2bbf72ec899b52ec3c3262ebb0ad02e4c42c82dfce7da2d97c9182d8fac382d8ad5a92d2af80f2cc3f0362cbf19a72cbb36482cb65fb92cafcf8f2c4434cb2c298d462c1ac8832c15f1f42bfe32162bfb9d6e2be33b7a2b36a32f2b2f1e2a2ab905402ab0185f2a79e8272a7511982a1f4aac29f78c2229c8efe629bd2a2229a4c8442939d10a28cfed9f28bad94127ebd2912781e19d277d0b0e276a36b4274dd3ff274b742f26f0252f26ce48e326a12ce12697f3102658a2a9264de8342604211025ec4c2825cb7ff925a773a725a1e48a258ab256256e09c625654f7a256078eb2537d98e253302ff249f1553
  | 5, 4 => 0x39689498394b52a939218c1338971353388d90f938787ea437f6bb1537b1c13f37aceab0377f8af437796b0d376f9df13730ef5c370315e336de6e6536bc497a36a933f43613d8913608e33435f8d79f35f4eb3035f1e2f835ddb88135b418e235b3234235ae4cb335a9b660359eeccd35838a72352f52a134b0d9fb3489756734845b6e347a65783477a3c7344ed8be3439a11f3434ca903420c8b933cc8abf3396657232ccfcdc320953c33208f4dd31ddcfcd31c1074a31b317ad319a106231745b28316b9bdf312cba263128077530dde61a30d5279a308e0b023078b1c8305bc946304e183f30417bd92fdcab6d2fad1f752fa08a262f424cd52f399abb
  | 5, 5 => 0x472fd76447109c0e46edc11446a7411b46643b3345fac909459d8a55459941374525557a45101cda44f886f044e7bba84467feef4452e93d4410ab0943e542cd43c85c9843a850314372147c436fb2f442fd84c142a21e8d4253bb78424f97fb4232dbc641fabbd741edc8cb41dd71d941955140417ba21940ed9d9b40d27b8a40a21764405b7bbc3fe0bcf23fd9609f3fcff61e3f8244cb3f6987f93f41685f3f3c91d03f25f0563ee485c53ede2a163ec91a343e9cce6f3e3005e33dd815103cf3cfd83ceef9493cd92bd93becf50e3bc0be1a3b6008cb3af05b4c3a7a4f303a41149e3a4069d73a1bf60539ea4a9a39c12b3439bb933339b1aafc396d6b27
  | 5, 6 => 0x52eafb03529e05a4529298045200877c51f5567551f2175951ed40ca51ea611851e5648951e38b8e51632dbd50d5e78250a8cb80509479c8508ffd6d506e9c015011d48a500bbfaf4fd8b03a4fd31e984fc5a9884fc3c7f34fa2c30b4f6891984f4331b34f35dc554ebb0a834ead16ff4dcd30bf4d50896b4d0c0c364cb61c724cb5ddf44ca17cf54c8723ed4c82c01a4c52d4e84bfffa534bbbd5774ba649cc4b8e806b4b8bccdf4b82080a4af42d194ac8b8ef4a9f6a724a7ec0e64a4c19124a3a95894a29ca414a20944c49604d6f4927f304491bb4a148ea5eca48bf21b7486f0102486da35f484515964813b6f94765a5fc47615281475c7bf247424cac
  | 5, 7 => 0x60c7318360c0479660abd2af60765d5d6075701e6070998f6070462a602793525ffc89cf5fd52c425fc81cd15fbd7eac5f891ae45ee30e835e4188cf5dbb6c295da9173e5da4e6b05d681ac95d2c4ace5d125d2b5d01bfa05c610a665c32819a5c10f2625be256ea5bb737bb5b1bba255b0551805b007af15ae584b95ae42a395ade32535ac9cc815abb7aa55a711ca75a621e0b5a5b17d359d29e0c59aaa44959a8266c59a34fdd591e500658e3231e58bc50c65825ef8157bfb107578fa2fe5730e01f56d9bf5d5639d7b45617f61b55eada1955a63245554dce4854f66f7854b90ddd54a2e4e354341ec1540cad6b53fd191c53e68ec553e1b83653ca3103
  | 5, 8 => 0x6e6db5296e6b5eb36e5a87dc6e47dffa6de67ba76d9924d96d3e36d16d0ef0556ccaa2f16c8062476c569df76c3a7a656bdd7de06bd4d1ff6bb4cb056b07d49e6ab5f1f66a6bce526a58a2556a1ccd276a0d955169d546a769c4fce6698a83ac69741c6569573455693a360368b2043068a46d0e684519fe680eb5df67e1783767b60a4467626b906753c5876736696e664d234465c92e5865c51d9d65c1137f6557989965565cee653e9868651e53c86442f2d764330112642739376424bde263f9e9b063f5132163f1e93963c331d2636ff59762dd575162bec4c2626c415762080f496160b55b615de813615300fb6125bb18611e9c2660f9465460f1bb25
  | 5, 9 => 0x79718f2e7954e69e794df51a792f3ae778ecaf4478c8145578c33dc67882004b786e9651786308df783a557f78393ab0781a089677eeba5877e102a077cc96e8775d6431774f715376eabebb768a5be9766289117626283a76130ebc75ec09c07589c7bb7575fda47532675f750356a2745ca8407459ca12743a4e59743577ca7417828673ff141473fe8024739c9675738adc9172c9773c728cd3d97227a7df721b5598720d62ba71622e41712749547119547f70d1002370ac757b7098314f708fd7746ff8008f6fb8a2de6faac5b56f9ab0ee6f68efb16f50ca3b6f2cf4196f17bb796f14ab006efaacb06eee42c06ee96c316eb138976e85c4ca6e728bb8
  | 5, 10 => 0x875179818719b2ce863a203985ba2a8f8571ccdc854de517853adccb8537574f8505b46f8503dd3b84ecabb584e5d0f284e24ceb836838e18350c6cc82f3cda082b4faa282a623718286a2b1825b988582015bcf81ccc9a581c7f31681922329819170b2816351e1815e25cd8136c139812ca7b080bfdaf87fa289527f58a4bc7f448aa27ef958f57ec0ac7c7ea10e9b7e96f5377e85b8f17e467d0a7e262a487dee644b7dd243dd7dc0851e7d89facb7d2ca5217cc137387c60e4b77c24da797c0178877bfc4f597bf9b5f87bb208437b9c82207b75e5877b51138c7b49979e7b2ab7967b12a4437a85b5667a7475f87a59563d7a2d986a7a250017798aa87e
  | 5, 11 => 0x940e9e5393c457cb93b1ba849195077a9187d69391468fa19137b5ef90ff2b3990ba4dc19087b6fa9059987290559c039055805b9054c1e39044f0d08fcc9c5b8fc656c28fbb35d88faad0938fa79af28f52d6f38f46e5a38ed2c81c8ea807a98e8804f08e3fb9d38e29e1378df862f38de1d1888dd744628d83f9c58d4a75628d104b3e8ceb6ebc8bf2dacf8beeb4318be9dda28bdf207e8b8b75e88b7c2ed28b7666068b2cc7648b0a6afc8a8ff3b08a822c8a8a46ff568a27df8b89f16ed289e1ad0d89dfb47789abcb43899fd8698990b983898aefb48945f657893d8e9f8935418988db8cca889535c9880d549d87b58c6c87b0b5dd87a9602387565010
  | 5, 12 => 0xa24cbf9aa247e90ba19eb31ca16659afa117e172a0fc6a01a0833fa0a07e6911a02c59589ff4b43b9fe1de879fc739eb9fc6a4369f68e4e29f3679d79f25a7379edd354b9e41ecf89e3d16699df2babd9dede42e9d909a339d8bc3a49d5617529d2d31ea9cb90b819ca348299bf3f3bc9beec2ea9be83a029be5d9769b9245169b8693329b64db4f9b2956549b2144109b1c6d819af778e69a9fcfee9a84959d9a828c7f9a77dff49a1113ce9a05dd4399fdd53d99dc267699b71995999b26b298692149980b8a3e97a178eb972c0cb89729956f96fd185196ec465896e5a2e89662f1e29650367d9637498f9597aa9c95779a3c94ba514c9488f43c9444d741
  | 5, 13 => 0xaebb2171aeb4436dae5f5afbae55b954ae3b11cfadeca48aade99f19adcbe7f8ad8f0344ad8a2cb5ad7d863ead747d55ad705dfdad6d9368ad272b92ad19d6f4ad18ebf3acea0c93aca9d5a1ac88d540ac6aca7eac19a21eac0ccc59abdfadceab700a83ab2a9dc7ab0f6376aa9ac0c4aa6d146aaa6c1df3aa683ddbaa49410faa15669ba9ca70a3a9af5bc4a98788f3a982b264a9326e92a8a79080a89e93d6a7aba599a792d08ba779561fa6e3c4f8a6a66f83a657f01ba656a039a619d58fa5f11a65a5dc334da5d13df0a558b22ba551bf61a540579ca4bf6492a4a3c11ca43ceed0a393c1d3a383fb91a37f2502a3792dcda31f468aa2ce30c2a29825eb
  | 5, 14 => 0xbd68904fbd63b9c0bc5b0b7fbc451403bbda3febbbc8550fbba7f882bb96b803bb77f9f2bb65bdedbb43be66baf857e4baf529a4bac7a750baaed242baa804e9ba4670abb9af3991b8f08025b85f676cb84e5ce4b818214ab81059ffb7e72ac6b7bfd13cb7b52070b705ee27b6f9c466b6cbc3f9b6a67816b64057e4b63bc654b623af54b5c1411fb570246cb52878dcb519c647b4bbc906b4403af0b409ce6db3f65206b3e78976b3ae718cb334f9a3b2daae82b2d0591bb2ce4b66b2693a2bb21de1f4b191df69b164697db15bb0b7b0f03ea9b0e04ce4b0d0e076b09f350bb013f220b010bed1afd50d38afa37b3daf9aa6bcaf907d15aef8456caeeb60b4
  | 5, 15 => 0xcaf3c8dccab0e210caadc80bca3204a5ca2515c1ca21efdeca064736c9f1a45dc9eccdcec9708381c93ff2c1c9205fc7c8d98061c8d2264bc8c508fac8b07b22c86dba97c80f0fc3c803d72cc783734dc769d5a1c7539f14c734d089c70a0b79c6f94031c682d81ec637f450c623af0cc6023270c53c18f4c52f4c1dc4ff1785c4db5d34c4c65ae5c44223e3c3fd2c95c3de512ec36f8543c323afb1c31ed922c307bf59c26ca1a2c227c708c2150fd5c211907bc208bec7c207626bc1dfb331c1620988c11df2f3c1158b5ec109f412c105c764c0efae9fc08c5fb4bfc5d758bf191313bf1003fabef1482abedf2bc7bed4f3b1be9092dbbd89670bbd716084
  | 5, 16 => 0xd6adb01bd68d0049d679752cd673ac09d63e0555d6146af8d5ec9284d525e085d4fbb4e8d4f74e13d4c52b36d4c054a7d45e01afd449cd6ed444f6dfd4349b2ed3f6e912d3d291dbd3c503d8d3c41b5ed38de270d38a7d2ed320aa37d2e76c0bd2e035cdd2ba5009d2b65a87d2a20b57d221d8b3d1e4a321d1d6b043d17856c1d1776467d1738032d157bcf2d0e5cd3cd0e0f6add01f5e62cfe3d1eccfd8dc8fcfc6c323cf620df4cee10902ced6f19fced504c2ceb2921ace3f6efbce2e87e4ce29b155ce23d565cdcd5a00cc95f734cc4c1a12cc3555cecc15ae59cc12a7a3cc10e265cbd3eb11cbc4e6b7cbaf675fcb6df84ecb635a29cb444109cafbe353
  | 5, 17 => 0xe778ff23e7737ce7e770e112e74146e3e6558617e635192de6036dc2e5d4b65be5cff3aee51f9893e513bb78e4fab965e4f5e2d6e4af1e7be42c3e32e427dbc8e3a0cc6de381660de30c2642e20e0e58e1be213ae0e26066e0dd89d7e071a39de0131eb4e00dea76e00913e7df630baadf4e519cdf362ba8de46c017de3f5774de352265de2276ebddb8efc7ddb17a11dd77fb90dd71fedadd020db5dce95099dc80a906dc7c12a1dc6fd5e7dc37e5e2dbf43175dbe61721dbca129ddbc53c0edb567991da20fd11d9fbfaa0d99f470fd974b8ffd94e16bed91e3427d914a074d7fc5ea2d7f86920d7f1c981d7b7b6ced796a1e3d791cb54d73e9a6dd72aa4a2
  | 5, 18 => 0xf54bdfa8f4f3891bf495305bf45c8899f41ee743f40d5fc3f3a581d3f37fba6df3337120f2d1f5c3f2bc3c27f2568f3bf228c9d0f205fdfdf1ff0b33f1d2e501f1a7dff2f18b11ecf162c1cef159cb6ef1477d82f142a6f3f13e78a2f1294002f05890c1f04f18e5ef3fa93cef10332cee6d3a19ee4bfeeeee3e3d77ed8fe72aed308b72ed2bb4e3ed1480a2ecdc9cb6ecbb0dbcec7a3ba5ec744041ec6a26deebe9c781ebe3c5a9ebd843bdebd6816feb72b0f3eb39c123eb120247ead32330eacc1f3beab5f197ea9b2fc4ea5dcbfaea58f56bea55ca11e95a070ce95093fbe92b2b80e9276bcce91df15ae8a13a46e822f7ede7ce8fe2e7c9b953e7a18cec
  | 5, 19 => 0xfff43123ffc1c79bff3b6a58ff102d6afe5a0bf4fe0b3a81fe0663f2fda8471cfda69a20fd938bf1fd8b4988fd75df3efd6f5e9cfd54023ffd1b9741fc03dea1fbf5bfd7fb7cb4eefb77f2cdfb6be661fb6bc11ffb666b27fb22cbf3fb1ad2affaf63484faf06092faed22dffae84c50fa9f1ba7fa691d77fa4de326fa185ff4f9b78434f9a477d3f964743bf94d7d37f917fd5bf8f6a149f86bf810f8493aeff81d5655f803ccfcf76ad869f76601daf743ebe8f7377bd4f71c4183f71a603cf71589adf7023ffaf684c888f66ec7a7f5bd5de9f591277ef5791680f5722de8
  | 6, 0 => 0x9596e0a0948b1e1092c728a091e0dfe0911589f090c821008f449d608e3ad5f08d23aaf0861ee9d08425a3d0839925807e018cd07863568072777b00708723506eae77706e2dcbd068c2c700683b140066597c10658a6b0063ff7590635a77505fbd01405f8c1fb05e0ba4605d4d86f056dc176056cd5c00551f8260544cb87053ff4f804db50ca04d4520b04ce0b6b04b207f804ac6056046662cd04618c3e04289bb0041cdd4f038420d20365d6590325d2c60318ecdf031416500304908302ff500a02f5773902e3db2e02a2f3ce029e0a340294f83d01e693fb01bd988f01bbb1ff0186a5590175830c014a1dd700a9147c00a43ded00949ee8005be59c
  | 6, 1 => 0x13de2f0413c9118b13c8244c13c34dbd13b469a7139d02f5139792b912bba97912b2fdb912b0cbe012ae272a126d3776124ef9f61227ae88121d571611d974bc11c7c69b115d18f1114ebebd10a8cc5610852ff710651159101fc5600fcd18520f83ce5d0f8364e10f63f76b0f63a6900f4980990f454a550f350b180ebc3a320e7d34270e5af45c0e572a460e5645660e5367380e4e90a90dead9580dd0031d0db4d2390dadcc010d9ff5990d67db9d0d595f530cb4430d0caf70570caa99c80c962c260c41fa1f0c3d23900bc5bfd90b8ddc340b2a197c0abdb1d80a91ce750a537f9e0a4f965b0a41bfc409eedeb809a8716609a39ad70970e87a096aaa49
  | 6, 2 => 0x1d758e351d70b7a61d6bafb61d4f92231d3888941d3543331cf39efd1cd9d41d1c30686f1c2b91e01bfaf8f51bbfaa501ba989e51b9345891b616a0d1b4956ba1ac83bd41abd542f1a9cc4fc1a97ee6d1a9237191a41087919de084b1984a791197dccbb1976f848197221b9193f66e61917d1cb190a7d7618d0f23418a804a71890925d187107f61867f15e185b0bc618401a30182f5a9a17b577d917a2090b179f48e9178fbe481769bd211715e6001714131216f75cbe1693e7e4168f11551675d0fd16273708161b51c115ccc0cc15adc9e315909bf21582428d1529b9081524e2791517776714dd986c14dac1cf14a5b529146df2b714691c281409ea1e
  | 6, 3 => 0x269efcc72699a8ff2610cf25258680452577f5f7256e09c6253c66e6253958cd2518b7492504082224d83bcc24d36d4824a933f524a7e0ab2479fd822476f5f6246f332c2423ccaa24209e6a23d8d99523c5c68023b7490b23841f5023835fce2367cd802328e337228f3ce3227a972d22006e0321fb977421b99f9d21a7a34921727708216da079212a21812126912321129f8c210762e820e8e3b8209f5dc8207e6375206cfb8b2061ffd820576c8a2035e75e1fcf699a1fcb720e1fc69b7f1f99cfba1f892b981f6f0ecd1f5dfbd61f5925471f30f4751f2016e41efd7a611ece60411ece01101e9b99321e53eda21e4151351df0e6041dba8e731d828aee
  | 6, 4 => 0x3179946f30c6c19f307f172b306ec4df3060454f304eb6473015f7b930146a7a2fd9cc532fbcf07a2f8ded842f3058bd2f2b822e2f0479462ef6aee62eed953e2edeba202ec899b52e8c7e662e47f2cc2e43bd7f2e3ee6f02db8c6b32db3f0242da3d0452d57e7d92cf0728d2ceb79cd2cafcf8f2c298d462bf28ee92be10b602ba798f12ba2c2622b52ddbe2b3153152adffb522aa15e862a4967b929edc5f629e8ef6729e43b7329df6fa129dd101729b9048f299ea558295d04ec28e86c7328aa4f66286af1d0284487d92840f8fb283b78c0283685fa281d0f6f280aa08d27cecd3527ce028827b9c5a0278d028727882bf8274dd3ff26f82b5026b4dbd1
  | 6, 5 => 0x3a384ab73a31799b3a1142023a0c6b733a075f1039fdacba39e3e82b39db7bad39826d25395884f1393016fd391bd81338f3410c38f237e9389c7a31388f78ec386c8db8386388c13858689d3839e80837df71ca374c325e374717d8373ca021372d094236ea1c8636e2134a3699a4593678605a3628cd6535b06d7a35ae4cb335a253e8359ed0993589534f351f7dd3351aa744351480c33511f470350faa34350a18a034d5a15434c5507734996d143486666d344242b134007b0133ce8cff33cd6acd33c8943e33c529193396f5bd332a7f1f32e6bf9c32a52d4f327ff2a1327c5d593232812632197c1832160f36320c412931c8abd831ae720c31a4fdab
  | 6, 6 => 0x44c0ff62447bfe154446ecc043b79fef43b2c96043a85031438ac85e4365c297435d924b43306c9443306c31432b960542cbca49429830fc41f3582c41ee819d41a632d641a15c474198099e41663a04414c79f741447e0d413cdcac40d2b0fd40c7bf10409c38a74098d27540724e2b3fbf9b843fb2a3e43f95b07a3f4b5c873efb20583ec76f313e7591563e70bac73e48b9c53dde88ca3dc1d98c3dc0cc3a3db768393db6d7b23d8a7e9e3d89bbb03d8976753d223f5f3cfe7f713cef90243cecafdf3ccd931f3cc8bc903cb40ec83ca891b63c8e40f73bba6ef33b8f41cc3b6008cb3b303f923b117e983afa0ee13a70954b3a6c66fc3a65af693a586abd
  | 6, 7 => 0x4de0f03c4da4025b4d9877ed4d92854a4d50896b4d23ec0a4cdd79ff4cd4d1c34ca17cf54c69dba64c6505174c6215484c470fd34c2c72734c1a46d24c1250dc4c0f2cf34c0a56644bf92c304be8cbfe4bc13e3c4bbbd5774b8af25b4b3a9ba74b25f2fc4a4c19124a4ae2e54a3a95894a0f37594a01231a49e09335499d1863496e22d5493e937a4927b58348f1e29248ea5eca48e6ef7a48becdb5486d7fa7484f567a4821357a481fe23047c8a56447c3ced547bdad0447b56ecb47a07111479e03b54777236447615281471dcf6b46dceed746a6b790465c3f0b465679f1464a901445dae10e45c412054569a7a944f886f044e7bba844d7bf1344cf8298
  | 6, 8 => 0x573992855738558b56fd891e56d6afbf56d1d93056acd101569e91f45699bb65562dba3c561e7c6b55f9eba955eada1955de4e6455aa156255855d3e556fbc0e55685cdc555f5b13550f3a6f54ed644f54c829a15461b31854607fc453c1cb6f53b3d89153a8d5c75354783152d9c6ec52d8538252d4f05d51d808a751bb7a8551b3c4f65194a126518fca97518b372d5181833a514e6cb3510484d451034cd550fa04a850f52e1950d658e150d5e78250d4a3db50d2d96950be315050b95ac150a8cb8050a5782c506806c9501d4c7a500bbfaf5000fdb34ffc27244fd31e984f71fcbc4f22a1ce4f1f05124eb5662c4e47c7014e2d804f4e262e2b4e21579c
  | 6, 9 => 0x5f5524415f4f60e55f48742a5f1dc39d5f12d0255f0d46445f0c324c5efc45c85ef7bbb65eee52ea5ed4fa5a5e75126d5e569d5e5e4ca52a5dd5bb905dc571cf5dc0a5215da4e6b05da02bcf5d9b55405d971b795d7be2225d404ae25d38d4895d2b39105d01630c5caa1b645c6442a35c5a95315c10f2625c0de4495bf8aba95beedf9a5bca5c615b85ae605b6b58315b553a9a5b3b780c5b2a7ff95b08402e5afe59c75ae584b95ae429ab5ab9b0615ab444b15aaa6b755a93251b5a82bbf65a2ff33f5a1c091959eb0bbe59e2e087599a5af25937732e59329c9f590b246558e06fef583b280657ef2af057b978ee5789a126576afdaa5769b23d5749a74c
  | 6, 10 => 0x69bd3e896955ee34692e051068f274fc68e11f9868daa62868d5cf9968c4754468a46d0e6872a021682e6a1267ca810f67c1cfa3671fb7926710e5a46709366266e107e366b0305566ab59c6668c46c96687703a667079e86635d6ce6624441a661f6d8b661032816578a33164f90be964f1176e64d3008764b71dab6480067f647b2ff0644e40e5642394a4641bd5586416065f6413df9b64112fd063f1e93963c331d26387eea363831814633b63b763171805631241766303636d626757bd6248b433623e14e26236e0eb6233790d61fd745261d704da61d22e4b61ac45b260f1bb2560c3122b606827d5603ce1ea6037471a5ffc89cf5f95c87d5f5e17b2
  | 6, 11 => 0x728e51d072897b41728038f4725bed097231dff5722947fb721b5598720d62ba71f0fc1171c6c12271ba33bc71a8c1d4719455f5714aacda712441c870ce731b70bb4b4b7075b74f707312527068eba7702fb8a06fe0c4776fd7207b6fd2d0f36f9d720f6f80445a6f494a9a6f2cf4196f2a7f856f25a8f66f17bb796f10e2b06f04aa606ee96c316eaf18ac6e9211f76e76d6a36e61b4826e5a87dc6e2441e56db4aeba6dacdde16d1a475d6d0f4baa6d0ef0556c9fb7086c860d116c6578936c3a7a656c14712e6c131de46bf23eee6bee72e36b5372b76ae2f22c6a9e31d66a68b71c6a58a2556a5457426a18fb8869fda5cb69f92c4469cd826569c21518
  | 6, 12 => 0x7d0d91217cdff2217cae1d127c4645c57c2b0b747c27d5d37c03ec477bf9b5f87bf4df697bb388de7baeb24f7b3c0d3e7b0e85e97af858007aec51f47ae63b8d7a9af0227a9628b97a64f9de7a511c1779f7abfd79b2c4f1799dbe5f7998c59f7954e69e79202cf978ff942178ecaf44788ebd8378538cc578268564782094dd7761c1fb7758b9df774eaa5876d2ef8976cd590576a8b6c47671a9b376717a45766ca3b6765bf094765a7387760343f475d686e27567c4037532675f7522d310751af396750d6dfb7491a60d747c19077456b7067432f9fb7421e43773b8e53c7324a5d0731fcf41731b10697317d14d730b1e7d72edaf2c72a0ca817293dd0e
  | 6, 13 => 0x86b4aae286ae57a2867c16e2863a2039862b3a70862ad23c85f0c72785ebf09885c923e5858c11b0858128008581275e8563b063855edd95851fa3a484e5d0f284ba843784af8ebd8469bcaa8440437f8402d3b683f3f8f18376170b83522d7f8297d84f8291771f823c0f11822a9a578225c3c8822200ba81bf7620819b2a128190c0dc81729c498135d1cf8130fb4080c3c22a808a7a0c804dd55980284a26801b7cc4800ba1967fe862cf7fe6c6ba7fe38c407f81d0907f39ba967edfccf87ecd3c1f7ec0ac7c7e81152b7e7a64757e623b927e5f20297e5bbdde7e5b860f7e5a499a7e561b497e0ef7797dcee7ee7d62a3767d55c9b67d40a7707d35b213
  | 6, 14 => 0x936e16ed9338f292933760fb93328a6c932cc93292d0ea7292d03d0a92cc13e3927a887f9239a25b91e6ed5791d22f6f91997445917e2ff99179596a91752b1991715b7690fb41f690d07fa99092f2bc906c78e59054c1e3903d756d902992d88f8041d08f6d99ee8f4e9d4c8f46e5a38e90c4408e8bedb18d8409ae8d80206b8d7c57eb8d1f68c88c9c8e428c89f81a8c4a65998b6eb3528b42871b8b22dd288b1e06998b0f0d078ace20498a9ba9cd8a96d33e8a6f255e89ceed6c8996c181899352058990b983896909f48936078a889ae3a88802344087fd5db187d883a087b2e2e487b0b5dd8780c01e877e1daa877dd29587511759874c40ca8747e981
  | 6, 15 => 0x9cc1da389cbbdc849caf53bc9c6c25459c54262b9c1f488e9c06bf089be46bea9bcfeda09b882df89b5fe4aa9b55af689b54ce4b9b2144109b1c6d819af512d39a9fcfee9a97309d9a84959d9a6d19109a6842819a4cd29f99edce4999a5d8d7999b26b2992e422399276a8999199f0f9912bdf298a6bfb7987b012b980e227c97ef37ec97cb9074979e7cc79799a6389761ad0997107e6996f82eb796da79ae96be215e968ddf0796566cd595fda09b95d5015595a91742958d0fae9588391f957f84069569e2d69560084d94e0bec194c25069948e9e0094717efb9462ba9d9451d386944cfcf7943b47909439331193dfc3e193db8d2593d5ee8893b1ffb6
  | 6, 16 => 0xa62f7472a627b236a60b8ae6a6014724a5f484c0a567d2cfa558b22ba50258b2a4d3ec7ba4c1b390a4a340e5a4a1ab03a48df2d5a481761da4571b33a411f28ca40d1bfda3e7da8ba3e303fca3792dcda35c853da32cae9ea318e771a2f28399a2ec9ffaa2dd1fc2a2db060ea2ca1ef7a2c54868a291b416a1c8e1caa178a9e5a1267a83a0c84346a0aaffbaa0a2b067a09dd9d89ff4b43b9fd93f369f4be43c9f4987ad9edf8da89eca61939ea1de499e8defff9e7977139e41ecf89e3ededf9e3d16699e3a08509ddc4ec19dd6d8d89db7ab849db690519db5935f9db2d4f59d95a9b39d86f7e79d6b7d229d66a6939d5a2d559d54ffad9d4fa57d9d4e7ae0
  | 6, 17 => 0xb0524cbdb0296b16b0249487afd2b5e1af91fa99af2254e4af03afa3aefed914aefcfe56aee4eea9aee0181aaeb39152ae74f8e6adf1cfd5ad845ad2ad146e25ac8e689cac71fab5ac3e3dc0ac12cfe2abf801fdabb5ada4ab8a8bc5ab7de162ab71830bab53cab3ab4d997fab2c082aab16f958aabd8c97aab8b608aa82553eaa7ed504aa7d7eafa9f1523aa9d88a6fa9cd8c2aa9c8fadfa9baefbda9b3f16ca99a5f67a96015f2a9415935a932ea4da904d565a8e56481a8e08df2a8af0679a89e93d6a86cdd25a8680696a8494159a8488ff0a8307b8da7a8a847a7754e8aa745ea4fa72fec1ca723113ea6aee591a6985790a69029c1a6887a7fa6739f0b
  | 6, 18 => 0xba211b33b9e556a2b9cdf561b9af3991b94e8442b8ee492bb8bf89eeb86c6478b861511bb84f6e26b84a9797b8475872b83e0167b8392ad8b8286ba5b81e5a69b7d428e0b7bae0cfb73680b1b731025cb72c2bcdb6d6d500b6c77fcdb6c674b3b6aaf19db695bcbeb690e62fb6520438b65173b1b627fae1b61a55e5b5e00b40b5b89507b591b622b55e8e65b55d8639b5037538b4f09704b4df0c9ab4c04ba0b4b9f531b445be3cb440e7adb3e75316b3b99276b35d7c27b358a598b334bc0cb3052fc3b2e322a0b2d65c45b271c9d8b2338202b224e52db2116068b20453a0b1ea967db1e007b5b18a47c3b1857134b17b3a4fb15deeafb1591820b05f4622
  | 6, 19 => 0xc4472eebc3e14e01c372798ec329394fc31ec617c319ef88c2f55b28c2d94399c2d6190fc24164b4c2171c6cc1a61b66c1a144d7c14c0dc2c14110b2c0a0f7aec0730539c03bf0ebc019fe14bfffe284bffb0bf5bff9fabcbf94ae4dbf8fd7bebf67a6ecbf0e0bb8bf093529bf0114adbef9630dbef48c7ebe9092dbbe79430ebe677f8ebe5946f1be547062be3faa1cbe0443a8bdfaae7bbde482a3bdaedf40bd6a7a3ebd230321bd12038bbd0d2cfcbd0b936abcd50dd3bcd3013cbccff323bcc552a3bcc4c21cbcc07c14bc6e3968bc22c68bbc1deffcbc08834cbb9412d1bb63e56fbb4a9375bb45bce6bb0f0054bafaa3a0baf0133aba93aa08ba704d6e
  | 6, 20 => 0xcc9eace5cc4a31becbc142decba7ce20cb6df84ecb5d1137cb583aa8cb506c40cb393a0ccb2e60fdcb08d1e1caf02a97cae68d00ca4a10ecc9d74775c9d5535ec9bd63bac9b1be75c9ace7e6c999f352c98d3df3c9708381c96acee8c95f92b3c9530818c9235c9ac91f74fac8fa230ec8f81facc8f39197c8ed24a0c8944746c86b47e8c8228508c7ae84afc79bb5abc7766985c734d089c727e842c72311b3c701ed41c6d5942dc6d48c04c6850dcec680373fc6797ddec63dd1f1c6264c91c6023270c5f72b73c5e30647c5cddd7ac5aa7e8dc58c7f2cc55c0cadc4ff1785c4faccecc4d6bce6c4d1e657c4a9b585c47b5521c4779213c472bb84c45c9427
  | 6, 21 => 0xd4b70d36d48aa601d4775dfbd46d457dd4686eeed45d1269d459ef53d3f53553d3f4055ad3cf3fa7d3ca6918d339a877d33187c3d32cb134d317eaeed2e0b655d2d3135dd2b6a518d2b0e3ded2a86a6bd2a393dcd2502e8fd23cf821d221c527d210fc35d1ef9952d1b046e6d17856c1d1738032d15eb9ecd101aea7d0faf1a8d0b01f88d074e8c4d05624b1d05607b8d0514e22d037b2b4d032dc25cfef02f3cfe3d1eccfd8dc8fcfd2f18acf69d0a3cf5cfc83cf4dad23cf2b36e4cf266055cf125e7ecedbb03fced6d9b0cec3197ece82f53fce78ea63ce3e0caece0f06f8cdef792acdeaa29bcdd762a2cdd2c2c5cdc35096cdbe7a07cd4b8f6accb8ed68
  | 6, 22 => 0xde435dc6de1ab33bddd04e06ddc13115ddb46de8dd71fedadd5c3f80dd35d46edd0fde50dceac13fdcc80b3bdca93faadc5a9503dc461032dc4139a3dc2d8da2dc1ae5c0dc1624c5dbb468e2db1ca8eeda93e94dda6c60ccda669169da52be1ada20fd11d9d7ea41d9bb4c3ad9a41d9ed99f470fd996f0c5d959d3a8d9553071d93613f3d929f383d90ce4bad8966b95d8262176d824b08ad81dee5fd7f8b3b1d7e7aeb6d7b9b061d796a1e3d7923d28d791cb54d76f9659d6fb77a1d6f2557fd6ba81aed6440d53d643bd40d63ac7ced635f13fd615546bd6146af8d60a50fcd606e91ed6057a6dd602128fd5cc0dd4d4ec38ced4eb5da4d4c52b36d4c054a7
  | 6, 23 => 0xe6fdb8a3e6ebf9e4e62d59e1e5cff3aee5cdca2fe564031de55c07f1e5520ea9e5284986e51ad9c1e519465ce4f7b1d9e4f2db4ae4a15a4de4667769e45355bde44969a5e3b4cbcfe3374a6fe332cd99e3033faee2f67c81e2cb21e3e24a46b4e2457025e23b14bfe2316e4ee22ccfd8e2216d29e1cc03b7e1aadd64e1a27677e1995538e1881ecbe183483ce17d2f3ae13be9d2e0f80baee0eec47ce0e26066e0dd89d7e0d7b809e088d8f7e0679121e01b62bfe017c1e3dfe7e13fdfe68df5dfe30ab0dfe1b766df795fb5df182a23df177e86df1173ffdf09ba00df0656dbdf04e371defab84fdeaace80de91da4ede8e4a43de840743de6c021cde6299e0
  | 6, 24 => 0xeec5789cee762d9cee6a6aa6ee6432c6ee18207bed8e2919ed842eefed758f18ed6ebfd1ed6c35b0ed675f21ed5060e8ed386197ed369c59ed2e2fdbed0e4761ecf39d0aecf15305eceec67becd52153ecb1c5c0ec744041ec490353ec12c2e9ebf9f575ebf51ee6ebc2586cebb26d4ceba196f5eb7e8e9ceb57be99eb4acfb5eb4889e1eb361f4beb35320ceb305b7deb175e51ead30ed0ea899a93ea5ce85aea39c072ea02bd49e956db8fe90321a8e8c1b4dee8b741dde8a92d41e8841982e8795908e82a2717e8255088e8200fe9e80b489ee8075f5be7ec2142e7d21f19e7b5ddbae7a245ebe78c554de7877ebee778ff23e77410a4e7637bc2e711370a
  | 6, 25 => 0xf7bd5c04f7972928f7346fcef70d464ef6ffc449f64b9a79f6447e84f61e393cf5eea507f55e3373f54bdfa8f5460c5af54135cbf5407cf9f51ca306f51a28f7f5155268f4eabdccf4ddc75ff4a7a398f49f2e25f497fd62f4925bacf43a2d60f3c50259f3a6415ff3770f2ff364a170f34792a7f3387e0ff315c959f2dcc044f2b8d6b8f295616cf260b64ff23739f3f235aba3f233619ef230d514f228c9d0f225bbb7f223f341f220e528f1bdb5b0f18b11ecf16eff62f15b8343f14ef6d5f1098be0f0e10132f0dc2aa3f0d3704bf0ac966ef07b4f50f0782de4f042964ef009d10ff006c2f6efe664a8efd66769efb47e92ef498f59ef43a7f4ef161545
  | 6, 26 => 0xfff43123ffea3b20ff994231ff8fc3baff753840ff5135bffef176aafecf6489febae1bffe7d8205fe77a239fe32bd06fdf21ea0fdd6de46fdd207b7fda1cc95fd704c07fd689533fd66c216fcefcc91fce7d46cfcd6b6e8fcd1e059fca48562fca47da8fca36931fc4496c0fc15fb48fbe70b42fb570f74fb2b1d68fa95c269fa828b92fa6f5757f9d940d4f8df84c8f8daae39f8a6b009f882fecef87e283f
  | 7, 0 => 0x27797ab8270b996a25f3c55f249d61082476f5f6245bffc02169762d21649f9e210762e82094c3432061a4831f67255c1f65d2121dfc70dc1c30686f1c2d5a561c2b91e01c2883c71bc5544f1a901e091a053ebc192361bb1715e600163fe2eb15ba0beb1589951915862d3b1550288014fef9e014446f53134e83c412b0cbe0125ffa721227ae8810f79ade0fd568ce0fb6f6d10f63a6900eb3e30d0e5af45c0d6ebd470cc750e90bd6e5ff0bbf8ee70adc55540a8b09b9093102920921fd800911589f090c82100874fc7306a72c5f058c315d0489176f0458878d04560103044cb8d60447e24704289bb0029e0a340259b6e90239403801dfea1000591830
  | 7, 1 => 0x58550ce056c9611c56c48a8d56132c0154a8fd2553f5649553f08e065391208553476869528250555194a126518fca97505612b14c71e21e4c2eb4744bc13e3c4ab5f99c4ab1230d4927b58344c40fa44442ab3143e5a6ea429830fc4238598040d654c540d17e363e9b48293e7591563e70bac73dee5dfb3de9876c3d5622633c55fb053bc27ef03aa3cb873a9ef4f83a63065a385ec8e5380242eb37bc70d837b9a1d834c5507734996d14348885fd3483af6e3416765831b4efc031a80ded31591f8f3060454f2f4c6a262f4793972dd9fd012dd52a4b2d67b4132ceb79cd2c72e1272b7939922acf4e2b2aca779c2ab4762927a96b342784bbb7277fe528
  | 7, 2 => 0x8dd355718da572488d65df398be91fc38b8e71108841fb15883e11d287dd5a2f8749fe0e8747e9818616d16284d4feab83f3b09a83863a6282fcbece82afb0b181729c49812576f380ae66f5809e43987fad04137cdff2217c4cd73c7bd9fea57990861f788f6c3177597b3176717a45766ca3b67522eb4574be4a5f7493c4e0734caeea727426a7721fbe9c7025b56a6eaf9cda6dc3019c6d7f33c86d380ad06b26dd0e69e870ec69e39a5d69c0e2516993399b696d0a13670c46a466b0305564a5569063526a75634d93e66319122060f1bb2560ad68995f90f1ee5f4ab62b5edd3ff35dd5096c5dd032dd5d06a59a5cf4d2525bafac8c5a1cbe715a1c0919
  | 7, 3 => 0xb735e428b6520438b5f0be62b5495204b45d1aefb2ef4dd7b2a3e9edb20d95edb1857134aea9c3a2adb9122bad958a07ace314b5acde3e26ac759e7dac70c7eeac3238f6ac2d6267abc163c1a9415935a876d14da7d41196a62f7472a60b8ae6a6025012a5a38837a57b7dfea576a76fa477e773a3ff4a9ca3954a7ca35c853da332f468a30732c0a2965c22a25b8bc3a1738f4da15648f7a10c80aea0379c479f150c9a9e6661649e27559d9d1f6fec9bc0aa1699c27078997946b999132926990e529798b6b74b97f40e7b9655f3dc961dd6119552906e92cc13e3929fdabb925c6e2e92590b099257979f91e1053f9113e543907948c5903d756d8f8041d0
  | 7, 4 => 0xe0842ea5e021f484ddc13115ddbd1ad3dd36efa1dceac13fdc3b20a1dbc30ec3db5d54bbdaa0882dd9ec5d2dd9921e6cd929f383d88f1b14d7bb76b2d50c53cbd4c52b36d4c054a7d3d117a3d2dbdfc6d2b6a518d2502e8fd23793b9d21de9c2d1d8a209d1b046e6d0fd7416d0c84263d0c36bd4cf831c9dcf7e460ecdef792acdeaa29bcba80f32cb321019ca1aedeac83e44ebc75c9e4cc6d05b76c6c04e3ec60e5da7c5700b44c1c86a5bc1a9de74c1a61b66c1a144d7c0b515ecc0022485bffd4df6bfbccff6bf94ae4dbf8fd7bebf67a6ecbe913716bda93293bda45c04bc640ccdbc5f363ebb78fa15bb32ccfbbad0695abacb92cbb9cc79abb94e8442
  | 7, 5 => 0xff7f26a1ff13f26afe95579cfe8d4fd5fe78a72afe6c860cfdedc52ffdd6de46fdd207b7fd804ef7fd61eb87fc4496c0fba20aa8fafda435fac9d792f87a1212f87470a8f7ceb243f76bf9e9f6b04679f6a95330f61500dbf497323bf3c50259f12da906f128d277f1098be0f0dd32ccf0dc2aa3f009d10fefa8af33ee82f3c0ee6432c6ec490353ead40492eab7ce76eab2f7e7ea42dbb7ea3cd0b4ea1dd9a0ea01995be864a89ee7ec2142e4f7b1d9e444800be3671ea8e2ff063ee2496314e178226b
  | 8, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bcf831c9dcf7e460ebc640ccdbc5f363eb5f0be62a967b5099d544d899374a8b29113e5437d6da2187a230fa47407ca1a6ecbae435bafac8c43cbfcf33d56226314446f53104786800f0260ba0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0c0f0c0f0c0f0cf050f050f050f05f0f00000f0f0000b030b030b070b07f0f0f0f0f000f00f0f04040f0f0404f070f070f070f07
  | 0, 1 => 0xb0b0b0b0b0b0b0b0000f0f00000f0ff000f000f000f00808090908080909c030c030c030c03a0b0a0b0a0b0a0bc0c0c0c0c0c0c0ca000a000a050a05
  | 0, 2 => 0xf0f0f0f04040404507050705070507f0f0f0f05040504a000a000a000a00f0300000f030000a0a0a0a0a0a0a0a3030303030c030cf030f030f030f03
  | 0, 3 => 0x70706060707060690909090909090900000000f0f0f0fa000a000a0f0a0f0000000000a000af0f04000f0f0400f040f040f040f04808080808080808
  | 0, 4 => 0xb0b0b0b0b000b000000000000f000f40404040404040400c000c000c000cc0c0c0c0c080c080000f0300000f03a000a000a080a08303030303030303
  | 0, 5 => 0xf0f000c0f0f000c70707070707070700f000f000f000fa0a0a0a0a050a0540f040f04040404606060606060606505050505050505d0d0d0d0d0d0d0d
  | 0, 6 => 0xb080b080b080b08f0f0f0f0a0a0a0af0f0f0f0f040f04b030b030b030b0300000000b0b0b0bf0f00000f0000000000b0b00000b0bb000b000b000b00
  | 0, 7 => 0xf0f0f0f0b000b00f0f00080f0f0008b0b0b0b000000005050505050a050a406040604060406807080708070807a000a000a0a0a0ab090b090b090b09
  | 0, 8 => 0xb0b0b0b0b0a0b0ab0b00000b0b0000a080a080a080a08f0f03030f0f03038080b0b08080b0ba020a020a020a02f0f00000f0f000fc0c0c0c0c000c00
  | 0, 9 => 0xf0f0f0f05050404c0c0c0c08080808f0f04040f040404f050f040f050f04f0f0f0f0f080f088000800080008000000f0f00000f00c040c040c040c04
  | 0, 10 => 0x303030303070307f0f0f0f0f0a0f0a00b000b000b000ba050a050a050a05c0c0c0c0c030c03f080f080f080f088000800080a080ac080c080c080c08
  | 0, 11 => 0xf0f0f050f0f0f05f0f0f000f0f0f00f0f0f0f03000300f0b0f0b0f000f00f0f07070f0f0707707040407070404f020f020f020f0240f040f040f040f
  | 0, 12 => 0x70007000700070000f000f00000000a0a0a0a08080808103010301030103e0e0e0e0e0e0e0e003000300030003f0f0f0f0a000a00a0a0a0a0a000a00
  | 0, 13 => 0xa0a0a0a0a080a08f0e0f0e0f0e0f0ef030f030f000f00f0f00000f030000101010101010101c000c000c000c00f0f0f0f00040004000030300000303
  | 0, 14 => 0xf0f0f0f0e000e00505050705050507f0a0f0a0f0a0f0af000f000f0a0f0a400040004000400e0c0e0c0e0c0e0cc0c08080c0c0808f0f0c0c0f0f0c0c
  | 0, 15 => 0x504050405040504000010100000101f000f000c000c00500050005000500505050505050707c0c0c0c04040404f0f0f0f0c0c0c0cf000f000f040f04
  | 1, 0 => 0xf0f00000b0b0000e0e0e0e0e000e00000000000030003a0a0a0a0b0b0b0bf0f0f0f0b0b0b0ba0a0a0a0a0a0808e000e000e000e00f0f0f0f0c000c00
  | 1, 1 => 0x505040405050404a0a0b0b0a0a0b0b505050507070707f0f00000f0f000a505050505050404c0e0c0e0c0e0c0ef0f0f0f05050505c0c0c0c0c0c0c00
  | 1, 2 => 0x3030303030f030ff0f0f0f05000500f0f0b0b000000000000000070f070ff0f05050f0f0505f0f0f0f04000400f0d0f0d0f0d0f0da0a08080a0a0808
  | 1, 3 => 0xf0f00000f0c000000a000a000a000af0f0f0f08080808202020202020202f000f000b000b00f000f000a000a005050505050f050ff0f0f0f0f0c0f0c
  | 1, 4 => 0xf0f0f0f0f0f0000f0b00000f0b0000f0f00000f080000e0e0e0e0e0a0e0a505050504040404f000f000f000300d0c0d0c0d0c0d0c303030303000300
  | 1, 5 => 0xa0f0a0f704070407040704c0c04040c0c0404f0f0e0e0f0f0e0e007000700070007f050f050f040f04f000b000f000b00f0f0f0f08000800
  | 1, 6 => 0xb0b0b0b08080808a0a0a0a0a0a0a08505050505000500a0a0a0a0a0f0a0f705070507050705f0f00000f0a0000f0b0f0b00000000f0f0f0f0c040c04
  | 1, 7 => 0x505070705050707f0f0f0f0f0f0f00b0a0b0a0b0a0b0ac0c0c0c08000800f0f0a0a0f0f0a0ad000d000d000d00f0b0f0b0f0b0f0b300030003000300
  | 1, 8 => 0xa0a0a0a08000800000040400000404f0f0f0f0d000d00a000b000a000b00000000000050005f0f0c0c0f000c00a000a0008000800e0e0e0e0e0c0e0c
  | 1, 9 => 0xf0f0a0a0f000a0000000000c0f0c0ff0700000f070000f0f0f030f0f0f0300f000f000c000c80b080b080b080bf000f030f000f03303030302020202
  | 1, 10 => 0xb0b08080b0b0808505050505040504d050d050d050d050000000030303030000000050f050f80808080b0b0b0bf0f00000f0f000c505050405050504
  | 1, 11 => 0xf000f000f0c0f0c707070704040404f0f0f0f02000200f000f040f000f04c0c0c0c0c0f0c0f0000000000c000cf000f000f030f03f0f0f0f0e0a0e0a
  | 1, 12 => 0xc0c0c0c0c0c0c08f000f00080008004050405040504050000000030f030fa0a0b0b00000000302030203020302a0b0a0b00000000f0f0c0c0f0f0c00
  | 1, 13 => 0x5050505f0f00000f0f000500e000e000e000ef000f0005000500f0f0f0f07000700008000800080008f0f00040f0f0004f000f000f050f05
  | 1, 14 => 0xa080a0808080808f000f050f000f05f0c0f0c0f080f08f0a0f0a0f080f08a0a0a080a0a0a08f0f0f0f0f030f03a0a0a0a0a0b0a0b005000500050005
  | 1, 15 => 0xf0f0b0b0f0f0b0ba0a0a0b0a0a0a0bc0c0c0c0c0d0c0df0f0f0f0f050f05f050f050f000f00f000f0003000300f0f0f0f00000404a0a0a0a0a0a0b0b
  | 2, 0 => 0xc000c000c0f0c0ff0f01010f0f0101f0f00000f0f0003303030303020302303020203030202f0f0f0f030303038080808080a080a0000f0f00000f0c
  | 2, 1 => 0xf0f0f0f0e0c0e0c505050505070507f0f08080f0f0808f0f0f0f00050005f010f010f010f01f0f00000f0500000000f0f00000f0a808080808000800
  | 2, 2 => 0xf0f0f0f0f0f0505f0f0f0c0f0f0f0cf0f0f0f0d0d0d0d004000400040004f0f0f0f0a080a08a000a000b000b00f0f00000f0f040400f000f000a000a
  | 2, 3 => 0xa0a02020a0a0202f0f0f0f0f0f0c0cf0f00000f0f0505000000000000303000020200000202f0f0f0f0f0f0a0af0c0f0c0a080a08000050500000505
  | 2, 4 => 0xf0a0f0a0c080c08f0f02020f0f0202f0f0a0a0c0c0808f0f0d0d0f0f0d0df0f0f0f0f0f0808f0f0f0f0e0e0e0ef0f0f080f0f0f08000070700000707
  | 2, 5 => 0x1000100010001f0f00030f0f0003000000007070707f0f0c0c0a0a0808303030307070707f0f0f0a0f0f0f0a00000000000000fc0c0c0c0d0d0d0d
  | 2, 6 => 0xf0f0f0f01010101e0a0e0a0e0a0e0a000000000000505f0f0f0f0c080c08f0f0f0f07070707f0f0f0f0f0f0303a0e0a0e0a0e0a0ef0f0f0f0f0f0f0a
  | 2, 7 => 0xf0f00000f0f0303c0c0c0c0c0c0808307030703070307000000300000003f0f0f0f000a000af0f0c0c0f0f0808f0f0f0f02020202f0f00050f0f0005
  | 2, 8 => 0xf0f0f0f0a0a0808a0a0a0a02020202f0f0f0f0c0c0808c0c0d0d0c0c0d0df0f0f0f00030003f0f0f0f000c000cf0c0f080f0c0f08200020002000200
  | 2, 9 => 0xf0f0f0f00000303000000004040404000000500000005303070703030707f0f0f0f0f0f0e0ef0a0f080f0a0f08105010501050105f0f0f0f0f0e0f0e
  | 2, 10 => 0xf0f0a0a0f0f0a00f0a0c080f0a0c08f0c0a080f0c0a08f0f0f0f0f0f0f0ca0a0a0a0a0a0a00f0f0f0e0f0f0f0e000000001010101f0f0a0a0f0f0808
  | 2, 11 => 0xc0d0c0d0c0d0c0d002000200020002f0f0c080f0f0c08f0f0a080f0f0a08c0c0c080c0c0c08000000002020202f0f0f0f00000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40401980802003
  | 4, 0, 0 => 0x38101a1f4020343c1d402024381b403868320940b8041a1840b8040c0d4038041a1640a8101214401040260f401010120840203424114010401e0e4038101a0c403810160a40381012084038040c054
  | 4, 0, 1 => 0x2034122b403834540e4020401e26400864121d401010200f4038101618403810162940b8041a284020344e1840208c282640202442264010104a2440101046144010484022401010122140380432204
  | 4, 0, 2 => 0x3810203740083412334010d8083440b8041a0941a80432094010101e3440202460334010c8200f40386412314010041a2e4010040a0940b81012304010bc24204038041a2e4038103c2d402034122c4
  | 4, 0, 3 => 0x20401e274010101e424010101a2a420834801841f810200f4038101a2a4010f8121841a81012144020f46018402034123c4010041a184038101a3b403810123a4038041a1840202472264038101a384
  | 4, 0, 4 => 0x38343c0e403804980940b810602040b8681a09403804322e425810804a4069003049403804000d401010902e41f8101e344010102047401010681840101068294010401e4640381016454039101a434
  | 4, 0, 5 => 0x38041a504278041a094038109c3040380432184010f812124008345c1d4011341a094038040c1940b8041a2040b80432094039341a0940101090184038041a454020c04033401010002540101020254
  | 4, 0, 6 => 0x2024a226402034a612403804a40d402024562d40101012514038101a1e40b8341231401010464a40380432284020d02426400834301d4010bc12184010bc122940101068124038041a4e4038345c314
  | 4, 0, 7 => 0x10102857403804302d4010242422403810a43440380432094020404e1242b0080834403804125540202c241d40b804122d403810a8204010101e2440383430314038045c2d402034541d4010101a1e4
  | 4, 0, 8 => 0xb8041a2e42e810200f41a8041a094020347a3742581080144178242426420824281b402170200f40396c1a5a401010b20f403810542d41f8106812402024a81d40b810125840100432094
  | 5, 0, 0 => 0x2060402d332810522016999404040499428a36038101230502034120f0ea81c080d2299140e320683c40a022f0108018503834c64507281c080d1298940e010686052a61020341e2052083412123028080812210814045f0202424a022f01012255
  | 5, 0, 1 => 0x1010126a12a81c080d17081404360202494a07020645c255038101a230c281c080d118a5404040488c28a02020241e3050381032091728101a09050754d2040682424a070203486685010c81a630c281c820d0486140e410682452a070200012675
  | 5, 0, 2 => 0x3810d44531281c020d0483d404410682430a020203412255039c0080d37a808820d048a540e043714028a04068241e6650101c081007a808084035061404320683c40a02021b424205038f81a0909281cd80d0908140e040c1ac5aa0702194402d5
  | 5, 0, 3 => 0x3834124614a81c080d3909540e040686054a36038041a095011b01a121029041a090c0994080d048944ca070203c68305208341229132808080d2006140e04048585aa02020345c205038101a7107a808080d11861404040688c52a072082424145
  | 5, 0, 4 => 0x38101a7a17281c080d228954f2320690024a07021e0121250110412120a29dc080d048614ee040682452a07020945a245038101a093b2808e004069bd4080d200604ca07021d44614503910080d22a80808740484940e040c824e6a07068248c185
  | 5, 0, 5 => 0x381098090928081a093283940e0402824fea0702018d46f50b810122916a90412120a09940e0406860fca02021f4126550b8101a2510281c122e1683940874048484ca1702064122550b8101a093e280808230905140809078f460a0702034127b5
  | 5, 0, 6 => 0x38100c1912a81c080d430614080d200490aa07020341284502034123d12aa0c0e04048c1404040682504a070201902185038100c8114a80808050908140809350484ca800203412185400101a0914a848402d0707540809090904ca0202040120f5
  | 5, 0, 7 => 0x1010124a172a240e010682540830090803aa070202452555011780818102808bc041488142e040682428a04068248a265038041a2814a81c640d0489540e0406a2030a61020341225503a1c1a0f1029041a090906d40e04068dc40a070201816125
  | 5, 0, 8 => 0x10101a880c281c08190486140e040c82452a07020346812503834461207281c1a094683940e042918c28a02020350c185010101a0942281d180d0484940e040682516a070203514185020345c250ea81c640d200614085c0684840a04068245c1d5
  | 5, 0, 9 => 0x10101a0947a9e4080d3d04940e040803c5aa07022441a2550203520200ea81c8c12100b542e040684840a0702130128f5258101a4009280808093785140432068244aa0702064302550b810320909281c0809470b540e2f0682430a071783412295
  | 5, 0, 10 => 0x10101a18102808080d148814080d0486128a0749834128f501010320914a85c0e01068254040d118481ca07008345c255038041a09172809180d0484952404068244aa04068245c665010c81a400c2808081007849404043506040a02021a852205
  | 5, 0, 11 => 0x203430201328101a291009946c040682532a00010104614402034242019a81c080f1698940e0f180801ca56020344660506824246024aa60080d0925d40e700203486a8c06824242650698c300e0ea81c0806351fd52c040282452a95020341e205
  | 5, 0, 12 => 0x3834126f07281c080d3d06140e0404850fea070683c8c9c503864122507281c089b0908141a0f100383aa0702034a02553c8101a4032aa600840090b540e040483c5aa02022681218501011340914a81c1a090c12540e0d048a492a3f020341e205
  | 5, 0, 13 => 0x2048282013292c0e040492940e04371a88aa0717848402d50101000091728100c0d1287540e04069384aa070203430a05380101a450ea81d3e0d0486140e9f0682452a0702024142d501010241410281012124f09953a040690024a0706894400e5
  | 5, 0, 14 => 0x20347a181028101a3d148814ba040684840a07020341e245038101a6322a81c08091806140e04048c052a7702034c6185020341e271028081a09378394ac070208c28a170083412255038041a121728080809078b54040d0486092a020682452495
  | 5, 0, 15 => 0x101148090a281c080607851512040682546a071903430205038c81a2910280808090c129404040492852a070228824205220101a180ea808080d0c28140e0406a844aa610203430205308101a291028080863090914049f0682430a024f83412295
  | 5, 1, 0 => 0x8081007a008080d3191555004068245ca04031a88a1d503864121207281c1a12100c5500040698c30a560101046145538101a400c281d4c0d0788140ea50682430a4f02034121250203430250ea81c02060689540e0406a9030a4b01010124a5
  | 5, 1, 1 => 0x10101aa40c281ce00d568a542a040682424a80020341e205010c81a18102808640d148814040d0791840a07560101a2e501178080932a81c0809252ad40e0d228801ca07022a812a3503811521210281c080d2388140e040c8a04aa040486094265
  | 5, 1, 2 => 0x2034122957a81c020d0c09542e010682424a040483c7a2d503834127f07281c0806240a54080d318b83aa02021f424205038041a090c281c020d048a540e04068255ca0202138d4125012941a090c281c080d21861404042c82424a3f020241e305
  | 5, 1, 3 => 0x2034e4290ea93c080d04a3d4ac040698040a070203c40555038101a0959a81c0204068b940e04290344aa07590341218503ac81a0914a808e00408049408b10683c40a0202024241c50b8101a0951a808080d23881560040682452a07220101a655
  | 5, 1, 4 => 0x12c81a090c2809640d048a545e09090b43aa07020641e205038105c2516a81c0809170b5404010682452a07008181a12502024241c1328101a095a06d46c0d049801ca0d048941c1d501274080925283424200709940404049a8caa04069c8301d5
  | 5, 1, 5 => 0x1010122e16a81c82093504940e0406adc40a020200012185020341265132808bc410484941a0f1e91840a02020401218501010200914a81c080d04ad940e04480805aa070682424225038241e4618281c0c0d0783940e04028256aa00038041a2e4
  | 5, 1, 6 => 0xb804080d04a81c820d0484940404028256aa35020341229503834124612a81c0219068254bc41048484ca07380101a165068f42420072834120f230754ac070205040a0702034e46550204024b80ea81c080d048a940e010684830a022f01046125
  | 5, 1, 7 => 0x2b008081410285c0809128b540404119a824a02022e812295038101a4022a81c08b91808140441049a824a04068a04a1d5068248a0e0ea81c1a0f0c03940e040688c24a0702034128d5010101a095b281cc6181683940e04078c138a890203412b55
  | 5, 1, 8 => 0x10101a23092808080d04a3540e3e048605aa7902035781250005c020d04a184080d04995404410682424a025d8100a09520824d412132a00080d0489540e040689538a07078805a0e5010108012122aa0080d04861550040682452a040683d381d5
  | 5, 1, 9 => 0x381012252aa81c080f1808157c040690030a022f010126f50383412a307281c020d140954820d048484ca02020348045501010c61825281c08063505940e04030945aa04068244e125400101a400c281c08520a0814ba040802424a07020357a205
  | 5, 1, 10 => 0x3810120b09281c08190489546c07020c040a040683c401d5010c81a0932aa6184040684940e04029f040a07020343c6b5012b0080d0c2808080932b0540e0406b0030a07008101a18503810161231281c080d04afd4080d118484ca0702034242a5
  | 5, 1, 11 => 0x2034126061a8080809351bd40404068257ea0404a405a1d503810302516a83430200707541a29100383aa1702024242d502034c618332808080f1808142ebb0203412a07020344a205038101a0937a81c88040c0b540e042c8341ea072203430685
  | 5, 1, 12 => 0x3810128e62281c020d1404940e010683c40a02020344a205010101a0937a8101a0f10199404040c8244aa0702048b0205010401212072959640d0498140e04068b8d0a00038041a184010101ac00c2808088104861404044082452a070201868125
  | 5, 1, 13 => 0x3834306b07281c080d391bd46c5e02024c0a360203412c7503834ca2007297808121009940e04068618ca020804c1212502024302d13281012291689958a040682452a07020341e2e502034126f13281c0863170b540e320688c24a070202424555
  | 5, 1, 14 => 0x10141229072808086a090814080d04af43aa04078f460205010102420122808640d118494042f0484848a07048945a0e5038101a4510281c080d4108140e040485186a020232412125038348c1810281c1a461488140e040c82424a07020341ec85
  | 5, 1, 15 => 0x21701a0907a81c080918095404040484996a043504840265400101a18102a00080d1488140e040682594a020206412125038101a093fa8000e04068a9004040803c40a040483c601d503834121607281c080606a3940e040698c54a0429024281d5
  | 5, 2, 0 => 0x4c0101a400c2a60080d200a54080d048943aa040684840265038c81a0937a81c08101804940805049f03aa0406848c81d5308101a0937a8101a3d1288152c040282424a02020348a2054181c0830102809980404849404040485186a020203424205
  | 5, 2, 1 => 0x2268121213281d3e0d0491540e04031a814a040684840ce50b834122907280808400c1294080d170803aa07020343c185038100c6a07a81c080d470614040406824fea07020351e205038241e4616a85c080d0483d550040698c30a0766834122e5
  | 5, 2, 2 => 0x3b441a0909281c080d04b4140e01068244aa70020605a1d50381012122a2a600840090514080d04894cca070203d382d5038101a0921a8d99e04068254086a091883aa0219034126f5038100c0d07a81c080d078dd40e040c8a440a07020a04a2d5
  | 5, 2, 3 => 0x2034122969a8000e040584900e04318605aa07381101a185010100c0d07a81c089b0483d40e043a824a8a61020342420506824244913281c080d1716940e043720430a04068f424205038101a0969281c080d3889540e040482828a04068241e335
  | 5, 2, 4 => 0x1011aa0914a809a20d0484940e7002034b4a020203430685010041a0912a8101a40093514040402824c0a04068248a1d5038101a0f0c2a7c1a0909099404040483c28a9602034121854b0101a0914a81c080d171ad4ac04049805aa040682430d35
  | 5, 2, 5 => 0x3810142016a808080d2019540e7006ab424a020218c302d56c0101a0963ab441a090909940e70021945aa070203412d75038101e2016a81ce004068b940e930206412a0202048409e502024244a13281c080d04b594040431a0430a07080341e0e5
  | 5, 2, 6 => 0x10101e2016a808e004068b946c3206824c0a320684840265580101a0909281c081007ae14040406825aca02020249029503840260d07a81c08062404940e010682424a3602024282652e8101a0907a808080d0786140e18100b41ca07148805a0e5
  | 5, 2, 7 => 0x4c034801207281c1a09078394080d391143aa04030341e3d502034e4120ea81c08300c08140e04180a440a07068241e315038681a0914a81c0275068254080d04a3c3aa0406825202651a8101a0912aa00080d2704940e041a0c024a020236412125
  | 5, 2, 8 => 0x400101a0932a81c08dc048494080d0c0803aa790203424975010101a0951a80808182508140e0d048281ca0702018d42e50206412290ea8101a340907542e04068b84aa02008341212503b341a090c28101adb0936942e04068245ca07022a4120f5
  | 5, 2, 9 => 0x5903412121329e40840090b5404040802424a0700834128f501034120f07281c080d568b940e13068241ea07700101a18501011be09092809120404851404440204024a070203412de50001c08092a2374080d0908140e04030144aa04048f460125
  | 5, 2, 10 => 0x38101a182d28101e3d100b54080d04a39c6a070083452205038101a0f7128101a18101994080d14880cca04080242426503804320914a8101a0905385404042c84840a3f0203c6020503a1c1a12102811be09090994080d078f430a020200012125
  | 5, 2, 11 => 0x48a45a0e0ea8101a121039140e04048945aa073816c1a2e50a8101a093fa81c080d0c25d40e0406acc40a040483c5a1d5021d428200ea81c080d1403d40404048505ca0702034306b5208341240092809c0040686142e0406824e6a350203412125
  | 5, 2, 12 => 0x3ab0080d22a834120f1e839404040699440a071f024242d5038101a090b28080e041a04940e0406b9c24a80020344612501011cc090c281c080d7288140e04200605aa07020b8402d5010100a090c28080805048a540e0406900dea090c0b41c1d5
  | 5, 2, 13 => 0x38101a25122808080d201bd4080d319143aa02020403020501010202910281c08810918940e0d0908044a02020244a2d50383c8c3010281c08aa048a540809078b4cca02020343097502014122913285c0806068954040406860d6a07020342c255
  | 5, 2, 14 => 0x3824ca2d07281d3e0d0499540e0d2309440a07068b84a0e51a810320914a81c1a091703940404068242ca0d07918401d5010101ae709281c6012100394ac020202494a07020181a37501011d00909280808400c0b54960406824c0a950203424205
  | 5, 2, 15 => 0x540101a1810280808091a04940e04069c82ca07020351a205010c8200909281c0809410b540e5e020401ea073824c1a1850b8101a1812a81dd20d0484942e040682430a072083424205380101a1813285c080d048a547e040684840a070201828255
  | 5, 3, 0 => 0x208342420132a74080d049814080d1384840a5d020402420502034122919a81c080d0799140e0404a105aa0202024281b50983424200ea92c0e040485140881048484ca0220834242050083412290ea81c080d568614040d048b81ca020202430ea5
  | 5, 3, 1 => 0x101020630929dc080d0908140809170b43aa02020242818501010121414a85c1a091283940e04080341ea07069182420503810128f16a8086405048a55305e0210024a0702034121e5038101abf102bac080d048b9408090a09836a0702034128e5
  | 5, 3, 2 => 0x10101a0947281c0818100b540e04148805aa04048503026502024282913281c5e090c0b540e2f048a45aa0702034de20501014121207281c08191288140e040483cb0a075303424205039c0b60d0c281c0819049f140e04450605aa4b0101012145
  | 5, 3, 3 => 0x381020185c281c081014ae1408091e8485aa0208048400e5038101a0f312810122e169994ba040682430a5d02034122954c010806a092a00080d0908140404080341ea07021a814625010348c1210281c0c0d128394045e020241ea070202428ab5
  | 5, 3, 4 => 0x6824801224a81c1a181283942e0d048481ca0702034120a501010126a07a81c080d09079404047602452a0706824523150381024202aaa58080d04895404040c0805aa02020a4402d54c0101a40092811620d0908140e040c82428a0202034de205
  | 5, 3, 5 => 0x20357a200eaab0080d0c07540e010283412a02021f41218501010fa0914a9e584040684940e9f06824dea0202034120f5038bc1a1210281c08190908140e060683c8ca07022f4602050b8101a2812a80820130908140e040698c2ca024e81012145
  | 5, 3, 6 => 0x38681a0912a8101a09303bd40e04069fc40a5602034129950203c60200ea81ddc0d0484940e0d318b81ca0702064127f502034120f132810200d078f541a3d2304840a0202034120a50384c1a090c28080809093b540e130682452a07020348a685
  | 5, 3, 7 => 0x790101a1250281c080d04bc540e042918c94a070203c5a24503810c64516a81c1a0f230614049f06824dea02660102420506824300e13283412290709940e04069c81ea042e0341e20503810282078281c08301288140eb20688c24a04068257e1d5
  | 5, 3, 8 => 0x80834092008089a0908140e0d0908092a0277034121250383c8c2016a85c080d0788146c040698040a0406894401d501011aa09092bac080d0486140819048943aa07020341e345540101a0932a81c08f40485140e040683c8aa0702035e6205
  | 5, 3, 9 => 0x38c81a0907a808081020049404040492024a022f010122e5038101a097ba984080d0483d404040484884a02023d812125010101a0978a81c08f50485140e9f0684840a0403204241d51b01c080d1a295808093005140ec20203430a025903446125
  | 5, 3, 10 => 0x3811360f10281c080d170954049f0684840a00038101a1e403910080d17281c080d04be1404c20203430a020218c2818503804122916a8101a0f100cd40e010689440a0702034125a5038101a630f28081a1210125530320690024a070086412255
  | 5, 3, 11 => 0x3c8101a400c29e4080d200a540404028244aa410682424da5020348a200ea81c1a2812839404040785040a96020345220503810ea30102808640d0483d40404049a85ca020202428ef501010244a1028bc1a090907540819048483aaf90203412125
  | 5, 3, 12 => 0x2034122e132808be04048a540e010c82424a5d020341e20501011f60914a81c121216889408090a3c03aa0406824fe1d501011f4121028080809328b540404068b84aa021b01028205038101ad7102808080d048b9404041804840a070683d380e5
  | 5, 3, 13 => 0x38101a5007a81c080d229ad40e0406825fca35020641225503ac81a1210281c080d390b940e0406860c8a070203452645038101aa31029581a093003940e0406bf424a020203520205038101adb0c2bf0080d04ad54080d04bcc3aa070083424205
  | 5, 3, 14 => 0x20181a0f0ea81c7c0d0486140e04069381ea020698c300e5010101afd092808080d6d861404040282424a070208c242d503810128d16a81d76040688d40e045483c40a0702018d4255038341e2007281c0806078c140e0d0788062a170203412255
  | 5, 3, 15 => 0x384c1a0f10281c08aa048494c204068245ca0406860d01d502035b6181328041a091287540805048484ca07021a83062503810d42931281c080606895404071782424a02590342420503a1c1a0907a8107a300908140e04048a4b0a070203412375
  | 5, 4, 0 => 0x2f0101229132810c6181687548209090b44ca0202024c09e501010461216a81c1a090940140e32068245ca0756010302d503bfc080d0c28101a09128cd404bb0203446a070203c601850101020121028101230090754040d078801ca0220824242d5
  | 5, 4, 1 => 0x103412128028080809350a540432068245ca02020243024501010122912281c080d0790940e04068604aa17020341212501010121412a81c08095f8b54080d078603aa35020641212503804081904a80808060689540810090804ca5e0202430265
  | 5, 4, 2 => 0x218c302d33281c080d04c05404440203430a020202424ea5540101a1210281c084c048a540e04030401ea0702094402d53c834801207281c0809378b540e040804940a0702034ca6850101080140c28101e20168754e004068b83aa0202024d4185
  | 5, 4, 3 => 0x2034121219a8341e3d1003940e040683e06b020203424a05038101a1610281c080d318b940e09078c01ca0202034302550083412120eaa54080d0483d404040682430a020203412295010100a29102810126a0c09940809350a44ca000380432094
  | 5, 4, 4 => 0x10101a6317281c1a0912839404320282424a0702034e4295038401a0f23281c1a09128c541a09078383aa02020341301501010126f16a80808100928147e04068241ea04078805a6650203412181328101a091489940e040684a08a07021481a0f5
  | 5, 4, 5 => 0x10c8201210281c0845100b540e04030351ea02498100a0953c8101a7a14a81012120a09942e04068a440a4b0203480185010101a1282281c1a400c03940ebb0206412a170206412295038345c200728101a098089940e04068d030a070203468295
  | 5, 4, 6 => 0x3a981a0907a80a0a0d048494ac5e02024c0a0702024fe2d5010348018072984080d048614c2040682452a02020d0242050101102121028101a091e8614080d048f452a02068244a0e502034120f13a81e0c040686140e042912840a078283412125
  | 5, 4, 7 => 0x38101a0f4e28081a090791953a040690030a0702034902e50ba4c080d04a8d80809300b540809128b43aa04090805a265038101a2812aa60080d201bd40e04068248ea0202024309e50101012294f28101a183587540e04068611ea070682424315
  | 5, 4, 8 => 0x22c41a0907a81c0806078b5524040682452a320682430265190341229132808080d0491d4080d048583aa070203cb020503834121284a958080935181496040682610a02020260e1250117808630c280808140c081404040a0a440a8002034120f5
  | 5, 4, 9 => 0x2e8101a18102974080d1488140e040688cc0a3f020c024205010101a0f4e281c0818169a14ac0406824c0a07008244a2d503810120f2aa808bc04078814087d048484ca04048945a665020260e1213281c020d0c0b940404068a04aa0706825080e5
  | 5, 4, 10 => 0x2b33c080d04a808080d3186140852049283aa070c824520e502018d4180ea8100c6a1487540809228b43aa070203c302d5278101a0914a81c080d200b940e040c8241ea0d048b81c1d501034121284a8107a12100b540404319a830a078503412295
  | 5, 4, 11 => 0x10101a0f102854080d048a5404048582424a040698c30265039c0082e16a80808092705153a040682610a792f01080125038101a095ba80a140d048a541a09078f48ca02020344660503834302007281c080d05081404043503c40a00010bc12124
  | 5, 4, 12 => 0x20341e201328101a0f1ea714040d0c0801ca02068a4400e503804121216a81c0810078c140e461804840a0709834302050384c1a2910281c080d170a942e010682452b0c0381012145011c0080d32a808080d200b940e047a9a824a0702024a8f05
  | 5, 4, 13 => 0x38040c0d14a8080809094414080d04861c8a040682452e4502034242069a810200d0787541a46090803aa0702034508f5038100c6a32ac3c080d5e0494080d04a383aa07022e412305038101a0987281e1a440686140e0404a8c5aa070203424575
  | 5, 4, 14 => 0x39c0080d46aa00080d048b94040406848aea07020349018503810125812a95808090a09940e5e0210030a07020001a2557e00808090a281e220d048495309f0690024a07020401a25503811e80960a81c120f16839404070208c28a960203424205
  | 5, 4, 15 => 0x3810120f18281c0809424494ac3206824c0a0719034c6185010101a0987281030201687540829100b43aa6102034c6185
  | 6, 0, 0 => 0x38100c0d228818000702014127c501034124009039800070203424645038100c0d0908180e040698c122564c008e0040684980e0429034c6186038101a09420498040406824244564c0101a090918180e320682424266400101a0909061900040682424296000101a0f1e88140f060203412126
  | 6, 0, 1 => 0x34122907075404040682425086038101a090945180e70020343068603810200d318498f2070203412a364c01c080d048619300702034122960001c080d048954ba0702034242060381024204e0b5a26070203412456000101a0907875404040682430206010101a0914881a26070203412126
  | 6, 0, 2 => 0x38100c0d049fd80e043a82428206010c81a0909099800070203480185038101a720911580e0506824240e68a81c080d048a58040702024304a60001c080d170814080d048485c1d64c01c0806350498080d04848d61d65381c080d048958080d09081701d6038101a090923d8000d048601c1d5
  | 6, 0, 3 => 0x3810121216bc18045e0218c12126038100c0d04bcd80e044883412126038101a120c08180e0406848522060101012120a081a2e07020341212603aec080d04bc180e5e02034120f6038103209090a580e0406824f4296010100c0d0908180e930203412256021d41a090909980f160203412456
  | 6, 0, 4 => 0x1b224080d048a580e043a8343020603810ea0d148818000202034801853cc08080d0484980e040698c246260383412124e03980e1006848400e60001ce0040c0b540e04048485b1864c01c08090905193a0702024302d64c008080d048619300202034122960001c086a09189400020203412255
  | 6, 0, 5 => 0x38101a093503d80e0437034121260101c1a12100398ba040682424206010101a120c081804040684852206038101aec048a580e040698c124560001c1a09328394005e0202424265038101212169a1a0407380101a126038101a09149fd86c07380101a186038101a18100b580e04068a4402d6
  | 6, 0, 6 => 0x3aec080d0483d80f0d02034c61860203412291287594e07020341245603834120f23081800020202424245038102012102e18047002034129064c00808090905180e10098342420601010c6093504980007020341245503810ea090927993a0702034121460001c080d04a0940e043703412456
  | 6, 0, 7 => 0x1b01c08060485180004049a82426500200080d0486140080020341229503812320d04849804043703412126038101a09093b58f20702034ca206038101a7d04861804040698c12126038101a7d048a580806049a8241d603810120f090b580e0406824a012603810ea120a08180e040682424e46
  | 6, 0, 8 => 0x3ca24080d048a580e04068251c686020181a092287580e040683c409c6038101a094235180e93021d41a09602034c60909099a040702034121868101c080d048a5804040682424d46038105009148b580007020341284500008080d0491540e09090605a0e60382424291683993a070203424206
  | 6, 0, 9 => 0x10341212100398000702034128f503810c6121689194e0406824242660384c1a0909081a340702024242d6038041a09148958049302034121262b008bc040484980e040698ce4126010101a0928049800040682424265038100c0d04a4180ecc02034242063c81ce004068618f207380101a296
  | 6, 0, 10 => 0x10d80809090b580e0406a6824206038101a630c08180e040698c52206010101a0927049804365d8101a0964c01c1a09090398000702034e4455038101a090946d80e040682430b86038101a0914ae180e0406b5412126000101a091707540e040698c24456038101a09388a593007021f412126
  | 6, 0, 11 => 0x5381c080d0c08194e070203452206038101a090910980e5b02034121267e01c080d0484980e047b034121268601c080d0484980f1d02034121260001c080d0c081400070203452205038101a121038980e0d07918242060101012120c12980e0406824251c60001c0819048a5400070203468125
  | 6, 0, 12 => 0x8f01c080d04a0980e930203452206039c0080d0c0b98087506824301d6021d41a091487580809090805a1d64c0081a090903980e04068a0242065401c080d048618c2040698c12126038101a092404980e5e02034122e60397808092004980e045c834120f62b00808093504980e040682520296
  | 6, 0, 13 => 0x8080d0c08140002020345220503810a409350499120702024242d6038101a630a0618ac020203412126038101a090c481912075d8101a0962f0101a121007580e040304012126038101a090947d804072083412126038c81a630484986c070203413186020341218168758080d048a45a1d6
  | 6, 0, 14 => 0x38101a09350b980e040682428ef6038101a12250818ac040682424266038101a090940d80e040682452a3603c84080d048618045e02024801268101c0812100b580e410682424266038041a09090a59f80202034121260203412120c1998080d0484852666039d41a1210039804070203446126
  | 6, 0, 15 => 0x38101a09118498080d35048401d6038101212300b580e040283412256010c81a630484980007020241e2d50001c08750a0814087504848281d69101c0809090b580809090805a66603810a40d0491580e040683c282068f008080d048498047902024242d60000808090927940e042903412126
  | 6, 1, 0 => 0x3c90080d048a5804410682424266038101afa0908180e04048485c2d6038101a09328b5a46070203412126038101212358b586c0702034282061b01c080d0483d80e043a8341265603aec080d048b980007048605a0e50001c1229168394000202048282050397808050484980e04068c024206
  | 6, 1, 1 => 0x3ab0080d0486180eac0203412296010101212300b580e5e020402420603c94080d04849a040706824240e60397c080d048a586c0706824300e61b01c1a09148399760406848401d6010101a090919580032068242426501010a40d048498040404900d4126038100c05048a580e040684840ef6
  | 6, 1, 2 => 0x1c1a0f230814000202024304a52b01c640d0484980e040483c602060101c08090c0b58040702024522d602034c6090c0758080d31824521d603c98080d048498040702034126f67901c080d0484980404068248012600174080d090814000702034c6455038101a095e881804040682446126
  | 6, 1, 3 => 0x2034120f1007580004031a8241d5038100c0d0485980eac020181a126038100a0d0484980e010203412296038101a091719d80e0d31848400e603810dc0d280498080d0490024266038101b280484980e70020181a186039c00806068a580e0493834121260101cbc040908180e040698ca0126
  | 6, 1, 4 => 0x3c81c1a090c0398f20706824520e603910080d0927180e04048a44a2d6038101a09094a580e0406824247e6498101a0914875808060698c241d6038101a09128819e40202034121260203450090907580e040698c9c126038101a093e09580e0406824248d63c81c080d0483d80e042903430206
  | 6, 1, 5 => 0x10100a0d0484980e7002034302964481c1a0914839800040682430665000101a091499940f2a02034121860101c086a0908180f2a020341229603810ea0d118498ea0d048481c1d6038101a090927180e0408034242065f0101a0909099950040682424186039c0080d04a398ac021903412126
  | 6, 1, 6 => 0x10101a09094a580e04030248a2d600010ea090a0754f2070203424686038101a09094ad80e04068251012603c340875068258080d04848941d6038101abd090818000206848400e503ab0080d09061800070983424205038101a860484980e040698c126568101c080d07881800070083412295
  | 6, 1, 7 => 0x38100a09093c180e040682424bf6038101a090c09180e040682452246010101a090927180e040683c40b8603bfc080d09081804040803424206038101e30090818050d0203412126011780809090819060702034120f602034c6120c07580e040682428256038101a0914ad580e0406824cad46
  | 6, 1, 8 => 0x381032090909580e040302428186038100c090a0a58080d07848401d603834121817039804040682510126010101a860484980e0406824312d60001c0809170b540e040684840266038101a121018980e0406a2812126038c81a0920049800040682424e45038101a09079ad80f2c0203412126
  | 6, 1, 9 => 0x3810a4090c12980e0406824252f60381012120c0b580e0404848522d603904080d04849804040682452b56039c0080d0483d86c0702034122e6038101a092288180e04068484a2060001024201687540e0406824246f6038100a0d1488180f2e020341212600008080d0499540e040682424ea6
  | 6, 1, 10 => 0x3810ea090c0b580e043a824522d601110080d090818040706824244969901c080d0908180f0d020343020603810a40d31849804360203412606038101a099884993a07380101a1864c01c0809350498040406848402664c008bc04048498043206824801269801c080d0484980404049a824206
  | 6, 1, 11 => 0x21481a090c0758c20702034242064c01c080d049158040404848302d6010101212148b580007208341212501104080d04849a660702034122e600010242016999404bb02034121860698c121207075804bb0203412296010101a09091bd804040682424206038101a181027180e04068a4409c6
  | 6, 1, 12 => 0x38bc12121689180e04069c824206002a0080d0486140e04068242535603a4c08050682580ebb4983412296208101a090909992c070203412296038101a090c19d9300202024d41268a81c080d048498080d04848402660001c080d118494000702034128d598008080d04849a68070203412126
  | 6, 1, 13 => 0x4e81c0809090b580e0406a04242064c008080d0484980e04068488a20600008820d0484953a075d8101a096038101a090c46180eac02034c618603810242016891a3c0702034126563c81c0809328b580e040682430f06038101a0914bc180e0406824f4126020401a09090758f20702034122e6
  | 6, 1, 14 => 0x38101a090c1a180e0406824526864c0101a090909980e04048485acb603810ea0d09081800410682424265039c0080d140a580e0406cd8242060101c640d0908180007020357a205038100c0d0483d800020203446125038101a293e08180007560101a185038101a090928180e04068d024206
  | 6, 1, 15 => 0x2034123d0908180e040484828f068781c080d0484980f3802034121260001c080d04afd4ee040698c12126038101a09091fd8040702034129060001c080f1808140e0606824300e6038181a0914839a6e070203412126038100c0d0482980ebb02048402d61b224080d04849800040698c301d5
  | 6, 2, 0 => 0x1c080d049bd4080506824521d6038101aa40484980e3206824242060001c08190489540e0431824302d603810c609148b5800040683c401d5220101a0909075804040682424a06038101a09093cd8c20406824242069c81c080d048498080d04848c41d6038101a090c27980e0406824529e6
  | 6, 2, 1 => 0x400101a63048498000702024302d50001c0809148b540e040698c249c6538101a092004980e5e02034c61861b0101a0909181804043a83424206038101a140c08180e040685052206038100c0d091a180007020344a20503810ea090a3c18080d048484a1d6038101a090786180e04068241e296
  | 6, 2, 2 => 0x38101a095a04980432068242420603978080d0788180e9302024522d6038100c63090b580e0414024242d6868101a090c07580e040483c402d6039c0080d048b9a0407220101a12603c58080d0908194e0702024302d60383412181483994e0702024522d6038100c63408498ac070203446126
  | 6, 2, 3 => 0x38041a090909580e7002035202062b008080d118498000202024302d5000080809148b55300719034121268d01c080d04861a340702034122960101c081004849900040682424e463ca24080d048498000202034126f5380101a12100758040406a9012126038100c0d0784986c0702018d4126
  | 6, 2, 4 => 0x38101a09094f180e040698c2420601408080d0484980f160203412f369981c080d04861804360203412186010d8080d048a5a76070203412126038102009091898f302020342420603ce8080d04849a1e0702034e412600008bc040908140e0d09081380e6038101a633506180e040684830686
  | 6, 2, 5 => 0x4c008640d0484992c04068242429603810ea0d049c580809090b4481d6011e4e0040684980e0431848302d6038101a6a0788180e0437034242060001c5e0d048494000702064121253c8101a090918180e0406824253d603aec080d3186180404068256812602034e4090907580e0406824ca8d6
  | 6, 2, 6 => 0x3812160d0484980002021a824205020341218100758080d048a4401d6010101a09388498080d04ad0242660383412127803980e04068249c1460203412293e07586c07021d41214603c3408520682580e04090805a9e60203502090907580007020348a2050203412122287580e040683c24186
  | 6, 2, 7 => 0x38101a099f0498f20702018d41265d810121216875804070201412296010d808090905180e930203424206038101a090936980e0407848402d687984080d0484980e7002034242e6038101a500908180ebb020341e206020366c090907580e04048485aef64e81c1a090c03980ebb0203412ef6
  | 6, 2, 8 => 0x10101a0909241800070203412f3553808080d0908186c0702048402d6038101a4e09081a040702034302068101c080d1488186c075d8101a20600008080d09081400070202428f05038101a090948180e0403034122e603810ea0d04a418000702034127f54481c080d04861804040698c24206
  | 6, 2, 9 => 0x38101a09300a5804040682424da6000d8080d0498140e0406824251060203412140c07580e0406824249960203412141487580004068244a1d5000101a12100996440702034121869101c080d048a580e040682424a36011e4080d0486180479020341229603c84080d048498080606848401d6
  | 6, 2, 10 => 0x3c81c08750485180e0406824302e6038101a09170a580e0406824306b6038101a09149ada2c0406824241d603834120f0903980e040686040b86038101a29102e180e0406824ca2060398c12121683980e0102034122560101ce004068618048902034122960001c1a090912540e0406824c0186
  | 6, 2, 11 => 0x10101a09300a580404068242499603978080d04895804790202424146038100c05048498080d09060401d60203424291007580e0d14024520e60001c08060683d4ac07020342420603c90080d0484980f1602034129060b81c080d048a58080d048484cda6038101a181709580e0429024302d6
  | 6, 2, 12 => 0x101a3d0908163c0702034242063c81c0812100b58040406824302e6400101a092004980e0403034246b603cfc080d0484980e045c8341e2060001c080d0c1a1400070083412255380101a094807580e040684884206038102009090b58000206824244950397c080d048498040406824c0186
  | 6, 2, 13 => 0x1b01c080d04929800960203412295010d81a090903980e040698c129060001c640d0908140e04068241e3060001c08630c0b54086e06824241d62b008080d0908197c040682480126038100c100908180e040684a3e20600184080d09081530070203412656038101a09328518ac070226812126
  | 6, 2, 14 => 0x1b01c080d3186180e04048485a626038101a121040d804ac0203412126038101a121050180e0406b0012126038101a09149cd80e0102034121260101012123005180809090b53c1d6038101a093509580004068248a1d5011c0080d048618047002034122960001c080d0786140e70020181a456
  | 6, 2, 15 => 0x101c08090a06180407020242829603810ea05048a582e040682452256000086c04048515260406824241d60001c080f100b540007380101a2e50203412500907580e0406848306b6039100809090b593a0702034122e6039101a09091a180e0406848ca20603810a40d0908180e04a083412126
  | 6, 3, 0 => 0x38101a63388499120706824240e6010100a09090a586c07020341e206038101a4009081a84070203412126038101a095e049800021903424205038100c093506180e0403024d4296038101212128b581a09090801c1d602034c6090919980e0402824522d6039c1260d048a580ebb0203412256
  | 6, 3, 1 => 0x4001c080d0908180479021f4121268101c1a121003980e04068248a166038100c0d1489580f0d02024302d6038101a090905980e040303412186038100c0d048a580e04068255a2960001c080d04a8d686070203412126010101212168998000202034129050001c020d048494040406b0012126
  | 6, 3, 2 => 0x3c81c080d3186180e0406d1012126011c0080d0906180f260203424206038341212300398ac3603810121467901c080d090818040406900242060001c1a090783957c0702034242069101c1a090903980004069c8241d5011e41a090903980e70021d41a186039c00812100b580e040682424b56
  | 6, 3, 3 => 0x38100a0d0908180e040682430296038100c092285180e0408034120f60383412460908180e0d048485c0e6038341212358398000406860401d5000101a2910075404040303412186010100c0d048a5a8a070203412126038101a09094b580e040682424c66038101a7d04995930070203480126
  | 6, 3, 4 => 0x3c81ce0040699580002020401212553c08080d0484980e0429024244a65f008080d0908180e04031a8241863c81c080d0788180e040682425466038100c6a090a580e04048488a2d6810101a090935180ebb0203412456010101a09092d5896070203412186038101a181489582e040682424296
  | 6, 3, 5 => 0x3bfc080d0483d80e0406848409c603978080d0c08180e5e020345220603c34080d09081a3c0702034129069101c080d318619300202034801264e81ce004068498040702034120f6038101218100b580f16380101a186038101229100b580e04048605aea6010341212300399e4020203424206
  | 6, 3, 6 => 0x38101a090518980e0403048402d60001c080d328814085206824241d603910080d0483d8ac075903412126038101a630c0b980e040698c306b625808080d04861a8e070203412126038101a090930d8040706824300e60101c1a0914839804040682430296038101a09250b9900040682424206
  | 6, 3, 7 => 0x10101a121027180e7002034c6186038101a094704980007020244a2d5038101a090c2ad80ebb498341212603810ea090a06180e043a824282964181c080d078819300702034126f6308101a095e049976040682424266038101a090789580e040682424d364c0101a09200498000702034306b5
  | 6, 3, 8 => 0x38101a123e08180007020341216553a24080d048a58ac0259034121261b01c080d048958040404848281860101012120a0a593a070203412296038101a28091ad80002020141229503810200d07849804040682424c360383412291283980e04069a830206038101a6a1488180e040682424f06
  | 6, 3, 9 => 0x3810dc81048498049d0203412186039c00809480b5804040682424f06038181a092283980e043a834131863801012121687580e0409060402d6038102429100b580e7002034501264c008080d049bd80ebb020343020603aec080d1488180e70020341e20603810320d048a580e045c83412126
  | 6, 3, 10 => 0x3424200707540e930682425186010101a09091a193007020342420603810dc09090b5800170203412295038101a09078498080506824241d603810c609090b580e702203412126010d8bc040484980007068245c0e5038101a9a0486180e0406a681229600008e00406861404040682425186
  | 6, 3, 11 => 0x3810ea0d0483da90070203412126038100c0d3186180e0403034c6296038101a281489580e04068a01218603810000d048b980e04068a0122963c81c080d0489580e04068241412603810121216b518040431a04121260001c0852049294000702018d41850001c0806350a540007020248a2d5
  | 6, 3, 12 => 0x10101a09078498043602024d412603824242016839912040682424ef601010c609090b58080d04849381d603a4c0809090b58081006848401d62f0101a090c0758bc0406824521d64481c080d0489580e0404940242d6868101a090907580e04068241e2d61b01c080d0491580ebb0203412506
  | 6, 3, 13 => 0x38101a09250a580806048485a1d60103412120c0398040d04848520e603810124e090b586c075d810122d6038100c0d0788180ebb02034124e6308101a090934d80e040684840a06038101a63090918040702034122e64c008080d0908180e04048485aed6039d41a090c03980e7506824520e6
  | 6, 3, 14 => 0x1c08100683d40e5e02024246060001c1a46090814080d049a8301d602034126a1487580e040682424c760381012300908180e040698c302960001c080d04a39404792f0101212600010121216899666070203412126038100c6309051a3c07380101a186a4008080d0484980404068a012296
  | 6, 3, 15 => 0x3978080d0499580e040682430ef60203412123e07582e0702034122563c81c8804068498880406848401d63c81c1a0932839930074f83412126010101a121028186c0406824242668d008080d0484980e04068245c256038101a09482fd8000202024281850000808090a0a5672070203424206
  | 6, 4, 0 => 0x1c0829100b540809090a45a1d603810b20d048498ac0702024242d65d8101a090c07580e70021481a1863c81c080d049159760406824521d61b01c080d390498f2070203412826038101a0f0c08180e040683c5220603812940d0484993a0706824240e62b01d76040682580e040682425496
  | 6, 4, 1 => 0x4c0093e0d048498080d0483c7a126039c008100684986c0702034302061b01c080d148818008002034242050117808090918180ee00203412126011e408093504980e04069f424206038101a4e35049804070201412126039c0080d0489580e0406825202060001c0818100b540809090605a1d6
  | 6, 4, 2 => 0x202424291699980e0d31824300e603834c609148398009802034801250001c080d0483d4f20702034128462b0080809090b58080d04848406664e81c080d0492980e0406824d46560101c081009081804072f010121860101cbc04048a58ac025d8101a096038101a630483da3c0702024242d6
  | 6, 4, 3 => 0x38101a09090b980ebb0203412656038101a09091ad80ebb021481a09601010126a091818f20406824242660001c080d0482940e04069c4242061b184080d048499060702034121264e81c080d3186194e0702034120f601380080d0484980e04068244a73601224080d0484980809090605a666
  | 6, 4, 4 => 0x8080d0483d40e04080341218603810200d048a58052202034121260383450090903980e040682424c8603834120f100398f20702034e41260b81c080d0484980e043a83412606039c0080d0918980e0404848ca2d601408080d0908180e04068485c25603810a409090b580e040682424976
  | 6, 4, 5 => 0x38101a09095318f20702034522061b01d260406825a96070203412126038101a09170b580e700203412456038101240090b580e040684920206039c0080d04a0980e043a834122e6010101a090918180ecf020341212603810000d048618040702024d41860101c0809350a580e060698c240e6
  | 6, 4, 6 => 0x6c01c080d04849804043a834126064481c080d148818080d04848c026602034242016875804040682424976021d41a1210075804361903412126010101a09090b980e042902428186010101a09091ad80e0406824254d6038100c0d048958000206824300e5000081a09148394f2070203430206
  | 6, 4, 7 => 0x38100a09149f180e44020341218603910080d048a580e0406ae812296038101a63140a580e0d31848300e6038101a090c09980e040682452266010101240090b580e040682430626038101a09149898f26102034121260133c080d04849800040682424d35038101a0909539804040802424206
  | 6, 4, 8 => 0x38100c093511580e0d07848400e6039c0080d04a3d80e0402824242d6038341212073bd80e704983412126038100c090909180e043a8141212603aec08050682582e040682424256038101a090c09580e040682452256380101a090909980004048605a1d50001012291687540e04031a824626
  | 6, 4, 9 => 0x38101a090921591207498101a096308101a0909181804791903412126039c0080d0911580e44020181a1260381012120a09980e040484828626038101a630c129804040682430266010101a091489980004068241e3d50001c24201683940e04068605c206038101a2e1488180e04068a4406b6
  | 6, 4, 10 => 0x3ab0080d0908180e040698c122e63c81ce00406a4180004048605a6650001012291699940e0404849382d6010101a091489580e320682424606038102012100b580e700203430206039c0080d1488180e040303412456038100c0d0909580f0d02024242d61b01c1a121003980e04068255a126
  | 6, 4, 11 => 0x101012120a0998080d31848401d60001c0809328b540007020345c2550001c080d048b969e0702034121260203412125c07580eac5d8101a186038101a0932b058c20702034121863081c080d048a580007020c024205011780809090618045e0202424296038101a090906d8080d049c4241d6
  | 6, 4, 12 => 0x38101a092286180e040684830256038101a09228a580f5002034121260381012181689180e04048a45a246010c81a090918180404030341245603910080d0906180e04069c812186038101a72048a580e040683c60206010101a090921580e5206824300e65381c080d048b98040702048402d6
  | 6, 4, 13 => 0x39100812100b580404049a82418601010126a090a580e04031a824456020181a090909980f520203412126038401a090903980e040682425516010101a090906d80e04090805a626038101a810486180e0406a0412296038111409090b58960702034121260001c080d480814080d04849201d6
  | 6, 4, 14 => 0x38100c0d391158080d048484c1b6038101a090c42180ebb02024302d603aec0809148b58f20706848400e603810ea0d0486180e043a83412296038101212100b580e0406cd812186038101b36048a580e04048485aea60101c640d0486180407190341229600008080d048b940e040c83412256
  | 6, 4, 15 => 0x3811920d048498ac070203412606038102009092e1aa8070203412126038100c0d0c08180e040303452206038101a63090b980e0404cc4242d603840260d04849800070698c300e525808080d04849804040682424186010101a09090a580004068484066503ca8080d0908180e040682425536
  | 6, 5, 0 => 0x1c1a0f100395300702024242d6010101a090954d80e0406824528f6038101a09092ad80e2f0682424246010101a090c42180017020341225503812aa0d04849804043a8341218601010ea0d048a58040404848402d6038341212070998080d04848302660203412121489980e0d04848c40e6
  | 6, 5, 1 => 0xaa008080d0484980007380101a4559101c080d2704980e5b02034122e6038101a280489580002020141212503c58080d0486180f1602034122960383412121283980009090b41c1d5038141a091483980e04069c824186038101a72090a58080d048605c1d6038101a121009180e0403024249e6
  | 6, 5, 2 => 0x10341212070998e00406824301d6380101a091487580e044883412296038101a181488180007020181a2551b01c080d11849a2e07020341229603810320d048498ac020203412606038101a0907a7180e0403048282060101c080d3186180e04080341e20653a24080d0484980e700203424d46
  | 6, 5, 3 => 0x1274080d0484980eac02034129069101c080d0499586c07868101a09600008081009081400022f0101218500008bc04048a54047902034126564c0080809090b594f020203424206038101a12a30819580406824241d6039c0080d2804980ecc0203412126038101a090932d80e04048a45af06
  | 6, 5, 4 => 0x3834120f2304980e04370341218603810dc0d048a580e0429034122e60001c8804068614e00403034241d603bfc080d0788180e70020349c126038101a630486180e040698c12296538101a090918180e043a848402d6308101a09090618c204068242429603aec08750688180407020341e206
  | 6, 5, 5 => 0x3910080d0788180e0403024304a6038101a090c35180e0437018d4126038101a0914b5180e04048605a9e603810122916a798000406825201d50001c080d0c095400170203412125039c0080606a4180e040318cd4126012ec080d0908180e040682424e26038c81a090906180e320682424296
  | 6, 5, 6 => 0x3ab0080d3884980e0403034c6126038101a280909580e0406824a0186038101a09280a580e04068a0121260383412122283980e700203412656038101a0f128818ac020381012146038101a09078818000202024d4185000080809350a54000702018d445503d5c080d0484980e04ab03412126
  | 6, 5, 7 => 0x3810dc090905193a0702034302061b01c080d049f1804320682424186010c81a09090a5a540406824241d6038101a0f0927180e040684840f0603b08080d0484980e0d04860400e6038341229100398f20702034128d6010101a6304861804040698c12296038100c0d3191580e930203412186
  | 6, 5, 8 => 0x8101c0809090b580e045c834242060155c080d048498080606824301d6020181a091487580e047a034121260001c080d318b954e0202034121861b01c08090c0b594e0202034122961b01c0809148b580e04068249c296380101a120c07580e04068484118600008080d04861400020203412295
  | 6, 5, 9 => 0x1308080d0484980e040698c2418601010c6090905180e0606848400e6038101a09078518f20738010242d60124c080d048a58040403034c612603810dc7504851900360203412126000101a090c09940404068a012126000101a091489940e0403034a012603810ea630485180404068241e206
  | 6, 5, 10 => 0x39c0880d090818080604848281d603810ea0928051a760702024242d6038101aa1048a580e047a83412126038101271090b580e0406848409e60001c1a091283940e040698d02186038101ad5048a58000702034e41850001c080d390a5404790203480126020341212120758ac040682424606
  | 6, 5, 11 => 0x38101a0909565ab00702034121260396c080d048618000702048402d57e01c080d048a5800040484828265039c0080d0919580e70021481a1260001c5e09090b540e040683c24206038101a630c0b58080d04860521d603810ea0d318618ac0702034121862b01c080d048a580e0431848402d6
  | 6, 5, 12 => 0x8f01c080d048a58f20702024522d6038101a281488180e0404849202d6038101a09240a580e04068245c9c60383424181003994e0702048402d6038342429100398f20702034126f6038100c0d04995900040682424c763c8101a092004980e5e0204012126010101a630906180f0d02034122e6
  | 6, 5, 13 => 0x3ca00080d048498ac0202034121862b008080d048a5804040682424ef60203424204e07580e046c83412126021d412121687580061020341218500184080d048a5404070203412256038101a0f100b5976043a834121d603810ea0d078819120702034127c68f01c080d048618f20702024302d6
  | 6, 5, 14 => 0x38101a0909191a8e070203412906038101adb04849804070203480186000080812100b55f80202034122968d01c080d090818000719034121850001c640d048a54080d0483c7a2060001c1a0907919404040683c242062b01c080909051800070204024b8503810a409350619120702024522d6
  | 6, 5, 15 => 0x4481c080d0485180e44020401a12603810121216c41800070203450255038341212073518043602034242060001c1a09228394ac07021d41214603d40080d0499580e5e0202424266038101a09328a580e04290341218603810a40d048a580e04068609420603ab0e0040686180e6e06824240e6
  | 6, 6, 0 => 0x10101adb0484980e040682480186038101a09200a580e0d04940240e6001c0080d0c0754080d0484a301d603810200d04849804070202424246039c0080d04afd80e04068245c20600008640d048614000219034122950001c080d07a7140e5e02014122962b0080809090518080d04849e01d6
  | 6, 6, 1 => 0x3834124e0903980e04049a8242664001c080d0486190007020341229603810126a0918980e04290242414603810b20d090818045e020242426601010a40d0486197c040682424606010d8089a04849a040702034120f6038101218170b5a4607020341218601034c6090903980e040003412126
  | 6, 6, 2 => 0x5f01c080d0486180e0403034801265f01c080d048a580e040483c60126038101a09481a18005602034126050001c080d31861404070203412456039c008090c0b580e7002024522d64481c080d0908180c0d048481c1d603810dc0d3186186c07048485a0e6020341212340758080d6d82424266
  | 6, 6, 3 => 0x38101a092298980e040698c1e206038101a720919180e040682424626038101a090a0b994e0702034c6186039c0080d092718080d078f4242060203412124f075804040682480186010101a09200a580e04068241eb8603ab00809090b580eff020341212601010200d048498000d048481c265
  | 6, 6, 4 => 0x38101a090909580e040283412186038100a0d048a59b0800203412126038101a123008180007380101a65501010126a090998080d09050401d60001c080d078814080d0483c241d61b01c080d049c580e0402824247c69101c080d0908180863048485a1d6011e4080d0908180e040698c50126
  | 6, 6, 5 => 0x38101a12101ad8080d14024521d6038101ae6048618000702025202d55f008080d048618040403034801265f008080d048a58000706860400e50682424180707580007068a4400e5068242429070758ac0706824240e600008080d31861506070203424206038101a09ad04994e07020341e206
  | 6, 6, 6 => 0x3810200d14881804440203412126038101a121032180e04068244a2d69901c080d0484986c07020341290603c34080d048a580e043a83412256010101a090909980404068242462603d6c080d0491580e0406900241860101012400905180f5c020341212603d6c080d0484980e04068485c206
  | 6, 6, 7 => 0x203412182507580e0403034126f6039c008120c0b580e0474034121262b0081a0909039804040682424256a101c0809090b5804040283412296010101a12300818f207048485a0e600008080d0788140e0406824309c6038101a0914a718005603810121450218c12121699980e040803430206
  | 6, 6, 8 => 0x38101a090957580e700203412f36038101a090911580e0406824248260101c080909279804700203424206038101a720491580e0d04848ca0e60015804040485140e5206824240e601434080d048618040702034302060101c080d14881804040690024186038100c090c0b580e0403024522d6
  | 6, 6, 9 => 0x101c08120a08180e04a5034129063c81c080d04a4180e04068a44a2060001c08520485140e040682430206038101a091488180e0d04900240e6038101a090c3a980e040c82452256038101a090c1f180e040682468126001e4080d2004940e44020343020603910080d1488193007380101a126
  | 6, 6, 10 => 0x1c0809078c140e0406d7812126038101a090942193a07868101a09603810ea0d0491580e04031a824206038101218148b580e047a03412656
  | 7, 0, 0 => 0x1c080d0906040c00038101a12148818f20702034126a0938000f16020341212603ab0e0040682424f1a03aec080d04849c040702034124009380004043a834121260001c080d0485030c00038101a090a0a580000038101a0912a8000e0403034242063c81cbc040682424e07021d41a0928049c6c075d8101a09093a9c0e043a83412127
  | 7, 0, 1 => 0x1d26040682424c00038101a09280498000001010126a0928000e040682424d460001c0809090b53cc000001c080d0491554e0702034c6090938000e0437034121260001c080d3182424c07021b81a6304849cac07021d41a090939e40ebb020341212700000045e0202424a00039c0080d04a41800700203412120eb2f804070203412127
  | 7, 0, 2 => 0xe04068a440a000203412121487580056038101a090934686c0702034121270101c080d0484840e000001c080d390494000002034121213281c08100682424207000100c0d048483ac0053808080d048498003603810121216b0000e04068249c126000d80ebb0203412c0000008080d048494000706824242007300004040698c12126
  | 7, 0, 3 => 0x910d80e040682424e0000008640d0484940e700203412123438000e0406824246560001c08520682424c075d8100c0d04849c0e5e0203412120c381cbc0406824242970015804040682424c980101c080d04849c0000308101a090928023c070203412126001e40e04048485ac07220101a0909081c0000038101a18102800080d04848301d6
  | 7, 0, 4 => 0x911e40e040682424e00038100a0d04849800000203412180ea800000406824521d51b01ce0040682424e07020341212100b5c0e043a834121210380004040682480126002f80e040682424c00039c00809090b580ebb0203412120c381d76040682424297002000e040682424c00038101a092004980e0406824d4120c381c080d049a824297
  | 7, 0, 5 => 0x1c88040684840c0702034c60909081c000702034126a0c30000e0406824d42961b01c08060682424e000101c080d090818000702018121216b000000702034126553c81ce0040682424e00038101a090927180007020401a121030000e5e02034121860001cbc040682452c0003c34080d04849800be010101a09093000000706848400e5
  | 7, 0, 6 => 0x3c81c080d0484830e79038101a09090a5c0098010101a09093000000d048481c1d53c81c08060682424e004c01c080d048498000202034121210301c080d31824241471b01c080d0484830e36038101a09090a5d4e070203412121038000e0404848302d60001c0809090a45ac0003aec080d04861800075d8101a0914b0000e040682424206
  | 7, 0, 7 => 0x1c080d049c424c07380101a0909061c0e7002034121214b800f207380101a126004080e040682424c001b01c080d0486180036038101a0914b01c080d04848302e70000100040682424a36038101a9a04849c000003810121816a800000702024522d5039c008060682424e89038101a09090a5c000702034242016b0000e043a83424206
  | 7, 0, 8 => 0x3ca808750682424e07020181a0909061c0e0403034121214b81c080d04848409c70000004040684840a36038101a09093bdc0089038101a0914b000080d048485a1d600010ea0d048483ac003c81c080d0486180079038101a0914b0000e0406824249060029c0e040684840c000001c080d09081404075d8101a090938000e040698c24206
  | 7, 0, 9 => 0x1e40e0d048481cc072f0101a6304849c0e04068242414103800000702034129050001ce0040303424c000101c0809090b580ebb021d41a09093800080d31824241d60001d58040682424c00039c0080d0486180007380101a0914b01c080d048483029703ab0080d3182424e001b01c1a09090398000003824242d0728000e0406824302e6
  | 7, 0, 10 => 0x1c080d0908138c0003810ea09090b5804070203412123038000ebb021d41a096038101a280484852e00038101a090c0a5800070201812120a301d76040698c121270001c080d0484848c0702034c60935049c0e043a83412127838000e0403034121860001c08060682452c00039c0080d0906193a070203412120c38000f2a0203412126
  | 7, 0, 11 => 0x3c81c080d048485ae00038101a09092798f207021d41a090938000e0606824240e60001c080d04848d0c000001ce00406861400070203412128c30013a070203412186038101a090908170e00038101a09093c180407380101a0909381c080d04848304a71b01c080d048485ae3603810ea0d04849e040702034121210380004bb0203412126
  | 7, 0, 12 => 0x101c080d0484852e00010d8080d0484980007020341218253000000202024242d5004680e040682424c07020181a0909189c000702034500914b0080e0403034121270001c1a09090601cc005381c0809090b5800070682424290730d80e040698c12127000000e04048485aa00038101a120a0818000702034120f0930000e0431824242d6
  | 7, 0, 13 => 0x38100c0d048488ae009101c080d04849800023c8101a0909301cbc0406824242079101c080d3182424e008101c080d0908180f16380101a090939586c070203412127002240e040682424c0702034121214895cf2070203412126a3800080d04848401d63c81c080d3182424e36038101a0927049c0e70021d41a090938080e040682424187
  | 7, 0, 14 => 0x80e040682430c000101c080d048a580ebb02034121210380004040682424606038101a093504840e07380101a6304849c00070203412121730000e0406824246b6038100c750682424e00038101a12102e180000038341218072800000706824520e5038101a6304848d6e00038101a0909181800040682424140eb000000702034120f5
  | 7, 0, 15 => 0x5381c08060682424e00038100c0d0491580007020181a0909301c086e0303412127038100c0d3182424e79038101a0909195c000702018126a093000040702024241460001c080d048a44ac00011c0080d04849a3c79038101a0909381e2c040303412127038101a09090605ae07020341212148b5c0e043a83412120c381c08750682424297
  | 7, 1, 0 => 0x1c080d048a45ac07498101a09090a5c0007021d41a090c30000e043a834122960001c0809090805ac0702034120f09081d4e070203412120c3a9c0e0406824242970001c080d0484830c00038101a09090a5800000203424200ea80004040303412126038101a630484830e0702034c609090a5e3c07380101a09093800000702034122e5
  | 7, 1, 1 => 0x1c080d3182452c79038101a0909081c04070203412121338000ebb02034242061b01c080d0484828e004e81c080d048498000702034d41210301d760406824e2127001e40e0406824cac0003810ea090905186c07020341212103800040706824240e600008080d0484830c00010101a09090a5800072f0101a121030000e0406824302d6
  | 7, 1, 2 => 0x4040682430a0000008080d048a54005e0203412120eb0000e9302034122960001c08060698c24c00038101a280484993079038101a090939e40e04068242414703810a40d0484830e00038101a090788180000038100c6a0928014e0702034121860029c0e040682452c000001c080d0486140000038101a0914a8000e040698c12186
  | 7, 1, 3 => 0x3c81c080d3e82424e001b01c080d090818000003810242016a81c08050682424297002ec080d048483ac00038101a0f090818000702034121277b0080e043a83412127000d80e040682428c00000080809090514000406824d4120eb01d58bb02034121270001c080d3184830c000001c08750485140e700203412121038000e7506824240e6
  | 7, 1, 4 => 0xe040698c30a98038100c0d04849c0e0406824241810381c080d0484852207038101a09090a4f8e00000081a09090394040702034c609093800f2070203424206000080e04049a824c0003810200d0484980007021481a090c301c080606824242070001c1a63048481cc07952ec080d04849c000203978080909301e1a040682424187
  | 7, 1, 5 => 0x1840e040682424c07380101a0909241c000002024242d33281d760406824251870001ce0040684840c0003c34080d048618000202034121213301c080d0484828187038101a090905052e00038101a09090958000002024242d0ea8000e040283412296000000e040683c40a0003910080d04849800070203412121330000e040682424626
  | 7, 1, 6 => 0x1c08750682424c36038101a0935049c0007020366c090930000407190341212603810dc750682424e0702034c609090b5c00070203412181030000e04068245220603810ea0d3182424e00038101a09149f18000702034121222b0000e04048485a246038101a634082424e00038101a720484986c072f0101a0909395804070203412127
  | 7, 1, 7 => 0xebb02024242d6
  | 8, 0, 0 => 0x38100c0d0484980e7002034121263c81c080d0484986c0702034121260001c0809090b540ebb0203412126038101a093504980e5e0203412126000101a0909075400070203424205038101a090905180e04068242420600008080d0484954e0702034121260001c080d0484940e040698c12126
  | 8, 0, 1 => 0x38101a09090b580e043a834121260101c080d048498000706824240e50001c080d04861400070203412295038101a090906180e040682424296
  | 9, 0, 0 => 0x70203412125
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc004bf0ffedfcc3e2c00f000ffc3e6fff0f9b003c003ff0f9b
  | 0, 1 => 0xfffffffff0ffffc03e2773fde7c7c304b9ffe7ec43f193900e08
  | 0, 2 => 0xffc00486f0193ffc064f900e0800000039cfe7c3bfcfffff0f9b
  | 0, 3 => 0x230086373fde7003ffb790fe6c003c19000f000fc03e2710fc64
  | 0, 4 => 0xffc3e6c00f064000000000f064c43f193ff0f9be43f9b0ef039b
  | 0, 5 => 0x3c190ef039b03fc1db9c0e1803c00488c021818c060f73fde7
  | 0, 6 => 0xfc3ffb7fffe7effc3e6fff0f9b003ffb4000000ffc3ffff00f89
  | 0, 7 => 0xffc3e6c00f064ffc004863f1e703000431f0c12e43f9b3f3ffef
  | 0, 8 => 0xffffffc00f000e43f9b0eff39bfffffff9c0e18003c193100c00
  | 0, 9 => 0xffc004b10fc640000003f00f89fffffff100c00ffc3e6f100c00
  | 0, 10 => 0x3bc0e6fffffff03fc1db930e0ac403003f0ffedc43f19310fc64
  | 0, 11 => 0xfcffe2ff0ff89ffc0e6fff0f9b3bfce6c000000ff03e640ff076
  | 0, 12 => 0x3800e240f0012e73f1d06f0193e73f9f00f0012ffc386b9c0e18
  | 0, 13 => 0xe73f9f3fcfffdffc3e6c00000018c060f100c00ffc0048ef039b
  | 0, 14 => 0xffc38686f0193ff3fff7f0ffed000000390fe6cc43f19310fc64
  | 0, 15 => 0x1800604630183fc0300060018118c0e2f100000ffff1dbf00f89
  | 1, 0 => 0x3c0039c0e1800000039cfffdfffffff9cfc74e403823ff0c12
  | 1, 1 => 0x3ffffff18c0e2c00f06418c000b1cfc74ffc064f10fc00
  | 1, 2 => 0x3bfcfffff0193ffc004800f3ed18fc60fff0012fcfffbf10fc64
  | 1, 3 => 0x3c0000cf074ffff1d88c0218fc03e27f00e0818fc79fffffff
  | 1, 4 => 0xfffc04800f000003c0039cfe7c18c000bf00389dc3f794ef039b
  | 1, 5 => 0x3f9b0e00389003c0039cfe7c03c004bf30f8bfc03e27ff0c12
  | 1, 6 => 0xffff1db9cfe7c18c060f9cfe7c38c0e2c00f000ffc004bff0c12
  | 1, 7 => 0x3bc0e6fffff9bff3fff7100c00e73f9f3700d81ffffffce00389
  | 1, 8 => 0xe703040000000ffc364ff00f890000003100c00e4030039cfe7c
  | 1, 9 => 0xe70386000fc640000003ffff9b03fc1db1ffc76ffc3e6cef021a
  | 1, 10 => 0xc43f190630183dcc360c000389003c79710ffed003c190600181
  | 1, 11 => 0xfc3ffb4ef0012ffc086bf00f89c43f19000f064fc03e27fffe7e
  | 1, 12 => 0xc43f193f00c0000c000800f3edffc0048ec0399e7c004b10fc00
  | 1, 13 => 0x60400f000033c1d3f00181ffc0e6c00f064003c003f00f89
  | 1, 14 => 0xe43f193f30f8bfc3ffb7fcfffde43f9b3ff0f9be73f9f0030002
  | 1, 15 => 0xfffffff9ffe7ec43f193ff0f9bfcc3e2ff00389ffc004b9cfffd
  | 2, 0 => 0xc43f19063f183003c000ef039b2300863ff039bc43f193ff0fff
  | 2, 1 => 0xffff9f8630183c43f193ff0012fcc3e2c000000ffc3fff100c00
  | 2, 2 => 0xfffc64ff0ffedffff7dc000000ffff9fb900f89003c0000ff076
  | 2, 3 => 0x233c863fffc76003c6040003892300863fffe7efc3f9b0630183
  | 2, 4 => 0xff3f1d08cf218e73f1d373fde7ffff1dbfffe7efc3ffb4ef039b
  | 2, 5 => 0xc00080ff0120000e2710fc643bc0e6ffcfffd000019310fde5
  | 2, 6 => 0xffc064f9cfe7c0000607fffc76ffc0e6ffff39be73f9f3ffffff
  | 2, 7 => 0x3ce2710fc643bc0e6c0f0012fffc1db10fc64ffc086803f002
  | 2, 8 => 0xffff1db9c0218ffff1db73fde7ffc004bfff076fc3ffb4800208
  | 2, 9 => 0xffc0e6c00000000c0008ef039bffff9fbf0ffed18c060fffffff
  | 2, 10 => 0xe73f86310fc64e43f9b3ffffffe73f863fcfffd00006079cfc74
  | 2, 11 => 0x313fc66030004310fc64e43f9b310fc640000823ff0193
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0103f5efe0f8dbe8ecafb00b29ecffffcfc0faffe83eb7fbf
  | 0, 1 => 0xb7b6d7d3504fff813e0214c843ca9727e9eda5fcd7b382806a23
  | 0, 2 => 0xffe93816b35bfffe9782804a00b296c029cda5c3288c83ea5f9f
  | 0, 3 => 0x7acdef256c943001fefe807a3f0004073eaff80f85be8214c840
  | 0, 4 => 0xb7b2d0000303f484928015a060cd7330120049fa012800ca131f
  | 0, 5 => 0xb7fed81eb37bf07ec1fe9cea634fe9381a936bc58c968f77ede3
  | 0, 6 => 0xb532d03ffda5cfffbf82ca5b1f0016c7ecacb00050017ec04b00
  | 0, 7 => 0xfff2d02defb40b7a010163159c4a4d2f20b783fa016872d6cb43
  | 0, 8 => 0xb7b6d72cadb00a532902cafb1f853217e885a1cb2becff35ccc0
  | 0, 9 => 0xffe978335c840fafbe83e36fa0fff3f020048004d41303216ca0
  | 0, 10 => 0x328ccffffdfdc07a417e836a23cd7737ff4cfc0801607334ccc0
  | 0, 11 => 0xfaffe8feaff80ffe0d03fecfc0faffefdeb37a0fa17e713fb4ff
  | 0, 12 => 0x7801e001f8040a7321004a111fef7fbf00a101ffff29029cca40
  | 0, 13 => 0xa732903fdfffcfa93e02cadb00108040f204c80ffe818000001f
  | 0, 14 => 0xfff3b016325bfff37f73e05f9c4801203b5eee0853a103ffffe0
  | 0, 15 => 0x5849680000003f81320160058058c96ff35a4e0fffb383e06fa0
  | 1, 0 => 0xb2b6c03bdcec0000407e9cdb5ffff6d7e9cda40e813a03ffccc0
  | 1, 1 => 0x58c96829cda5f58cdefecafb1c58c96833dfcfcffe978f35ecc0
  | 1, 2 => 0x328ccffff85c0b7a01000037bffaffe8fff84c0fdfbf8e9cda40
  | 1, 3 => 0xb2bac001c905cfff210088121cf812c03e04a0058cd6ffffefe0
  | 1, 4 => 0xfffed02cadb00b2b2c03bddedc58c9283e04b00dd7b780ca0300
  | 1, 5 => 0x1e8fde127a0c87b283fffffc02cc0ffe36fa0b012c03ffc840
  | 1, 6 => 0xb7b21029cda4058c16029cfa7f78c9e8ecadb00ffa0103ffece0
  | 1, 7 => 0x58c96ffffffc0b736d7335c840b7bed73604d80ffb7f7cc00300
  | 1, 8 => 0xa7321012104a0fff3702804a00000808fffcfc0a012003bdeee0
  | 1, 9 => 0xb7b2d00007cbfb29ec03eaff9f07e81821ed85ff813e7cca121c
  | 1, 10 => 0xb7b6d016325a0d8db68c00131f000d6fe14db5fb2bec816325a0
  | 1, 11 => 0xf81be81eb24a0ffe0903e14fa0cd7f3fc002020f817e7fffdedc
  | 1, 12 => 0xcd7b303e0480048c928c00333fa720100c8131ca7a0103ffffc0
  | 1, 13 => 0x968ecafb23076c1f3e00580ffe1f00148040b2fec83e06fa3
  | 1, 14 => 0xa532103e14fa3fd73f03fccfc0a736903ffdfdfa73697c032023
  | 1, 15 => 0xb7bed7e9cda5fcd7b38fffefe3f8d3e03e00300ffe13829cda5f
  | 2, 0 => 0xc81f2fecafb03b2bec7cca131c3284c73ff935f85361713504e0
  | 2, 1 => 0xfffbb816335bfb7bed03ffa063f893e0ecaeb004d4137214c840
  | 2, 2 => 0xfffff8fffffe0fffb78c012020fff2902804b00b2bfe801f905c
  | 2, 3 => 0xa236873ffffe0b2bfe8c00001f0000073fffb5cfd729012104a3
  | 2, 4 => 0xff33302cafb1cb7ba103ffffe3fffed03fffefcffbff012104bf
  | 2, 5 => 0x8000ecafb1f000deffffda40328defffeffdc00000ff35ede3
  | 2, 6 => 0xffe050fbcdedc000128fffccc0ffedffffffb5fa77e9f3ffffdc
  | 2, 7 => 0xb2bec7f35e84032cccfc00001fffe4173fffb40ffe4972cbfb23
  | 2, 8 => 0xfff69029c925cfffa10335ece3ffe417fffa060fd3bf00800200
  | 2, 9 => 0xffe017c0024a0004008deb17bfffffff3fcdfc010c848ffffffc
  | 2, 10 => 0xb7bed03fcdfc0b53ad03ffffe0a736903fffffc000040edefb40
  | 2, 11 => 0x337ece30204073feffc0b7bed0334ecc00004873ff84e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 351 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 351 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 351 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 351 then wireAt i else 0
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
  | 4 => 20
  | 5 => 1195
  | 6 => 2197
  | 7 => 442
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9ae1f94d16c021acd48fba2c4e50c0bbd499829bc1bae508be462d5881643555325068251019da347d5c5104463c014432a214d3e4d9c2338f2ee0c367ce84a324e0cb31fc0b88d1eb948041de9aeb4
  | 5, 0 => 0xeb2f7130e5d41360e50c9fe0e4d93950db4d2390dadcc010dacb7790d49b5a90c9bb36e0c8490080c7e09ce0c3a6d980c225eba0c1d882b0bc939240bbbbde20b3d9b2a0b17df340b1308a50adc55540a7dacd20a600a4d0a5b33be0a537f9e0a4e6c9e0977aa290970e87a089f4f3a084923a6083ae58f083785d208131fa10807a71007f18af107e5026707a6b9be0764a71506bf2300069fc0c20695a5c30683b140050c5e0504ead8d004c0fb1604a38c9304289bb0041962f003eb58ee03e8ad5803cbd22d03bf2eb3038be1c903342d3902f5773902a830f002674e410256a57001e8057a0160a88e00cbeef300949ee80089e210004499dd002030f9
  | 5, 1 => 0x1bba75c71b7b5da21b7687131af41dc41af3be7b1a60b8a0199742ea1994e0cd1984a791196e760a1968754d19639ebe1955f3ac194ae805192361bb19200846188cf6231889fc90187107f61861168e18157cac1792cba7178df51817792ed21717e8fc1715e60016f98a84165b6e99165149ab164c731c162c14a615fe9c3e15a3c19b151a69821518dd0b14a6224014a5b529145b5f7a14446f5313741a2e132f4e79131574b612fad74812803577127b5ee811e13cbb1158e0b4110f3b12110a648310f79ade10b56f3710b098a810a831ec10931e26106511591064c85d0fd85ae90fbfbb6b0f958e370f63a6900f5162690f350b180f1d7c920f0260ba
  | 5, 2 => 0x276cdf40270b996a26c7ca3026bb4d8226903ba2267bcc37267819c6265a5571262d14b5260b0116254b631f2547231625468c90253c66e6250212cb2479fd822439283e23bec4f5239eb67e2363c52d2348eacc232c3b70231f625f22bef5a922939165228cd0dd22557102222ad0a7221527e9220638c421c98ad12181c480212a72d5208b65532074f6182061a48320447a732013fbcd200767a41ff9847b1fe823dc1fda88831fc004321f8d2e931f811bed1f6a56971f0197af1ed82f4f1ec6b62a1e79f83a1e6570541e09631a1df2e6881d90f5fd1d7ba9d71d76d3481d59b3e21d56a61a1c30686f1c2b91e01c2adef21c0ee6cb1bfa0ae01bf53451
  | 5, 3 => 0x339d48113328ce9a32db5526329f4d2d329e8b683256106f3220c8c631dd596031a80ded31941201316802ff31044cfd30e1f47130bfd7fb3055451e302618603003545e2f8da6bc2f8224ba2f4c6a262f4793972f3d27512f24fe642f0be2b32ee01acb2edebd8c2edeba202ebcf3702eb6ded62e5761962e3592972e30bc082df0260c2de7f1ac2d8202872d5c8ae42d318a5a2d1401d62cd1ef4d2ccf11202ccd18be2cca3a912cb852782b8510a12b6fe68f2b20e9df2b1ebb432b1336852ab44d8d2aa2cd522a7e757f2a2d7a682a1fbd4829dd101729640d7b2962fb1a293fc9ca28fc3916284db9612848e2d2281e4d0627d59ffe278d028727882bf8
  | 5, 4 => 0x40e05d0f40bdbfb640ad5a32409d29904061187d3fd444d63f2a953a3f155d723f1086e33ebff9b13ea24c2b3e943c673df938823df889ff3dce39223dc962933dc755183d8e36823d8a7e9e3d3bf57b3cfe7f713c8b03d83c82fd0f3c82a7823bffd5263bdbb2f23bc3dcdd3afecda63afcc2753af7ebe63adcf4f83a7996bf3a3f352f3a14fe16397d8db8392b30ec3919eed038fc957438eaf43538c9eb1638367643382d56f937e09a0137bc70d8377c5c95374127993739320936ea1c8636bdc68d36bb738c369baaaf3699a4593674f9da367470683592c0df355dabb63545850b351f7dd3351f2d8e351aa74434d570d734d3d80d347f5bde34462bad
  | 5, 5 => 0x5051252b50449cd95039d94b4fa50eaf4f8e27ab4f8b5d604f46a7ea4ee510a54eccae044ec7d7754eb78f7d4de06e174dd749cb4dd1ae414db5f0294d9598764c1250dc4bc3da9f4bac74e04b6025644ae0a4924aa7c4184a5852bd4a3409914a01231a49df4e6a49ce25c849b5a61048d787f748d2b16848be938a482a41564805c41b47490c7947170a8845f756dd45d3a6e7459d359d4565b57f452dd24844edec8444e1cd9244c40fa4446a1ced445b020e44403f334410976843b19ce643acc65743a7a7e9435d924b430ffc75430963b1430751b642cf2ccf42ac3f864279699e4213943d420ebdae41e5b1ef41d8f52741a5e7a341926e01418fc3cc
  | 5, 6 => 0x603aa4325fd503395fcb3f815f26cc2d5f1cc9165e6217a45e57736c5deb8b275dcc186c5da2719d5d9f67655d9d9b0e5d9751df5d70d75b5d6f219b5d5c33ca5c876c2f5bb5a2275bb0cb985bafac8c5b794efd5b2d65085afe59c75a0f48585a0a71c959e8676c59e38671593c247358e7b96a58adbab358a20475588e6045583c34d85809ee3b57d39b295789a12657120fc456d6afbf56d1d9305681b3a65671fab856559360557b84755509ca8254f791e454d0f041543275c25421e9a35411f2e753ef26c953e0228853ccf1f053ae7cc3536bac1a534768695345dea05319586453062a0152f1f58052f0468d5274fc145194a126518fca97507467f3
  | 5, 7 => 0x6b9a0ca06ae4132c6ace26a36aa5048b6a68b71c6a671c5f6a50cb3d6a4ea0736a0efffc69f92c44699dd9d669990347699167cb695e344368f65fde688cff186831d6146830bd8867bbb3606791d5a66780237b6776915a6772a4dd6771bacb676d8c7a6757a9e26736e06b670c46a466ac57cf664cfec9660e9280660520c465ffcdcb65df50a1650ebca464ca810664b71dab64aabc32645bcb3d6456f4ae642bd74c642394a4641c84cb63d21daa63a6d6566387ffd5637c6b0f62fbdd6b62f3e4ef62ef0e6062db1a5462b13034623e14e2623cebb361880da1616a49366113dc9160fc083760f731a860c3122b60bdbf3260bb5d9660a9b6f260406860
  | 5, 8 => 0x797cc185795292f679263f807918da4877abbdae7761995f7712ccd776e7a8e776e1368576dac63a76d555ff766a20a3765a73877600420475ed159c7567c4037502ce8f74a40f58749ec1f0742f031e73b8e53c73706894730af9f6726bc7417231dff5722255f4721aef8e71787f527119a5717114cee270dc1b3970864d61706c10c77025b56a6fefe0d46fc0bff66faa330c6f9388136f22aa176f1fcbea6f02bcd46efe58a16eecf4856ed376646ecc64e66ecaae206eaf46046e849b766e78cdec6e47ddd26d7e1fc26d5dc2486d2af9956c73d2fb6c65d0766c51336a6c4334536c33d6e06c300a116c11aa806bffaa046bfddd106bcbc23e6bc6ebaf
  | 5, 9 => 0x8bd7e10c8b2842c18a373539893048e1892b300188f41f048841fb15882eee1a882ecf8b8829f8fc876f0fce86fa76d686e0969e86cd272586aacf99862b5bc785e0cab2857a07f3856f7b258557c1938551e7ce84f90a0c84b4785784762fae8469bcaa841befaf83ea31368373639f8309d61782ecdf8182c13a328230b147822bdab88166183c814367bc810f07e980388a478033b3b87fc44bfe7e5a4a7a7e0801c57d78a4367d4d7d3f7d3705dd7cf89d7e7cc701dd7c7313f57c52e0f67bf4df697b9ce4cc7b5d7ecc7b5c2b827b5af01b7b5754f37b1218af7a8ea6947a7c06927a7055dc7a6915d47a643f4579cb47c579b3d8cc79a2d61c79853d54
  | 5, 10 => 0x99a13ede999c9c629997c5d399276a8998b87bde987aea3f984eeea997e18c059775d4aa97737f4397727b5897446f23970d34d596db82de96c03e9296bb680396b739b2968c9a3c9667017696622ae79655f3dc95d9a8d595d4d2469555349195505e0294f4d82e94d81bd7941dade593cc6d0493a12dc09365d2e293548bfe934fb56f92fb8a9692cb629d92bc25fc92949db79223419291a6439b91997445917e2ff99179596a91752b199113e5439103b3f0910132d290d3d100902bdd019014a7568fb51a188f8c18df8f8a1dd18f71c1058e1446098e0f6f7a8d8409ae8d7a61528d4330a98d2963bd8d248d2e8d1df1d48ce132f98cc9bde58c205a2b
  | 5, 11 => 0xa7571b4da671fb79a66d24eaa62cfcf9a6044eb0a5e76454a5bd5aeda57b7dfea576a76fa5424511a53d6e82a4f5d897a4c1d479a4b10931a489b5d6a47b56a0a3c41ccda3bf5b96a3ab1b69a3719dbaa36116cda35c853da35c403ea31d1c1ba2f2208ea2b38adca2b22d9da2aeb44da2ad570ea2ab36ffa273290ca2609d5ca20ca314a1d80bb2a1557298a1509c09a11a294ba094921ba07b4c54a04b33c5a021fde39eacc5669e679d6a9e1ae6699d5adb439d58d20e9d4f13829cd6dd949c6003229c350fab9be00eb59bdb38269bc492b09bbf435c9bb257eb9ba9100f9ba439809b962c1a9b34e6449b09252c9afb73b99a0084c699fbae3799ed3fc6
  | 5, 12 => 0xb71e865bb6dac1c7b6d5eb38b6bc4bceb6b0fd18b6869120b63eb39db60bdf36b5e964c0b5ba026fb5b92200b5b44b71b57957b4b5748125b556e041b55209b2b47a4950b41da234b3e75316b3b99276b36a603bb3094c8fb2cc26bab1f6415ab1f36cb6b177f30eb15deeafb1591820b1236770b0eabf03b098e98eb0721909b05e73e9b0599d5aaf9c7effaf97a870af21f609aec15418ae6d86ddae0bf7ecade86e27ade39798add7a5e5add38b0aada09754acb854a8abee94a0abd417ffabb7f18cabb40a12abaf3383ab4b065baabd8c97aab8b608aa80e1daaa7c0b4baa6ef5b1a9ad6c95a95fb20ba88a1e62a838cf79a7a7ed91a770b822a76be193
  | 5, 13 => 0xc439bf06c40b2233c2e56708c2e09079c24164b4c196d6fdc14c0dc2c14aae12c0c46395c06c7f8bc02f94cabff88758bfbcfd89bf974ab0bf927421bf737dfbbf0e7210beff2e71bedcb4d6bebc2502be7b3429be765d9abe1e42a4be03a9ffbd87e07cbcd3013cbcc43b7dbcbb2089bcb9d09ebcb5fb84bc9ca3adbc82b7debc7deb85bbe4d362bbdffcd3bbc3b8cbbb9b1b81bb9a4057bb78fa15bb429c86bafc1108ba7caf93ba7aeef0ba622286b9d89a5ab9cdf561b981f610b95e0d99b94e8442b945ce9fb940f810b9392590b9344f01b8fe7f3cb8fba10fb8ab28e2b88e35c6b8475872b8152f15b7c46518b7a0bba7b752505db731025cb72c2bcd
  | 5, 14 => 0xd2d598bfd20eb965d15eb9ecd0fd7416d08f5280d07aecf3d068703dd0465876d020af71d0120de3cfef02f3cfe8ce54cf831c9dcf7e460ecf619af9cf43085acf3e31cbcf2cda10ceb703c2ceb6420ece82f53fce7a8b4ece40242cce19d2a1cd891e2dcd74881acd6493a1cd240f99ccbb297bccb652eccc981a27cc8e471ecc8702c4cc5d9d9bcc2afee1cb9cb513cb5d1137cb583aa8cb38de5aca7f8a55ca636734ca02c17bc9fac911c972d70ac95ab554c923efd1c8cf2009c8b485a6c86b9139c82f9b54c8228508c7bf6481c792da4dc7295264c7043e4cc6d99a12c6d4c383c673b0b1c5b9d4bac57daae0c4f56226c4af1472c4816c11c4806b34
  | 5, 15 => 0xdee155a8dec29abddeb6f632de243b4ede2403bfde1f64bfddf9cad9dde35281ddd129adddcbba62ddc13115dd8ad386dd4f7bc3dd0fde50dc8b5f3ddc513f90dc0e7002dbb73870db28542cdb01ce03daf93df3daebcec3dabcf019daa0882dd9ea5b5ed9c4f0cbd9c4ac0cd9a41d9ed98c0d9dd93f0056d910f95cd8edd89ad8e22cb5d8dd5626d89b552fd88f1b14d7d8f2f3d7a5ef5bd798a4dfd793ce50d79100cad77a4667d7756fd8d74950a4d730fc76d7205751d6cf4d7cd6ca76edd6a0c885d67f5821d63f82afd62a0bd1d623c110d6105bc4d60b8535d5e64593d5c4f90bd5c337a8d5be6119d558ecf2d50417e6d4051679d3ea8001d366affb
  | 5, 16 => 0xe9c172ece9c085ade9bbaf1ee9811031e912aa43e90e157ae8ee9dd6e8ec3129e8b5760fe8543039e80b489ee792ffdbe78c554de7877ebee787782de70e1250e6effc3fe6e77e2de6e2bd77e6c8a234e65d72bae6487284e63bd847e61214f5e5b1d197e590cdc5e55c07f1e5320f91e53083fbe52d6c79e4d61114e48ed7d7e48b672ce44f996be4437f3ee43f80d8e43aaa49e4330a33e3a62d62e396d307e3957fbde3160e9ee3033faee2fa2e8ce2349df6e232cef9e2316e4ee20dbefee1d3310fe1cc03b7e13850b6e0ce0a1be0a51fe4e0a2a05ae0843e88e04be0ffe0452025e00283bddfb7f63fdf9dd8aadf7d9e91df6949dbdf41e989dee62c37
  | 5, 17 => 0xf65a05e4f64d9a44f5ca69c5f5858ff4f5407cf9f538661df4e217f1f4d9b145f4d7b6b2f4b67c13f453c58bf30be869f2b720e0f2af2eb3f23739f3f2240001f223f341f1c837aff18c7c26f141b81bf14093def0fe790ef0faf0baf0e4e5cbf0dde96ff0dd32ccf0885b2cf07b4f50f06a2c16f03928f1f009d10fefddb806ef7d08f2ef2e6720ef2074deef1bc31cee696957ee54b8dcee04c4dcedde5c4bedcc4aeded67b244ed41ddeded0e4761ece01758ecdfab2cecd7c885ecd2f1f6ec734e95ec490353ec47e69cec0ab0cdec00dad9eba2ec54eb3032e1eb281d7deb0d0070eabb18f8eab64269ea9e168aea3cd0b4ea0025f7e9ec5887e9cf018c
  | 5, 18 => 0xfff972ffffc79febff9f0a2aff8a28bfff617dfaff18e0e6feff290efe84987efdfd6523fdf21ea0fdc05ccffd9ecd40fd6aff3bfd463560fd3769e9fce7d46cfbcdf727fb72fea8fb47d377fb34c847fb0afae5fb08b808fafe33cdfaf44585fae1e397fa828b92fa725ee3fa65f33cf9e96686f99aaab3f94289e5f9265892f8bb568af8b5bd42f8ada278f809dccaf7f92f79f7eddcb9f779488cf7118c4ff6fa5c17f6cfaf06f6b04679
  | 6, 0 => 0x6a72c5f0690e2a60658de2f0657c98505ecad4f059db1ef055960d804f96d9304c6f22404c3773b04c21b9504c1353a046f30c004560103044cb8d60447e24703f184c403ecae3503e94b9c03cf5e6e03c898250398c42d03889f9a035a57ea03421f0d032c392e032bf98c0327629f032722fd032586150311055d030abf3202f0aebf02e9761b02d0804902afc82102a3fa20028120f9026b42880264ab2502243b33021f64a402042d1101f3c40f01d3564101a76ad501719af3015c6f61011f9680010f76b2010d00cb010aa023010a35cf01092c8e00e4194100cb771000acd78a00957d07008289f9005bb4930044bd3c002f3f98000be62b0006f7a4
  | 6, 1 => 0xe2739aa0dfd82790dfaa44c0def83620dd7a5660d6ebd470d4b4e9d0d23787d0cead05c0cace2310ca80ba20ca777590c8c8b930c87b5040c83a1b10c3a6d980c217b1a0c11a2fc0bfb867f0bf6aff00be93af80bbb60490b8a6fa10b6d2aa80b62f8330b1563250b1418d30b0ae2730adc55540aa6ca250a8b09b90a80e75e0a7c10cf0a625f7c0a18841b0a0ed7b90a073c3409dae02e09d6099f09cf071809ca308909a269a3098ec76f0989f0e00955494d095072be0934f36b08dbcd6b08a031c808553bcd084264a40833cf5f07fc0fd407e169e407d83a2c07ad512107a6493b07a47fc50794ede806d6ed4206b977e606b687b906b4a15706b248a9
  | 6, 2 => 0x15a72610158f9fe115862d3b157e560e1573a2c61565c29f156358d61550288015427bc515330fcb14f9056a14f78c5e14ec72a8149ac900146b8d31146641a114446f5313efdd5113e6bf5c13e1e8cd13731bc41370a182134e83c41331a5c31301da6612edf1a312de679412db058f12d8e15b128acd4e125ffa72124e5c66123cc0a4121d23fd12184d6e11db1c8111d6e376117e30de11795a4f1113eb5810fd6ee210f79ade10ea060d10e0ac6b10d36257109c2ce81097565910733633104a5b17104786800ff42ce10fd2445f0fc5765d0fb6f6d10fa46e150f751e6d0f2fc3760f0260ba0ee553770ec24c770e6db9d70e68e3480e35e3ba0e310d2b
  | 6, 3 => 0x1f52553f1f4e1a511f066ced1ee496c61edfc0371eb258871e6570541e5f2e891e3e24361e2d61cf1e0400431dedc9061de8f2771da37f6b1d8efdde1d8a274f1d87617d1d5f1f0b1cf4ffd41c5772c21c311d641c2e71fc1c2d5a561c2883c71c19ff791bc5544f1ba67be71ba1a5581b79c4b01b74ee211acaa00b1ac5590b1a6887811a0593041989e8af1985122019728be6196db55719692a42194266c4192361bb18d5c8c3186170d21853e7a01843e8ff182d5b7c178aa152177e431f17796c90171d2b1a1717e8fc1706e5af16feffd016f98a8416ee3d4f16da5d0816871c30167b2a36164e9199164b4a4f15dfc6a115ba0beb15abfc9f15ab9942
  | 6, 4 => 0x26b43f0926af687a2601d22825d7ab3025a6cf05259e85bb2599af2c2586953a250908db24ee49e124dac6a924bd8a7824b27a5e24a7543f249d6108247d79ab24235ad2240c3dc12407673223e0335e23bec4f523af95f1238d974c23899f8023826cce237f5e9c233d4da222fcd12022cda0f022acad782295e726222d6c1b2229f4022228958c222715d5222487af21ac02fe21a6ca4921994e852177a4e021732bfd215f29ad214c5c2a20f7e7ef206c2ea5206758162061a4832040f09e2027de3c2022f904201e22752006d21320058edb1ff21fe41fd7fe641fd327d51fc687291fc4dd9d1fc0070e1fb7d5221f9077f21f8d2e931f67255c1f65d212
  | 6, 5 => 0x307601c92ff684c22f7edf2f2f4c6a262f4793972f29a9512f21f79c2eee9dc62e7f1d842e7849cb2e681b4b2e4d6e412e2ba8092e26d17a2e2551c32dfe9ca52d3d9b882d33982b2d2ec19c2d183c382cf5e89d2cdb97702ca9b04d2c570ca22c4877812c2bdd7e2c0b8d622b7939922b17c7752af376052ab476292a97012b2a3a5d152a35bb5529ff991129dfe90329d664f229c5092e29a2fee4297f23b4296c8754294e4c5a294975cb2948f2fe293fc9ca293770b729329a2829260cb22906160f28fd76b828db7cc628c2bf7628bde8e72850bf30284cd5c1282aa33727b50cc027a96b3427a1c11427402c582725ebd5270b996a26c25da326b55ec4
  | 6, 6 => 0x385ec8e5380242eb3801582137bc70d837aaffe93793c208378eeb793777039f3775852f375b8e3537454767373647a336db98a036a99903369ffce03693d9ed363a2736363550a73624bdf235f9b5be359ed1963593784f35728263354fe8a03545f5b93543178c351221f1350bb5b434b5503c348885fd3483af6e3473b86d346ee1de344278d83416765833f5ff4833dda83e33d7e037338b3e75338667e633656e8432ff06fb32ed33b3329adeda3275a6c43270d0353267af7f324f6497324a523931dffa6c31db292b31b4efc031a80ded318a861a31749bf4313bb188313a0ded3136daf930f4c7a830bb482b30918fec3090ba6d308cb95d307b20c2
  | 6, 7 => 0x3f3a0b3e3f36f9fb3f35d7db3f18a07c3ef06dd13ec5f1d83eb6aff13eb3f4963eaf1e073ea163cb3e747d783e55f1e13e2f8cac3e207f3a3dee5dfb3de9876c3d7843cf3d736d403d5622633d45a29b3d4451843d1fc4d43ce606333cd5d0a13cd0fa123cce54dc3c9224c13c55fb053c433d163c19786f3c0e5f793c046e2a3ba801c13b90a2643b7c35cf3b71aca33b5ef6f93b26a2443b07e3ae3aefddba3aec3d763abd998f3aa69dd83aa3cb873a9ef4f83a91f7393a8e2f413a4d2db03a3a9d8c39dfb77839d9e20e39d34ed939ce784a39ca949639c5be0739a45927399cf32a3971e5fd396d0f6e39584357391adaf53901969e38f108f4386aadb2
  | 6, 8 => 0x46420c6b4641a006461e16cb45d1d68045b4eb92458662524586417e4521e47444d8fcb744ad060e44a7fe3b4492f233448f518d447cbd03447c19d74478b1b0442d42c943e5a6ea43cbfcf343c6705143be412a43bb62fd43b0421343a7882543986bba4358fa19432a710b42db62cd42c69a7542ab7d4b4287b134427de474424f0913424e22d2423f6fbd422814cc4212b09d4208fff34194bd6f418fe6e04141537a411f3e6f410409d140d2247740cba12440be805f408ebacf4016a7b34016a22f4011cba03feb420d3fe8ac713fe5da203fe103913fe0d24d3fdbfbbe3fcc3d4b3f7cac253f6b74eb3f6af7753f68b5743f6479383f3bd08a3f3aae6a
  | 6, 9 => 0x4dff576b4decfdf44de455c74ddf7f384dd749cb4dba4c9d4db527d74d6ef4044c8d6c244c8ac5cb4c3ead0c4c2eb4744c2c264e4c07bc5d4bdf82394bda6a3d4ba4ef1c4ba1a2d74b1b4ca64af6a8f64a9186e64a8c26414a80da564a7c03c74a333fe94a2a97a34a25c11449f97ee149df4e6a49cae6e449b84f32499eedb5498844da4983502d497e799e492eafb84917f17f490e0b8c490bc98b48e1dfff48d196d648ccc04748ca27d748b9f72648b2be2848a34793489276a14877b35f483a8255482df62747ed8be447ed4c4247e1077647affa75478385df47701a66472c593846fc9e7346fa5c7246e58de946e5184e469a2b4b469a01d94675fbde
  | 6, 10 => 0x55480333552b40bc552add5f55232922551fa767551ad0d854dabbbe54ba8aff54b253e854a8fd25548c8e2f5459a8be542e167b541ee3ac53f5649553f08e0653e2da2053e021b553de0391536bac1a5366c3b85361ed29534768695336961a5305155753000dec52f7367052ce356c52c3d8de52c357c252b0e9e05245389d523241d651ff799451e914525170c30d516e34e7514b8e6351051d5350b2ecf350649a935059bd0450460fff503d6cce503987165038b78f5034b354502f1eb150218ce6501bed8e5012f2f34fb416ae4f8e42954f88e7804f6ca63c4f67cfad4f674d0d4f1736344ebc428b4e9c32e44e95a27e4e64eb644e4c41494e169c03
  | 6, 11 => 0x5cfaedf45cf4d2525c9c99295c97c29a5c82b4a05c3f95d55c0095205bfde1b65be576f55bd535a35bd1cdf85bcde4b55bafac8c5b794efd5b5a05995b25c0045b1a7daf5b08dc075afaa1bf5ade58fd5a2e28bc5a105a915a0a914f59fc999859f89a6f5984d721593ff35e5920122a59092ccc58f63c6558f1d00358edd83758e7b96a58e2c9a858dac60a58b1bcd458a812125868ac1b58550ce0581a767a5797ffcc5774506f571dd85457120fc4570fab4e570c62ed56fd873c56de76b35696a4f95691195d567257fb5672378c563f83945637ccb35619b8915601af4f55e29c2c55d08dc855a967f0559ec35b558a849f5587bbaa5585ae10555d7f9e
  | 6, 12 => 0x6431d15f63fefcf863ecc7b463ae005863a5e97c63a3a77b639dd3a9638b81de63853cb26365cc796349fe0363452774630bb27962d9dead62af1bbc6288e15862834ec4627c153d626d67126250509462076e1261d9173e61acb03861a18f4e619a1df161947c6361923a626186d2716183fb34616127b1613e6bde60b9ba6b60add34060a4bd526070df0a6067ce9d60509b4a603b17665fc3d9d45fb324ef5fa722595f90f1ee5f6576785f4ab62b5f4421ba5f3ab2cd5f26cc2d5f1e43f35f16e8875edd3ff35eb3f0765e87feff5e61af6f5e41f4b35e3a5c765e384afe5e3673335e33de9c5e119dbf5dd5096c5dd032dd5d6ed9445d6d0d235d06a59a
  | 6, 13 => 0x6b62c8656b3a13256b26dd0e6af3d3c86adaada16ad2e0a26ab14c156a9b14d86a970b926a963e496a5f2a9a6a01ab7769e870ec69e39a5d699167cb698d5e19696424a6695e9364695a7f9e6948caed691740376912c67068f00ef168de693668cd907768b6b4d468a9946f68a4bde0689a5c57685a7c9d68516c6a67f8de7567ccfd7e67aab76d67443e4a6742970c671dacbf670c46a4670125ba66f07e5966eebed166e39de766e366c766a0f69366788788667211096671aa2665b1c52f65b14f3e6580bc026580419a65269f1a6521c88b651dc9d8651b87d764e4939764e44bba64d756da64caa73c649e736e6499511a6486305364710982646c32f3
  | 6, 14 => 0x72c632297256b48471f2a8e071d16ef0718cc1b47176df1f71729830716adb30716ad64a71665a557162fa98713fd6f8710a163471053fa570fb9a3570f75e9b70ed640b70b9899370b4b30470947849706db97a703c5a7370286c207025b56a6fc11a896fa5a3d76f9eb6576f90f4156f267e8c6efe234c6ef2cc216eecf4856ecbae436eaf9cda6e594ed06e47ddd26e1765106e164d966dfa5ab46dec6fdc6de87f5a6dbcc28b6db4d6b46dad31466dac82df6d93874f6d84122c6d380ad06d14221e6d00465f6c7d5a7b6c6c57596c67fba56c5fa1ff6c51336a6c4e553d6c4334536c39411b6c1637726c0b11836bffa1116b9f07246b9a0ca06b7825c1
  | 6, 15 => 0x7a230fa479e0e3fd79e036cc79dc0d6e79d5d37979c6a4d87990861f798dabdd79526ff07949d8b3794796b279350b23792cd0e97927fa5a78f38eb778ec430378d05f0e78c102fd7848f1587821e77177fb459077de6bd977bf204077beef8377abe78d7788b5fc77744bfb775b1c827753fbaf7731055c77137d8976d3dd4976c942d876a3ab3a76a13e69765adcbd761d4bd876043e5475c4a72175b96b5375535807754f7ac47522eb45751976097505dc7c74eac5a774cb1eb474c8476974c6618e749ec1f07493c4e074690ff07468ed1874641689743ecf71741768367407ca1a7402afa973fdd91a73f5503273f1ab7373afe8eb7361c2ea72f46f63
  | 6, 16 => 0x809ed45e809e4398808a2bb3803e4cd98031d17d8017a1038012ba567fe53b5d7f7d78bc7f758de77f7370107f651e3d7f62dc3c7f6083f57f3072e57f2f1f9b7f268b6b7ee8d3367ee3fca77ed294b87ed016b67eb9f2877ea2cc317e97c2017e94a18f7e6600e87e3555f97e28cb1b7e1220117ddaac457dd5d5b67dc72d177db61b627da2137a7d86d4407d6da2187d4d7d3f7d2f316e7d2601b67d234d9b7cf787ec7cdb5c1b7c7313f57c5514be7c4cd73c7c1b4f607bf9cc327bb4d9f57bb1ae3a7bb003667babaa3d7ba6d3ae7b9be9987b94ba8e7b8ea1d87b85c2767b228e717afb79ec7ae6643e7aa5aef67a9509417a84557a7a7c06927a6872bf
  | 6, 17 => 0x88326e23881104a28805f74e87dd5a2f878ea319877ec0b98772b8bd875e17048753e9aa8734d7e08715e09a87112ec686e6aabc86d24585866dd83d8667858c865e3d5f865966d086312f11861f31cf861a5b4085e0523185c9d4318583d05a85670de3850a59d58502334884c0d86c84bc14f884a6d26884a2250384a1fbd984717cf98466ae91844410a584410dda843d5849843c374b83fc012083f0f5a0838c2d66835c61ca8330e10383122b1b82e7730882e5501482dd1c4082b8141b82afb0b1828ee54e82399685823897e6823694ea8221c22b818ee5d581771b1181340726812576f38104af6080f6e88e80f211ff80dbd25b80be406d80b969de
  | 6, 18 => 0x9034cc2f901e14b38fb3395d8fa740fd8f97c61e8f9484608f85ca378f58c91d8f58897b8f422d0c8f1c3ed58efc54e58eebea598ecce5e18eb64bc58e9e101c8e99398d8e8bf47c8e50cb228e4bf2218dac1b058da572488d92e98c8d84a4218d8372178d3c06a18cf17c328c4591fc8c3c2eb08c11c50a8be91fc38be7fa3c8b9f15e48b82536d8b5460d68ab31c1f8aad39468aa4b7b38a7dc3b28a730b7f8a55e79b8a506de38a0b219689f2ee6d89e74f3789e0929689cc888a89b7579889a9dbc089a9368c898720db893f70938920a5ee891398a288fba1de88cafc6f88c625e088b8b0e8889c4b4e88885933887249ee8856cc148850daf38841fb15
  | 6, 19 => 0x96e4b52c96d7e37596d30ce696ca345396ad774d967b719a967749859655f3dc961dd6119607701d960374bf95fd641395fb970795fa85e695f88d8495f5af5795bb575e959f0c579581d93c9576dac8956cec66956cbe969567e807955c4e059539cb089524ff3194d692f994c8d87f949eeb84943ff4bd93ce421893cadcc193a9ea459374a8b29365d2e293621e3d935251c392e780e192e607d592949db7927a0d8492704674925c6e2e92590b099257979f92487d5f922c485491bd6106918a0715915567b1914147ff91328f1c912db88d912b2e5c91159ac89113e54391118dcd90fa62ca90f3821390b697f4907eb666907948c590646039904291b4
  | 6, 20 => 0x9decbbd19ddbd9a19dcf54769dc93afd9db359149dae82859daac0cd9d9ea4219d544d899d361d149d21b5ba9d1f6fec9d0ef0249cd0e6c99ccd11aa9ccc103a9cc8bcd79cb705f59c8338c09c81e5769c3b8e679c1bdd469c0102859bd6d5f79b9696a99b7531259b705a969b686ca59b34e6449b1bb5e89b091f899ac490019a6feb619a6273a99a2d307d99e0fa1d99944375998e8c75996e65f4991d032498d9722098b91b8298a42cd69887b60f9886692298845164987ac0ab98689c17983a6a3c9839b91a9828166e97f51b2e97f40e7b97bc1c1d97aea6de979b19a29785be619761075d975d0f91975c30ce97583902971bea989713667296fe56a8
  | 6, 21 => 0xa5a38837a59f1bd5a57b7dfea576a76fa55df62ba5591f9ca541a9a3a5240f61a4ef51a3a4be3201a4309d9da42f900ba415b59aa40869bea3ff4a9ca3ea9a00a3db0f5aa3bd8787a3aef473a3aad30ea34cb811a316b356a3117a0ba30732c0a2f567ada2f0911ea2e203d1a2cd06aea274cad4a273290ca256b3c2a1f8c1d4a1f3eb45a1d88c8ea1b31470a1ab3a38a19812b7a1963f0ba186b22fa15e443ba15debdfa15648f7a12ce2b9a1000cf2a0eb4c97a0c2dddca08b4f63a07b4c54a038fe88a02d175da01be792a0171103a0134f4b9fcd16439fb370649f3444fe9f2db08d9f1b21689f150c9a9e7b78ee9e49b3ec9e42a1ed9e30911b9dff4cd3
  | 6, 22 => 0xad8676d4ad7e7560ad6f30f1ad6bb3f9ad5610b3ad2358f7acc5fab2ac4f88f3ac41866eac3238f6ac2d6267ac048e53abf16d8caba0569cab6a3a31ab5cef2dab4b065bab48f540ab441eb1ab395322ab1126b5aae596d0aa834634aa75c52aaa661dfaaa1a58f5a9c97904a9bb8dcda9a25ebea98ef48ba967b509a949e4fba9450e6ca9325c38a927e609a92371d4a91d1df3a91798bea9045c26a8d44127a8d0c4a4a8920a8da81e7703a80b6122a7d30bd6a7d0898da7a6549fa79dbd10a75c10b3a7352c74a6f5d577a6cf0f01a6c5ebfca6c0a3c4a6bf578ba6bbcd35a69fc1e7a69b1d5ba6953519a62885ffa61dc24aa618ebbba60d6268a5b6789e
  | 6, 23 => 0xb56400a6b53e376db4ef4f65b4eed4b2b4724aaeb460e920b3c67449b3beb21eb3b9db8fb388b60ab3785050b3735c66b34c272db32f5102b328cb40b310568ab30fd614b2cc6092b2a3e9edb2a23ef6b29561ecb26c6766b263ebdeb249d523b23210cfb20d95edb202fcbdb1fe262eb1cb15aab1cab2fcb155b61cb1518b80b0f7e3f7b0ecd6a3b0e91395b0e43d06b0c9d09db0c6c284b098e98eb05a5908b038cdb0b010212eafe4be8eafe1cf8aafdcf8fbafc0751faf5c678eaf5b3b27af451cb4af404625af39fffdaeff1badaed38f28aec4585baea9c3a2aea3e454ae877c75ae8465b0ae59fc0aae341e43adec90c1adb64b7dadac906fad9591b3
  | 6, 24 => 0xbd20684dbd20287ebd0b974ebd05c8a9bce1ce48bcd78f84bcbe1fdbbcb82261bcb55010bcb07981bc99e872bc640ccdbc5f363ebc4c0229bc2edf20bc2eb8d0bc2e96eebc1dcfc6bc1c5d7dbb9567c8bb9563e8bb836a86bb7e93f7bb78fa15bb580dd4bb35c8e6bb341e12bb32ccfbbb2a70f2bb0efb34baef0d8dbadb6f9fbac6f8d2bac25656ba793fcaba5837f8ba4d68aaba33f6b4b9e859f1b9a54691b9a07002b99c19abb997431cb960281ab8d27a55b8c09a81b8bb1d8cb88f6bf2b84cd1c9b84babbfb841c475b8396726b8025fd4b7e5f886b70e12acb6c6d4c5b69a0a86b69533f7b6891b2ab6765515b5f0be62b5dc798ab5cb68eab57adc49
  | 6, 25 => 0xc3be0461c3b503d9c38367d8c3768eaac36cd9b6c35ab58bc347a358c33abd1ec335e68fc2a192a2c2a05befc2a03f58c29bfefbc266b725c232beaec1fb9f78c1d92f79c1b2a9c7c1aff564c175fdc1c170edb9c16d33b7c15b6c9dc14c32f3c10f05c6c101ba4ec0c09abec0b515ecc0a29c04c0886331c0762cabc041011fc03d848ac011bf63c0022485c0000b1fbffd4df6bfb7ce64bf78565ebf5a3f77bf20900abf0d6f43beffc195befe0d53bef78abcbef49cc7bee08e13bed692f9bea236b3be8e3139be8e03ccbe863be8be681753be5d09ffbe3a0d86be2d286cbdee239fbdea1b94bd9e56f5bd998066bd684177bd59f062bd3631c9bd295836
  | 6, 26 => 0xcae08485cade44d0cab219ddca8f939cca1aedeac9d52bb8c9ade8f1c9a4d3bec97e0056c94bcca7c936579cc9026090c90077ffc8b7e879c8af04cdc8a23fbbc89fea0bc880025dc86ae036c86225c7c85d4f38c84a408cc83ba284c827051ec7ae13a8c78ba872c75c9e4cc756d7d6c750022bc74ac5c6c749116ec73372eac72c1055c6d05b76c6bf9714c6bc60f1c6a1a57dc69cceeec6778d62c667ff05c657bacac616ba96c60e5da7c5f72485c5a11094c59e75ecc5824d6ac5700b44c5597508c5551f13c544331ec53f5c8fc4e082f0c4d4c004c4bd01d4c4aed68ec4a7ee5ec45691ecc425224bc4082365c4034cd6c3e5d254c3d537a6c3c051f7
  | 6, 27 => 0xd289a909d258d827d24299dcd221394ed1f53abcd1c2c4b0d1a7b82ad19a6c09d0fd7416d0e99b1fd0e47674d0c84263d0c36bd4d0c238f3d0b7b4b9d0b2de2ad084432ed05dc5d2cfc6ac60cfad4e6dcf910c45cf831c9dcf7e460ecf3f7905cf30958acef097ceceededc0cee91731cecf0dfdce3daad7ce1d5439ce10085dce0b3899cdf9f712cdeee36fcdd630f8cdc713a4cdc14d5ecd938a26cd8c4f25cd7439afcd034539cccebd1cccbb297bccb652eccca8a7dacca573ddcc9361dbcc43321ecc3c1c2ccc37459dcc15e9dccc126a0fcc0d623ccbdfaa51cba69bcecb6ba8d4cb686079cb673e59cb5c2bd0cb556117cb4886e5cae611f3cae31b5f
  | 6, 28 => 0xd90c91cbd89b3b3dd88f1b14d83bbce2d8365ad5d81ca433d801aca8d7f4fe56d7b047e4d7745f4bd7735298d758acc3d753d634d7024a1fd6d25bc8d6cf4f0dd6ad6a45d69b2eb5d67c9a35d6572792d6463ff5d63f82afd5ff11f1d5f3e1d2d5ef881ad5d31d93d5d0e463d5afe01cd591453cd58e1e51d582b8dcd579ca03d5778802d5770f4ad56d8e02d568b773d5678606d558ecf2d52b1ecad516513ad5122792d50c53cbd4fe26c5d4ec02b3d4d478aed4c166a5d485b136d4790524d4581103d454e22cd443c65fd3bc4a13d3adeca3d35f62d2d35a4ce8d35216f6d32f3f65d315fc73d30ef984d30e22ded3094c4fd300ed80d2dbdfc6d2d3d01b
  | 6, 29 => 0xdf6f4c26df2963f3df27d755df1fc684de90f6c8de846230de2e8696de1adc9cddd2f7ceddd129adddc5ebefddb4abc7dd93e307dd5835e3dd37448ddd329d31dd0a8d56dd0563fedceab048dce5d9b9dcd1d7e2dccb1c39dcc0d575dcb56131dcb1d947dcb01132dcad02b8dc9f8dc0dc337984dc1fd8b1dbe5adf3dba26987db99362bdb973c07db7e277edb7950efdb752049db5f52d2db5d54bbdb466454db28542cdb1ab155db07c0eedaf11cd0daec4641dabeb6c9dabbd89cdaad3b1ddaa3f418daa0882dda92e086da75e7a6da6b8893da4e6264da451a37da4043a8da147ecada10e5b6da078fffd9d440dad99ae64dd97fc8e3d9688cbcd91be07f
  | 6, 30 => 0xe62f5a37e62e0954e62b9729e626c09ae5f276a3e5f13f96e5ce32b3e5af5832e5a7ca1ce59d0667e58ca685e57e55bce5462277e53e465be5396fcce52190e2e51e1cebe50ee213e4fac21be4dd3a48e4c1892ee4abb3dae4a416b5e48cc21be465933ee4337a17e40b20fce3ee2e30e3a77b58e3948a9ae38fb40be3769780e3671ea8e307fa88e2f6bc8be2e05aeae2b01c15e293271ce274abcae2706806e232cef9e23171bae22cbee1e227e852e20fa79ee1b3c1aae192397fe19065d3e1554ebee14c3756e1398c4ae0eb7c13e0d4b6b5e0ce72e8e09f6354e0836b1ae06a90b4e05ac0dde021f484e00f6a0fe007e934dffc7185dfb848bedf7e91ac
  | 6, 31 => 0xefa8af33ef768df2ef56d08def528954ef4713b9ef1bc31ceef905aeee91e0faee8edf04ee833659ee669844ee0b37b1edcc4aededbb9f59edacbcb8ed67b244ed61a48aed476475ecfcada1ecc93364ecc45cd5ecbc9884ecaf8985ec41e588ebbb009eebb17d13eb929051eb8db9c2eb81f67aeb5c260deb574f7eeb37fa22eb3370cceb334e2feaf75b41eadf1500eacd3070eac8395dea60a4e6ea5bce57ea3cd0b4ea01995bea0025f7e9ee5edde9ec5887e9bc2cb0e906cd10e8e989f1e8c92918e8bfa89ae88fe7d7e88eccc3e864a89ee8585bd3e8081bd8e7aeb0f5e7a6a7b8e7539e32e73ba06ce7320868e7201430e715d9a9e6effc3fe6c1d829
  | 6, 32 => 0xf77cca8af7604243f743bc81f73394e9f72fd1dbf72afb4cf71429d6f6fa3c53f6e8f19cf6b04679f6ad3c73f6a54969f65a05e4f61f8d79f61500dbf60d35d6f6048113f5f532abf5e7239af5dea34cf5d27e14f5b236ecf570e60af55f86bdf5531289f538661df5108d2bf4d6245ef497323bf468390df4589c1af3af46b9f398f932f3657c50f362a9fff3292da9f326f904f3223190f2f77712f2cefa01f2afd637f26e719af230c475f2225892f21f93caf1f08148f1dfb643f1c731a6f15a4451f1556dc2f1532f09f0fa6f78f0dd32ccf0c12163f0bc8370f09d9971f09a8494f084df8bf068c24ef052a080f016ae6af00a47f6efed8308efddb806
  | 6, 33 => 0xfdc65e7efdc4daeefdc187effd8f2cebfd7ca69dfd77d00efd61eb87fd36a623fd10c0dcfd0b0360fd0514b9fcfd0d68fcb97580fca1b134fc9147a8fc80537efc77afe1fc4bff48fbe52acffbe2aa0dfbd0dd3efba34d54fba20aa8fb64177ffb513026fb2bd2b5fb2759bbfb22832cfb051340fb02aea3faede704faeaaabffae49ed7fadfc848fac9d792fab971d8fab5ebd9fa6642c8fa4cc9e4fa3b4cbafa35c611fa2f28b6fa2ca798fa049f22f9ffc893f996c049f94d9947f94aa6f9f945d06af91109e8f8feace7f8de4cddf8d8f5acf8c512bcf8be5ed3f8b6babef840a0b2f811089af7f98ce2f7f56c3ff7e5a661f7d77389f7ceb243f7caefdc
  | 6, 34 => 0xffebb358ffe6dcc9ffe5351bffe2ae78ffe05e8cff8ed87dff8168a2ff7f26a1ff7925c1ff7700e7ff168ecdff13f26aff090c75fede5a23fe8d4fd5fe80a957fe7bd2c8fe204cf4fdfed752fdfa7846fdcaf63d
  | 7, 0 => 0x240767322329e705231b17662313ceb722e7d85c21c98ad121c6958121ac02fe213b338821116d4c20ac4b22207b194c203987721fdf87c21e0163cd1c69f4651c311d641afd6b9b1af627c21a7060ed1a14885b1a0fb1cc19c45e5417fbc88f17d2f66716d7f0e014ecd21f148863f31464c7e813a139f013567e69128d66fb11fc396a11785a7410ed2df110e85762104786801036f8d60fc692210f0260ba0e72666b0e6d31dd0e6d1e690e310d2b0e1c23b80deeed580c3ceed10c3a6d980bbb60490b865eda0a79df860a625f7c07e169e4074316e90718309706b977e606b4a1570620e99a0564f2f404c3773b03876782030c6ee302ba013b00c68e68
  | 7, 1 => 0x4446364143cbfcf34370c8e142e8a51642ab7d4b42ab3da9429401824238069141a37f504117d9d840bef3c1408ebacf403a9e373fa6660a3f6af7753f6479383f3aae6a3dffed743d45a29b3cfbeaba3ce606333c8ad7983aa69dd83a63e2f43983e33f3971e5fd396d0f6e38c9eb163793c208378eeb79370b87d33706b14436b7c3eb36af15f8364a4db3363a2736344b04db33dd8ea330d9886e309839682f9373cb2db806ed2d33982b2d2ec19c2c984e7c2c4877812c1b9e9a2b5e33742b11d46e2adb6a2a29dfe903299f5f70292b7fe5271756642654ccfc2652d62d264dff9e264bdd13264b9d4424bd8a782474b238246fdba9240f300f240c3dc1
  | 7, 2 => 0x640d73a7638b81de62227bba61f7de6b61acb03861a4e5295fa23d215f5742815f4421ba5ebcee5f5e63dae35d6d0d235d31e4305d0e41fb5cc46df85b25c0045af908cd5935bcbc59092ccc58f63c6558f1d00356fd873c56d22bfd55a0467355997261552b40bc540a89c653de039153c2227e539d138e5366037952e18de0523241d6519c681a50fd74fb50b6e673501b71054e066d0d4decfdf44db527d74c2c264e4c0bcfb04b9dde8f4b7aca9c4b3751b44abbda994a2a97a34a25c1144a19b3304a002b7b49ce25c849860ae14961f8a1495a244b494e4b35490e0b8c48d48d6a48534c1b477de1c946fc9e734638bc03451122b944a5189044a0950f
  | 7, 3 => 0x7d6da2187cf787ec7c5514be7bb4d9f57bb003667b68356a7b02583c7a364fe07a28e3a87a230fa47a0369e27a007ffe79bb6d70795292f67949d8b378f12a1a78cfe2db78582beb7797f180775d86a77713062575b96b53757f62b2754cefe0749ec1f0748c7dac7407ca1a73f2fc8a730a829271f4eae170baf5a57023c50b7010d4096fe1fc7f6ecbae436df8020e6ded187e6decaa006daaec266cb2dc486bac95bf6b848a006b1f38d56aa2178c6a34a1546a0f8e0769adfebf69872959697032026902bbca68cd907768b6b4d46895ca256890f3966842039367920e0d672497d56658f81965a324a7651dc9d864d0a7a46486d202641c84cb64195bca
  | 7, 4 => 0xab45afc2ab3e2563aaacdacfaa1a58f5a967b509a8d16653a828d88ca744ebc3a66fc64aa566c7cea4a5e337a3f04d9fa30556d4a2c94220a17c7881a0863de9a01be792a01711039e99734f9db359149dae82859d544d899c1bdd469b069df199e6bcf198551e1797e33a6b9762fbd795d5251394b9ce78949eeb849374a8b293621e3d92e607d591df438791784a878fe0d38a8eebea598e347da18dd2c9058d6399e48cfcd7c28cf801338bc0cecc8aef01868a9449448a8f72b58a001e7389a9dbc08902944a8850daf38816384d868989578420fad98114018c7f95e64c7f651e3d7f60166a7ebb14a77eb9f2877eb2c7de7e3338b37e247a307e17e76e
  | 7, 5 => 0xdc502ae6dc3084fbdc186f85db9ef9bedb1e1da6daf47542d9992e40d7d38b32d7735298d6e04b7ad6dc53aed6572792d57ca830d579ca03d4ec02b3d48aa8d2d2982310d1f6c33cd1b845a8d0b1d339d01a3397cfacbd5fceac30c8ce1d5439ce10085dcdb1a519cd442ee1cccf1c41caab03fbca6f9eefc890eb3ec84a408cc75f5362c5dd817cc59e75ecc56b0a9bc4261685c3c051f7c0762cabc03d848abe7377f9be681753bd59f062bc7943d8bc4a4808bb341e12bb2aee5ab9e1b98ab9a07a9fb960281ab8ac1506b7fd9d69b4a3fd61b3e83135b381f3c6b2373e51b1596aedb0895a51b038cdb0aeecabddadbac653ad6b8212abdca25eabb325fa
  | 7, 6 => 0xff8168a2fdf0d62dfd637212fd1d9b12fc9147a8fc34942dfb854e1dfb11fd5bfb04c917fb02aea3f9248aaef91910bef8151d1ef6194ea3f4ca8aaaf39a6816f3959187f33df63bf31a83f6f1dd6eadf18240daf1252440effdba4bef92fa52ef6113a7eec460d1eeaf4520ed2719abecf6a2d9ebb17d13eac8395deaba5a9be987dfbbe8c92918e88e5102e7fdc9d6e75c6b78e63fe7e1e59d0667e57e4783e4fac21be4dd3a48e411d904e3c07e07e274abcae2730b78e233b50fe194fb80e17805f1e0e05175e09e1052df9b2bafdf287904de77c2f7de315142de07883cddf6937add329d31
  | 8, 0 => 0xdf9b2bafdd329d31bb341e1289a9dbc078f12a1a771306256cb2dc48638b81de4638bc03
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x648044048521081080051013044020200102202900388100003080314c920242080408c91008080060880314402040880c4050021481122011010004010000004200900188110240102140022040880c4080603880800200808000210100000008000184042464901410c1200000000000000000c0005080b1081201
  | 1 => 0x48880404051008090a2010121402202090804040001841004031013040220264880408c900881024201021000a204001922048c0288100c051021400220228900408c13248088003101028022044000c408d10188088007101210022042000c408020188120062901000000022880440440038811820510124406202
  | 2 => 0x460804088c00881102071010400a20400080209042048120026902400c52040101c4080202881000070800080e20200008202d10288110203101314402020500c408d10088080405101400852020301c409013248090020102200022048299240400000005a220101024082046480c40406028809220310210440202
  | 3 => 0x6880c408c11008118a01101344022040700c409040248100a021020000a1048009240810018809a22010200002102070044080020041118031020000210464814408c10188098a05102000061024281c4049010081108051020380a20462814404c50188108220102244022040501c40410018812086490100085100
  | 4 => 0x648144040021041182051021000220205004404810088098a0310113440204030044080a01880a0064901124842044280c4048510080200249012000a2046080c408c100881000010818000610348004408060088080a021011244820400008200c9018811080310231402204408804040920081182021010280e204
  | 5 => 0x18220885038811a2421010008d104649084040003840800640800008c1040010a20800028401924010120480202000082040020441000608812144020442804408810188110020101200022020001020800100408a0051022100e2020010a20410028808820110100040103000822080002840800628810000e104
  | 6 => 0x4081c4084101880992609013448020240880408810088100024082144802022080c40800124408002488214402204420804048400880992409012400220200012208901008080002082000811026498a40400134411922090124006202680144040032441192429012040a2042000440800314410002088121484202
  | 7 => 0x8010200108204410388110803101104022040000a2088102880800068822140a2040001220441028808000508180005102428144045002880900071011040a2042081c40485018811222010220006202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x60603030006080704060500040003020100
  | 5, 0 => 0x1b1a19181301150617160909150c1413120b0311100f060e0d010c050b070a09
  | 5, 1 => 0x190601232201131b12212007161f1e0b090908051509081d1610191c03190f10
  | 5, 2 => 0x101b0b2c102b072a10290617280610161f032726190a03011b15091210250f24
  | 5, 3 => 0x383736352907340c1007272606332f32310930011c100f100305032f161f2e2d
  | 5, 4 => 0x9190503064116401b0c24070a34323f10190309143e3d3c093b27263a132d39
  | 5, 5 => 0x9054c40010335104b4a49034819470309463b253b4645444342240909192406
  | 5, 6 => 0xc03434f20240909080809140e302546074619244e0546194646161f46431d4d
  | 5, 7 => 0x6464246434609520a2035010307463055310729540953524b431351500d100f
  | 5, 8 => 0x29065a12165958074c524325224630434308190614064c1d0f34575613032446
  | 5, 9 => 0x524624072d0613161f200b5c092d34562409311d5b1913584306095234564619
  | 5, 10 => 0x3b4e3b63643b43121908630317462f100f62312461064660555f5e065d434609
  | 5, 11 => 0x40142a671919240134560366242419556506131634430909400307020908221b
  | 5, 12 => 0x6a55094303100f300703290d09690b29132f091022030368463109013b345668
  | 5, 13 => 0x34630701e0224256f170c286e6d1b4c1d100f426c6360161f3d551a3103056b
  | 5, 14 => 0x43604306465809084572243f06501671100f471b09060b46162d390f43434660
  | 5, 15 => 0x30f56242d75430924330908744646730730090909092d08090c65634617460f
  | 5, 16 => 0x6290924241301017658741f3103350530032258134b1b034611053116462726
  | 5, 17 => 0x3b244630460b55425506091d0c0f0616460b071f43034a03720f090309080355
  | 5, 18 => 0x8057b462d397a0b7903784e09144615260714340856242907770908034c0525
  | 5, 19 => 0x13010913106a29164948157c0324170306144007241b19672716012440163009
  | 5, 20 => 0x54212d1e70042010100f10420346807f322e65557e507d160932090825041b01
  | 5, 21 => 0x92954788382430b500503067010100f1006161f78100f090807098107290329
  | 5, 22 => 0x2580161f200b6c160c85454c1934301d0540148425124c161f1003160f225758
  | 5, 23 => 0x9161f464629432954100f3b5a35012d08192452340b5625742216571f24030f
  | 5, 24 => 0x100f09085219032509081335027e012624161f3a161f272646464e4c1b860908
  | 5, 25 => 0x7090820093539431d070908161f2d3943880b420110190f522b34560b874612
  | 5, 26 => 0x551d4d8b298a0a0a0765241924348912353d3c161f06060616190b063b133456
  | 5, 27 => 0x925507d408e31405216654b460908270b46118d161f3d298c2d6b2401062d07
  | 5, 28 => 0x9190d11161f1b90270c3110544634030b1d092a1c3130345625528f241e011a
  | 5, 29 => 0x1858101e0d1b19202a4029461d4d2422576015542d8371035109090b34560391
  | 5, 30 => 0x161f060d2d01100f92090824076e5f5e102d03050c09082403100f0306270907
  | 5, 31 => 0xf0750163b1f051d033f319603609568940d0510319340038b834c1019035508
  | 5, 32 => 0x990903090827059834351955096813031a1956655d55241d5a03163b3b069710
  | 5, 33 => 0x1090865462f02204c242955161f091946195246461343137809092d0325190b
  | 5, 34 => 0x94619463046050903460b019a56090846653346304d0c24071d4d09053a2485
  | 5, 35 => 0x462506020d031903341b9c191f551d05396519066a9b0f873163061446010b03
  | 5, 36 => 0x30806529e460307064c1755169d1546070316464c24080c011f070910071931
  | 5, 37 => 0x2d340603156c13464a1047
  | 6, 0 => 0x714a3460f463324a48d65a303a2a2a13a5b0b70a0030334463a03469f3a0310
  | 6, 1 => 0xa703782425a98f5b50037d46a803100f5b70a7037207a646034022a557780703
  | 6, 2 => 0x747807aaaeaa74adac03100fa48d03ab24259e1e336c8533aaa155245b467003
  | 6, 3 => 0x1e03464635a3134319b0afa03456700733215b7046782413071978a733a3aaaa
  | 6, 4 => 0x46a48d4672aa74b37803240386090803b22403100d0303784624b1a0100f9c74
  | 6, 5 => 0xf46782456aab65b03220331b5705b0307a2aa741f746c3b240746b44619746c
  | 6, 6 => 0x4610100f100fa00303aa243a338bb9100f46037035467403a0b1b80746b71035
  | 6, 7 => 0x303b609087403bb03420b272633aa74aa6cb6aaba9e5b7033b2839aaa7431aa
  | 6, 8 => 0x64d06be334619bda03b46bcaa7403a75b2257553b40aa74a01d4d789e07a178
  | 6, 9 => 0xaa74a25b55100f1e0307a207b4035b05075b70bd463a190a03653b100707031d
  | 6, 10 => 0xa224076c5724a113075b707846100f46356cb20908333346199e3a0b5b33b746
  | 6, 11 => 0x1303aa5b70724346032446b3aa746c03335b700db67003036c31a1a25b079e4c
  | 6, 12 => 0x7424aa357424aa744baa6ca25b70074631033a336c432409200802465b2470ba
  | 6, 13 => 0x3a03075ba7aa7433194603a375550970aa9cbd780778bf330101034655aa74aa
  | 6, 14 => 0x5b7216310c724c46c09d24100f333a7824b246aa740908b33aaa74bf075b5bb7
  | 6, 15 => 0x3308c3c203a0c1161f240baa0646aa74aa743aa2036c03161f02076c07ba3a70
  | 6, 16 => 0x305a703c6245b70bac1726533aa0703aa743ac5100faa741005c40346ba095b
  | 6, 17 => 0x24a3aa4203c86c03c703a70bb55b335b10b772030346460b46035b3006249fb4
  | 6, 18 => 0xcb5b70ca07034619100f0374aa030a24a39ec9a0244246722403460207241203
  | 6, 19 => 0x4e035b70240b240312cc0319077055241e24aa2455cc1c385b5b7065463a0672
  | 6, 20 => 0x9e0707190701ce09032f7f0719333a2303cd190313465b706ca70933075b7802
  | 6, 21 => 0x7203075b1d4d2478223a4640cc075b70c34670032726030d6c401f6607a22446
  | 6, 22 => 0x3a46aa0c3331aa137203460319a00302cccf74aa33406c3301330346aa4674b6
  | 6, 23 => 0x246c2d393a036555a1b9aa743a6cd0243a2407390387a178130307700303a263
  | 6, 24 => 0xaa0902d10f3346245b70c678a242706c03b24646a2b8aa037403245b701507aa
  | 6, 25 => 0x74331215034646076cbaaa74070707c1ba033333aa0ca2240a03466c5b03033f
  | 6, 26 => 0x330a58463aa224659f4724c0a1190624079e3bd3d2784603a0030703339faa74
  | 6, 27 => 0x4678c13342030b275b260770aa747474cc33575b435b154b0703aa74d4bfa224
  | 6, 28 => 0xbaa74303300954093a2403d52f7203a312251512331003464630b10719780307
  | 6, 29 => 0x5b63bf2413c178aad7190fc6aa7433d6cc272678461146aa06243a07c2aa5b74
  | 6, 30 => 0x4619ba074607c2240378aacd467233bf7807cc095b7007a7245b701346032446
  | 6, 31 => 0x9e27032646d803014c3333337e8e030307090f3aaa193ac1c6064c9e24244a2f
  | 6, 32 => 0x5b8c2b2478c01e13240346330301d9aa7c74172806b8b2247816bbbf46100707
  | 6, 33 => 0x3cc46465c464b0703700f034614c27805100f030c0703723330030372dbda9e
  | 6, 34 => 0x35b032d46390758073a03d82da2013a33243303556c0324d80305161f24100f
  | 6, 35 => 0x6d03465b463b9eba930924060db50303100f4b2d394603c6035a78b4b8373336
  | 6, 36 => 0x9e030b0306019e2409dc12423ba0a4a1070aaa41aa1ba1345646460cdc4678aa
  | 6, 37 => 0x243a2403072410de4bdd33190746763456098c7803030346243a3a5bc60aa727
  | 6, 38 => 0x19070307df033a70246caaa27478b978034646aa74464678783399a17819554d
  | 6, 39 => 0x32726036c3a0303b16c2909e0090808196c8c335b100fb1aa136103a219462f
  | 6, 40 => 0x6b39019f72330346e231072a03724009cc073a5b1095a3465b10290f54e10363
  | 6, 41 => 0xc2ccc601aa746c030710073a63aa0f740670c278132407240f5b7046036c7203
  | 6, 42 => 0x7419b825a7c0aa6c433a02031003266c24aaaa746c25a755c007709f8c800803
  | 6, 43 => 0x1919aa74161f3307097878c18046729e469fb71978cd03a3161fc746e30319aa
  | 6, 44 => 0x3933b4ba46e5aa74b50707aa519e6c3358bf46e455aab474c2bbc1aa34564519
  | 6, 45 => 0x1754b346aa78034b465b706c42706c463a100fb5061933b7073aba6cb7c6242d
  | 6, 46 => 0x9ea05b706cba46303a03015b70243a0334562464c63a33074646426caa550303
  | 6, 47 => 0x1903069e3a46465b7046248daabab7303a0703e633bf5b034672090819461b07
  | 6, 48 => 0x46ba406c076c461d4d5b703a5578550e031d33bf0703335509080c24b7c2333a
  | 6, 49 => 0x39e090740ba3ae7100f035b703a245b0324aa804c1d4d3abd072403aa035d78
  | 6, 50 => 0x30310c60f6c1470ba63b2a7033333463a0307ba0346130107245b700607bdbb
  | 6, 51 => 0xfe9a106030705aa74c23378072d03cd03464663333a033403b7b66c130333e8
  | 6, 52 => 0xc21933461484780367cc5b066c6c7803a0d8100fc746ea580303245b70ba036c
  | 6, 53 => 0x430f03aa6c46eb6c0702a04346462f462455072d397824aa073a5baa0303c724
  | 6, 54 => 0x3469e58463a2478ba46a35b704603dc6c345607196c783aa20627b17807e910
  | 6, 55 => 0x463046cc1b07334603ed24aa74465b7001784dc6035b70240f245b706cec7872
  | 6, 56 => 0xa2c129543303aaaa07cc190346304603079e03bae9780803c2a0a21d4d0374ba
  | 6, 57 => 0x3324036caa030b72465b03aa740706036e076c3aaa03aa3356075b3a1b0329a2
  | 6, 58 => 0x3a0329543307ab093303035b7003b60303030baa24460908aa3a0346dca003ba
  | 6, 59 => 0x3babba2aa0107aaef0378034c74ee24a203161f1314ba03222457a733a74607
  | 6, 60 => 0xc178030703aa3324a024161f248033bba342aab133a215aa03b63a26034cb731
  | 6, 61 => 0xa0a25b7014247846aa7824150565f0035b03243303075b24a0c2242507090824
  | 6, 62 => 0xc33b17858032d39333a3a0324d803076c0333b19e74b5055bd8bf07b7034603
  | 6, 63 => 0x6c6c03332446aadc1507464303b8464624aa462d391503c678075b70330908b1
  | 6, 64 => 0xb224090303080246b2a1aa786a74240b4948f1dc7846b76c1535a0aa5b032503
  | 6, 65 => 0xb12424a05b70b2070378aa46465b6c07a21bbf6c03aa07a10203336caa63aa74
  | 6, 66 => 0x9080324f20d07c7030346225770c25b70076c2424240360034614780b08721d
  | 6, 67 => 0x1db14d0729540f6c0303243b78c0037072b20ac1720203a23a463d3c03a24624
  | 6, 68 => 0x100f2910540778a2bd3503b2a27003090807623324
  | 7, 0 => 0xf4245b702407f324b1072474076c0307786cb7036ca1c25b7007a10307a22446
  | 7, 1 => 0x70a3aa46072407330703020324a7a724a0ba46075b7046072424ba46f4b72424
  | 7, 2 => 0x7807b2aa030307b703025b70036c5b0307466c24c6bff3aa74039e07aa74c25b
  | 7, 3 => 0x2403070224a0032402c1700707b103ba5b46a2ba03782446a0aa7407aa745b70
  | 7, 4 => 0x30224464624032407072407ccf35b70022407a10724240302f307030746a324
  | 7, 5 => 0xb107a7a3a2b1a024a22403077824b22424030303030303332403787033b22402
  | 7, 6 => 0x7460707a146240746a1a30303030346a2cc0703aa7403a2cc07720307032446
  | 7, 7 => 0x242433aa7446722478030724b2244624032424c12424c124073a242424074607
  | 7, 8 => 0x73a3a464607030307aa743a07aa7424070703a3a7a7072403244607243303f4
  | 7, 9 => 0xccc6243a2403246c036c2424462472c2aa7407aa7407243a467233020307a207
  | 7, 10 => 0x3036c03076c33037203072433240733c13a073abf0707469e243a03f4b2f4a2
  | 7, 11 => 0x240324c1bf07469e0303ba3a03460307a1bfc624a2cc9e7803a2cc46076cc678
  | 7, 12 => 0xc6b7070703036c6c4607242478242433f3463324f3a72424c224032446c12424
  | 7, 13 => 0x3c2b1070303b17407a2a233bf469e5b7007b7074607f4030778
  | 8, 0 => 0x242424072424070707
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 143 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 143 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 1264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1272 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 z5_576) (range_split z5_592 (range_split z5_608 z5_624)))))) (range_split (range_split (range_split (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704))) (range_split (range_split z5_720 z5_736) (range_split z5_752 (range_split z5_768 z5_784)))) (range_split (range_split (range_split z5_800 z5_816) (range_split z5_832 (range_split z5_848 z5_864))) (range_split (range_split z5_880 z5_896) (range_split z5_912 (range_split z5_928 z5_944))))) (range_split (range_split (range_split (range_split z5_960 z5_976) (range_split z5_992 (range_split z5_1008 z5_1024))) (range_split (range_split z5_1040 z5_1056) (range_split z5_1072 (range_split z5_1088 z5_1104)))) (range_split (range_split (range_split z5_1120 z5_1136) (range_split z5_1152 (range_split z5_1168 z5_1184))) (range_split (range_split z5_1200 z5_1216) (range_split z5_1232 (range_split z5_1248 z5_1264)))))))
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
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1696 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1704 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)))))) (range_split (range_split (range_split (range_split (range_split z6_848 (range_split z6_864 z6_880)) (range_split z6_896 (range_split z6_912 z6_928))) (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040)))) (range_split (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 z6_1152))) (range_split (range_split z6_1168 (range_split z6_1184 z6_1200)) (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 z6_1264))))) (range_split (range_split (range_split (range_split z6_1280 (range_split z6_1296 z6_1312)) (range_split z6_1328 (range_split z6_1344 z6_1360))) (range_split (range_split z6_1376 (range_split z6_1392 z6_1408)) (range_split (range_split z6_1424 z6_1440) (range_split z6_1456 z6_1472)))) (range_split (range_split (range_split z6_1488 (range_split z6_1504 z6_1520)) (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584))) (range_split (range_split z6_1600 (range_split z6_1616 z6_1632)) (range_split (range_split z6_1648 z6_1664) (range_split z6_1680 z6_1696)))))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 369 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 369 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 10 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (18446556044325246039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 8]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129389__k11_aux

theorem PEqualNP.Outside.V_meta_129389__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556044325246039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556044325246039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129389__k11_aux.upper, PEqualNP.Outside.V_meta_129389__k11_aux.lower⟩
