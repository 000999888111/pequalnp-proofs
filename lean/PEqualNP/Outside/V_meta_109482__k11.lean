import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109482__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xeeee0000cccc00008888000000000000eeee0000cccc00008888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0ff00f0f00000f000f00000000000fff0ff00f0f00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfefe0000fcfc00008888000000000000fefe0000fcfc00008888000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeff00cccc00008888000000000000ffeeff00cccc00008888000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaff00f0f00000f000f00000000000fffaff00f0f00000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcff00fcfc0000f000f00000000000fffcff00fcfc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffeff00fcfc0000f888f00000000000fffeff00fcfc0000f888f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(18, 82), (19, 51), (19, 83), (35, 51), (49, 51), (49, 113), (50, 51), (50, 114), (66, 82), (67, 83), (80, 82), (81, 83), (81, 113), (97, 113), (98, 114), (99, 115), (112, 113), (112, 114)]
def r1sG : List Nat := [18, 19, 19, 35, 49, 49, 50, 50, 66, 67, 80, 81, 81, 97, 98, 99, 112, 112]
def r2sG : List Nat := [82, 51, 83, 51, 51, 113, 51, 114, 82, 83, 82, 83, 113, 113, 114, 115, 113, 114]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [89142875730770]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdc98a638
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000a000a000a000a000a000a000a000af0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a00000000000a000a00000000f000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0ba3ec73dcc3cf280e3ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3e9ba7effffecfdf6c1ebffa5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (20, 84), (28, 60), (28, 92), (36, 44), (40, 44), (40, 104), (52, 60), (52, 116), (56, 60), (56, 120), (68, 84), (72, 104), (76, 92), (76, 108), (80, 84), (88, 92), (88, 120), (96, 104), (100, 108), (100, 116), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 20, 28, 28, 36, 40, 40, 52, 52, 56, 56, 68, 72, 76, 76, 80, 88, 88, 96, 100, 100, 112, 112]
def r2sG : List Nat := [44, 84, 60, 92, 44, 44, 104, 60, 116, 60, 120, 84, 104, 92, 108, 84, 92, 120, 104, 108, 116, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [61694393472044, 83803877157992, 61797875340332]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x21e0e213
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000001100110011001100110011001100110088880000888800008888000088880004400440000000000440044000000000202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f803766dc70f1c001980c34cffff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2bfacf76fde75f1d395bd5cf5dffffd4a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 80, 84)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 51), (19, 83), (26, 90), (27, 59), (27, 91), (35, 51), (40, 104), (41, 105), (42, 106), (43, 59), (43, 107), (49, 51), (49, 113), (50, 51), (50, 114), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (66, 82), (67, 83), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121), (96, 104), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (112, 113), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 19, 19, 26, 27, 27, 35, 40, 41, 42, 43, 43, 49, 49, 50, 50, 56, 57, 57, 58, 58, 66, 67, 72, 73, 74, 74, 75, 75, 80, 81, 81, 88, 88, 89, 89, 96, 97, 97, 98, 98, 99, 99, 112, 112, 112]
def r2sG : List Nat := [82, 51, 83, 90, 59, 91, 51, 104, 105, 106, 59, 107, 51, 113, 51, 114, 120, 59, 121, 59, 122, 82, 83, 104, 105, 90, 106, 91, 107, 82, 83, 113, 90, 120, 91, 121, 104, 105, 113, 106, 114, 107, 115, 113, 114, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [89177369686866, 123391091894385, 64018374021683, 82712936534632, 21316648003666, 109235168367217, 62789626909235, 98101804356209, 109097189075057, 89143006423122]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 38
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63fd31d92fe7355e
  | 4, 0 => 0xe637d08f654a1f414f70af8437bf2d1e313422c610fe7d2b
  | 5, 0 => 0xe0c450bddd80ccfcd32e12a1d1143709c7166ba6b6ad0d6db600b890b21ad2d4b0a08891ad6778dda861835fa4dc4ab2a2be29dc9b8d9bad9b418a029a89589292d30b518899ee9673e2cc2970c64e376dfbe25d68a55d825f192c025748a74453c7f53150bd9cec4ddb3cf336d7fa123087f7512e7251b32daaa94b2b19ffea2553118f1a1c986a1984724d0915b45d05c14ab503580900
  | 6, 0 => 0x7d0f120e7c11cded7ac742837a82c5b97773e10e76c2c74b7373bd0371a78fe46cc4fbe86c2a843b63c9f66961bc81b160bf5d705ebc9a965ba01ca45b96ae205ad18dfd59bb2991569c0c2d554acb824eb1d2f3486cba1e4819b5bd4810444f439962c1435caf9d425eb7693dd727943cf7e42b3abcca7a38bbc30437abcd0535aeab63348f4f132fa8d3d02c3c2ef528bde01c289f2e832712f18a25f99cd325ea2b67241e5cde22e183262046bcea202033551ff75add1f046dd31ea163201cc1569f1bdd5a8a1af4975a1a839c2e18b9e7a6160e964d15e7169a1506a270128839e410c68f3a0ec029060e53edc406d6224f06381e05012ff42d00801e3f
  | 6, 1 => 0xf6b30a33f6470184f40360d2f3ef82caf2b78cc7ee039e0deca64a02e9f1b767e2a87e9fe18fdf17de736125dd4895a6d717d1f4d6368793d1a44cfad02a02b7cd9a3aa5cd1a0691ccdeb539cb1180a7c7eafd85c600073ac599759dc2e0e9d6c19369e0bfcb28acbe503cd5bd59e7d6bad819c4bacb0428ba12d2b8b82792ccb71ac66cb50b14dab37edee2b25c8577b1f9aa30ae29c769ac2eb2d4ab0d4977aaaed880a9069942a8c1c4c7a82368bca500a0ada22e638c9e88a80c968965f69662dc61936c464f933b51cc92d30b51927b31d3904fc85d8d855c838c6510fe89d1859f8922bc2b86b507ad84574ada84385fa9833c3f8a7ea2a6287dacd9be
  | 6, 2 => 0xfe13763bfd0a4722fa492156
  | 7, 0 => 0xe388f41bdaef8eb2da6193ead717d1f4ce6c705ecd1a0691c8bc1351c8901368b313b80cb25c8577acf257f6a8c1c4c7a097e20390717f2f8dcd670d8048d7967dacd9be7d4e94aa7663a0f660d528e860128e285f6186d85ae762a9569c0c2d4b992bdd41e4e9c0418bafcc3f074be33ec86bce3a0d165439f6e67134901c96344d27062a4cf9df23b408a92020335511d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0f000f0a0f000a0a00000a0a0000f000f00000000000f000f0000000000a0a0000000000000a0a000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000000000000000000c0c00000c0c00000c0c00000c0c0000f0a0f00000000000a0a000000000000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0ff000f000f000f000f000f000f000f00f0f0000000000000f0f000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000f0f00000f0f0000f0a0f00000000000f0a0f0000000000a0a00000a0a00000a0a00000a0a0000f0f0f0f000000000f0f0f0f00000000
  | 0, 2 => 0xf0f0f0f0c0c0c0c0000000000000000c0c08080c0c08080c0c08080c0c0808f0f00000f0f00000f0f000000000000f0f0f0f000000000000000000000000f0f0f0f000000000f0f000000000000a0a0a0a000000000a0a0a0a000000003030303030303030303030303030303e0e00000e0e00000a0a00000a0a0000
  | 0, 3 => 0xf000f000f000f000000000000000000f0f0f000f0f0f00000000000000000050505050f0f0f0f050505050f0f0f0ff0a0f000f0a0f000f0a0f000f0a0f00f0f0f0f0f0f00000000000000000000f0c0f000f0c0f000f0c0f000f0c0f00f000f000a000a000f000f000a000a00c0c0c0c000000000c0c0c0c00000000
  | 0, 4 => 0xa0a08080a0a08080a0a08080a0a0808e0e00000e0e00000e0e00000e0e00008080808080808080808080808080808f0f0f0f000000000c0c0c0c00000000c0c0c0c0c0c0c0c0000000000000000a0a0a000a0a0a000a0a0a000a0a0a0000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000f
  | 0, 5 => 0xf000f000f0f0f0f0f000f000f0f0f0fa0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a0a0a0a0a00000a0a00003030f0f03030f0f03030f0f03030f0f5050f0f05050f0f05050f0f05050f0ff0f0f00000000000f0f0f00000000000000f0f00000f0f00000f0f00000f0fc0c0c0c0c0c0c0c0c0c0c0c00000000
  | 0, 6 => 0xf0f0f0f000000000a0a0a0a00000000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af000f000f000f000f0f0f0f0f0f0f0ff0f0f0f0f0f00000f0f0f0f0f0f0000a0a0a0a080808080a0a0a0a08080808f0f00000f0f00000a0a00000a0a0000
  | 0, 7 => 0x50505050000000005050505000000005050000050500000505000005050000c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0ff0a0f0a000000000f0a0f0a00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c0c0c0c0c00000c0c0c0c0c0c0000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f5050505050505050505050505050505
  | 0, 8 => 0xc0c0c0c0c0c0c0c0c0c00000c0c0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e3030000030300000303000003030000f0f00000c0c00000f0f00000c0c0000c0c0c000c0c0c000c0c0c000c0c0c00a0a0a0a0a000a000a0a0a0a0a000a00e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aa0a0a0a0a0a0a0a0000000000000000c0c0c0c0c0c0c0c0808080808080808f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f0f00000000a0a0a0a0a0a0a0a0808080808080808f0f00000f0f00000c0c00000c0c000000f000f00000000000f000f00000000
  | 0, 10 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0f0f0f0f0f000f000f000f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00f000f000f000f0000000000000000f0f0f000f0f0f000f0f0f000f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000a0a0a0a0a0a0a0a0a0a0a0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201066080803
  | 4, 0, 0 => 0x14086004101038341610080414084804100838040c082804
  | 5, 0, 0 => 0x107010c00a2c5041201468e0830da8816103805106810900a2cc84240145860814028b1c6061751038b0900a547041851498e08301a8b0c488805103821000a3c40e0425458a0830028d0c086005
  | 5, 0, 1 => 0x163940c28a207024e01441c042402881c992805101810900a20209067d45860448028b1c90623510086033ea207024401440e0424028e0425080510084a000a20109007d440e0430f28b0c10e805
  | 5, 0, 2 => 0x40e12b002881c095805543810c00a3c5860849430424a402881c082805
  | 6, 0, 0 => 0x205af08300300102cd0418018008163823100c0040e04300036002070418c00300102c3042401800b1c308a100c0040e04314806002d78418840300164c70418018008163820c36c0040b1c10e806002058e08b80300102c7045a01800816308a000c0040b1c109006
  | 6, 0, 1 => 0x20586184403001610621007d858e083090028e01a8b1c606006002c304184803001e2058e082580082a3820c00c01a0b1c109006002058e0830bb001038209000d800b1a1820c00c0198816106006002058e1844030064347041801800f102c70218c0040e08254806
  | 6, 0, 2 => 0x58608480280102c73d1801800b1c1062100c2070404300037002de0e08300300102c702240180081639d8c46c0040b1c11c806002058e2c3003001e2070418a580081639d0c00c0058e08e50806002058e70440300163820c6e018008163823600c0058418810806
  | 6, 0, 3 => 0x2058e86300300102c70484018008163824100c004401c104806002058e08fc03001e2058e0849800b1c11c2100c0040b1c248806002070424a40300161820c42018008166810c00c0058e08480146002070218240300102c238400180081611c003ec0040b1c11f006
  | 6, 0, 4 => 0x3c40b1c308b00102c20940018008161823800c000081c084805002c70448300300102c209007d8008163820c3cc0040e1845480600205821880030010393041801800816086003ec0040b1d192806002058e19140300111070418018008167020c00c0040b1c11c006
  | 6, 0, 5 => 0x12c58e0830a3001e20584187d8008163824a00c0040b1c104806002058e503003001010620520180081c1248c00c0040418a401f6002058419200300103470218018008163810c00c0058e0825080600207046ca40300102c7471801800b1c0862100c0198f102c20c6
  | 6, 0, 6 => 0x2070404240300103820c5201800f163820c42c0040b1c1280060020586082403001039e8c52018008163813800c0070418a50806002058e093e7300102c71222018008161810c00c0040b1c326806002260e04300300102c20c067d8008163822200c0078816106206
  | 6, 0, 7 => 0x2058e18b003001638212420180081610600a6c007881638238600a858e0830030011487021801800f102c30418c0040e08e14806002030418a40300102c2124001800816109003ec004511c106036003c40b1c106300102c7040a018008163822700c0040b38104806
  | 6, 0, 8 => 0x102c611007d8008163822b00c0040b1c084806
  | 7, 0, 0 => 0x682058e083003881639d841801c00816106003ec2058e08300037102eb8e08300388163820c5201c788163820c00f5840b1c1060076a2058e08300380102c70c2201840b1c1062100e2290b1c106007102ea8e0830038817507041801c40b1c1060046e0040b1c109006
  | 7, 0, 1 => 0x102c70418027380102c7021801840b1c1278c00e2200b1c106007102c70418940388163820c1201c008163823800c2058e08300147002058608300300102c7041801840b1d1820c00e2058e08606007102c70418440380163820c4201840b1c1063800e0040b08310006
  | 7, 0, 2 => 0x40b1c1010c00ec840b1c106007113058e083003801e2058e0831840b1c1061200e0040e08314806114458e0830038816347041801e588163820c00e0040b1c104806
  | 8, 0, 0 => 0x40b1c106006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f7e18c0d8000001f0f8000000018c0007801e78ce7fe03f800000000000018c03f00000018c003fffffe00000
  | 0, 1 => 0x7ffffc00f1f9f0fb8e000007fc00066cd9463d76e03f807fc0fc000001f3f8000330018c0dbff0001fffc0
  | 0, 2 => 0xffc0798000006001858cc7fe03f807fc003ff000000000ffc0007fc00066000063d40e1ff861cc60000cc0063036
  | 0, 3 => 0x3c7e00000380fff800000e67fffe70afc00fdf9f3fbeffff8000000000f1f9fcfbf0030647c3ec07800018ce40
  | 0, 4 => 0x18336118f1d800cc01ef03f1800610031dbff00018ce401e007980000000cd9063d36003fff8000ffff0e060f047
  | 0, 5 => 0x3ffffc3efc66cc0063d7619b36518c0dbfffffe73fc0ffccffe73f27800001fff801fc07f803f007801e78ce40
  | 0, 6 => 0xffc00018f5007fcdfe63ff6ffc079ffffffffcd95ffff6003c7e7ffffffffe01fffff19806118f5db80fe0063036
  | 0, 7 => 0xe64000670a038032019c0091fc07fe33ffc660001f3fc0ffffffe339fc7800018ce7f19bfff98f5ff99326b9c289
  | 0, 8 => 0x1e0079e300fc7ecdf7eff7fe03f801cc003800001ff03f0000786338fc66c19063d701fb37d98f5dbe6ff95ffd7f
  | 0, 9 => 0xffffff98f5d866cd94000001e00798031dbf8ffe7ffe7fffffffffff0066cd9400c76e03f806300ffff00000f040
  | 0, 10 => 0x1e3c7fff3ffffff1f9ffff8fffffffc3ee066fdfdf3ffeffc38180000380fff9fffbfffffffffc0fc66cd9463d40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbbff7f7dfffa2ba159f0f9031220039d1497857e7ade7ff53fa9d680b55056a7ad47fbbea567dff4bffffff5abad
  | 0, 1 => 0x29514a2bf1f9f0fb8f52a007fd148e6cd94e7d76f53fa9ffd1feefa959f7fd231332139d1dbffa959fffd2
  | 0, 2 => 0xffffffd6aeb57057a7adc7ff53fa9ffd1ffffa9595ab80ffea567fff48e68910e7d52a1ea06148601d4dea7ef47f
  | 0, 3 => 0x8afc7e542ea3ffffff5abadc65dbbc60ab6effdfdf7ffeffffffd6aeb77bf7fffdfff8af8767c3ec1780141ade52
  | 0, 4 => 0x39336139f1d9d4dea7ef47f1811612971dbffa959fffd25e15f9c228b4e6cd94e7d760015a98000b5d40e060f047
  | 0, 5 => 0x8afdfffc3ef4e6cd94e7d7639b36539f5daafa95852b80ceccdec62e27ffa959fffd20ac056002e017857e7ade7f
  | 0, 6 => 0xffea567fff48efcddce7ff6ffffffffffffffedddffff68afc7e7d7febfffffffffff39b36539f5dbd4fea7ff47f
  | 0, 7 => 0xc64812460a03103223180095ed5ffeb7ffeefa959f7fd2fffffffffffd7857e7ade7f39b7edb9f5ff19326b18289
  | 0, 8 => 0x5e15f9eb79fdfedff7eff7fa12a00148003d4fea7ff47f5e15f9eb79fce6c990e7d727fb7fdfbfdfff6ffb7ffd7f
  | 0, 9 => 0xfffffffffffce6cd94429245e15f9eb79fffcffe7ffe7ffffffffffffce6cd94e7d76f53fa9ffd1fdd408000f042
  | 0, 10 => 0xdefdffff7ffffff9f9ffffafffffffebef6effdfdf7ffe750381828017ffffffffffffffffffffffce6cd94e7d76
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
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
  | 5 => 5
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd6633dab9adbd24e6eff67485ad18dfd4e957232
  | 6, 0 => 0xefe1089edead62f0cd32cbf3b66de547a70b65f89edcd3238e2dc611849e699d7663a0f66dc929406a27852b62b20a1860d528e8526a0d0b4d73d59541e4e9c03ec86bce330ac20b263001381f4c9cc901fd4dba
  | 7, 0 => 0x9c90aff14e9cd50431d42deb2748436a1a1e1dce17019fdc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1ffff7
  | 7, 0 => 0x3f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (20, 84), (21, 85), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (40, 104), (41, 45), (41, 105), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 84), (69, 85), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 20, 21, 28, 28, 29, 29, 36, 37, 40, 40, 41, 41, 49, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 88, 88, 89, 89, 96, 97, 97, 100, 100, 101, 101, 112, 112, 112]
def r2sG : List Nat := [44, 45, 84, 85, 60, 92, 61, 93, 44, 45, 44, 104, 45, 105, 113, 60, 116, 61, 117, 60, 120, 61, 121, 84, 85, 104, 105, 92, 108, 93, 109, 84, 85, 113, 92, 120, 93, 121, 104, 105, 113, 108, 116, 109, 117, 113, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62798216063020, 111296384150632, 62901681935404, 98084660194417, 61694410315052, 45412189819948, 97982052052052]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 2
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4564644d29cb4fe7
  | 6, 0 => 0xeeaae7c2d61221bdce189fc0bcaf0a72ab927ca78b63455073bf584e3d78b30f20e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3330000333300003333000033330000cc88cc8800000000cc88cc88000000033333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc032320000323200003232000032320000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc0000000333333330000000033333333cccc0000cccc00000000000000000000000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00ce22222222222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f2323232323232323232323232323232
  | 0, 2 => 0x33003300000000003300330000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc51840a4188205
  | 6, 0, 0 => 0x8680540620c2a7818c30a9c0620c2a03598430c2a62182a5818861a92062186808188638c206
  | 7, 0, 0 => 0x86185406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19bf7f7e7efbe03f807fc0fc1980007e7e00ffc0007fff00003c7e783cf300330067c0fc1e00798783ffffffff800000
  | 0, 1 => 0x1fc07f803f03003fff8000ffe03f800000000000007fffffffc38187c30c19b3656672cae1ff86787c001fb37de7f3ff
  | 0, 2 => 0x783c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbbff7f7efffbf53fa9ffc0fcbbea567eff53ffea567fff538afc7e7abff37537a9efc0fc5e15f9af97ffffffffd568ac
  | 0, 1 => 0xac056003f030015a98000acf53fa9d540ac0000002a975375038185400c39b3656672caa1ea065068007fb7fdeff7ff
  | 0, 2 => 0x8ae8567abf53
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x1c9656d2
  | 6, 0 => 0xf476c5d5c3e03a50aed23dd25c549113328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 80, 82)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 86), (23, 55), (23, 87), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 51), (36, 44), (37, 45), (38, 46), (39, 47), (39, 55), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 59), (43, 107), (49, 51), (49, 113), (50, 51), (50, 114), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (54, 55), (54, 62), (54, 118), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (58, 59), (58, 62), (58, 122), (66, 82), (67, 83), (68, 84), (69, 85), (70, 86), (71, 87), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 84), (81, 83), (81, 85), (81, 113), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 104), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 19, 20, 21, 22, 23, 23, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 35, 36, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 43, 49, 49, 50, 50, 52, 52, 53, 53, 53, 54, 54, 54, 56, 56, 57, 57, 57, 58, 58, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 88, 88, 88, 89, 89, 89, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 112, 112, 112, 112]
def r2sG : List Nat := [44, 45, 46, 47, 82, 51, 83, 84, 85, 86, 55, 87, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 51, 44, 45, 46, 47, 55, 44, 104, 45, 105, 46, 106, 47, 59, 107, 51, 113, 51, 114, 60, 116, 55, 61, 117, 55, 62, 118, 60, 120, 59, 61, 121, 59, 62, 122, 82, 83, 84, 85, 86, 87, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 84, 83, 85, 113, 90, 92, 120, 91, 93, 121, 104, 105, 113, 106, 114, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119, 113, 114, 116, 120]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [89160118654034, 47619803470892, 64005488530476, 85891484300114, 58408760857139, 97990642576469, 47722276334696, 113384172432435, 61694410315052, 47618827889768, 98089355662418, 47723266730028, 98300247420017, 46515996415276, 25731874383954, 96886767039314, 62901681935404]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 89
  | 7 => 773
  | 8 => 561
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6b67d0f064fda956
  | 6, 0 => 0xc281eb75c17c5efbbf031270bc2939a3baeb7e90ba3e05f2b96108cfb5366a79b0359b59aecc42dfae00deb3a7f071d995932e6094465832901ad8a78fcaaf548cdb9e198bec5cee8b72df238b6f195a8739c0e67009635a69312f5e6817a664630adf975e0cd01e59619d82594311d459422c8254778dba4d2b123e4bd9e5334b4b29524319bdc7407fe55a3f14bbcd3c50de323a15bdc0390c94623701c37136f53c663699128b31a65ed730fe0a2230d6b87e3031a28126e511672540b77c20c3597b1b14036617f6bf5a168cd806151fa09f11ea5ff80eb8f3270eb579050e0c4ff00dfd05080b4d5b94095f7e7c085b62e902a3c25501c6b55201b1e652
  | 6, 1 => 0xffd4aa18fed3f6a6fa0619cef7812eddf5d78a13f39bf234f1c96336ed40f068e738c8fde704dad0e3e5823de1eea40ce16556e0df4548b4dddc6462dd7b5aa3dc670702daf6f65dd89e79fed5b20becd521b6d9d1bd28b1cbcd512cc91a6584c5ebd7d4
  | 7, 0 => 0x14a271321455064213a88550137d159a130fd46b130279f2122b4304119b4df5113ef7131129b4bb0fa26a3a0eda3acc0e3737650cd661dd0c9852580c6102920c451f2e0c33e2950c0d50d00beef12f0be626c50bb16cc90b4e86960b4a6ae40b37ca880a91bd830a5779500a3b04730a15f3e709e8b8d7098f4acd08ff05a508b20ca80891d3ec0854b33407f001d107dca6b807cfc75b07a8d67f0798688406f32c2d06e6829306e007f306cb4f9006931115067ea1a8061fa53005f27b2705d95f5205b0d54a0587632c05566afd05521b8604d30b6e034829b8031333420307533202c3a51a01f2ab5901d9bbc6010daddf00bd3370002734cd00086ca6
  | 7, 1 => 0x2c46766c2c3280dc2b6264c42abb391d2aacedf72a9d14172a6230c02a2fc90329ffda8d29e348752992d30e29019fa529018c1128c747de2891e9e22763609f274327e3267a268c264aeaf526089d152605cd0d26041914256d331d235ca74e22296db421f97daf21dba33e21af3d442174f911216f51192119934a20e9d15920ae5540208cfc25200418631f6e235e1e54eed61df8bd821df416091cd1546f1caf01861c71e4881c1b4f211c035abf1be5404a1bbeeaa01bbca6341ba487b41b0361b61abab8251a609bfb197dced11815c0da17e67a60179f56e0175e0d31163d2d17163044fe159beab5159bd474158ea45c1525feb914e9bf2214c20e4a
  | 7, 2 => 0x45553f88450c8fba449786b1446036eb444b0279442e25a24336aed84245397d40f0e39e4080d4374062af313fd7371e3f6e21d43f66c3a93f61959f3f4384b93ef440913e5784fc3da1925e3d6d90453d57ec1e3bce382f3b8dcaae3b2e2d9b3af7f12a3a6dfa2b3a6769953960b84f395d73d2388cd0873878e26b382d9bbf377d3bda3734ec3336b4cd4d36a54b32369f19953652973f364a8554361560093582d56734ee810e347febe2341dfaa33395f47a336bcf1033215d393315346132ca9fd2329222e1328181fc31980a4b30d6ab4330c1874830af243b3043c9652f89382a2f3605002ea2529b2e30869a2cee09c62ca68d6a2c8ff57a2c6d3d17
  | 7, 3 => 0x5a25d20559dd02e559b96e775991bd9f596d62635911a69158990b0c57e3f66c5744d1d6572a3662570ee07556f69dfc56cf2e8f56b5173b55eca32755e389065569db40554d3e56549807fa5497707f5462dc165410983e53be1ef95302960f529265b751d60f31517d032a510e3f3a50a89573508636e150495e424fdeef984f95f2914f9572af4f5960a04f2366ae4dd2f6ac4d9dd3c94d9b1f0e4cbfb1264ca055284c9f76b04c905d3b4c5619084c37c6724bd9e5334b1f58a54b01ae4b4af7ca634a80849f49dd75b7494dc8ea493bd0c7492e02a5491384b748eba98648d1af4748be5a614891a869485aadf048471d1645c77ed6457ff400456fbd99
  | 7, 4 => 0x70ec57cc70b3aaf0708c04e0702f26526e93a4626e6c0d696e295eb96cf2899a6cec92016c1d2efc6b828e3b6b7f01cc6b71051d6ad57c626a93f15c6a5d6d8d69d744bb69d17f0b69944ca76983ba136974e5666931d89668c831296860a36b6810f87c67ba188f67886c8367608054675cdf69674c191667429e44671f0b746706b16a66c92d04664bf56966411bde6627726266183a7266028f3c65e403f764cfb05663d7187c62e09b426261d50e61b55607617bcd026105ed1760c7496560b4ef9f608021b65f4bc5f75f02e4255e2af37d5e0501665dbf7c615c6f06355b5bdba75b2f385c5acaf7bb5a81113f5a6b9a0a5a5d21cb5a50481d5a3f1ea5
  | 7, 5 => 0x8505c93884a63bd9848f9194847892e4840328a083af0ef983a8ae4f836bd5b083631c428327345182649a2082056de681e3ab3c81e2ca168162ab30815e45788142ead8812d36fe80c3d5ef80b06233808ab19e802d20f97fca414b7f6643967f480f877e738c597e3067a47e01dd267dc6b32f7d5c7fdc7d4e079d7c5e48357c4a36d27c049b887b35e3317b2246947b205a2c7a3693af79e783ce798b3f53795538f8791cee0178ba07ce786ac26e7843119677fcaf7477e914aa77c03d92776d562d77475998771b1afa76f2570576bc47ef7655c9c1761d8de075a999bc758520db754b767575490a0e74ffc07c74fe44c9743ee0ce718fe5f4713c407e
  | 7, 6 => 0x960312b095a90c1394d7cd7593f84fe493b141d293ab894c9391b4b3938c4e49937bc7e493455bfa9334d6a192c9a7e992958581926ace639248a434920fd1ec91d10b0191c827d0915194519117501e9110daea90fb7e4b90f0952e8fea9de18f7661298f0e14ce8eadb4b58e51afca8e24a9978dfdb1fa8da15e9c8d4c72af8d44168d8d32f1478cff7a538c5bbf9f8c0fcc978ba7fbe18b41456d8ac96ee18a88b5ec8a4cadd08a155eef8986d0598928276c890c398f88b0944588856b3a886cddf0880cee868805ca0187f7e5ee87930151875cc5a7875b088b872c744a8687d54985ef033385ad787d859f038d8550838c854dafc385325e86852758b6
  | 7, 7 => 0xac52b293ac124d99aba17a17aaf13a25aa9420a4aa1d5a1ca9e9659da9b24c44a91738cba8f94be6a8b2df49a830697da82e5aaba7b04a97a6d67604a638dc61a6206bbfa5e463a3a5c41861a596f8baa4d3afe8a44f2b4aa401d783a3120dc9a30438a1a2d4b0bba23591f7a209c314a1d88848a1d567b1a17419bfa0e565969f73db939f62c2b49f4f3b7b9f45e5dd9f2cd1209efedda39ef5815a9e4b06549e1e2fe69e176ecb9e0b91d79d68ba619d56dcac9c83ed149c5450049c0dd3d39b7673659ab5ef7f9a9a9c9d9a552cae9a383f6a99eba47299d39a8b99b1f7a49949ee75991a769d98d1cf54987606ad97cdb1f8979656a29748622597014a57
  | 7, 8 => 0xc18604b2c1275bc5c0e15136c0c99b53c09c8d01c057779fc047c27ebffec577bf96f89dbf6b2baebf41dcfcbdde2517bda6d551bd7512f2bc42ac35bc1a0e58bbe2090bbba7e2a8bb1884c3bace1b3bbac6341ebabe8c3aba2b325eb8d73c9cb89c9b0fb89a4bd5b7f81430b7ec05d7b7c8b347b739b4d9b678c9cab5f12616b5b29e4eb5835a45b55bb435b4f05d68b485229eb3dd09e5b34f9867b2de4f3db25f9167b21ad128b20e5e37b2023497b11cd10cb11c225ab0b93c27b091e1dab07dc9feb032aaa9af7d8e39af72edb3af5c0aa0ae536968ae34a141ae1cc239adc0bf04ad97e07eacaf05f1acadb6c1ac9d4b7eac910fbfac65e7a8ac5bd2c7
  | 7, 9 => 0xd43ee6d4d434ae3cd40d082cd39c51fed382c7acd323907bd2c617f7d271b2e9d240b5b8d202a09cd1b12bfdd1a43ea8d16d7dc2d140a754d1012d1bd0e8f49cd0d19668d09ce116d06336b0cfcce651cf007eb0cee74e3acea14582ce860bb7ce2070d7cd8b460ccd88ff95cd2dcdf1cd2b12f3ccd76c62cc88d239cc493475cb82671bcb3a170ecb214f4fcac3a190caaacbaaca6ad993c9f7080bc9da876dc91b24fdc861f688c77d6521c6fd3ed7c6e1bd74c6db6c58c6d51d3bc6b2796bc67ed741c5fce653c5938544c5464492c537b917c522a6e1c48290e4c45af3f8c4484cb1c42598aac3e25d53c3246cf4c2d18c7bc2c02331c2931cfdc21db6f2
  | 7, 10 => 0xead19e9beab89a10eaa59ab9e9d2a346e9a35f3de9701cc0e96612c8e8bdf12de8a85c02e88dc7cce7e1bd1ee776c717e758663ce668c321e65905a8e5f53b92e5d3c32de592816be563cd62e4ae3a4ae49d734ee485ba91e3f062c0e3c85480e3c4c299e3c25024e31ab5a9e2443485e1eea40ce1e899f6e1869e85e182e072e0f8803fe0cf0ae9e0ad0c15e0656ffee0166d60df5ad9e1df358e02de50faa1de096a95dde397fcdc7605b3dc198727dbc2816ddb6cb036dae8fa02dad2c205daa84752da208f12d9ec8cf9d8b3a6c1d85bfd9ed8540ed5d7f715ffd761f70dd74b9fccd6ecf6dfd682427ad5fe0f03d52c3a82d5028768d4cc00b5d4a27a0d
  | 7, 11 => 0xfde618fefdb433d5fd9c6aa0fd85953bfc792c06fc6db308fc67ec09fc5978d2fc09642efbfd25d1fb9fd784fb44f4a7fb160008fb0291e7fa824da3fa73d564f98415fcf968ac25f9573119f906bdb1f8b10098f86e9ce7f85763bff84907b6f7f0f8fef7ae3510f766e720f7481018f6ea807df6be1b59f5ef30d3f590d538f48dc47df47c8197f3d87f7ff3a93316f3667e36f2bc04c4f29ddfbef2467e6df22a66b7f1e4141cf0b3f493f0af8180f092b589f0804fb8f0759afdf02c17d0efeb3a30eeaa9cb3ee2afce0ee0968bcedb4ffc6edb1d2a7ed828e9eed4a3ecaed279227ecc85af6ecb0f16cec0c0acfeba62559eb8a2c20eb477ce2eae5d354
  | 7, 12 => 0xffd4aa18ff6babe3ff3a73d5ff3887e2fefc7330
  | 8, 0 => 0x1afe2ed51a8a871e19adf713191da05119056fde18f6971718d249fc18a8e8a0188644d0182316f117d0b1b8179e9253176750a9168f19c115c9f8f414a557e013f1825713e03d4013d5d67113b9b2991398ef50137eadc712dcf80212afea60127e084312034bf411aa665d1134d98b10cf47f71081f41a100673930fd78a7a0fc3b1df0f0eb80d0c96cc030c773f860b907baf0b0609310adca4e30ab35a530a7c280e0a6e173a0a1fa6d609362f25090539cd08f35af207c4f17b075725aa072f7f9a069910f80611f02b03c5ab72039fa6b50335e21d030b9f2e02c61e3b029f3d03021425eb0207384501dbcf0801203cb500cfb35b0028e6e6002734cd
  | 8, 1 => 0x33fa8a6f3380ffa732ebe77732624d2e326090e2321af5983209bee431e4c1ee316461b030f8a76830f503c12f0cf3a02ecb0af82e8161812de250752da4c5112d964cd22d5db3a82ca68d6a2c54b4db2c1b908a2c07c3d52b7606152b61d0852b1fd4852adb030f2a709c152a4383fa2a2fc9032a23fcd82a134ad929cf964b29c14690299e18fb28e43b1e28d33cda28b34ca6279ef905277001772629e4ba261184d22603f20d25c7729b254a64ef25050bbd24adcced23d4433c23511c7e224ab55921fceae321b11340213adaef211ed87820d44a152073dbac1f6c42e51f598dcd1d6cc1251cf51ab41cca14431bfa5e071bcad3701b7a5e6c1b561174
  | 8, 2 => 0x5259d3f651e8ca4851b693ab5146eedb4fb656414f3dc68f4ef8d9b44ee79c974ddd2f934d4d1ae64c5619084b7de2204ad6c4c94a91f7fa4a80849f48c49ed048be4be24881287348729a87485d335648262bfc47aa8650479eb2bf4747e7a84729fcca46a00c7e466ebc01462a81b744cc331244a1f9124464ac9d431145a44273a13c4210a9cf41579f7d4129e34b4123d2d43f565a033f4c73e93f3c68383f22939f3ed3e4373ea9d6383e8e344a3e70b6583e26646d3d79f0be3bef7fd43b772aa23b6409d33b26574a3ac240543ab9038339b58883394fb8b43878e26b37839df33740a3f835a63ddb3570ed58351f28e73517af4534ee810e340a2dc3
  | 8, 3 => 0x6c3fb0cc6c2af9786c21c35c6ad2bbe86a9ca6ba6a08f33d69a020e96990f2506905f1de68cac9576810f87c67c38335670c27f966a83bea66a00faf6633c4bb65ac0cb865a3f96a659bd6d46388f31c62fdb383623d59bb61c4ca0961437d3a60de9ed75ffebdc45ed814615ec4e5225ec0a0d45e9179445e46c38d5e10b92b5d85382e5d2be6265d220a4f5cf92bd15cd9d4965ccd19515c99a7b05be9bf4c5b03cc9f5a718fc25a659f515a3189ca596d879458afec95583fe4dd5759a0dd5709eed656fbbfa656cab36256bc14ea5682191155ce8c7e55802c59555817c955432b30551bf51d54faa4b65497707f547a381d53af9a6d53a138d5536d36bc
  | 8, 4 => 0x863dcb34847427a684554d6183cb0ce18379858d836bd5b08335bccb82912c5381825f1680bf2f2980761e008065600a805cdfa18059a2527fc58d287f4e6f717f3218677e29b6107e1a41d17cd1c3137cc8d37b7bf5a68f7be224367be06ce07b71e4607b6994847b0689127a915ed17a72d5957a4a86af7a32246e7a0189a879eed83c79eac4a478bbf1df78684b4e7761408c7656ba3b763302ef75a33844756a51b37404923073f2d57473effae773d65445739aba4d72de8bd97265fc27712eded37124643070c409cc709007b36ff842d26fe72bac6efb5b9c6e9f6f316def1a866ddf391b6d9071996d7021b16d4e497e6ccba2d86c9dac1a6c723022
  | 8, 5 => 0xa22ad984a1b7ccb9a01ea3699f7083209e937c8b9e7342159e3da5289e2ebeaa9d9b0b2d9d74f3089d31aa1e9cc887c49c702a6a9c5450049b2729919a6434249a1ae87b99f3538199eba47299563c299953801d98a02c339856c76d977ecc11976cea5a973ed5bb972cc7c8971b78fa971b0b0c96bfd52d943c37c093ef512a936e5d7d92586433924c0e4492251e7692239134916cbbed913ca0a89117501e9016997d8fd5b8278f7e85b78f532f108e51afca8d8d8c8c8d7d2b808d6196138d217f1f8cf9d90f8cf5db518bfe1f158bf9ac1f8b313f378af104c38aebb8cd8a59084f8a4cadd0887fc31787b9792f878f7c00873a7812869920c38679d8ee
  | 8, 6 => 0xc749d4ecc6d9260ec61b6dcdc5b466f5c520b378c4c3a943c401c7bcc397ce49c35c2706c267a10bc25b793ec2054b3fc1c961a3c1c7c6d9c1a17268c0b1d38bc0acaabbbeb27013bea0b357be3cff8dbd0b56b6bca947c7bca76cc7bc61b383ba5dd02cb9a9397fb917cd8fb8a6039ab89cf869b6d8d75bb6c6f64cb54ee1f2b5416367b3a73663b36f1e86b34f9867b3294770b2840b19b2716118b270e6dfb1b9b89cb1835a13ad3efc7bac857047ac3f656fac03c689abdc3790aba938e9aba72f48ab8d39dcab658904aaab0016aa8f5ebaa9167427a8adeb37a854886da7d6ccb2a7325707a69ea38aa6132c8fa5b90342a3bc95ada381d7eaa2856c09
  | 8, 7 => 0xe75a5974e6c9add1e6b6c017e5439b84e4f1973be4ee52bee43e99c8e3e7eb29e3db6be9e2b31bb3e1063b85e052c65fdffc3c88dff6d8e6dfd17d5fdf995cf2df7e4a35df752a01df632782df3041e7deea97d0de8fe568de2301cddd2676c2dc400327db1f1e4fd9ab3204d8bf007fd7575791d74a8cf3d7244ef1d70629ebd64c5e49d4faffb6d4f48d21d4029aa7d3261dd9d2ef6187d2e7ae7fd271b2e9d220727dd1bae1c4d134612bd0043309cf7e006acf304b41cf2bfc21cf1e1ca8cee4c0d7cdfdc547cdd866edcd75390eccf611f9cb9ed109cb0bf4d2cb078035caff024acacc134fcaada87dca6f605dca247a61c9317ce4c8056c20c74fc98c
  | 8, 8 => 0xff6babe3ff59cf87fea82cddfe1aa226fe02d276fde618fefcfd74c7fc959272fc1715cdfbd7cab9faea3f8cfac7f7bafa615c89fa3b72c5fa0434e2f98415fcf9652d57f889789af886cad6f8213c27f7705476f76ac41ff6b1a46cf5d284e5f4e5aef1f4a87c20f3f7ad9df2b86089f284aa95f2721ab8f2301733f1585dc2f1551f9cf1009c85f0e506c5f0c94cbff09d6ea6efbf048eef3c85c6ee43f5cfee2ab061edd61869ec49cb77ec02065ceb6e52dfe9b0e5b2e9ac4e8ae8d515bce7b46f4b
  | 9, 0 => 0xf7e6f7f4f4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eaa83b7faa31aba40a11191f490a7af9c904481bd7f7890767be7163e7b9511f56aa61561586cdc5d4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe419d9378515d5932113753dcd12859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff00000000000000000000ccccccccccccccccccccccccccccccccaaaa000000000000aaaa000000000000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccc0000cccc0000aaaaaaaa00000000aaaaaaaa00000000ffffff00ffff00000000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00aaaa0000aaaa0000aaaa0000aaaa00000000000000000000ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffaaffaa00000000ffaaffaa00000000aa00aa00aa00aa00aa00aa00aa00aa00aaaaffff00000000aaaaffff00000000
  | 0, 3 => 0xff00ff0000ff00ffff00ff0000ff00ff33333333333333333333333333333333cccccc00cccccc00cccccc00cccccc00ffff0000ffff0000aaaa0000aaaa0000ffaaffaaffaaffaa000000000000000000ff00ffffffffff00ff00ffffffffffaaaaaa0000000000aaaaaa0000000000aaaaaaaa0000aaaaaaaaaaaa0000aaaa
  | 0, 4 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffff00ffff0000ffffff00ffff0000aaaaffff0000ffffaaaaffff0000ffffffff0000ffff00000000ffff0000ffffff00ff00aa00aa00ff00ff00aa00aa00cccccccccccc0000cccccccccccc0000aa55aa55aa55aa55aa55aa55aa55aa55cccccc00cccc0000cccccc00cccc0000
  | 0, 5 => 0x55555555ffffffff55555555ffffffffffffff00ffffff000000000000000000cccccccccccccccccccccccc00000000aaaaaaaa55555555aaaaaaaa55555555aaaaaa00aa00aa00aaaaaa00aa00aa0000000000ffffffffffffffff0000000055550000ffff000055550000ffff0000ccccffffccccffffccccffffccccffff
  | 0, 6 => 0xffffffffffffffffffff0000ffff0000ffaaff00ffaaff00aaaa0000aaaa0000ffff0000ffff00000000000000000000ffff00000000ffffffff00000000ffff33330000333300003333000033330000aaaaaaaaaaaaaaaa55555555555555555555555555ff55ff5555555555ff55ff0000ffffffff00000000ffffffff0000
  | 0, 7 => 0xff00ff00ff00ff00aa00aa00aa00aa00cccccccccccccccc8888888888888888ffff0000ffff0000aaaa000000000000aaaaaaaa00000000aaaa000000000000ff00ff00ff00ff0000ff00ff00ff00ff00550055ffffffff00550055ffffffffffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000
  | 0, 8 => 0xffff0000ffffffff0000ffff0000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffffff0000ffff0000cccc0000cccc0000ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc000000ff00ff55ff55ff00ff00ff55ff55ffaaaa0000aa000000aaaa0000aa000000
  | 0, 9 => 0xffffffaaffffffaa000000000000000000000000ffffffff00000000ffffffffffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaa00ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffff5555ffff5555ffffffffffffffffffffffff00000000aaaa5555aaaa5555aaaa5555aaaa5555
  | 0, 10 => 0xffaaff0000000000ffaaff0000000000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ffffffffff00ff00ffffffff000000000000ffffffffffffffffffffffffffffffffffffff00ff000000000033333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffff
  | 0, 11 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaaaaaaaaaaaaa0000aaaa0000cccc8888cccc8888cccc8888cccc8888ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000000000005555ffff5555ffff5555ffff5555ffffccccffccccccffccccccffccccccffcc
  | 0, 12 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff0055555555555555555555555555555555ffff0000ffff0000ffffffffffffffff00ff00ff0000000000ff00ff00000000ccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 0, 13 => 0xaaaaaaaaffffffffaaaaaaaaffffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaffccffcc00000000ffccffcc00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffff00ff00ffffffffff00ff00aaaaaaaaaaaaaaaa8888888888888888f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffff
  | 0, 14 => 0xffff0000ffffffffffffffffffff00000000ffffffffffffffffffffffffaaaaaaaa88888888aaaaaaaa8888888855555555000000005555555500000000aaaaaa00aaaaaa00aaaaaa00aaaaaa0055550000555500005555000055550000ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000
  | 0, 15 => 0xffffffffaaaaaaaaffffffffaaaaaaaa55550000000000005555000000000000aaaa8888aaaa8888aaaa8888aaaa888855554444555544445555444455554444aaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffff0000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00ffffff00ff00ff00ffffff00
  | 1, 0 => 0xaaaaffffffffffffaaaaffffffffffff00005555000055550000555500005555ffffffff00000000aaaaaaaa00000000000000000000000000ff00ff00ff00ffaaaa0000aaaa00008888000088880000000000ff000000ffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 1, 1 => 0xffffaaaaffff0000ffffaaaaffff0000cccceeeecccceeeecccceeeecccceeeeff00ff00ff00ffffff00ff00ff00ffffffffaaaaffffaaaaffffaaaaffffaaaaccccccccccccccccccccffffccccffff005500550055005555555555555555550000ffff0000ffff000000000000000055555555550055005555555555005500
  | 1, 2 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff0000000000000000000000005555555555555555ffaaffaaff00ff00aaaaaaaa00000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000aaaa0000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 1, 3 => 0xffffffffffff0000ffffffff00000000ffffffffffffffffaaaa0000aaaa0000333333003333330033333300333333000000ffff0000ffff3333ffff3333ffffccccffffccccccccccccffffccccccccaaaa0000aaaa0000aaaa000000000000ccccffffccccffffccccccccccccccccffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 1, 4 => 0x55555555555555554444444444444444ffffffff00000000ffccffcc00000000ffeeffee00000000ffeeffee00000000ffffffffffffffffaaaaaaaa00000000ffaaffaa00000000aaaaaaaa000000000000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cccc0000cccccccccccc0000ccccccccffffff00ffffff00ffff0000ffff0000
  | 1, 6 => 0xaaaa0000ffffffffaaaa0000ffffffff333322223333222233332222333322220000ffff0000ffff5555ffff5555ffff33333333333333333333000033330000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee55555555555500005555555555550000cccc0000cccc0000cccc000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 7 => 0xff00ff00ff55ff55ff00ff00ff55ff55ffffffccffffffcc0000000000000000ffaa0000ffaa0000aaaa0000aaaa000000ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000ffffffffffccccccccffffffffcccccccc
  | 1, 8 => 0xffff0000ffff0000ffff3333ffff333300000000ff00ff0000000000ff00ff00ffff0000ffff0000ffaa0000ffaa000000ff00ff00aa00aa00ff00ff00aa00aaffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffaaaa0000000000000000
  | 1, 9 => 0xffccffccccccccccffccffcccccccccccccc0000cccc00008888000088880000ffff0000ff000000ffff0000ff0000000000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000ffffccccffffccccffffccccffffccccf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff
  | 1, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffff00000000ff00ff0000000000aaaa0000ffff0000aaaa0000ffff0000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaaff00ff00ffffffffff00ff00ff00ff005555ffff000000005555ffff00000000
  | 1, 11 => 0xffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaaccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffffff0000ffff0000ffff0000
  | 1, 12 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000ffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff000000aaaa0000aaaa0000aaaa0000aaaa00000000555555550000000055555555ccccccccccccccccdddddddddddddddd
  | 1, 13 => 0xffffffffffff0000ffffffffffff55555555555555555555555500000000aaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffff000000ffffffffff000000ffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffaa00000000ffffffaa00000000
  | 1, 14 => 0xffffcccc00000000ffffcccc00000000ffffffffffffff00000000000000000055555555444444445555555544444444ccccccccccccffffccccccccccccffffff00ff000000ff00ff00ff000000ff00ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000000cccccccc00000000
  | 1, 15 => 0xffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff333333333333333333333333000000000000000000000000ffffff00ffffff0000ff00ff00ff000000ff00ff00ff0000ff00ff0000000000ff00ff00ff00ff00cccc0000cccc0000ccccccccccccccccff00ff00aa000000ff00ff00aa000000
  | 2, 0 => 0xff00ff00ffaaffaaff00ff00ffaaffaa00ff00ff00ff00ff00ff00ff00000000ffffaaaaffffaaaa0000000000000000aaaaaa00aaaa0000aaaaaa00aaaa0000ffffffff00550055ffffffff0055005500000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ffffffff00ffffff00ff00ff00ff00ff00
  | 2, 1 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaaffccffccffccffccffccffccffccffcc0000000000000000ffffffffffff0000ff00ff00ff33ff33ff00ff00ff33ff33005500550055005500550055005500550000ffff0000ffff0000cccc0000ccccffffffffffffcccc00000000000000000000ffff0000ffff0000ffff00000000
  | 2, 2 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa
  | 2, 3 => 0xccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeeffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ccccccccffffffffccccccccffffffffffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff0000ffff0000ffff
  | 2, 4 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc55555555555555550000000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffcc
  | 2, 5 => 0xff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa
  | 2, 6 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ffffffffff00ff000000000000000000ffffffffffffffffff000000ff00000000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffffffffffff00ff00ffffffffaa00aa00ffffffffaa00aa00ffffffffffccffccffffffffffccffcc
  | 2, 7 => 0xffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff000000000033003300330033003300330033003300ff000000ff000000ff000000ff0000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333
  | 2, 8 => 0xffccffccffccffccccccccccccccccccffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffffffffaaaa0000ffffffffaaaa0000ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaa
  | 2, 9 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffffffaa00aa00aa00aa00ffff0000000000000000000000000000ffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 10 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000ffffffffcccccccc000000000000000055005500550055005500550055005500ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8030301400a040180802005
  | 6, 0, 0 => 0x98100620008398260401818020060987c06060403980803008781e0e60980c0c050d0398260401874020e60b85806060e06d8260301004340e60981006060c8398260401818300e60b85806060a8018260401818020760a04c24030304580803030401e0e60683006060402d814090181810076
  | 6, 0, 1 => 0xa04c06060086981a0401818020e61301006060283982604018a0020e60200c0c270783984c0401808020e60981006061283982e1601818102460501006060400184603030041e0e60980c021e0d0398260401888020e60b84c0606108398280401818020f60b81006060a801814040181810076
  | 6, 0, 2 => 0x1a0580606040398260401804660e60b84c2c03030c98260401818620e60200c0c010e03982c0303020600e60a04c0803030bd8260401818022e609810062d008398261601818580e609810060615839854130b00c0c086098100606148398260401818200e60900c0c110783982604018180a0e6
  | 6, 0, 3 => 0x984806061f839826120b00c7c0e60200c0c011e83980803030601e0e6098100602138398260401818780e60b84c0606040ed828130200c0c0560b858060204001828130200c040160200c0c2f078398260303044740e61c8e00606040b986e04018180235601818021a0783982e16018186c356
  | 6, 0, 4 => 0xb91806060403980803030141c3560980c0c010d0398241601818380e609858060604115826040189c3c0e60200c0401070d58080303110020e6218100606040d58260401908020e60681006060402d8260303004820e60a04c08030087982e0401808100060980c0c2f0d0398260401818800e6
  | 6, 0, 5 => 0x2604018185e0e60b85806062403980803030141e0e60a04c08030309d82e470b00c0c0860200c040107839828131180c0c0160200c50010783980803030941e0e6
  | 7, 0, 0 => 0xb84c2c03041441ce140b84c2c0303141c2e130b00c0c0827b85806280403c9c0e7099342c03030041ce1709858060614839c28170b00c0c1507b924261601808100b70b84c2c03040785ce170b00c0c080781dc2e1326058063e07385c260316820960e70b9282c03030201ce490685806060402dc72130b00c0c0807385c261601818200e7
  | 7, 0, 1 => 0xb858065c0403c1ce172d80c0c0807969c2616018543c4e0738502e130b00c0c5970b85806580403c1ce1409858080303005c26570b00c0c15073958260401818100e7099540803030201ce170980c0c08258b9c26540200c0c0807394c2e130b00c0c087098580606139381ce1329010060600839c2e13018207c4b07384c860401818100e7
  | 7, 0, 2 => 0xb8dc2c03010206ae13018182a4b27039c4c0a0200c0c080739902e1601808100e70b84c1803030041ce1601808100f27039c2e1601874100f07385c260303054c60e70b84c2c03310201ce6105058060630039c261601818c04e07385c2c03030207a0e70b82406060403c1ce130b00c0c5f27039c2e130b00c105e07385c6e1601818ba357
  | 7, 0, 3 => 0xb84c1803031b01ce1709858066519839c2e130b00c0c01173924261601818ca0b73584c0803030541ce1709810060602839c2e130b00c501507385c2c0303110d40e70b84c2c69030201ce17098580606041a1c2e1601818386507385c261601818ce1b7098584603030041ce661c8e0060604039c2e130200c040107385c2604019943c0e7
  | 7, 0, 4 => 0xb84c0803031d01ce130b00c0c6a27039c72130b00c0c7307385c260401818e40e70b9c42c03030206ae7009858060604039c281709858062d04385806062803c9c0e70b85806063783c1ce170685806060a839c281709810060204384c0606040689c0e70b85806063703c1ce1336858060600839c28170983006060438502e130b00c0c2f7
  | 7, 0, 5 => 0x2484c2c031682016e170980c0c6c25839cf4130b00c0c0807384c980401818020e70b84cf203031d41ce490983006060402dc2e133c00c0c080739dc2e1601808100e70b8dc2c03031946ae762484c2c0303021c2c03031941e4e07385c262301808100e70a05c2616018207ce3909810060604039c2e1601818ea0f07385c2c030102016357
  | 7, 0, 6 => 0x996c060604138b4e170985806063e039c265401808104e07385c060604070960e70a05c260401818cae490985806080f02dc2e1601818ba0e1ab85c260401818ce7b70b85806080e0781ce140985806060a939c2e4c0b00c0c1c07398414160181810077098580606041380ee170980c046525839c2e1601820383e07384c9a0401818020e7
  | 7, 0, 7 => 0xb85806063983c1ce170985806023a039d021709858060640385c2603040cc960e70b84c2c03011c81ce7f0980c0c0125839c2e1601888100f07384c241601818100e709858061d041381ce490980c0c082582dc2e130b00c0c7e0738e4263801818100e7308281203030201ce130480c0c0827039c2e1301818fa4b07384c2c032e0209c0e7
  | 7, 0, 8 => 0xb8580606008701ce130200c0c0842839c06060412c1e4e07385c06060418c1e0e70b84ca803031bc1ce170980c0c0842169cc2130200c0c0107385c2c0303111060e70b84c0803008781ce171b85806080f0d5c2c03040781e4e07385c261601818c00771c84c2c03010201ce1709950060604039d041709858060604385c262301818ca0e7
  | 7, 0, 9 => 0xb84c2c03008cc1ce140b84c2c0301195c265401818ca4e073924261601818020b70b85806062c8386ae140b84c2c03031b1c2e130b00c0c8807385c2616018190e0e70b84c1203031801ce130b00c0c6f27039c2e16018182a8607385c2604018082a0e70b8580602040d4b4e170983006060a839c261601818103a07385c6e030302096357
  | 7, 0, 10 => 0xb84c4603040781ce140b84c2c03031f5d1816018182a4e0739987003030209c0e71c84c2c03031941ce140b858060604071c2e1601818ba0f07385c2616018182a2e70b84c2c03458201ce130b00c0c7527039c2e130b00c0c8a073850260401818100173581006060403c1ce140b84c080304079c2e16018a0100f07385c2c03010201c897
  | 7, 0, 11 => 0x488580606042401ce1409810060600839c2e1301808024b07385c260332878960e70b8100602040386ae1305010060204039c2e04018188808073a3c260401818020e70b858068e0403c1ce140b84c2c03040cdc287f09858060600b85c6e1601818023570b84c0803210201ce1709a34060604039c92130b00c0c6c05b85806060083c9c0e7
  | 7, 0, 12 => 0x98580606399381ce170b00c0c5007839d2e16018181096073984141601888100e70995006080f1381ce140b84c080303005c261601888104e07385c2616018192a7b70a05c264c0181822e170985806064a039c2e130b00c049307385d241601818100e70a05806060403c9ce1309010060604039c2604018181027073800260401808020e6
  | 7, 0, 13 => 0x1c84c2c03030205ce170988c060600839d2e130200c0c0807385c2616019d03c0e70b8342c03032681ce170985806720f039c28170980c040825b85c2c03031641e0e70b84c1203030200ee160200c0c0107839cc20a0200c0c0807384c0803030209c0e70b85806990403c1ce000981006060283982e130b00c0c9807385c260303014960e7
  | 7, 0, 14 => 0xb85806064f0546ae1709810060613839c260a0200c0c6507385c261601818100770b84c2c03042741ce170200c500807839c721301818104b07385c2603031d0960e70b8580606042701ce17099e4060632839c2e1301818e44b07385c261601a6c100e70b00c0c15270386ae130200c0c6f27039c260303020c64e0738e42616018203c0e7
  | 7, 0, 15 => 0xa05c2616019943ce132a00c0c0127039c2e0c01818100f07385c2c03030bc1e0e70b84ca803010201ce1709810060630039c28170988c060604385c261601819460e70b8580606042881ce130b00c500827039c2e130200c2a1e07384c241601808100e70b84c2c03032841ce1750058060604039d3e130b00c0c0805b8e4261601818320e7
  | 7, 1, 0 => 0xb85806081f03c1ce3909858060600839c92130200c0c0107385c261601854660e72484c2c030305416e140b84c06063292dcc20a0b00c040807385c2c03168201e0e70b84c06063392cf6e0d0b00c0c0827039c26a50b00c0c0807384c080303290020e70b81006020403c1ce140b84c2c0301005c2e1601818381507384c2c03031749c0e7
  | 7, 1, 1 => 0x3205c2c03030541ce16018182a0f27039c2e130b00c0c0800385d501601818103570b84c2403030441ce170200c0c5007839c2e130b00c0ca707385c2c03011941c3570b8580606221941ce1353058060604039c28132a00c0c082739fc262301818020e7098580602379381ce170b00c0c08078b9cd6130200c0c270738502e130b00c0c057
  | 7, 1, 2 => 0xb84ca803031941ce17330e0061d04039c261601aa4104e07385072130b00c0c0870b84c0803031a81ce130b00c0c5027039c28170985806063a38002604018043c0e60b84c2c03031bc1ce170b00c0c1807839c2e13018043c4b07384c241601818ca0e70b8dc2c03030546ae132a810060600839c281709858060639384c1404018203c0e7
  | 7, 1, 3 => 0xb85806282803c1ce140b84c080303055c28170980c101e25b85c260401818100770b84c2c03032bc1ce170985806ae04039cc20a0b00c0c6507384c2c03030215a0b70b84c2c03110200ee170980c041525839c2e130b00d261e07385d581601818100e70985806062c9381ce170200c0c6507839c2e1601818023d07385d560303021540e7
  | 7, 1, 4 => 0xb84c06420412c1ce170b00c045007839c2e131180c0c1507385c261601821680e70b85806060a82c6ae170b00c0c670e1edc2e130200cb80807385c2c03141941e0e70b84c0602040681ce640a05c2c0301021c2e1601acc0c1c07385c261601819640e70b84cf203030041ce1709824062204039c2e0d0b00d620807385c261601819600e7
  | 7, 1, 5 => 0xb80c0408258386ae170b00c046507839c2e0303110104b07385c2c03031b01e0e709858062d041381ceb809810060600839c26120b00c101e07384c2c03032dc9c0e70b84c2c03042d81ce130200c040827039c2e130200c3a0807384c1803030209c0e7098580606179381ce170b00c0c085a839cee170b00c0c1507384c140401818020e7
  | 7, 1, 6 => 0xb8342c030302016e140b84c06060092dc28130501006060439841416018203c0e74604c0803030041ce130b00c0c08270b9c26570b00c0c0807384c2c03040f89c0e70b84c2c030302174eb909858060604039c080303020020f0738502e133c80c0c0870984806060412c1ce170200c101e07839c28170985806010f385c2654018203c0e7
  | 7, 1, 7 => 0xb84d7e03030201ce130b00cde1e27039cc20a01818104b0739242c03030201e0b70b84c2c03030217ce170985806065e839c2e130200c0c6f07385c260303020c60e70b84c0606042f01ce170b00c0c7d07839cc8175d858060604380028130200c0c0160b84c08030302000e140b84c2c0301055c2654018182a4e07385c26160180810077
  | 7, 1, 8 => 0x4c4603030041cc1709859840604039c72130b00c0c1507385c2c0303110020e70b84c0803100201ce1709859820604039c260401818ce0107385c265b01808105a70b90c2c03030206ae170980c0c650d039c2e130b00c0c0860384c2c04018185e0e70b85806081983c1ce1713058060204039cfe1601818020f0738502e130b00c0c937
  | 7, 1, 9 => 0xbb142c03030201ce140b84c2c0321021c2e132a00c0c0107385d1804018182a0e70b80c50082583c1ce170980c0c0862039c2e166180c040807385ccc3801818e60e7098482c03030041ce1709858062804039c265b0200c0c0107384c0803031949c0e70b84c0803031d41ce170b00c0401070d5c2e130480c040807384c06063792c9c0e7
  | 7, 1, 10 => 0xbb202c03030201ce170985806063281dcc20a0b00c0c0107384c2c03030049c0e70b84c06063012c1ce140b858060622021c2ec70b00c0c0807384c2c03030058c0e70b8580606028386ae170980c2a1e25839c2e16018182a352d385c1a1601818100e70004c08030309c1cc170200c0c0107839c2e4c01818220f07385c26030309c960e7
  | 7, 1, 11 => 0xa05c26540181810e1709858060668039c2e130b00c046f07384d9e0401818020e70b85806080e3381ce1366810060604039c260401818020e1ab85026120b00c0c0870b8580606043301ce170b00c0c1507225c2e1601b2c0c0807385c2c03030941e0e76504c0803030041ce1701808104b07839c2e130b3240c080738502e160180810357
  | 7, 1, 12 => 0xb85806066983c1ce130b00c046527039c261601818ded2073850c20a0b00c0c0870b85806500f03c1ce170b00c0c1507839c261601818d84e07385c260401818e60e70980c0c08008681ce1709824060632839c2e16018a0020f07385c260304078340e70b84c0803110201ce170996c060632969c26d101818104e0738502e0401818100f7
  | 7, 1, 13 => 0xb8dc2c03210206ae170200c0c15070d5c2c0303020384e07384c1404018182a0e70b85806020083c1ce000984806060883982e16019943c0f073850261601818de4e70985806066a1381ce1701818a04b07839c2e130b00d320807385c4603030201e0e70b9987003010201ce17099e406060a839c2e130b00c0c5007384c0803040789c0e7
  | 7, 1, 14 => 0x98480803030041ce1709810062804039c264c0900c0c1107385c2c03030141e0e70a05c2616018543ce170985806080f01dc261601820664e0738502e130b00c0c2770b85806066b8541ce1701818ca4b07839c26166b00c0c0107384c2c03033549c0e70985806063e9381ce140b85806280403dc2e1301818d44b07385c4c0401808100e7
  | 7, 1, 15 => 0x99300606089381ce170b00c0c7207839c2e130480c101e07384c1404018180a0e70b85806066c83c1ce170996c06080f169c2e0d0200c0c0807384c0803030041e0e70b84c0606008681ce170981006062e839c28170980c0c1525b8502e1601808100f70b84c06060412c0ee5401818100f27039c281709858060630385db0160181810357
  | 7, 2, 0 => 0x98580606043781ce170980c040831839c2e160181888150738280803030201c3570b84c2c036e8201ce390b00c0c0807839c2e1601818200f07385c26032e020960e70b9987003031941ce170b00c0c7407839c260401818024e07385c2616018196e0e70b8e00606043701ce1709858061d040b9c26160181810db6d38dc2c03030209c357
  | 7, 2, 1 => 0xa04c0803030209ce170200c0c1507839c2e0304078960f07385c261601818020770b84ca803030541ce140b85806062803dc2e130b00c0c0817384c2c0303005c20e70b84c2c03700201ce140b84c060604069c26120b00c0c1507384c080303021a40e70985806060437c1ce1301808104b27039c2e1301874104b07385c2c03010541c357
  | 7, 2, 2 => 0xb8580642040386ae170980c0c6f25839c2e0d0b00c0408073b902e137180c0c0870b84c2c03030d81ce170996c060600969c2e130200c0c590739841416018182a0e7098580606378041ce140b85806063283dcd6130200c040807385c260401818a00e70b84c2c03378781ce140b84c2c03031a9c2e1601818a0e207385c2c030319c1e7b7
  | 7, 2, 3 => 0x980c0c65259381ce170980c0c7525839c260401818109007385c26e701818100e70b84c06063298c1ce170b00c501507839c2e661c00c101e07385ccc3801818102e709b982c03030201ce170b1a40c0807839c6e130200c0c0107384c2c03010049c0e70985806650f1381cee509810060604039c2e130480c0c0107384c4603030209c0e7
  | 7, 2, 4 => 0xa05c26160187410e1701818024b07839c140401818100f0738502e130480c0c0870b84c2c03033b01ce130b00c0c0875839cc20a0b00c0c0507385d180303054960e7098580606029381ce130b00c0cea27039c281709858065c04385c261601819d20e70b9e406060403c1ce1709858062828039dd0130b00c0c0807385c2c03008781e0e7
  | 7, 2, 5 => 0xb8342c03031941ce130b010060200839c28170b00c101e07b84c2c03031c89c0e70b85806060e038f6e1709b44060604039c2e1601819260f07385c2604018b4100e70b84c2c03011401ce6b09810060632839c2e130b00c506507385c2604018185e0e70a04c2c03010209ce130b00c0ced27039c000401818020f07305c2c03010541e0e7
  | 7, 2, 6 => 0xb8282c03030200ee170980c0c150d039cc8140b85806060ab85c260311020960e70a05c06060412c1ee17098100606040b9c260401818020e05b85de41601818100e70b84c0803040f81ce170b00c0c084f0d5c2e130b00c0c7317385c261678818100e7098100606780201ce130200c0c0877839c2e130b00c0cee07384c2c03031d09c0e7
  | 7, 2, 7 => 0xb84c2c0303021ece130200c0c1527039c260304078964e0739dc2e370b00c0c0870b85806150f0386ae170980c101e31839c2e130b00c0cf507385c2c0303020380e70b84c2c037a0201ce170b00c840807839c2e1301818e64b07384c2c04018180a0e70a05c261601818dee170985806066a039c2ef301818100f07385ccc3801818020e7
  | 7, 2, 8 => 0xb84c0606043ec1ce140ba302c0303055c2817330e0060604385c1a16018b4100e70905806060403c1ce1709830060204039c281709be8060604385c06060a92c1c3570a04c2c03031949ce140b84c2c03031d5c28170985806f904385c1a0c01818100e70b84c2c03033541ce1709be006060a839dee130200c0c0807384c2c030319c9c7b7
  | 7, 2, 9 => 0xb84c06062e92c1ce130b00c021e27039c260a01818101a07385c4c16018182a0e70b84c2c03010205ce6609810060600839d3e0a0b00c0c0807385c261601819fc0e70b8342c03040781ce170980c500825839c2e130b00c0c1503b85c261601821fa0e70a05c2c03030041ee177e04c2c0303021cd6130200c101e07385ca803030201e0e7
  | 7, 2, 10 => 0xb8580606044086ae140b84c2c0311021c2616018082a4e07384c06060092c9c0e70b84c2c03030941ce130200c0c0880839c2e138000c0c082d385c2609018182a0e70b84c06060098c1ce130200dfe0600839c2c03031bc1e4e07385c265b018182a5a70004c0606008681cc170680c0c0825839c26120b00c0c6707384cf203030209c0e7
  | 7, 2, 11 => 0x99e00606041381ce170980c0c0883039c2e130b00c50010738502616018203c4e70b85806150f03c1ce1709810060232839c2e16018182a0e82b85c260c01818ca0e7098580606499381ce1709810060636039c2e16018184e0f0738502e130b00c0c7370b84c0803034101ce610b00c0c0877839c2e166180c0c15073c0c261601818100e7
  | 7, 2, 12 => 0xb84c06062812c1ce1706858060600839c26160200c021e07385c080303020380e70b8580606044281ce140980c0c0825939c2e0303054960f07385c261601819a60e70a05c2c03030546ae140b84c06060418dc2e130b00c0c0884b85c2616019403c0e70b85806063003c1ce6b09810060600839c2e1601818110807384e0e03030209c0e7
  | 7, 2, 13 => 0xa1ac26040181810e1601818880827039c260a0480c0c080738502e130b00c500878685c26160181810e1709810060819839cfe130200c0c0107385c270c01818100e70b84c06062c92c1ce490981006060402dc261601908104e07385c260303046160e70b84c0803031f41ce17098580606328b9c4c0a0b00c0c08073898260401818020e7
  | 7, 2, 14 => 0x99500606041381ce3909858061d04039c2e130b00c0d110738502e130b00c0d1070b8580606280541ce17330e006060a839c26540181810c60738502e130b00c0d0f709c380803030041ce140b8342c0303021c2e0d0b00c0c6c07385c261601819d40e70b80c0c080d03c1ce140b84c2c0303175c2e130600c5a080738580602041381c357
  | 7, 2, 15 => 0xb84c2c03031c81ce132a00c0c6f27039c2e1601818111844ba5c0803030201e0e78bc5826160181810e170985806068a839c2e130b00c0cd90738282c0303022280e70b85806063503c1ce171301006060a839c2e130b00c0d1307385c260c018203c0e70b8dc0803030206ae1709858060689039c0803030201e4e073850261601818024e7
  | 7, 3, 0 => 0x2604018185e0e60b84c2c03031d01ce170b00d360807839c2e1601808101c07385c2603030bc960e7
  | 8, 0, 0 => 0x5c260304078960e70b8580606041941e0e80b84c2c0303290020e83085c2616018182a0e83584c2c03030209c0e80b84c2c03030201d1d80b84e381601818100e80b84c2c0303022360e85c05c261601818ca0e80b84cb61601808100e80b84c2c038d018100e80b8580606280201e0e80b84c2c0303021b60e80bc64261601818100e80b84c141601818ca0e8000e4261601818100e7
  | 8, 0, 1 => 0xb84c2c030319cca0e80b85806060403dc40e83585c2616018184e0e80a05c261601818101580b84c2c03010201c3580b85806060403d2c0e82485c261601818020e83f84c2c03030209c0e80b84c2c0303110100e8000502e130b00c0c6570985806060412c9c0e80b84c2c0303020c60e80b84c2cd601818100e80ba30261601818ca0e80005c261601818ce7b70005c2604018182a0e7
  | 8, 0, 2 => 0x5c2616018043c0e70a1242e130b00c0c0883084c141601818100e80b84c2c03030212a0e82485c261601818d80e80b84c0803030209c0e80b84caa1601818020e80b84c1416018203c0e80b84cb61601818ca0e80bc80261601818100e80b84c06b303020960e88f85c261601818100e80b84c2c0303022040e80b84c0803030201e0e809c382c03030209c0e88f05c261601818100e8
  | 8, 0, 3 => 0xbb28261601818ca0e80b84c2c03030201c1b80b84c2c0303021c20e80b84c2c0303022300e85c05c260303020960e80b84c2c037f818d40e80b9302c03030201e0e800000260401818020e60005c2616018082a0e70a05c2616018182a0e80005c260303004960e70b84c2c03030201c0780004c140401818100e70b84c140303020960e80b84c2c03030201d2180005c267901818100e7
  | 8, 0, 4 => 0xb84c2c03338203c0e80b84c981601818ce0e80b84c2c03010201e0e80b84c2c03338207c0e89205c261601818100e8000502e1301818104b70b84c2c0391818100e80b84c2c03031bc100e80ba30260303020960e80b84cb603030201c5a8000502e130b00c101e70b84c2c03031941d2280b84c2c03031941c3580005c261601819260e70ba302616018203c0e80b84c2c03140201e0e8
  | 8, 0, 5 => 0xb8580606040041e0e80baac2c03030201e0e80b84cb60303020960e80b84c2c0392818100e80005c2c03010201c3570005c2c0303110100e70a05c261601acc0c0880b84c060633820960e80b8dc260401818100e80a05e2c130b00c0c0885c05c261601818020e8098580606041949c0e80b84cb616018203c0e80b84c2c03010209c0e80b998261601874100e80b84c141601818020e8
  | 8, 0, 6 => 0x502e130b00c0c0170b84c2c03031401e0e80005c265401818100e70a05c260a0b00c0c0880ba30261601818020e80b84e561601818100e80bca8261601818100e8320502e130b00c0c0880b84c2c0303022520e80bca0261601818100e809858060604139a40e80b84c2c0393818100e80004c241601818100e74f85c261601818100e83085c2c03030201e0e80bc98261601818100e8
  | 8, 0, 7 => 0xb8dc261601818ba0e80a05c26bb0b00c0c0880b84c2c030319c020e82485c2616018182a0e80b84c06060412c1c3580b84c2c03031941e0e80b84c2c0401808100e80b84e581601818100e80bb28260303020960e800184141601818100e709930241601818100e80b84c0803030201c7b80a2e02e130b00c0c0880b84c2c03040781c3588b85c261601818100e80005c0803030201e0e7
  | 8, 0, 8 => 0x5c2616018543c0e70b898261601818100e80b8580606040541c3580b84e5c1601818100e80b84c2c03030201d2d80005c2616018184e0e709858060604139200e80005c2c03140201e0e7099302c03030209c0e80b8dc261601808100e80b84cb61601818020e80b84c0803030201c0b80a05d18130b00c0c0880b84c2c03031949c0e80004c2c03031bc9c0e7408502e130b00c0c088
  | 8, 0, 9 => 0xb84c2c0401818ca0e89805c261601818100e80b84c2cc301818100e80b84c2c03030215a0e80b858060633820380e80005c260303054960e70b84c2c3801808100e80b84d9a1601818100e80b84c2c03030041c3580005c2c03010201e0e70a05c265b0b00c0c0880b84c2c03030201d2f80a05c2c03030201e0e80bb28261601818020e80005c261601818c00e70a05c261601818ce088
  | 8, 0, 10 => 0x5c260303020340e70b84c06060412c1e0e8098580606040049c0e87205c261601818100e80a05c261601818103580b8dc261601818ca0e80b84c2c03040789c0e80b84c2c0303022280e80a05d94130b00c0c0880b84c2c03010201c0b89885c261601818100e80b998260401818100e80b998261601818e60e80b84c2c03040781e0e80b84c2c03030201d0580b84ce21601818100e8
  | 8, 0, 11 => 0x3585c260401818100e80b8580628030201e0e80b84c2c5201818100e80b8580606040541e0e80b84c2c3801818ca0e80005c2c03031941e0e79905c261601818100e80bb28261601818fa0e80005c261601818d40e75c05c2616018182a0e80004c0803030209c0e70b84c06060412c9c0e80b84c1416018182a0e80b84c08037f818100e80005c2c03031401e0e73084c2c03030209c0e8
  | 8, 0, 12 => 0xb84c2c03031941c0b80b898260401818100e80b84e6c1601818100e80b84c2c03030201d3580b84c1416018180a0e809858080303020020e83085c261601818c00e80b84c2d3401818100e80b84c2c03030041e0e8000502e130b00c0c1570b84c2c04018203c0e80005c261601818100770b84c06060412e660e80b84c2c0303140100e80ba302616018182a0e80b998263801818100e8
  | 8, 0, 13 => 0x4c2c03010209c0e70b84cb616018182a0e80a04c2c03030209c0e80b84c2c0303022700e80b84c2c03030212c0e80b84c06060412cc60e80bcdc261601818100e80005c260901818100e70b8282c03030201c3580b84c2c030319c2a0e80005c265b01818105a70b8dc2616018203c0e83f85c260401818100e82485c2c03030201e0e80b84c2c03030049c0e80b998261601808100e8
  | 8, 0, 14 => 0xbb282616018182a0e80005c06060412c1e0e70b84c2c0401818020e83585c261601808100e80b84e7616018182a0e80b84c2c38018203c0e80005c2c03040781e0e70a05c261601818104e89d05c261601818100e83b05c261601818100e80b84e001601818100e89c85c261601818100e80b84e1c0401818100e80b84c2c03010201c5a80a05c261601818100f80b8dc260303020960e8
  | 8, 0, 15 => 0xb85806b3030201e0e80b84c2c037f818ca0e80b84c9a1601818100e80b8dc261601818020e83f85c261601808100e80b84c2c0301020960e80b85806060403d540e80b84c2c03040781c0b80bb94261601818100e80b84c2c0303022780e80005c261601818de0e70b998261601818ca0e80b84c06060412c1c7b80b84c2c03030541c3580b84c2c0303021b80e8098580606041381cda8
  | 8, 1, 0 => 0xb84c1a1601818100e80b8282c03030201e0e80005d1816018182a0e70005ccc3801818100e7098580606040549c0e89f85c261601818100e80b84c2c03031941c5a80a05c26160200c0c0880004c2c03031949c0e79f05c261601818100e80005c261601818ea0e70b84c06060412c1c0b80b84ca40401818100e80b84c2c03030227a0e83085c261601818100780b84c2c0303021200e8
  | 8, 1, 1 => 0xba302c03030201e0e8a085c261601818100e80b84c2c03033c0100e80b84c2c0303021de0e82484c2c03030209c0e80b84c2c03030201c2e85c05c267901818100e80b84e801601818100e80b84c2c0359818ce0e80b84c080303020ca0e83585c261601818ca0e83085c260901818100e80a05c6e130b00c0c0885c05c2c03030201e0e80b84c2c3801818020e80005c2c03030041e0e7
  | 8, 1, 2 => 0xa05c261601818101180b998260303020960e80005c261601818e60e70a05c261601818107b80b84c2c03030541e0e80b84cda1601818100e80a05c26161c00c0c0880b84c2c0303022160e80b84d561601818100e8000502e1601818100f73f85c261601818ca0e88f8502e130b00c0c0880b84c2c0303194960e80b9982616018203c0e80b84c2c03030041c0b80b998261601818102e8
  | 8, 1, 3 => 0xb84c980401818100e8a105c2616018182a0e80004c06060412c9c0e70005c2c03030541c3570b96c2c03030201e0e80005c260303020c60e70a05c261601818100b80b84c06ff03020960e80b84c2c03040781c5a80b8580606338201e0e80004c2c03040789c0e70b84c2c03032782a0e80bbdc261601818100e80b84e1c1601818ca0e80b84c2c03030549c0e8099502c03030209c0e8
  | 8, 1, 4 => 0xb84c2c04018182a0e80b84c2c0304078960e80b85806060403c1c3580b84e8c1601818100e80bb282c03030201e0e8001ac260401818100e70985806b3030209c0e80b998261601818020e83585c260303020960e80005c2616018a0100e70a05c26167180c0c0880b84c9a0401818100e8a285c261601818100e80b84e881601818100e80bd0c261601818100e83585c2616018203c0e8
  | 8, 1, 5 => 0xb84c2c03a3818100e80b8dc2616018182a0e85c04c2c03030209c0e80b84c06060412c1d2f80b84c2c03030041c5a83f85c260303020960e80baa0261601818100e80004c2c03030049c0e70b84c2c0303022020e8098282c03030209c0e80b84c2c03030210c0e80b84c2c037f818020e80005c1a1601818100e73f85c2616018203c0e80ba3c261601818100e80005c261601818ba0e7
  | 8, 1, 6 => 0x50261601818104e70b84e921601818100e80005c2c03030541e0e70b84c2c03030201cda82484c2c03030201c0b84604c2c03030209c0e80a05c261601bfc0c0883085c260401818100e80b84c981601808100e88b8502e130b00c0c0880b84c080303020020e8a405c261601818100e83585c261601818020e80b84e1c0303020960e83085c261601888100e80a05ccc130b00c0c088
  | 8, 1, 7 => 0x996c2c03030209c0e80b84c2c03030541c0b80a1ac2e130b00c0c088098580606338209c0e80005c261601818b20e70004c2c0401818020e70b84e961601818100e83f85c261601818020e80b84c2c0303004960e82485c261601818100b8098282c0401818100e80bd28261601818100e80b85806060403c1c8980005c261601818a00e70a05c261601818105a80b84c2c38018182a0e8
  | 8, 1, 8 => 0x98580606041381c3580005c260c01818100e70005c2616018185e0e76504c2c03030209c0e80b84c2c03030201d4c84b85c2c03030201e0e83085c261601808100e80a05c261601818108080b84c981601818ca0e80a1fc2e130b00c0c0880a05c261601818104b80b85806060403c9c0e80b84c2c0303021480e80b84c2c0314018100e80b84e1c1601818020e80b8dc2c03030201c358
  | 8, 1, 9 => 0xb84c2c0303020e40e84884c2c03030209c0e80b8580803030201e0e80005c261601818102e70b958261601818100e80b84caa1601818100e80b9982616018182a0e80b84ca81601818100e8720502e130b00c0c0880b84c861601818100e80b84c2c03030229a0e80a05c270e0b00c0c0880005c260401808100e70b84c060604194960e80a05c260401818100e80b84c2c0303021080e8
  | 8, 1, 10 => 0xb84ca803030209c0e80b84c0803030202a0e83585c2616018182a0e80b84c980303020960e80a05c261601808100e80005c260401818ca0e70bc58261601818100e80b84c06060412e780e80b84c9816018203c0e80b84c2c03030541c5a83085c261601818ca0e80b8dc2c03030201e0e80004c2c03030549c0e70b84c2c037f8182a0e80b84c2c0303020e80e80b84c2c0303020380e8
  | 8, 1, 11 => 0xb8580606044601e0e8330e4261601818100e82485c260401818100e83f85c2616018182a0e80b84c2c0303054960e8a785c261601818100e80b8580606040441e0e8098580606041398c0e80bd38261601818100e80ba30261601970100e80b8dc261601818103583205c261601818100e80a05c261601818106580985806060403c9c0e80b85806060403c1c7b80b8587003030201e0e8
  | 8, 1, 12 => 0x9858071a030209c0e80985806060436c9c0e80005c261601808ca0e70a05c261601818ca0e80005c261601818d80e73085c2616018203c0e80b84c2c0303540100e80b84e1c16018182a0e80b84c981601818020e80b84c2c030319c1c7b84085c261601818100e80b8dc261601908100e80b84d761601818100e83f85c262301818100e80b85806060403c1c0b80b8e4261601818100e8
  | 8, 1, 13 => 0x124261601818100b70005c261601818fa0e72485c1a1601818100e80a05c264c0b00c0c0880b84c2c030324c100e80b84c2c0303196a20e83b85c261601818100e80005c2c0303020380e7098580803030209c0e80b84c2c0303020163580bb60261601818100e80004c080303020020e73085c260303020960e80005c2604018203c0e70b84c060604004960e85c05c261601818ea0e8
  | 8, 1, 14 => 0x5c6e1601818103570005c264c01818220e7098587003030209c0e80b84d9e1601818100e80005806060403c9c0e70b84c140401818100e80b84c2c03030210a0e80b85806ff030201e0e83085c261601818020e80b84e761601818100e80b84c080359818100e80b9982c03030201e0e81b84c2c03030209c0e82485c261601808100e80005c261601820660e7001fc261601818020e7
  | 8, 1, 15 => 0xba30260401818100e80ba44261601818100e8098580606041381c0b80a1842e130b00c0c0880a05c261601818100183585c2c03030201e0e80005c260301020960e70b84c2c03030201d5280a05c260303020960e8098580606040449c0e85c05c260401818100e8098580606041381c7b80a05c2616018203c0e80b85806060403c1c5a80005c260401818020e70b84c2c03030201d228
  | 8, 2, 0 => 0x5c261601808020e70b84cb60401818100e80005c2616019943c0e70a05c261601818020e80b84c141601808100e80005c262301818100e70b84c2c03030201c8980b84c08030319c100e80ba3c261601818020e8098580606378209c0e83f85c2c03030201e0e80b85806060412c1e0e80b84ea61601818100e80b84c2c03030206a5a8000502e130200c0c0872485c261601818ca0e8
  | 8, 2, 1 => 0xba30261601808100e80b84c2c03030213c0e83085c141601818100e83304c2c03030209c0e80005c2616018180a0e70b84c060604054960e80bd50261601818100e82485c2616018b4100e80005c260303194960e70b84c2c0303194e80e80b85806ff03110100e80b84c9816018182a0e80b84c2c0303194e40e82485c260c01818100e80b84c241601818100e80bc382c03030201e0e8
  | 8, 2, 2 => 0xb84c2c030119c100e8098580606041381c5a82485c260303020960e80b84c2c030335c100e80005c261601818e40e7aa85c261601818100e8a105c261601818100e80b84c2c03031bc9c0e80985806ff030209c0e84b85c261601818100e80b84d9e0401818100e80b84c0803030201c3582485c2616018203c0e8000502e130b00c040870004ca803030209c0e70bb28260401818100e8
  | 8, 2, 3 => 0x5c261601818e80e7
  | 9, 0, 0 => 0xb84c2c0303020ca0e80b84e1c1601818100e83f85c261601818100e80b84c2c0303020960e83585c261601818100e80b84c2c03030201c5a80004c2c03030209c0e70b84c2c037f818100e80b998261601818100e80b84c2c03030201c0b80b84c2c0303020220e80b84c2c03030201c7b80b84c2c3801818100e80005c2c03030201e0e70b8dc261601818100e80b84c2c0401818100e8
  | 9, 0, 1 => 0xba30261601818100e85c05c261601818100e80005c261601818020e70b84c141601818100e80b84c2c0359818100e80005c260303020960e70005c2616018203c0e72485c261601818100e80b84c2c03030202a0e80005c261601818ca0e70005c261601808100e70a05c261601818100e80005c260401818100e73085c261601818100e80b84c2c0303020020e80b84c981601818100e8
  | 9, 0, 2 => 0xb84c2c03030209c0e80b84c2c03030201e0e80005c2616018182a0e70b84c2c03030201c3580bb28261601818100e80b84cb61601818100e80b84c2c030319c100e8000502e130b00c0c087
  | 10, 0, 0 => 0x5c261601818100e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc00000000000000000000f0f0003c3ccf83833e1cf87e7c00000000000007070c0000000000000000000003fc003fe00000000ff00003fc0f003fc001f7f8f8f000000000000383830000787e700cccc000000007070f99a800000f0001ffc0000000000000000000
  | 0, 1 => 0xfffe003ffffc00003fff80000fffffffffffffc00000000000000f0001ffc00003ffffc00000000000001f83fff03fc003fe0000000ffffe0000000000000000000000f000000000003ffffc00000000000001f8000003fc003fe07ff0000cccdc73332a87070f99ae66d6a
  | 0, 2 => 0xffffe00000003ffffffff80000000001f83fff03fc003fe07ff00f00001c70000007070c000666d600000000000003fffffffffffffff0001ffc00003ffffc0007ffff00cccc00000003fc70fffa80000000001c03332007000398066600a0fffe000000007070ffff800000
  | 0, 3 => 0x7c000fffc003fe0000ff0f0f0fffc3c3307c7cc1e307818300000003c3c0383833e00787e7cf0001ffc000007070c000666d600cccdff3fffa800000000000000ffffffffffffc03ffc01fffffff00000000000007070f9800000000cccc003332a87070f99a80000a
  | 0, 4 => 0xcccdc03332007070f99ae6600af0001ffc00003ffffffe07ffff00fffe003ffffc7070ffff80000ff0001ffc0000000003fff80000f00001c0333203fc003fe066600a0f0f00000000383833e1cf87e70f3333c0f33254738f398566629a000000000000383833e00787e70
  | 0, 5 => 0xf3333ffffffff8f8f06657ffffff0001ffffff00000000000000000f0f0003c3ccf83833e1c8000000cccc38cccd547070f99a99929500001c03332007070f98066600a00001ffffffffffffffff800000f0001ffc000038f8f00007ffff00fffe003fffff83833ffff87e7f
  | 0, 6 => 0xfffffffffffffffffc0007ffff000001ff3fff007070c000666d60f0001ffc0000000000000000000f0000003fffffffffc00000000ff0001ffc000007c7cc0000781800cccdc73332ab8f8f0665199295f33323fcccdff8f8f0665199ff50ffffffc0000000003ffffffff0
  | 0, 7 => 0x1f83fff007000398066600a0f0f0003c3ccc00003818e06c68f0001ffc000007070c0000000000cccc000000007070c00000000000001f83fff0003ffc01f800ff0f3333fffffffc038f00057ffffff000000000003ffffffe000000000001f8000003fc0000007ff000
  | 0, 8 => 0xfffe003fffffffffc0007ffff00fffff80000fffc00001ffff000ffffe00000000000000007ffffff0001ffc0000383830000787e70ffffe00000003ffffc0000000000f0f0003c3ccf83830000787e70ffffe3fcccdfc03ffc01f999ff500001c00000007070c000666000
  | 0, 9 => 0xfcccdffffffa80000000000000000001fffffffc000000007fffff0cccdc73332abfc70fffae66d6a0cccdff3fffabfc70fffafffd6fffffe07c000fc03ffc01f800ff0f0001ffc00003ffffc6657ffff5fffffffffffffffffffff80000003333c70ccd547070c665666d65
  | 0, 10 => 0x3fc70ffe0000000f0001f83fff03ffffffe07ff00f0cccdf83fff03fc70fffafff00f00001fffffffffc003fe07fffff00000003fffffffffffffffffffffffffffffffffc003fe0000000f0f0fffc3c3307070c1820601020ffffc73ffffc7070ffffe66d6f
  | 0, 11 => 0xcccdff3fffa87070f99afffd6ff0f0fffc000007c7cc1e30781800cccdc73332a87070c000666d600c0c00030308b83833818f87e78ffffffffffffffc003fe07ff00f00001f83fff0000000000000000ffffe38ffffff8f8f3fff99929f0f0f0003fffcf83833ffcf87e7f
  | 0, 12 => 0xffffffffffffc7070f99ae66d6af0001ffffff03ffffffe07ffffff333238cccd578f8f0665199295f0001ffc00003ffffffffffffffffffe0000000003ffc01f8000000f0f0003c3ccf83833e1cfffffffffffffc00003fffffffffffff00cccdc70000007070f99ae66d60
  | 0, 13 => 0xcccdfffffffc7070f99affffff0cccdc73fffa87070fffae66d6f0f0f000000003ff833ffc8000000cccdc73332a87070f99a800000ffffff83fff03fffffffffff00f0cccdc73332a800003818e06c680fffe003ffffc03fc001f7f8f8fffffffffffffc0000000000000f
  | 0, 14 => 0xfffe003fffffffffffffffffff00001ffffffffffffffffffffff0cccc003030887070f99ae06c68f3332000000038f8f066500000000001c73332007070f980666d6af000038c000038f8f0000199290fffffffffffffffffc000000000ff0f000000003fffffffc800000
  | 0, 15 => 0xfffffc73332abffffffffe66d6af0000000000038f8f00000000000c0c1c73030887070f818e66d68f303038cc0c478f8f06041992940cccdc73332a800000000000000ffffe00000003ffffffe000000000000003c3c03fc003fe078700c00001ffffff03fc003fe07fffff
  | 1, 0 => 0xfffffffffffc7070ffffffffff03332000ccd5400000665000005ffffe000000007070f99a800000000000000000003ffc01f800ff000001c700000000000000606c600fffe000000ffffffffffffffff0cccdc73332abffffffffffffff00000000000007070f99ae66d6a
  | 1, 1 => 0xfcccdffc00003fffff99afffff00fcfc003f3eef83833f9ef87e7e00001f83ffffffc003fe07ff00ffcccdfff332abfffff99afffffa0f0f0003c3ccf83833ffff87e7ff333200c000578f8f06651992950fffe003ffffc00000000000000f3332380ccd038f8f0665199005
  | 1, 2 => 0xffffe003fffffffffffff80000f0fffe0000000000003fff80000000000000000038f8f06651992950cccdf83fff007070f99a8000000cccdff3fffa87070f99ae66d6af0001ffc00003ffffc000666d60f0001ffffffffffffc0007fffff00001ffc00000000000007ffff0
  | 1, 3 => 0xfffffffc00003ffffffff800000ffffffffffffc7070c000666d60f0001ffc3c3007c7cc1e00781830fffe003ffffc7c7cffff87818f0fffe003c3ccf83833ffff87e7c00001c70000007070c0000000000fffe003fffff83833e1cf87e7c0fcfdff3fffec7070f99ae66d6a
  | 1, 4 => 0xf333238cccd5783830604181214ffffe00000003ff833ffc8000000fcfc00000003fff3fffe800000ffffffffffffc7070f99a8000000cccc000000007070f99a8000000fffe003ffffc0000399a80000a0cccdfff3f3b87070f99ae7edebf0001ffc00003ffffc000787e70
  | 1, 5 => 0xcccdc73332a87070ffffe66d6f0fffe003c3cff83833e1ff87e7c0000000000000000000007ffffff0001ffc00003ffffc0007ff0000fffff83ffffffc003ffffff00f00000003fff0000003fe000000f00000003c3ccf83830000787e7cf0001ffffff03ffffc0007ffff0
  | 1, 6 => 0x1fffffffc7070c0007ffffff0c0dffc302207c7cc1820781820fffe003fffff8f8f3fff99929ff0f0fffc3c3307c7cc0000781800fcfdc73f3eeff3f3ff9efe7f7ef333238c000038f8f06651992900000000000003838300000000000ffffc73332fc7070f99fe66d6a
  | 1, 7 => 0x1f8ffff57fc003fe07ff29fff0f1ffffffcc0000000000000000001ff0000007070c000666d60ffffe000000cc03ffc01f800e700000000000003ffffc0007ffff0ffffffffffffc0000001f800000ffffe000000ffffffffff800000ffffe003c3ccffffffffff87e7c
  | 1, 8 => 0xf0001ffc00003ffffc1e37ffff300001f83fff00000000007ff00ff0001ffc00003fc70c0007ffd60ffffe070000a803ffc01f800d60f0001ffc00003fc0000007ff0000ff00003fc0f003ffc01fff8fff0fffe003fc0fc03fc001fff8f8fffffffff332a800000000000000
  | 1, 9 => 0xf0f0003c3ccfff833ffcf87e7c000000000000000000000606c60f0001f8000003ffffc0007ff0000fffe003ffffc00003ffffffffff0001ffc00003f3f3c0007e7f70ff0f1fffc3ccffffffe1cfffffc0ff00003ffffc03fc001f7f8f8ff0001ffc00003ffffc0007fffff
  | 1, 10 => 0xfcccdfff332a87070f99ae66d6affffe00000003fc003fe000000000001ffc000007070c0007ffff00cccdfff332a87070f99afffffa0ffffc73ffffc7070f99ae66d6a00001c73332a800000000666d6a00001fffffffffc003fe07ff00fffffe000000038f8f3fff800000
  | 1, 11 => 0x1ffffff00000000007fffff00001ff3fffa8000000007ffd6f0f3f2003cfddf83833e7df87e7d0fffe000000fc0000001f800000ffffffffffffc000000007fffff00001fffffffc000000000000000ffffc73332a87070ffffe66d6afffffffc00003ffffc0007ffff0
  | 1, 12 => 0x1f83fff03fc003fe07fffffffffe00000003fc70fffa800000fcccc00000003fffff99a80000000001f83fff03ffffffffffffff0000000000003fc003fe07ff00f0cccc003332a80000399a80000a0000038cccd54000000001992950f0f0003c3ccf8f8f3e7df9fefd
  | 1, 13 => 0xfffffffffffc00003ffffffffff333238cccd578f8f066500000000001c73332a87070c000666d6a0cccdc73ffffc7070f99ae66d6f0fffffffffffc0000001fffffff0cccdfffffffc7070f99ae66d6a0cccdc73332a87c7cf9fbe7edebfcccc00000003fffffffa800000
  | 1, 14 => 0xff0f000000003fffffe1c800000fffffffffff0000000000000000f3332000c0c478f8f06651812140f0f0003fffff83833e1cf87e7f00000003fff03fc003fe000000ff0001ffc00003ff8300007ffe700ff00003fc0f003fc001f7fffffffffe0000000383833e1c800000
  | 1, 15 => 0xfffffffffffff83833e1cf87e7c0cccdc73332a87070f99afffffff0f0fffc3c3307c7cc1e30000000000000000003ffffffe07fffffffffe07c0000003ffc01f800ff00000000000003fc003fe07ff00f000000000000383833e1cf87e7c00001c0000003fc003fe0666000
  | 2, 0 => 0x1ff3fffabfc003fe07ffd6fffffe07c000fc03ffc01f800000fcccdfff332a80000000000000000001c70000007070f980666d60ffffe00c00057ffffffff800290000000000000000003fff80000f0000007c000fc00000000000ff0f0001ffffff03fc003fe07ff00f
  | 2, 1 => 0x1c70000007070f99ae66d6a0f0f1f83fffcfff833ffcfffe7f0000000000003fffffffffffff000001ffffff33fc003fe07ff18ff333200c00054038f00050002900fffe003ffffc00003e1c80000cffffffffc3ccc000000000000000fffe003ffffc00003fff800000
  | 2, 2 => 0xffffe00000003ffffffffffffff0000000000003ffffffff8000000cfcfc733f3b87070f9fbe66d6b00000003ffffc0000000000000ff333238cccd578f8f0000199290f000038cccd038f8f06601992950cccdc7f332fc7070f99ae66ffa0cccc000000007070f99ae66d6a
  | 2, 3 => 0xf0f0003c3ccffffffffffffffffffffc73f3eeffffffffffe7f7efffffc73332a8000000000000000cccdff3332abfc70f99afffd6a00f0e0003c330000001e30000030f0f1ffffffff83833e1cfffffff0001fff33203fffff9807ffffaffffffffffffc00003fff80000f
  | 2, 4 => 0xffffffffffffff3f3ff9efe7f7eff0f0003c3ccffffffe1cf87e7cff0f1fffc3ccf83833e1cf87e7cffffff8000003fffffffffff000ffffe003c3ccf83833e1cf87e7cf333238cccd54000000000000000f0f1f83fffcc00000000000000ff0f1ffffffcffffffffcffffff
  | 2, 5 => 0xffffe07c000fc000000000000000fcfdff3fffeffff3fffeffff7fff0f1fffc3ccc0000000000000000001ff000003fc70c0007ffd600f0f1f83c3ccfff833e1cfffe7cfcccdffffffabfffffffaffffff00001ffc3c33000000000078183ffffffffffffffffff99afffffa
  | 2, 6 => 0xfcccdc73332abfffff99ae66d6af000000000003ffffc000787e70ffffff83fff0000000000000000ffffffffffffffc0000007ff0000cccc070000a80070c01a800d60ffffffffffffffffffffffff00ffffffc0333203ffffffffe6600affffff83fffcffffffffffffe7f
  | 2, 7 => 0xfffffc73332abffffffff800000ffffff83fff03ffffffff800000f0f0e07c00030007cc003000180f000007c0000003ffc000000ff000001ff3fff03fc70ffe07ffd6fffffffffc3ccffffffffffffffcffffffff332abfffffffffffffa00000000000007c7cc1e3078183
  | 2, 8 => 0xf0f1f83fffcf83833e1cf87e7cf0001c7000003ffffc000666d60fffffffffffffffffffffe66d6affffff83fff03fc003fe07ff00fffffffffffffffffffe1cfffffcfffffc7000003ffffffffe66d60fffffff3fffabfffffffffffd6fffffffffffffffc70fffafffd6f
  | 2, 9 => 0xffffffffffffffffffffffffff0ffcfdffff3eefffffff9efffffeffffffffffffc7000398066600af000000000000000000000000000cccdff3fffabfc003fe07ff00ffcccdfff332abffffc0007ffff0fffffffffffffff833ffcfffe7ffffffffffff03ffffffffffffff
  | 2, 10 => 0xffffffffffffffffffffff87e7cfffffffffffffffffffe07fffff00001f8000003ff8300007ffe70ffffe003c3ccc0000000000000000000380ccd038c000660199005fffffc73332a87070f99ae66d6a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffe4a4aa540555bd02f0f0497c3ccf93937e1cf87e7c1888904000000f0f1d010a2242085557202aab03fd243fef2aa00f4ff0092bfc0f127fc0abf7f8f8f2a0a0495414cf93935010f87e701cccd04222200f0f1f99aa2242affffffffffffe4a4aa540555bd0
  | 0, 1 => 0x5556002aab0000002fef00000fffffffffffffe4a4aa540555bd0faaa9ffd554ffffffd010fffff085557f83fff03fd243fef7ff00ffffff242aab024a4aa540000000faaa924000003ffffd010aaa42085557f83fff03fd243fef7ff00f1cccdc73332a8f0f1f99ae66d6a
  | 0, 2 => 0xfffff242aab03ffffffffaaa42f85557f83fff03fd243fef7ff00f18889c71110a8f0f1d010e66d600000000000001b5b55abfaaa42ffaaa9ffd554ffffffd010fffff09dddf242aab03fdf5ffffaaa42f04445c0333200f020398a66600a1dddf042aab00f0f1ffffa2242f
  | 0, 3 => 0x8555723eaabfffd243fef2aabdfd0f0fb683c3306c6c81e30781832f0f0497c3ccf93937e1cf87e7cfaaa9ffd554fefafbd010f77ff09dddfff3fffaa4840a5405559407aaa8dfd554fc02dbc010d55ff01cccd04222200f0f1f99aa2242a1cccd04222200f0f1f99aa2242a
  | 0, 4 => 0x1cccdc4333200f0f1f99ae6642afffffffffffffffffffffffffff1dddf042aab00f0f1ffffa2242ffaaa9ffd554fe4a4a8aaf555bdf85557e03bbb03fd243fef6ee00f2f0f0497c3ccf93937e1cf87e7c66665c0f33254f22a398a66629a2f0f0497c3ccf93937e1cf87e7c
  | 0, 5 => 0xe3332fbddddff0f0e06655ddbd5ffffffffffffe4a4aa540555bd02f0f0497c3ccf93937e1cf87e7c1cccd1ce66654f0f1f99ab336ba1cccdc4333200f0f1f99ae6642a00000dbd554fdb5b55abfffffffe2220fbd554ff0f0e00005ddbd02f5f6497ebfcf93937ffff87e7f
  | 0, 6 => 0xffffffffffffffffff550fffff09dddfff3fffaaf8f1f550f77d60faaa9ffd554fe4a4a8000555bd0faaa924000003ffffd010aaa420d0a09b68140306c6c80000781801cccdc73332a94544a3254cc945e33323bcccdff0f0e0665199bd505556dbfffffc00002fef555bdf
  | 0, 7 => 0x85557f83fff02f8203dca77700a2f0f0497c3cce92937c18f07e78faaa9ffd554fefafbd010f77ff01cccd04222200f0f1f110a2242085557f83fff0248916550d5542062220dbd554fc020a0000555bd0fffff242aab03ffffffffaaa42f80001f8155403fd2410007ff000
  | 0, 8 => 0x5556002aab01b5b57550aaa42080001f8155403fd2410007ff000fffff242aab024a4aa540000000faaa9ffd554ffdbdbd010fd7ff0fffff242aab03fffff550aaa4202f0f0497c3ccf93937410f87e707aaa81fc444fc02dbc010911ff018889c4111000f0f1d010e66420
  | 0, 9 => 0xffffffffffffe4a4aa540555bd000000dbd554fc00000000555bd09dddfe73bbbabfdf5ffffeeed6f9dddfff3fffabfdf5fffffffd6f7aaa807c000fc02dbc010800ff0faaa9ffd554ffffffd235fffff5fffffffffffffffffffffffffff1999bc71999a8f0f1d675e66d65
  | 0, 10 => 0x9dddf242aab03fdf5ffffaaa42fffffffc3fff03fffffffffff42f9dddffc3fff03fdf5fffffff42f85557fbfffffffd243fef7ffbdf0000000000001b5b55abfaaa42ffffffffffffffff6ebfef7ffbdfd0f0fb683c330686881c20701821dddfc73bbba8f0f1ffffe66d6f
  | 0, 11 => 0x1cccddf3776a8f0f1f99af77d6ad0f0fb683c3306c6c81e30781831cccdc73332a8f0f1f110e66d602e0e0497434cf93937818f87e78fffffffffffffff6ebfef7ffbdf85557f83fff0248002540555000e777638eeef570f0e2fef19929f2f5f6497ebfcf93937ffff87e7f
  | 0, 12 => 0xffffffffffffefafbfddaf77ffafffffffffffffffffffffffffffe333238cccd570f0e0665199295faaa9ffd554ffffffdabfffffff7aaa80400000002dbc0108004202f0f0497c3ccf93937e1cf87e7cfffffffffffffffffffffffffff1cccdc73332a8f0f1f99ae66d6a
  | 0, 13 => 0x1cccddff776fcf0f1f99af77ffa1dddfc73bbba8f0f1ffffe66d6faf5f7202aab03ffb77fffaaa42f1cccdc73332a8f0f1f99ae66d6affffffc3fff03fffffffffff42f1cccdc73332a8d0d1f918e46d684ff5692bfebf127fc2fff7f8f8fffffffffffffe4a4aa540555bd0
  | 0, 14 => 0x5556002aab01b5b57fffaaa42f00000dbd554fdb5b55abfffffff1cccd45323288f0f1f99ae26c6ae3332200889030f0e06650880051cccdc73332a8f0f1f99ae66d6ae222038c444570f0e0000199290ffffffffffffffffff550fffff0fffff242aab03ffffffffaaa42f
  | 0, 15 => 0xfffffe73bbbabffffffffeeed6fe2220200000030f0e00000880001c8c9c73130a8f0f1f818e66d68e323038cc4c570f0e06041992941cccdc73332a84040a100444940fffff242aab03ffffffffaaa42f85557683ebf03fd243fef7af00f85557fbfffffffd243fef7ffbdf
  | 1, 0 => 0x1dddfdffffffcf0f1fffff77fff011120008890000000665000005fffff242aab02fafbfddaa2242a00000000000000091401080042018889c71110a8d0d1d010e46d600000000000001b5b55abfaaa42f1cccdc73332a9f5f5fbbfeeed6f0000000000000b0b1589aa2242a
  | 1, 1 => 0xfeeedfff776fffffff99afffffa2f4f4497e3ecf93937f9ef87e7e85557f83fff03fd243fef7ff00ffeeedfff776fffffff99afffffa2f0f0497c3ccf93937ebff87e7f6222000c00055070e022508829505556002aab0000002540000000e3332380ccd030f0e0665199005
  | 1, 2 => 0xfffff242aab03ffffffffaaa42f05556002aab0000002fef00000f0000000000001050402250880059dddffc3fff02f8f1fddaf7742a9dddfff3fffaaf8f1fddaf77d6afaaa9ffd554ffffffd010fffff0faaa9ffd554ffffffd010fffff000000dbd554fc00000000555bd0
  | 1, 3 => 0xfffffffffffffffffffffffffffffffffffffffefafbf550f77ff0d0f0fb683c3306c6c81e307818305556002aab0024242fef02800f2f5f6497ebfcf93937ffff87e7f18889c71110a8f0f1d010e66d602f5f6497ebfcf93937f5cf87e7cbfdffff7fffeefaf3fddaf77f7a
  | 1, 4 => 0xe333238cccd570b0a0644191294fffff242aab03ffffffffaaa42fbfdff242aab03fff7ffffaaa42fffffffffffffefafbfddaf77ffa9dddf242aab02f8f1fddaa2242a05556002aab0000002dca00000a1cccdd7b372b8f0f1f99ae76deafaaa9ffd554ffffffd010fffff0
  | 1, 5 => 0x1cccdc73332a8f0f1fbbfe66d6f2f0f0497c3ccf93937e1cf87e7c000000000000000000000000000faaa9ffd554ffffffd010fffff085557f83fff03fd243fef7ff00f05556002aab0000002fef00000f2a0a0495414cf93935010f87e70ffffffffffffffffff550fffff0
  | 1, 6 => 0x18889dfd554fcf0f1d010f77ff0d0e0db68342306c6c818207818205556002aab0105042fef08800fd0f0fb683c3306c6c81400781803fcfdcf7f3eeff3f3ff9efe7f7ee333238cccd570f0e06651992952a0a0495414cf93935010f87e701cccdc73332a8f0f1f99ae66d6a
  | 1, 7 => 0x85557f8ffff57fd243fef7ff29fffffffffffffe4a4aa540555bd098889ff1554aaf8f1d010f77d607aaa8054000cc02dbc010800e700000000000001b5b55010aaa420ffffffffffffe4a4aa540555bd0fffff242aab03ffffffffaaa42ffffff6d7ebfcffffffffffafe7f
  | 1, 8 => 0xfaaa9ffd554ffffffd0b3fffff300000d815540000000000555000faaa9ffd554ffffffd010fffff07aaa8070000a802dbc010800d60faaa9ffd554ffff6e90007ffbd04ff0092bfc0f127fd4abfff8faf4ff0092bfc0f127fc0abf7f8f8fffffffffffffe4a4aa540555bd0
  | 1, 9 => 0xaf5f7697ebfcfffb77ffffafe7f2a0a0495414ce92935010f07e70faaa9fc155403ffffd010fff42005556002aab0000002fef00000ffaaa9ffd554fffbfbd010ff7ff0ffaf9fffd7cfffffffe1cfffffc4ff0092bfc0f127fc0abf7f8f8ffaaa9ffd554ffffffd010fffff0
  | 1, 10 => 0xfeeedfff776fefafbf99af77ffafffff242aab03ff6ebfef2aa00f18889dfd554fcf0f1d010f77ff01cccddff776fcf0f1f99af77ffa1dddfc73bbba8f0f1fddae66d6a00000c31110a80000000044494085557fbfffffffd243fef7ffbdfe7776202aab030f0e2fef08800f
  | 1, 11 => 0xdbd554fc00000000555bd000000db1554a8000000005559402f1f2497cbdcf93937e7df87e7d000000000000000000000000000ffffffffffffe4a4aa540555bd000000dbd554fc00000000555bd01dddfc73bbba8f0f1ffffe66d6fffffffffffffffffff550fffff0
  | 1, 12 => 0x85557f83fff03fd243fef7ff00ffffff242aab03ffffffffaaa42ffeeed24222203fffff99aaaa42a85557f83fff03fdb57ffffff42f0000000000001b5241aaf2aa00f04444002222000000298a00000a0000018c44454000000001112902f0f0497c3ccf97977e3df8fe7d
  | 1, 13 => 0x5556dbfffffc00002fef555bdfe333238cccd570f0e066519929518889c71110a8f0f1d010e66d601cccdc73332a8f0f1f99ae66d6a00000dbd554fc00000000555bd01cccddff776fcf0f1f99af77ffa1cccdc73332a8f4f5f9bbe6ed6bfffff242aab03ffffffffaaa42f
  | 1, 14 => 0xffaf924282803fffffe1caaa42cffffffffffffe4a4aa540555bd0e3332284c8d470f0e06651892152f0f0497c3ccf93937e1cf87e7c85557202aab03fd243fef2aa00ffaaa9ffd554ffffffd010fffff04ff0092bfc0f127fc0abf7f8f8ffffff242aab03dbdbff5ca8242c
  | 1, 15 => 0xfffffffffffffdbdbff5cfd7ffc1cccdc73332a8f0f1f99ae66d6ad0f0fb683c3306c6c81e30781830000000000001b5b55abfaaa42f7aaa807c000fc02dbc010800ff085557202aab03fd243fef2aa00f2a0a0495414cf93935a1cf87e7c85557e03bbb03fd243fef6ee00f
  | 2, 0 => 0x85557fb3fffabfd243fef7ff94f7aaa807c000fc02dbc010800ff0feeedfff776fe4a4aa100555bd01cccdc73332a8f0f1f99ae66d6afffff24eaab57ffffffffaaa6bf000000000000000000aaf00000f0000003c000fc00000000000bd0fffffffffffffff6ebfef7ffbdf
  | 2, 1 => 0x18889c71110a8f0f1d89ae66d6aaf5f7f97fffcfffb77ffffffe7f0000000000001b5b55abfaaa42f85557fabfff33fd243fef7ff18f6222000c00054020a000000029005556002aab0000002f4c00000cffffffffffffe4a4aa540555bd005556002aab0000002fef00000f
  | 2, 2 => 0xfffff242aab03ffffffffaaa42f0000000000001b5b55abfaaa42f1cdcfc733b3a8f0f1f9fbe66d6b000000000000000000000000000e333238cccd570f0e0440199290e333238cccd570f0e06651992951cccdc7f332fcf0f1f99ae66ffa1cccd04222200f0f1f99aa2242a
  | 2, 3 => 0x2f0f0497c3ccfb7b77ebffafe7ffffffef7fbfeffffffffffeff7ffffffe73bbbaa4a4aa5404449409cccdff3776abfdf5f99afffd6a0050600028300000001e30000032f0f0dbfd7cff93937e1cfd7ffcfeeedfff776fffffff99afffffaffffffffffffe4a4aafef555bdf
  | 2, 4 => 0xffffffffffffffbfbffdeff7ffeffaf96d7c3ccffffffe1cfafe7cffaf9fffd7cffdbdbfe1cfd7ffcffffffc3fff03fffffffffff42ffffff6d7ebfcfdbdbff5cf87e7ce333238cccd560a0a0440111290af5f7f97fffce4a022540555a50fffffffffffffffffffffffffff
  | 2, 5 => 0x7aaa807c000fc024a8000000bd0bfdffff7fffeffff7ffffffff7fffaf9fffd7cfe4a4aa400555bd098889ff1554abfdf5d010fffd60af0f1f97d7ccfffb77e1cfffe7cfffffffffffffffffffffffffff000009281403000000000050180ffffffffffffffffffddafffffa
  | 2, 6 => 0xfeeede73332abfffff99aeeed6afaaa96d5414cfffffd010fafe70ffffffc3fff024a4aa540555000fffffffffffffff6eb5407ffbd018888070000a800d1c010800d60ffffffffffffffffffffffffffffffffe43bbb03ffffffffeee42fffffffd7fffcffffffffffffe7f
  | 2, 7 => 0xfffffe73bbbabffffffffeeed6fffffffc3fff03fffffffffff42f50a0806800030004880000001807aaa807c000fc02dbc010800ff09dddfff3fffabfdf5fffffffd6fffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000242400a3028003
  | 2, 8 => 0xaf5f7f97fffcfdb937f5cfd7e7cfaaa9e71110abffffd010eeed60fffffffffffffffffffffffffffffffffc3fff03ff6ebfef7ff00ffffffffffffffffffff5cfffffcfffffe73bbbabffffffffeeed6ffffffff3fffabfffffffffffd6ffffffffffffffffffffffffffff
  | 2, 9 => 0xfffffffffffffffffffffffffffffefdffff7effffffff9efffffeffffffffffffefa6abdca777bdafaaa9240000024a4a80000000009dddfff3fffabfd64bfef7ff94ffeeedfff776fffffff110fffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffaa0a1f95554cfffb75010fffe70fffff6d7ebfce4a4aa540505a5081112380ccd030d040665199005fffffe73bbbaafafbfddae66d6a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 342 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 342 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 342 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 342 then wireAt i else 0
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
  | 6 => 55
  | 7 => 522
  | 8 => 526
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf49955ebf490ecd5f44afb79eeb6986eee06bab4ede0d3dfe30ccb47e28aedc1dc7f2b71d82498bbcbc5b29cb7653b8cb533b2e9ac531780aa148e1ba845c05ea41354cf9efedda39d2d7b759b919ffe929907078e24a9978a5fba52886cddf08678ee7d846cd95a8460c26178a0ba2c756cf26371fd67de71cc08396f989f686f463381681a89a56750c9015c96d4b559db2b6c576a650355714ab5531f7f5c4f8c64e3476ff3e93695bfdd30ddf4362c9b7f112a76842c2223520f1e10fcdd1c653c79198546f118a8e8a015c9ff5914820ea510d1b9b10f4de60a
  | 7, 0 => 0x1ad7126d19f69888193520121931313f19011df917bf34b41788e16a175808f016f2a77c16d9da46166030cc165ad6cc160187df15c9631714a557e013ef030c1384daeb12e1a7ed12ba1890124f981e12344f22120d0f3e11175b0b10e435f110c2f505108a897110820ec2105286ac0facef040e9bbe830e6fa2b50e150fb00d34ea5a0d16d6460cd582ae0c3bfefa0b9cd77b0a35e04f0975d7d209380fd4091783d60827b3a107b3f6a5076ca8b505f64e74056c0a5804f27c6e04bc7839045ad5920414915903ccfee4039d8bc803352f9c02f837d302dd727602d6b5970285c8da025be685025399d9022d59d601c1d4af01c0a2e700ddacaa002bd691
  | 7, 1 => 0x3a67503839b5888339886664393eacb7390150a33762894337230fee36fff84636c2c610362166ce35d2ac59348bc674347ab70e33a2557d335a973e32bdc416327e91ab327d376f30be63353037f1332ffdb8462ff1a14d2f2ce4cc2f266f2c2e44bd4a2db8c1c32cf1b2a32cd3970b2cc663a72c6796e52c3c23272bdcebf62bb7946e2b41ce8e2b03ffa728e7344628a985ec279ef90527531fb926eb0ba526bde4b6268b5817263606932520698c24c9371824b2ba8124a6f9202431991823f4142323daaaca2398168023622185233bb58922d4f8802277646120e552501fbbedd41f5c86281e5ac4f41d8e46ca1d5ce7251d43f2e81cadccc41bcad370
  | 7, 2 => 0x5e5e75555e21f32a5e20bb495da550395d2738d75be9bf4c5bc1c96e5bc0aead5a42c99259b50b98588dd5fc57f23d1557e2c83d57836091577cac46567627c1566cd1dc565a280c55cf124055a56d075560122954b07bb5548979ee5476faa35465cdfe53fe502253f4d42853d69f4a533f520a51b27c0b4ff74e764fee32ef4f794c924d5727714d23f2344cafc42b4c83a5fa4a97ada749dc731d495a959748e36a4a48be4be247227eea471f10cd470492d146eaf56d46e4585b44c5664a449cab7f434ed347428bfec1425cbab8421dfd1941c9edef416c2cd9415977994128b8583fc828593ed3e4373e29e5f33d7fd1de3d79f0be3bf15eaf3ab1c8ab
  | 7, 3 => 0x8159c9f07f9565377f7890767f7740317f34ac6f7f16c98d7ebd748f7e36f1407e1a41d17dd0fff87d6c15fc7d2b15527c99a72f7b4e07a07b3c6fc47ae2c92f7aa4048c7875494f77a16187775bb9297756b3d076497d33758df98c7567283f74bbd4ba746f70fc731dec5972db8a2e72bce2ca71f0a601717cb6c06f61bd9c6e9a90b96d25bd346c85ab036bfb4b7e6ba249ac6b42f1056b34f9f16af397156a40c5b76889e07367bb25f767b8fd81679e92206770f19467690736667c5d7c65cee4de651a5e0d64e7d4c564b2fce3645d12ab63e0daa363a729d1638e1c8562feb19d6200f11861586832610e0eaf610723526101f15c5edfa5765ea90564
  | 7, 4 => 0x9ec525f09e937c8b9e5494c79dede79d9dbfc3e49d94ea5e9d8adec59d1992669cbc98229cb6c4159c8253ef9adddd159a5746929a53094c9a3a2cdd999799a09971b2cb993a630598d1428797b68f5e97ad9c0c96150724960e62e595c5ea9c94a474f194640375946084ed91462c029113a2ba90a7af9c8ff1716e8faa386b8f9cdb348f0439188eec82708eac1c1c8e1bccad8deb1aab8d6196138d581d288d31ab898cafb00e8b13c4d08a6c67b389a81592896d434e88db1f0e884293a588100a5d87ef607b87e64047875bae1686f595918698f62585f34bf984e0a4b384a2a973842f58ea842ce8478350b3548334e44f82bd595881d08b48816145a2
  | 7, 5 => 0xc05b6139c041c7febfd866efbf4c849dbebb03bdbe31eb63bdb64b1ebd7b3ee4bd482c64bd3559e1bd166e26bc62989dbc40f28bbb3418a8badec4f6ba286b0cb9ef2732b99d2edcb98de3f4b966b376b7ae08a2b777c4cfb7599c14b754e947b72ff481b5a4d64fb5a174f8b398956eb2df2d80b1c24a7fb1bad7c1b17be717b0788a3cb03607c1afc83bf0afbc9eafafa095e0af95b2a8ae5030dbabb50135ab8d39dcab658904aae116caaac1d3c5a9430d46a93de178a8984b13a890d603a7dcc229a67bd72ca6572f44a616e4bfa5d3ececa5d11986a5b70c88a4cde5cda378b4b9a355d875a2754b28a1f52c42a17cfcbda11191f4a0d8e4b19fdbda65
  | 7, 6 => 0xdf9f142bdebad3e1dda7b50cdd5f9754dd1950dedc8ee90edc1e7956dbef145fdb8828b0db57c61adb126aabdaeafa2fdad63e3ad9c1f02bd969bdaed8c49050d82c5dfdd74165f4d7244ef1d6cee20ad615db57d6076318d517a3b0d4a41cafd2a0df49d1d9f268d12462ecd0f9b3c2d0100f4bcfb2184ace143b7dcdd53e1bcdd1fc9ccdb430fbcd3d5fe9ccf611f9cbc0b069cb5a5184cb503a95cb1e4658ca9da11ec945605bc8f6e72fc8c84686c8476399c83d4bcac7f61b65c7adb006c74dacedc6bb0aa1c61e73d1c5fb7e5ec56630fac43be9b6c439c78cc387473fc24e5a2fc22a08b0c1e6bbf1c1816788c119fee6c0f75b16c0aad342c07bc497
  | 7, 7 => 0xfb1d43cffaa06856f9ff19d6f9fde3c6f9bce6f2f8aa079bf7aedcd5f76ac41ff6819ca5f64e45d9f55246cef54c801ef4cad83af4c72f4ef4be9d79f494a606f481db33f441931bf4119e02f3e88feef2f19ae5f20a2c41f1ee5b8bf180fe26f12f6228efb97255ef7bc3b0ef3c85c6eefdf988ee587d50ee4b3756ee0f2c2aedf45a5aeda63b9ded489653ebbf6fd7eb7388ebeb3c8130eab87239ea86bbddea43a18ae96eb876e9056eb7e8b96856e7f9ecdfe7c77049e744fa7de692b248e6054f28e603d098e5eb0704e500e72fe489a12de3e840e8e3d9d697e377203de2646d41e243d4c0e2269ec9e0f0d7fce0e9f8b1e02ea024e0277a65e01c9ac7
  | 7, 8 => 0xff17005dfeb05e48fd8d0b63fd0886c5fccb0802fc6ba056fc29c4fafc25c9e5fbb3eaeffb7b65c8
  | 8, 0 => 0x20d53b2f209f67771f233dd11e7a9e281e6c691a1c4f9d401b23c1681aea0a4d1a69146e1a017ca419cec221194af0fa17beeb9217483212165c071915ecdf7b1526407d151fd8b1143b447a13a62290137f559c13741cbf134c04e313172ba711f56dd81133706110fb98ac0f3fa5900f3808bd0f1efb710dd52f760dcb36fc0dc84fe20d4b7f020d3268a60ce9471e0c61d3620c5d09e50c0d30c80bfe0a830a944c7d0a7b81a90a7084620a39349c09d68ccf09b19a35089092cb0833f08107db97c807d6e69c078c2302068a022605dedabf053879fc03b7b6530373a729025d084f02364b0c011ae94c00e490f200e34df100ddf2a300d286c100274461
  | 8, 1 => 0x4127055140c7e70740bb7374404f1c0b404bf199403c12c63ff68f7c3ef803273eb9d19d3e95daab3e110dca3d5b38783d4653de3d421e443c5a87423b860e3b3b833cf43ad1ad2e3a5d6d8d3958a0f3392c4c5d3918c5e238e1339038b5980337933a55378e462f375cae6736b8da2f36a4a3bc3681c0203674907336703f8936650291360b263135758c3a346eef693415ef4931f62cad316d48f4315793512efd20052ee480802e4d59812e1d54c32dc2dfc42dbc729b2d8ab2772d85324f2d616a342ccb26342c15bd4a2b6edaf12a56ef15292cd5a0281f543527e9a6bc27b71d7424ebbc0224582c842406283b23d66c0123c8f7f12337f35b22a83ace
  | 8, 2 => 0x5faa0f485f0070025e76f40d5e6fdd7c5dfdfb1f5d9313835d2251fb5c09abb45c0969285bc117205b8e454f5b75e7395b104e755abc8ed05ab837c45a85d80d59e10fc758d9d417586cdc5d5843cc1457071c3855eec6f455ca6f1f54e7127f54c4023053064a7252f4ce4052d9dbb352c74340520cb61850a5f51e4fd860234fd5168d4f47666b4f402cf04f23b3f54d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934bc1e32f4b8bd0864a46c8134999d4f84982a83a4732c7a146710d20462e36a1460f732745f21165455186bb454ab35b451c491b4518904744fac76444bce07c43007ac4429c681a426ce2424223348341a5e610416b83fa
  | 8, 3 => 0x76f5200b76ce8273769239d8762e800a7610422375ae762f758352767506df3b748f851c744b2fc67433b9e7742490e173f5bfea73d8428573ce2ab6724be98d723112c271df6540716e180b709f29e06ffad12e6fefbffa6fe334a96fdeeb236f18262b6ddf9bf86db13d6a6ce1db266caaddd26bdfc9916bc50eb06ba28d866b6945db6aad1ab5696c7d4d692341af68fd01ac687be4eb67fd978d679d2e7c66849277661c891c65a9e554658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced64551b2863e0daa3632cf89862f571bb62e4a82462c0d36d629d57ab6256236e61acaf4061aab76f615fcb71611f4c9560e2837260800df65fe8db15
  | 8, 4 => 0x95f6170295cf9faa95beaa3695a5e4029575775e9510fdda94964da39430861d93ed392e92e0a5cc92b76c1d90bdf752904481bd8f07ff298e6174548dbb17a38c564a1f8bd5dd3d8abc432d8a31c075891d8b738916220787d44ae6878bfb77873abcfc86ca8c49863e8dca85618e778552cf178533b156852a6cca85096e75848e733984833e2e847d64f584515c62838f117382d244e08245fc6c81a96b4a8166b81280f867437fd0a08c7eb1fcf27e66cd0b7e439ce07df89e587dbe67387c5139427c35fc257b4f81ea7b42f7367b34b1e67b0410d47a7d51517a73dcc57a5260d579925e63796de2c7789c2ad6781bbe8877e702e1775fe21d77039448
  | 8, 5 => 0xbb73ec4ebaf6b536ba7e2584b94a71c2b91526ddb8c5c946b7f3667ab6e81122b68da774b359fd8cb2eae545b288bb04b1c03c6db0ba412eafe6373aafb0ccd5aedf1bd4aec60e88ae42d19aadeac070ade478c5adba9d43adb40031ad2b887fac0707d9abb93d63ab2c30bbaa57ed2ba9dcb0daa87d0737a85be6eea8249728a7b6a8d1a7b45779a7451c10a6c36e48a5131d6fa2dc573ea1817081a1227608a0580e3a9fdffdca9fb759849f796eda9f665d639e6b37349e57715f9db428559d99e6009d7dd3be9d5b548d9d4346a79b53d3019af4a6149a6fb15599e605dd99d191d899a889eb9980045f980b9786971576b396d0746a969dce7696598bf0
  | 8, 6 => 0xda3bba91d9ce1a0cd980a4dad9572f2ed92f797bd909a4cbd8a178c2d8a058a1d76b586dd744e4e4d6d9413cd56e1b5dd56a2110d303e22ad2ef3c3dd2cc32a8d0cad57cd0a58c92d0a04b2cd037d80ccfe18f39cfa4cb5dcf539ec1cf3c511cce8acdcdce88a557cd94c6eecd087d4bccf7257bccaea0ebcbf8a2e1cb4cccc0cad798a1caa8a944c9eba3e0c8d4d1d4c88e04d1c8281008c7b2b977c6ff1725c6a0e381c665ab70c5af4d4cc5abd254c4fea445c31a71ffc319c056c2838668c24a4dcbc05ae385c01f313fbf932072bf203be4bf043721bee9bc69be9151c1be46a967bd29a123bceb6dddbca839f7bc493651bc1bf5eebbec2fc5bbe65413
  | 8, 7 => 0xf7e6f7f4f6ba45b7f65a6128f6288c93f589f083f54c801ef50052a3f4ea3e47f4d53b27f3b5d1abf3481209f2d80fa1f2d2750bf27bd459f2355aabf1714c2bf11ca230f110d2ecf0cb414af0ca0198f08bbb4af023cf4bef602a22ef56e089ef463ff4ed4cb68ced407379ecdca221eb9a0147eada512aea6b2033ea205b2ae9c11186e9b49d18e98d012ee955a311e90c618ae8a0331ee7ab06f8e7a23e5ee7484ecae682d354e646e807e642a797e60659a2e5b9d19ce5b3348ae4fa4eb6e42de242e2699555e1daa23be1b418c1e04b7191e02ff8c6dfdc66f4df333469def13f23ded08536ddcd5c28dd4e61d9dcdb46dbdb9cc1d4db22e5a3da67937e
  | 8, 8 => 0xff4ee851ff42f187fdf36a02fdcbb131fdae81a5fc481500fbb7c077fb8c9ad2fb7f6cb6fb741cc7fb443382fa8ae9a3fa15893bf9305a69
  | 9, 0 => 0xfbb07c3ff98822def1b3c92fcd087d4bb2f317faac905a35aa1797799222e77085e9baae6992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe83f2081f1343d60ba2eaf1240227957f711f2fca40ebf39420c51f0e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x19280100801884348040000000004002549420100000000018010840080400001802060000000000000000000273115450c06108c1806030831100301eaa1080180c201a400c06000d210602004210020386a1080180c3194434c05928420060315421003018e10240180c2180424c079080a006021642100301000008008025508400c040000210209084000e3016ea1080180f1115450c06108000c60200000c4102
  | 1 => 0x1806a10080118028804000302440200000d4103003006490080115300804000b01c402004340a2010021a0310080100038804006098040200324c820100004091008000003840c00c020a402002540e201001b00a9008000e048804008aa2840200310d420100032091008000042040c000028020600058c920100014071008010d008804000301c402000000000100000090818001645480400c022a4020031012201
  | 2 => 0x22a09100801080088040060024402000001610300328649008010d30080400c00aa4020000100103002106210080188454804000d200402003240e2010022a0710080195420804000001420600068c0201000320710080016048804006001c40200460c920100200091008001643480400c622a40200600d52010012a0910080109420804002c81c4020000002103001b02a9008010d40080400649804020002812201
  | 3 => 0xc0510080180434804008c00440200360022010012a0110080016310804004c82440200460c02010030864900800020288040086a18402004341220100188801008000201880400c420240200254c42010031a0b10080016420804006201440200354d4201001024010080095420804006c00c402004201220100202801008010d03880400c018a40200365082010021003100800c400880400648244020046081201
  | 4 => 0x21a841008018445480400c221a402003000a2010018807100800c0018804006480440200601092010022a0110080108038804000b20040200324c42010002c4a90080115310804000b01440200255002010002c0310080019250804008c10240600310c020100192841008019443480400800144020043108201003108290080100018804004a81440200455082010012a0310080016008804000a82840200420c0201
  | 5 => 0x8a880800001044040000190202000011410100000030808000042440400000aa202000010d10100000620808000005840400000242020000015101000004088080000420404000020020200000c010100000428808000003840400001022060000002101000006a08080000028404008aa0040200058c02010021a62100800c9028804000101c40200324062010022a051008001a420804004a9804020045406201
  | 6 => 0x400808000005040400001aa2020000014103000004a88080000404404000012820200000c1101000008288080000324404000021820200000c5101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5100f05000e000005040500050d07070c000b0a090008000706050403020100
  | 6, 1 => 0x516150000141310100000050007101205050700050511
  | 7, 0 => 0x517261d1725242317172221201f17171e1d1d1b05181b1c1b191a0719181717
  | 7, 1 => 0x361835243429051d051b333231302a072f1d1718172e1a2a2d2c2b2a291d2827
  | 7, 2 => 0x172a243d323c17181d3b3a1b07191a1d243917173818321700371a1d17051d18
  | 7, 3 => 0x1d174b1b4a181717491d481d4746244517442e4342171d072417411840173f3e
  | 7, 4 => 0x1b1d18325310522a51181d1b501a1a4f172a4e4d17172a4c230532171717181a
  | 7, 5 => 0x171c001817185c5b1717172a055a1d591d051d581b5717183c561755541b1717
  | 7, 6 => 0x181b171b3f605f441d171007241b1d1d175e44172a2400051b1d1a5d1d24105c
  | 7, 7 => 0x516968671b1b2d24176665196451172f291a631d3c6218213c1824003c611718
  | 7, 8 => 0x1b1b17175824173c1d6d0517171d181a586c6b2e1d181b183c1d58076a071018
  | 7, 9 => 0x1717775118291d76751b7418581d171d7372191d712a1b1707706f6e5c205117
  | 7, 10 => 0x1a81801c7f19101d18171d1d1b7e4c177d1a7c183f175c7b32187a7918331b78
  | 7, 11 => 0x8a89883b2417171d581b878618851d1d8417171d444017830518193d82341744
  | 7, 12 => 0x1d174e17171d1792059117491a05901e071a23108f8e4b1a18238d171a8c8b1d
  | 7, 13 => 0x17175c2b1d1d173297181717580575181d1a1b189695795860942c9343055118
  | 7, 14 => 0x1a322a5d1d9f1b32173c109e9d9c9b0718567e1d179a5c1a1d9998184523185c
  | 7, 15 => 0x1d2324171da6a5172459181ba4681a235b8c17104f07a33ca21da11824181da0
  | 7, 16 => 0x1ba9a88a00a7191a2424
  | 8, 0 => 0xb0b21db1b0af1b231bae5844241d1b1b241b1d5124172417ad1b232417acabaa
  | 8, 1 => 0xb65118b71d5c2417b5b0aeaaaeb224b61b2ab5b4b15c58b31b1b181b1d171b1b
  | 8, 2 => 0x5cb617b0ae1918181bac44181bacb21b582a1b18b2b517b21b17b8b11b181b24
  | 8, 3 => 0x1b17baae1b1d2417b724b2241baa1bb71b192418b2b7acb6b91b1744171824b5
  | 8, 4 => 0x2aaab7ac181851aebeacafb0b217ac1b1bbdb41d24aabc1b2417241d1d3c1bbb
  | 8, 5 => 0xacb5bb1b18171bbbb11bb2b7b6ae2a1b5818ac321b171b19b217bf18b5b117bf
  | 8, 6 => 0xc1c018b218172424be18181daa1818b6241b241db25c17b7aa17bb18321717aa
  | 8, 7 => 0x23c51b17aab61718171bc4b71bb117b1bb1b441b171b2424b1c31daab1acc2ae
  | 8, 8 => 0xacb01717b0b1aa181932231bbbb917c7441bb61732b41b24b7b0b55cb6b218c6
  | 8, 9 => 0x181b181b181d58b01b1b511bb6b1171b17b6acb6c4b7511bab17c018171db224
  | 8, 10 => 0xb132b5ac24c2b2aab5ae1b58242424175cb5aebb17aa1823b024acb6bb17b0b7
  | 8, 11 => 0x18bdaebb1817c9b6b018c91b17b6aa1d1d171bc5b1b2b217bbb3c8b0ae5c1d1d
  | 8, 12 => 0x1bc7b117b5b21b19ab232ab61bac1717bccaae1b1724b7b5cbaaaeb1241918ca
  | 8, 13 => 0xc517aab7b5c717aab9c3ac23b0c2b61bcbae24b11d24acb02a181bbb19241b1d
  | 8, 14 => 0xac1818b3182ab8ab441bc6b1c1aaaabfb032bb18171818ba17b5171baeb551b5
  | 8, 15 => 0xb5181858ae1b1bae171bbbb81db11bb01b17241bac441db5b6321bb0af1b1718
  | 8, 16 => 0x1b18b7bb51bbaeb5b6181d1b1b18
  | 9, 0 => 0x241b241b1b241b242424242424241b1b2424242424
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 89 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 89 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 773 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 773 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 561 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 561 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340277154419965196783506324659887931392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109482__k11_aux

theorem PEqualNP.Outside.V_meta_109482__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154419965196783506324659887931392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154419965196783506324659887931392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109482__k11_aux.upper, PEqualNP.Outside.V_meta_109482__k11_aux.lower⟩
