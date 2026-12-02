import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126458__k11_aux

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

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00ff0fff00ff0fff00ff0fff00ff0fff0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xfff0ffffff0fff00fff0ffffff0fff00fff0ffffff0fff00fff0ffffff0fff0
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x330333003303330033033300330333003303330033033300330333003303330
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcfffcfff33303330cfffcfff33303330cfffcfff33303330cfffcfff33303330
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0fff0ff0fff00fff0fff0ff0fff00fff0fff0ff0fff00fff0fff0ff0fff0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcfffcfff03303330cfffcfff03303330cfffcfff03303330cfffcfff03303330
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcfffcfff8bbabbbacfffcfff8bbabbbacfffcfff8bbabbbacfffcfff8bbabbba
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (28, 12), (16, 20), (16, 24), (28, 20), (28, 24)]
def r1sG : List Nat := [0, 0, 28, 16, 16, 28, 28]
def r2sG : List Nat := [4, 8, 12, 20, 24, 20, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [30907054687236]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab2e7a40721b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2200000110011000000888c444000202020200110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x509ca4e166883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x326407f321b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x28560fe16a9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_28 == dom_28) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (0, 32), (44, 12), (44, 36), (44, 40)]
def r1sG : List Nat := [0, 0, 0, 44, 44, 44]
def r2sG : List Nat := [4, 8, 32, 12, 36, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48568228643844]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a41135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880000008804444000000020200000202001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb4e43
  | 4, 0, 0 => 0x2d3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | 4 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38e07
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab4655
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_28

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (0, 32), (2, 34), (6, 4), (6, 38), (10, 8), (10, 42), (14, 12), (44, 12), (14, 46), (44, 36), (44, 40), (44, 46)]
def r1sG : List Nat := [0, 0, 0, 2, 6, 6, 10, 10, 14, 44, 14, 44, 44, 44]
def r2sG : List Nat := [4, 8, 32, 34, 4, 38, 8, 42, 12, 12, 46, 36, 40, 46]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [15453527475204]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 7
  | 4 => 53
  | 5 => 96
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe60689a8b38e82dea262d9ec70fa2ab64b40ed7b06272fb303b3f05b
  | 4, 0 => 0xef7f6283ec9d8a3dc4028729b410f342a08f882099dc3d02955f59d78be6517b89fc8cde86e77fd0814fb04c7fb0b3607cf95d157b8083657985163770ae720f6f7198c06c2137ae6ac86b28677ad7ae652d22b7528307634fc9408f4f9039204ac4eede4abdeb404365e63541d3be9940f87f3c3adc27643ac0d3f0371afb2f3713f7913677dc1a34c2f14e3461345b340378f133be15462d77141a2cce97db261893f3242e30be21b3188e1f57d8511ddc85d81c52a9351733f8e3120df76a0d9b20cf08a8b58607fec75b014e7e2700477dec
  | 5, 0 => 0x80b394d57cef554279fecf15757a2e4074064b2272c78a15700dc3416e56380c6c8d962168e2efd268a9d461666241e4662cfb1261d03a9161c522d960e429f95ce43ce65800682f5388206b52f402aa528307635281203051728feb513395144be646484af808c64a21cfc94615bdcd43c997ca41a604e43ed72c813d79586a3a438203371afb2f3713f7913677dc1a352869cb33bb930628ed383828346dc22669d756265277da23b66ea52251dd66223dc729216495ad1f950f771f089df51eb48afc1d3c6f531b09f0ca18cff49b15e03c0d12a8842b1045286e0ddf2e570c2942790985de2c08a8b586087d07390808b4d603b1bcf702d28e4a01b29990
  | 5, 1 => 0xffaf160ff0787fbcf007c948edafbf67ec9d8a3de71ebf28e5bb65f4da1dd4ffd588cbe8c8ce324ec42b66f7c1821dfac142a8a6bd7dee72bd0342d0b92e31d3af86fed2add82a4bac5b00f5ac0bf34ca8203bae9f9010259d0f5e1e9d02cda69cbec01e935719a092691a7990d638df8fba1a448fa0640d86717dc4823c8584
  | 6, 0 => 0xf007c948d9456f18c59b7b69c44c091aadd82a4b72c78a1561d03a91528307633ed72c813743dafd3677dc1a12a8842b0fd73424
  | 7, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8a8a00008a8b115400011156aaa8000000050000000500022200000222141400001414222200002222005500005500
  | 0, 1 => 0x22220000222214140000141402a8000002ac44500004445a00a0000a00b54000001540282800000282855000000550
  | 0, 2 => 0xa0a0000000a14140000155540000000282854540000545400000000aaab540000001402aaa80002828505000000000
  | 0, 3 => 0x888000008881414000015542aa800002aa8544400005444000a0000000b115400011112aaa80002a80554400000000
  | 0, 4 => 0xa0800000a081400000015402aaa800002828505000000000202000002035400000000002aa800002aac54500004444
  | 0, 5 => 0xaaa80000aaa941540001415402800000028001100000011a0aa0000a0a155540001111002a80002aaad00000000000
  | 0, 6 => 0xaa880000aa8954000001555402a80000000440000004444aaaa0000aaa1541400015402aaa80002aa2000000000505
  | 0, 7 => 0xaaaa0000a001541400015416a2a00000000545400004444000000002222140000001402aa800002828540000005400
  | 0, 8 => 0xab41400001010028280002aaad55500000055aaaa0000a8a9111000015556aa800000000505000005000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x50830c28b0262848130a0441850e18c284066080803
  | 4, 0, 0 => 0xa08f8d4147809340a74e0140a1009b40a28a0740a2810c40a2811a432601014143c71340a5c08d41458095428046934140471340a481014224008d40a3c70d4
  | 4, 0, 1 => 0x140809341408f9340a7540140a7420f4328810f40a7538140a281034049809344a280a440a283a340a742014328810140a0808d40a740a140a7421f40a2900e4
  | 4, 0, 2 => 0x661420140a0472c40a1c08d40ac808e4041809343288a014626010140abd381414400b04023869340abc20140ab80ad4040561340a2958145414106432080a94
  | 4, 0, 3 => 0x1409a1340a0470d43a1009340a0930140a28f014
  | 5, 0, 0 => 0xa0808d26ac42b704054005141c0a057228101532145011ca4428a0405428a70080a85041808d50a881011aa15b82024d400a02389a05140940150abdb8202a14502083d42b614080a8504046b55
  | 5, 0, 1 => 0xa28a0402a0029d0805001944080a000a0808d40adc1011aa14514028d429d1404728a4408093500145014684428a043d428a28046a8514f410150a29e0202a9428a0405428a0405da85140473a5
  | 5, 0, 2 => 0x221451402a15b824e05488a04400a85140a00150028101268145021e39428a440472b7140809350a7451002a1570202354005043c6a0a040499550a501011aafc28a0405428a040472857c281015
  | 5, 0, 3 => 0x14a011a828104024d488514100a85140880f5140a10126a14e8a0405429d1408fa910adc10150a28a3d02a1450202e942c114080a8a04046935002810f268145022005428a0404da85041008d5
  | 5, 0, 4 => 0xa281018aa14502024d42af14080a851450801554141011aa44502024d620504046a85140830150028a012690c28a04054c8544080a8514080b556c2810126a145011c35429d14087a8514080ac5
  | 5, 0, 5 => 0x3a2810126a14502031d428a04100a8514080a15001408e1a8145028405428a38080a853a282015661450202a4428a0239550a04049a85140879350a2814602a15b822005429d14500a8514080955
  | 6, 0, 0 => 0x51408201500145021e80028a040502b714080a85140809350a7450202a145022005400a04049a05140808e5541450202a002820235088514080a800a28a014
  | 7, 0, 0 => 0xa281014
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x17fc5ffe803f00e803f3017e05c0
  | 0, 1 => 0xe81c0cf00fc5fffc3ffc0eb3c0f0
  | 0, 2 => 0xe8c3fff14c3ff817ffac0fcc3a00
  | 0, 3 => 0x17c3ff0ffc3ff8003c5f8ff03a00
  | 0, 4 => 0xfcc3fc0eb3c000001fa0003fc5f8
  | 0, 5 => 0xffe3f3f00c0007fcc3ff817ffa00
  | 0, 6 => 0xffe3fff00005f8ffc3fc0ffe00cf
  | 0, 7 => 0xfc03fcfe803ff8001c0c0fcc3fc0
  | 0, 8 => 0xfff3017ffa3fffe05ffe803f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd3bacbdf2b27006d4ef3192a0b6e
  | 0, 1 => 0x6d5d0ce20f64ac9c337c2b1898f3
  | 0, 2 => 0xb0c6f730c46fb90d4f4c2fef6c20
  | 0, 3 => 0x9282f73ffce7a80032cacffbb4a8
  | 0, 4 => 0x9c82742f3b908c411b48063ff4ac
  | 0, 5 => 0xffeef3d20c4815bcf7cac2dfe400
  | 0, 6 => 0xdfab7d320b2480ffff7ceffb8042
  | 0, 7 => 0xfeb37ceb2a2ca80d4d0c2fec6780
  | 0, 8 => 0x46c204f7fcbdfef67fbf282f20
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 72 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 72 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 72 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 72 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 33
  | 5 => 45
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf86c73ffd9456f18d88bcf21c59b7b69c2e1b495baa4ce4cb4ae54ddb068b3cd9cbec01e9582a09d945d888482d26c5480b394d579d068bc7791e3926cd4d005662cfb126297d68953c5d3ff4abd15324a21cfc9453352f0443bac913d3981143a13cb052975646f2939bca81f2db7d51d9575d11b09f0ca0fd734240da9e7850d1d6d50
  | 5, 0 => 0xdd72ead4d9bb4256d96802f2d9456f18d7f5fcc9d08a9c1fcc5d2063cb48830fc70f3051c59b7b69c44c091ac2e1b495ba375f73b5913e77817f93b878b285c77496914d6b84e8056a5a76ce676fc7ae5720b1b74f74639e4e4f4b854aedceac471eeb6d4278ca713743dafd3369385531af75a2319172af3007bb7c2b13c02427b2434b27aea38f2664a505238127d31e3a8b851b93d6601616e8550fd734240e87c1d50cc8905f0a72a17e089b14a30473182e
  | 6, 0 => 0xdd72ead4ba375f731b93d660
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa100210061000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3fd9fb01166a84
  | 4, 1 => 0x3
  | 5, 0 => 0x830d3c404000000
  | 5, 1 => 0x400000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 53 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 53 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 96 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 8 := S_46.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (0, 32), (28, 12), (44, 12), (16, 20), (16, 24), (16, 48), (28, 20), (28, 24), (44, 36), (44, 40), (60, 52), (60, 56)]
def r1sG : List Nat := [0, 0, 0, 28, 44, 16, 16, 16, 28, 28, 44, 44, 60, 60]
def r2sG : List Nat := [4, 8, 32, 12, 12, 20, 24, 48, 20, 24, 36, 40, 52, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [66229402600452]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 4
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdcd60f907b30a6025a59c77a30ad4558
  | 5, 0 => 0x69d022d719c518d4037515a8020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88880000888800004040404040404062220022222200220110011001100118888888800000004444040444440406200220022002201010101010101010
  | 0, 1 => 0x2220222022202221000100010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x37984376443504432104
  | 5, 0, 0 => 0x379105037044371085371045
  | 6, 0, 0 => 0x37104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcfa00e7cfbc0e7f0433effc63f18
  | 0, 1 => 0xfc63f18
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf82ac6df955a5f213be6a969539
  | 0, 1 => 0xfdec018
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 8
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe43e19d6c2d09e828890cd1981696dda729331ec34bcc2c12ed95f612e5b6ebd
  | 5, 0 => 0xd0aeebb5cd6dd2338a6aa157872987d5789b6152729331ec67c4e5854a69f4f64211f51b27253feb1edfd11c1b9eb79a1b2067e0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20001080e100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 15 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8684
  | 5, 0 => 0x2ebafea
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (0, 32), (2, 34), (6, 4), (6, 38), (10, 8), (10, 42), (14, 12), (28, 12), (44, 12), (14, 46), (16, 20), (16, 24), (16, 48), (18, 50), (22, 20), (28, 20), (22, 54), (26, 24), (28, 24), (26, 58), (30, 62), (44, 36), (44, 40), (44, 46), (60, 52), (60, 56), (60, 62)]
def r1sG : List Nat := [0, 0, 0, 2, 6, 6, 10, 10, 14, 28, 44, 14, 16, 16, 16, 18, 22, 28, 22, 26, 28, 26, 30, 44, 44, 44, 60, 60, 60]
def r2sG : List Nat := [4, 8, 32, 34, 4, 38, 8, 42, 12, 12, 12, 46, 20, 24, 48, 50, 20, 20, 54, 24, 24, 58, 62, 36, 40, 46, 52, 56, 62]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [17850389627936]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 5
  | 4 => 101
  | 5 => 566
  | 6 => 666
  | 7 => 142
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb5bc5a258f0ad15c429ac2c633e7248413dc39d0
  | 4, 0 => 0x8b82576285f96e298457116184263410814d4f8b80e3c7f180a187257b49ed2d7798c52173c3c16b67199b0b64d0ce99628fde5e5e6e53f55d85c0ad5cb2401b5bec6a5a5a5da38e5a323f2857da842c508d838e504871564e64c2484c88103648f0c7b947bcf06b462d35d9451e9d78429e6ac14267ef3742295cd23a1869e4395a41b43451bdd433e94a08318b8dcf30f6d07a2e2973492c98e3b62854eac3235249f3222ca038222bda6f1ddfada51c5108fd1b77d4091b248c521a5a3e2c184d5176159fd16f150ea41013613bf813324a0b0f4408480ee64c100a64e6d207e1d0ef07858d8b0621f2a205e75aed05e5cdd10396cb2801db8187011e0e97
  | 4, 1 => 0xfc37bf9ef6ba3feef3bf97a0f2b46d2cee8741f6edcecc7be9e4b15ee7a681f0dc0193bbdbfcfa66d88e4a4bd01724fbcf1ce016cdcfdc31c6563e0abd955242bc1e7115b9418098b2dcce6db1dcc182b1a1022ab19fa6b6b0486898b0374e95adc6b0ceaa4a437ca7f3a288a26f5bb3a05c2e179fc959729f2e7c24967288a2966d21af92d2bdb48f5c2e3f8ec3f77a8c8dc52b
  | 5, 0 => 0x12d4b9c712d097c81292a9c6128737aa10ef986a10c130de107d3e9610316c080fff655f0fea97520f8522a00ee529780ea90d690e97dbd80e4ab7b10e3e10800e369c480dc5d88d0d8f5d030d4c1a030cd463020c19a21009e6389b09a575be08e77524089b719d086159ac0827b6a707b7c315078585b5076cdada075eefc50747dc37070b79ad0709f7e506fc795706f5716b06c8e68806b9e31a06827c94066bceff05e75aed05c703c105a867510569441604da373c04c37a3104b483a60437541e040b839f03c066ad0399f50a034b11e303236be002c8f4b402c09970024610cb01c9229c01bb95a30191ae250115c7fb010486e2001424b80011b60c
  | 5, 1 => 0x24ac387623909f9d238854ae230402e522df8b4f22935853223acb4a223abb1b21c6bd3921af194f218d3a752152344020d9c1232088674620829ca42081885d1fddec2d1fd159a61f6207c41f5921741f20cf2a1ed1d37a1e16916d1dc6f98c1da118fb1cdbf9281cacd1a81c7884561c74888f1c2f93a71c1978a81c04b7f21b9018f71b0ee6fb1af0a08a1abcf3451a1fc27319e1593919a92bcd198ca3d0191c46a91897e320187f3a1f187b2c68186467fe18626dc3183108031830a2ad182dec7417e219a217c3331a1749fc451707b1ef16b1d257168d3dad163ff82415ec191615a61f3815a4ccf5155f7c5e152a0c3c146d6d0f1451779612d804ca
  | 5, 2 => 0x37e61cce3783947b36d7b53d35d864c935bc508835a31d6b35665f2c35390dfe34e58cba34890b3b3482ef04347d2fad344ecd3c33eb8ea733da9af633bb9e05337395d632fafaa632e55dd9327a2b83324acf953227983e3208253e31a838b1317be87b3129c17230a3a29430946728308411d6300c2d26300a76462f8ec6ac2f8614042f611cdf2f2bc37d2e83bf8a2e03b2372def20362dda7dcd2dcdc4612db519c22db2fb152cc13f982c9a3c1e2c99d4362c98e3b62c74ee842c38a98f2c0fda232bd0ea142a71ef762a447b762a419647299827142996d7ff29536a1629098ebe28da811028b36d822804324626c4a62126ab548225f04628258fc3ac
  | 5, 3 => 0x4d5253444c71b6e84c668bba4bbe19634b8dd6a04b80ed074b60cb424b26dae94a7652d64a3242634a26181049a44cf4492512cb488b73c24830bc474826c9d1481b7f7947cfc98847ceeb7247c60fd347c5ff894719ce5f46a675774646e09945f81c0845b9611044ff65c644fe905e447a8ca044451b0043b81310439cd6e1438273e843812f19428a1341419424574190152e414dd4cd40d6a49040cb5623409d5246407f00f14078f742406d5dc440165b253f538e5d3f442d0c3de950193dde89dd3dbc44bb3d748c563d635b203d32c79b3cd1cc4f3c2d4f413b724ae83b1e55793aefe3713ac2704f3aba723f393fb6363901eef03862f70e37e94a71
  | 5, 4 => 0x6450d10863fbb8b7639fca05632dd88762ded11d621dd9c6620075d56174e2b0615a478c5eaf64b65e5b398a5de656df5dafdb555d47e7ed5d377bba5bf9c36c5bec6a5a5b901f205b8b4e0f5b4abc0359954ade594f946e58cb5468589fdcc15880fb4157f8252557cb001857c8877b579436475791127a56e0d49e5694b751560b5302560a4db6557371f9553f0ec5551f06f054be54e65479148b543b529f541ebe2353f2aceb53ed500a534b718d52d9414b52c340b752ba1dba51ed1bbc516cae2c51354b0e50d2315250b93eaa508dca325084f2494f7963a04f50e4e34f4a477d4f2191e44f131d534f0d105f4f089f144e7c17024e4ed80b4dbae1ac
  | 5, 5 => 0x82ad121e80974b0d809457288086030c7f76197e7f32840a7efdbadd7ee090547e84c76f7e8093fa7e7c88e17e13f4907dd60ab87dd43d437d71158c7d40dcfb7ca449487b32d708797168217948a7c0794721b378c6800078bed60078822e9377f5b0b877a8317f7787d61e76870eb576683b4575dc6e1875cf231b7452e1d47362cb8d7308e1c470eb5dcb70bfc97c6fb132eb6f3fb6976f320b646f1969376d7bb1fb6d0c54356cb6e1c46c42ccde6c3885df6bf157946beeb3e96ba29b2c69f98d8d699fa60868d638dc6896517b682eddd46822f89367d410be67c0d37f6755b25a6752a704674f152765be450665705ae7656f869f655e61a764aa8fe2
  | 5, 6 => 0xa26f5bb3a26acd79a23bfc06a09de1b99ff90bfd9fdc910b9e9103959e5380bc9d7eaae29cfd42079cd2ad519c86941d9c1c3b479bef9d5a9bd098f49b6985b69af22adc9ae575629aaa4f81998cf8b0994baee49932765c9910bf519908602397bafb65978c30f197523d5d9683de1b967288a2959ebdc295506a5c947f8c809379862a92a6fff492867e17926b9a2591e46e5291aa81ef91a6552b917dabd69159774a90e4dca790b6fa2f902e59c48d0479e58cbefc8d8c9996418ab128c38a033f1589b33fa98989b6de8952bb0b8942da36893070f5880ac76a87f3d5dc8745dee18655d15285e4f3ba85e03367855990fe84ddece9849a881382cd9e13
  | 5, 7 => 0xccc46b0ecc9cd460cb07161dc8ecdf31c7969c4fc6d3f461c4dd5cc7c47a643cc4127a15c25da029c0c8920fc0836a1ac0514842bfb02682bfa49741beb5123cbe92c64ebe199b10bc592d7abb0f2a00b987dbf7b96754afb8fd4036b8bc4d4bb7f76651b710467bb6fdb708b6f8d392b339d31db324c120b295f5bbb280bf39b2685e9cb23c953eb20bbfceb1846120b17e71f1b0c78383b081152cb0633d57ae95e546ae860aaead9fe449ad6df8d2ad5a2dd9ac15e453ac153731abcc9aaca9be2957a883672ea840dcf8a80a1e3ca73d000ca71a4ed7a70408d1a63e43cea63896fca62b7062a6170b2fa5ba3e69a59172ada4de6c7da439f834a383fd0b
  | 5, 8 => 0xff2125dbfe1ae800fcac1998f9d747b3f7f29d75f75634a0f5517b2bf508fc07f4e958e6f4e277adf4a7c461f37c588ff30f34f4f2cf5aacf1acfe9df150b300f070fd1ff019ef06ed540e04ec922c06ea7a8056e9a48975e9a095fde9282e30e908b6eae7373afde54ba25fe32a5269df68fb9bdef0613bdda16ee1dd5d5476dc8abdaeda7bae33d9c32af6d9642a69d94cb49bd8fc3080d8a3eb93d6dd18c4d6abeee0d61abdaed5f5d7fcd56f174bd43bcc69d431f321d3ddc55cd3b6ccb4d389ee0cd2d3e5f5d2c76d1ccf1529bccd9660abcd25a4e8
  | 6, 0 => 0xe4585760e28f44b0de7bff10dd5380c0dd241fa0d564cc40d0f63510cca2c840cb950230c5a89a90c1494a60befcb440bafa0820b4da78a0b1adfe60af97f630addb3f80a0a8c3609b254dc09a3d86f0974acb709699bff08e8b72608817c320874c248077a356d07715fa306c5d20906974ad306134596060639ea05d5ec2705aac3c1058efa8b0515674004ef2b30048bae970419fed803c31268038a64da0378f8520358af7a034a32f1032bc01a03242bbc02fccd9e02dd47d102b0f064028ce581025eac0a0246e2820238f43f018ba9ef011bf3530105f5c000ffe30600ed86a100d1855000c4ae2f00a82d8e0071b204006ae3ed005dde9e0005717c
  | 6, 1 => 0x1ad0845c1aa0eae51a7de86119da5f8c19b32e90199451cb1969a88d191164481903200418cca47a18b0635f184c74ac184bbfa11734337916d91d1416c101f2166ed794166aa9af165971f515fa534e15dd45f515d6008215cf5c7615b8d5131539161d1515e62a14d541c114963494145be1ad144339ca14183b9f1415655113da2e33137d07531366506413575ceb1352fa22134f62a51333811212ed6d5512ddc6bb12b1e05112ac373a1295a8a61293b1b7127e45291249a94711ea207e11c935f611bac9bd117c48a31160b69910faba971098b767107fb791102fa63b0ffd05e50f8ab47b0f39b0e90f2929640ecc2db60eb204da0e60316b0e5a9e0e
  | 6, 2 => 0x2d2c239e2ca4a10f2c00a5b42be1d86e2ba8cae02b905a8d2b87afb62b59fed82b3059c62afccf2d2a8790be2a6260aa2a43b9942a4196472a00716729d086a628ede2bf28e66500282a413b2794877727591264266e72fd266bae4c26159aec25cadfd625a0f1482560abfe252bc5f3247c84e423fdf87c23ec264122df8b4f22dd9ca4226ff65b22446575223e40fb22129e4b2200683421bc965821873cf62170fdeb216e006421218dda20fbcf4c20f8cee720e02fa82051a90c1f407ab71ea810391e58c8321e3d51e71dd9dabb1d8bfcc61d8a51711d6e381a1ce4d0a11c9ff4ef1c9d9d391be557501bcd7ad21b9eae631b86b2901b6508371afefe35
  | 6, 3 => 0x4138b2f94121e2c040d7907b40069a413ff85f943ff68a023fe160cd3f960cb93f37b32f3eb9adfb3de950193d9b4ec83d3e59b33d32c79b3cd1cc4f3cc9b00f3c6a96e13c5e25813bf4526c3b3baf3e3b2fb92e3b1e3b563b0bd35b3acae8d13aba723f39885f94396379e239563bca389bb6113889af2e385efee13854817938306fc93822ba4f375dead53701285136faf50636b59939365e114e35e61fde35e22228353a1ca534e58cba34cf7d3e33aa02b9334f2ebc32fafaa632f8cbbf32d04c7a32c0fd3932870dc2326001ed31f7e48831d2fed63197a60e3148564b30d40666309c0ce32f1584722edcc07e2e1cbb2c2def36912dcdc4612d687935
  | 6, 4 => 0x53a1a12e52546c605243743d51f7c9e351c49c0c514bd803510ade2f5084eb3b506e2d685058b290500ff9b34f488bff4f1cb44d4ec8aaed4e7e7c934e60acb84e273e574dfd3f054dab20c84d9ce61b4d435f144d024cad4cd359394bd7ceac4bbbc4f44bb8e7d34b84e9a94aea5b724aaf11574a776c2d4a539e9e4a3f905949d3b2d549a32b524939d9cb48b25dcc482203a64821430a47febe8c47981d294719ce5f46a8490f45c740d645b0042445a35f01459c72bb455ffdba45421475453e67de44d9119d445a1fc044509e4a44483d9544436e164427a84843c5721043934ea74385c2b3431c11f542e06bc24228a80341d4ccb341c66533415d90b3
  | 6, 5 => 0x6840749e67f0e6e0678872206787a0be67363b0266249935645b28876416b76a62c5624062a401bd628de5766220d1f662164f6d61e48eaa61ab219d6199f66e5fa97db85f73022e5f3ed9a15efef69c5e934d325e2f039d5e02ac305df0d2065ddaa89d5d4e74e85d3f5eb35d0339be5ca4babc5c8f709f5bf93f9f5bf2c7a35bf046185bbc43de5b9ce1125b901f205b5ef81c5b34e7345af95a305af02a365acb1a4f5a7ba6915a60ba4e5a07de42597cd5365909f39e58d9169658bf1d11584d026e5815664757fff7c257cb001857b9db2057aa0644571340ed56c530ae565a546555bd0807559ea9bd5476b1af546d060254687809544ccf9653b3bf63
  | 6, 6 => 0x7abfeb387aa1d55f7a5599b27a5095a479fadf9379ad9a0a78a651a67814652d7811924b7803d67a77a8317f7772ae78772880df771fbb27764554867631487f760aa0c176034a8c75b74b2d7554d330752c27457529178c7444c898739d4821738fd9aa73476e48731e8b017316d63672a9da89726a648772646dd8724c915a7222ff0171d4a4ba71969631712ddedf71142ae770e692937071bb1a704625f37037ce6a6fd725a26fc96e066fa947ce6f3e44116f1eafcf6ef58b346eb4d97a6d66e7206d0051f56ce27a2c6cd73de56c3885df6c1d865b6be9fb8e6bb439126af11b6e6aa156756a9d2d436a791b9369e7df606943492b692da17068f17cbe
  | 6, 7 => 0x8f166cc68e8abc8a8e6d37e98e27fb8d8df030768da777998d29e5a48d0af9c18bc0ff988b3e43b989e5bbbf89d6acef89b2ec9d89833cd2890e932e887489dc8865ff6a883bd5f4877f2d0e8771da63870fcbf08670c2b485949afa8539c0ea84de9fd184dc4bdd84c441ae843ea0a683d04dc48399601783241c578304813282fc48eb82ed766b829c0a61820ce3048206395881b109fd81abb941812600d481002ba780b598d080a4d5898090e75a8090b31e807f87ef806764b5805aacfa801a738e800c0d2b7fd2c5617eea22207ecb75c87e7d79617e7c88e17e5893af7e18c1f77e17dd8d7da2c07f7d02fd497cc017f77cbfbc307c19d7447b990e0d
  | 6, 8 => 0xaa64a06ca9d3a133a9980886a92702f6a8ba607ea8b35c44a8889954a80334eaa775bf0fa65b22eda59bcad5a4cb1d88a4a0e9f3a383fd0ba358806ea3505357a3305f19a1e4a46fa1ae3550a14dadaca0fcac2ea0cf7c52a099b67fa07c50539fec564d9f429f839f403e7b9f3174549f13d37a9eeadd789eb9aac29e673a1b9e57b5169e1700f79dcfb3a19d17cfd69d0a80149cea41439cda3aa69cd60b969c2618e49bd098f49ae7c88599b36eb39953c1c4990929c997c9aa779770e3f29704657d96e23589968473789637a0f3960e126095fee46e94ca1f5794c3f1649477f72f93fb30cd9377c9829313194d930507e89149ff598fcc67ef8f4f3ce2
  | 6, 9 => 0xd8fe1221d8c18a68d818fd0ad7c3d892d5517beed499c545d2227b60d1162935d09f6d45d09afc32cf3d7073cdb6e329cd66e63acd0b2295cce21dc7ccb0eb11cb16c292caaa252bc9cd815bc843cbd5c5e17a6cc4a56016c2cd64f2c29b9dc8c188829bc1704e16c0dd1bd4bf5f5726bf577808bec6c7dbbe1a5d9dbce40726bbc139c4badd8f53ba6c38d5ba2f32a0b97af452b94478c8b896f4a8b8866265b7db82a1b7540012b695450bb627bfa0b4bffec5b4767bb9b426e090b366c638b307b485b1cb7437b1a84444b0aa99b9b03269bcaffbebbeaf2126afad5a2dd9ad485bb3acf0904eac621923ac5ad880ac31d9dcab4462f4ab33b1b9aaef82ff
  | 6, 10 => 0xfaf807acf8da68e1f80f158df6c211a8f0543c32effa36c5ee1f9798ebe8cc4de9de649ae78262ede4c70bede3f9aafbe3615101e2c881d2e0f4be66e0c0c983df23cc4cdeaac4eddd5d5476dc344660dc1560d5db030c48dad01f44da458df9d9c320d4d929840c
  | 7, 0 => 0x3da594033c2f2c4e3b0dd74538e4373237f56e21346e472e345938ed3430462c3429a5a1333fcb4b328a33f02ea292302e5c8bc22d8b32a72d3b23412d26624a2cdb1c992be3d90d2bbef35b272af6b726cc10b6244abdba23f2eb4b23a3cfc422dd9ca421bfbc862051a90c1e19899d1dd81ac61d44b5ab1cbdda231c5beae01b0c963c16d7fe5d16a637331539161d1499ba7410b5fd990fcbd32f0f9f7bc20ec7ac510e40d0c90de22c090d603d620d4f12330cd961da0c8f8ce20bb0ff430b5e997d0b281df3083b58230838bf6e083179fb080f00b607715fa306c6225405ae739b05943552050d59ca04ef2b30035c15e302587f5e0184a2dd0043396a
  | 7, 1 => 0xccb0eb11cc0e6fe5c79a7315bea2891abe012b86b6cffbabb37d9b99aaf9db27a91889b5a650ab2da64e0da8a48f84a69eb9aac29c0957f79b95b145979de812915cd8778f166cc6871dc1d085dd9841852a383e84de9fd182607e6180af3a7a77aaa1ac76d3f24a75cfcb6c7589c4fe74685c7d719696316fa947ce6e8881cc6cd73de56c56590c6b77f6f66a0ad5e068a0cdff6787a0be677ee24866f806c06546c2d961dcdb655df839d15cb7dc2457e336d5572ec52756f90c6b56ccb4fe5520dbb954dc1ebb5494958f546878095242a5304df35b904c8498174bd84eaf4bbb3c214a70dfc04920aa274696c34b44fabd9644f41d0b42a4d7b041782dc6
  | 7, 2 => 0xf77f7000f5b428f3f2c65d66f115197feaeccef4e3583137e1b00d1adaaf8c40d896b972d7784025d6177c6fd49b80c5d2c4f68cd2632d1a
  | 8, 0 => 0xb88e7d9fa4e5cfac9e7b792b7fc98cc6616ad6cd60e3fb455f32b75e3ee011902e159a2620b8053b1a3d9d9112ad228502274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a00000004440444044404442802a802a8028002d500500055000500a0a0a0a00a0a0a0b55555554000000022222222222222220550055005505550
  | 0, 1 => 0xa0a0a0a0a0a0000155115511551155128282828282800085555000055550000a08aa08aa08aa08b41554155415401540280028002800284445444544454445
  | 0, 2 => 0xa00aa00aa00aa00a0000000155555556aaa802aaaaa802ac54545454545454588aa88aa88aa88aa14401440144014428002800280028005500550055005550
  | 0, 3 => 0x8aa88aa88aa88aa955555554004000428282828282828285040504050405040aaaa0000aaaa0a0b5401540154015402a802a802a8000800101010101010101
  | 0, 4 => 0xa080a080a08080815541554155415542a222a222a22000055554455555544550aaa0aaa0aa00aa155551111555511102a802a802a802a85544554455444544
  | 0, 5 => 0xaa00aa00aa00aa4444444444444446aaaaaaaa82800285050505000000000888088808880888151155115511551142828282828282828055005500555055
  | 0, 6 => 0xa000a000a000800140054005400540040880088008800885554555455545554a0a0a0a0a0a080a15554155555541556aa802a82aa802a84444545444445454
  | 0, 7 => 0xa082a082a082a083555555555554000222222222222a222d500550055000500a8a8a8a8a8a8a8a9414141414141554002a802a802aaaaad040504050400000
  | 0, 8 => 0xaaaaa0a0aaaa0a0b555555541414141428282828000000055550005555500050aaa0aaa0aaa0aab4141414141400142aa22aa22aa202821111111111101110
  | 0, 9 => 0xa888a888a888888815541554155555562a822a822a822a85555444555554445aaaaaaaa0000a0a01450145014501452aaaaaaa80002a805454545454540054
  | 0, 10 => 0xa888a888a888a889540154000154015402a802a802aaa805544554455444444aaaaaaaaaaa0aaa15554154155541540002800280028002d500550055000055
  | 0, 11 => 0x20215401540155415542aaaaaaaaaaaaa805500550055004400a000a000a00aa00a1550155015501552a8002802a8002805050005050500050
  | 0, 12 => 0xaaaaa0a0aaaa00a1555555555555414028a828a828a828ad555555555550055aaaa00aa00000000000001540001555400880088008aaaad050500050500000
  | 0, 13 => 0x22220000000000014140000282a8000282ad5000100550001000000a0a00000aaab5415141554151416aaaaaaa802a802a8055005500000000
  | 0, 14 => 0xaaaa0020aaaa00200044004400440046aaaaaaaaaaa2aaa5555505555550055aaaa0a0aaaaa0aab5555140155551402aaaaaaaaaaaaa2a4444444444445555
  | 0, 15 => 0x2222000022231155115511111110000000000000282d555050555550505a0aaa0aaa0aaa0aa0150015001500150000000000002a2a0000000000005555
  | 1, 0 => 0xaaaaaaaaa000a0014001400000000002aaa82802aaa82800005000500055555aaaa0000aaaa00ab54015400000000000000000002a802ad050405050504050
  | 1, 1 => 0xaaaa00aaaaaa00015401100154011002aaaaaa82aaa80005555445455554454a0a0a0a0a0a0aaab5555555555541416aaaa2a2aaaaa2a2d455545500000000
  | 1, 2 => 0xaaaa8888aaaa88ab5555111141410102a82aa82aa82aa828505050505000500a800a800a80000015510141155101412aaaaaaaaaaa8080d555000155550001
  | 1, 3 => 0xaaaa0022aaaa00235554000155541556aa802802aa802800505050505055555a0a0a0a0a0a080815555400155540002a2aaa2aaa2aaa2ac050405040504050
  | 1, 4 => 0xaaaaaaaaa0a0a0a00000000014145456a802a802a8000005555050550500000aaaa0202aaaa02020000000000015512a2a2a2a2a2a00005505550555005500
  | 1, 5 => 0xa000a000a000a015555555554011002aaaaaaa80088008d500550050005000a0a0a000a0a0a00154055405540554040800080008000805555550555555505
  | 1, 6 => 0xaaa0aaa0aaa0000155555554000014162222222222022205555505055550000aaaa00a0aaaa00a15400000154001402a2a2a2a2a2a22220000000000005500
  | 1, 7 => 0xaa00aa00aa00001554155401540156aa2aaa2800000005505550555050505aaaaaaaaaaaa8888000044000000440282aa022282aa0220000000000050005
  | 1, 8 => 0xaa88aa88aa8800015555515155555152aaaaaaaaaaaa2a2c454445444444444aaaa00a8aaaa00a91111111111115512a802a80280020005555550555550000
  | 1, 9 => 0xaaaaaaaa888888880040004000400042aaaa0282aaaa028005000500055005500000000aaa0aaa0000040400000404222aa22aa22aaaaad550005055500050
  | 1, 10 => 0xa0aaa0aaa0a0a0a155111511551115122a2a2a2a22222220000000055550505a8a800a8a8a800a95401140154011402aaa82822aaa82825055505550550000
  | 1, 11 => 0xaaaa02aaaaaa02aa015541540155415622222a2a22222a2d555555555550011aaaaaaaa000022015541554155414142aa822202aa822205555555555005500
  | 1, 12 => 0xaaaaaaaaaaaa88ab540140015400000028282aa8282aaaad555555555555550aaaa0000aaaa00235554141554001402aaa80002aaa82805550555055504440
  | 1, 13 => 0x22200000222155540155414001400280028002828285555005555000000aaaaaaaaaaaa00a111111111115511568002000280020005050001050500010
  | 1, 14 => 0x8888aa888888aa8955515551555000028280028282800004454445444544454aaa0aaa000000000000040000000400000000002aaaa8280000550500005505
  | 1, 15 => 0xaaaaaaaa020002000444044404440446aaa8282aaaa82804500450045004500aaaa00aaaaaa00a014155414141554142aa82aa82828282c544454445444544
  | 2, 0 => 0xa00000000001555401562aaa2aaa2aaa2aad050404050504040aa8aaa8aaa8aaa8a0000000014141416aaa8002aaaa802a8000005000005050
  | 2, 1 => 0xaaaaaaaaaaaa000b5554000155540406aaaaaa82aaaa8285555505555555055880088008800aa0155540401555404000000888800008805555455555554555
  | 2, 2 => 0xa0a0a0a0a0a2a2a0404040404044446aaaaaaaaaaa82aad555555554545454a0aaa0aa000000015551555155511110000800080008000d555050055550000
  | 2, 3 => 0x22002341414141400140000000000282828285555554455555544aaaaaaaa000a000b5554044555540444000000000002aa85555000055550005
  | 2, 4 => 0xa0a0000aaab414141415541554000000002a802a805555555501010101aaaaaaaaa080a0815151515151115112a002a002a002a005555555545454545
  | 2, 5 => 0x22000000235415541414141416aaaaaaa828002805500550055055505aaaaaa00aaaa00000000000014001402a802a802a8028000050005000000000
  | 2, 6 => 0xaaa0aab540154001400140282aa82a802a802ad555555554005400aaaaaaaaaa88aa8955415541540154002828282828280005555555455555554
  | 2, 7 => 0xaa88aa88a080a0815541554155415402a82aa82800000000000000050005000aaaaaaaa00a000a15554141555540002aaaaaaaaa82aa828505050505550555
  | 2, 8 => 0xaaaaaaaaa0aaa0ab5151515150015002aaaaa222aaaaa225050505050405040aaaaaaaa88aa88ab4141414001400142222222222a2a2a2d555555554445444
  | 2, 9 => 0xa000a0a0a0a0b5541554141414142828a828a828a828d555555555555000aa00aa00a800a8000000000000000156a802a002a802a005555555555555544
  | 2, 10 => 0x5555555505550555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80e0830101c0c60202804c080300980802003
  | 4, 0, 0 => 0x1030022340108802214010803a014010303e0140f0303a13401030380840d8680601401064021840605c02164010542813401030021240103022064010401e014010381a01401030160140102802094
  | 4, 0, 1 => 0x10c802214010305c214010c4220140106828304168b0022f401030562140103022084010980e2e41686858014010980e2b401030540840100452284010984e014010681e064010984a0140109028134
  | 4, 0, 2 => 0x10302e014010307e0141f0082206401030223d4010f076014010e8023940600442164010d070014010986e014010cc022f4010306c0140103002354010d00e0141301c02164010681e0840106866014
  | 4, 0, 3 => 0x10301043424874023941f00828134010643a01401074022841f0082208401120022f423868060141e00452164230f0024540111022084010300c4340110826014011043a014010f05c2940103022404
  | 4, 0, 4 => 0x10989e01401030540141f0082e01401098024e4010309a014011302208401030022140109870014010882208401068842e4010980e014011102e014010c402434010cc26014258681e01401030024a4
  | 4, 0, 5 => 0x10302e2e40615802294010302e2b4060502616401074025540604410164011503a134010882e014010302e084298080e01401148022140101c025140d10802164011403a014060440c1640108002294
  | 4, 0, 6 => 0x1030b60141f0080221401030025a401164b001401030ae084
  | 5, 0, 0 => 0x1068022935a808d41a0e8054181a0e8182ca6434874026850119c341d00a80864260090d4cc020d03c5ca02060d0026553218c341d00a8083a01179894041a0e804c2a020e980022f5010683a012fa8082a1a210054185e088042ca5d011703a015
  | 5, 0, 1 => 0x106876013ca808342e149e1404770e804eca3e010980e0153a808181100a808e81a0e805404730d07402a02390682801538808340f00a800040c088190c802008a45ea020d074e06f5010687601372808341d009b54041a3600430a150707402165
  | 5, 0, 2 => 0x10403a013c28f804340880547c26088042ca00010688401441a083a0140a8083a80098054f81a0e8b82ca020d160220150109822013fa808181a3f0a54041a07804faa023e0b8522f5010ec022f3c2990341d008594040c0090c42a02061ec027a5
  | 5, 0, 3 => 0x450081c1d00a808343c008a5404890d05030a020a8685c2950119c3a0117a918f81a009154040e0e81c02a021d83c022f5062203a0117a990c61d008bd4041a078b852a87060990c01501054840117a8090a1a1d8054041a0e80508a020603826295
  | 5, 0, 4 => 0x609802430b2a44041a1d805404900d07402a022c044022f50123c340114a808181d088194048e008a45ea02061f8522f534808344200a808181c009454048d1304402a02460683a01532074022f0b2808e81d008bd4047c0e804eca020d22c026e5
  | 5, 0, 5 => 0x1214342e14a808181a040a540002210045e8024d068022950103132014c28084c5c0e805404970d07402a0208074026e5012583a0117a808189500a514041a1da4c02a5d011503a01501030680121aa28041a0a005404920d00452a02190383a015
  | 5, 0, 6 => 0x29808181c00a809461a0a06147c4b0d07402a020d07402a25012843a0117a808f8a00e8054041a0e90802a0c0d05030165060383a130b2998340f008594049f0d00452a024f0683a01501274340114a8084c1a00a714045c0e8045ea020ea6c022f5
  | 5, 0, 7 => 0x123c022917a9a40442008bd47c021315c02a0246074022f501098340f00a8091a1d008bd404a82c87402a7c008a45e1655386c342c00a808341d138054041a0e8054ca023e074260150107402763c280834a50a0054041a1287402a02520683a015
  | 5, 0, 8 => 0x4f8683a010b280834b20e8054181a0e8202ca0258874022f5010683a015828681e0114859404a5008a55ea020e83c02765570083a0117a808e41a008a54040c040a45eaad010303a13529831582c00a808f81a5580551c1d008bc2ca02062a802a95
  | 5, 0, 9 => 0x2e8083a011caaec0401148bd4041d008bd74a02132dc22015012e43a0117a808181100ae14041d09804f0a025b8683a0151f2d8341d00a808341d038b94040c0d2d452a150d00452165012d04c1100a800040c0882104426088042ca02599ec02095
  | 5, 0, 10 => 0x11dc1c1d00a8081811009454c8020e8057ea02060057c29501098a81d00a80818950e8214041a5287456a3e0125402af506220760117a8317a1a0a0054041d008e560a025e06802295010981e0117a800040c0a04d114020d0745ca150e8b85e165
  | 5, 0, 11 => 0x1074022f582808341d610054e2020d28402a020d0ecb001501098346000aa14340114859404320d0745ca0244850022f501030342b14a80834c10e805404540e8045ea5d0129402295011643a0117a8b4041a0e805404c00d00452a710106936015
  | 5, 0, 12 => 0x1318349b00a808347b2c005404265287456a02060742208529808181100a808361a0e80547c021e00452a025b874022f501088341d382b14041a0a0054040c0eb105ea8a010680229501240343b00a809861a0e8054041a0380452a020716402295
  | 5, 0, 13 => 0x1054341d3f2808180114b314040c158a45ea0c088042ccb5168083a0117a808341400b294040c0e85026a020626402095010ed420117aaec041a0e9c14041a0eb2402a0c0a0045e165010c8340114a809901a0e805404346387402a020d07402395
  | 5, 0, 14 => 0x60d038010b28088826088054041a6807402acf01030262950d0740e010b2808881a0e805404c30e8045ea020607426ce50120c1c1d00a8f80401149d9404cd0d07402a0c1304456165011643a0121a8f804260e005404340703c02a02132943a2e5
  | 5, 0, 15 => 0x30ac1d00a030021817859404265281c02a020d0ec02b0501074023917a808f81a6a8a54047b2c0045ea0c130445c1650106c3a0117a808340114b514041a6987402a020d3483a015010541c1d09a808340f00945404d10707402a020d16476015
  | 5, 1, 0 => 0x1099b21100a9a41801149a15b07c4107402a1a008a4fe165010892a0157a8094a01148bd4641a0e8042ca0206264027a5012dc343b00a8082ad7008bd404d60d00452a0207074029c501068141d00a80946010c0bd4041a0e8dc02a0219004522f5
  | 5, 1, 1 => 0x137c341d00a808340114b79404d00e8045ea02110683add501068b22e14a808881d008bd5b8020d07402adb010683a01501030bc1100a809b41a038054047c0a0045ea021306942015010554a1d00a94c041a0780547c020980452a0c0e8ac5e165
  | 5, 1, 2 => 0x8181700a190041a0e8055c8025287402a020d03c280150d07402166a2a24341d00859404e30d07402a027106802295010304c110328083a01179bd4040c0d0740ca023e0683a2b501384341d00a8091201148bd404e00d07402a020609802655
  | 5, 1, 3 => 0x10683a2b3c28683ae9008594040e0eba002a02418683a2e573808341d00a8083442008bd4040c0b84402a0259868760151f008343b0a2809cc1d008bd404d90e8045ea021a2943a015132943a010b2b14041a008a54041a0e805caa02120383a135
  | 5, 1, 4 => 0xf030341d00a8083a58098055b0154107402a022206876015010683a0176a809863b008bd4921a0e804f0a69012943a01501214341400a809d81d008bd4041a0780430aeb010683a015060d022010b2808181d030bd4041d380045ea02060383aea5
  | 5, 1, 5 => 0x758083a0117a8683a016505959e024486828a020d07402ef5013b8341d00a8081895172bd43459008a42ca02598ec022f501110220128a8084c8e088054040c0e85c02a020d0745c9c5010304c0121a8082a14008bd492020d07402a020d0eda6015
  | 5, 1, 6 => 0x4880834010c28304c5700859514021e00452a5d0131c3a015010eda60117a94c18f3088054041a0e805e4a64010688401501054021817a80818d7008bd404df0d0ec02a3e0d07402f15010383a0130a8083a0117bc14041a0e8b8dca9f0e804ec165
  | 5, 1, 7 => 0x678082a1d09a8083a0f170bd54e020d01c02a020ebd4022f501030281817a808182608821404850d0745ca024d0982201501068d81d00a808181d7a1d94040c0d07410a8a010681e0151f008344200a80818570e84d404150e8ac5ea830d07402165
  | 5, 1, 8 => 0x10683a017d2808181a00be54040c0d0edf0a0c4a8055e1653e03802290b28f8041a158a55461a1d8042ca02260683a0151f008220128a8683a014e0594041a0ebdd74abb01098220150d86802290b28081814098bd404f60d07402a02008a45e785
  | 5, 1, 9 => 0x1090340114a80864590e8055fe0c0d0ec02a020609802fe501030024328a809fa1a008a5404265283c02a3e29808220150127c1c0114a808182608ad54041a008a4c4a024116402295012943a0157a80818957e005404fb0d07402a64010ec022f5
  | 5, 1, 10 => 0x10683a01802b60041d008e543a0f008bc2ca3e010742676501294f61d00a809b41a0780550a1a0e8042ca025287402b050106942010c28084c0e0780540485008a45ea3e010403a015000084c0700a008181100b2d404c70e8045ea0c0d1583a015
  | 5, 1, 11 => 0x8180110a12c341d009b943b04008bc2ca02350680229501030343b042b6004a5008a54040c0e87026a020640c3a085010681e018128f8042e148bd4047c4a8055ea02130440e01529808180121a8304c1c008594041a0e81c02a02808683a015
  | 5, 1, 12 => 0x1030341d1ea808181100885418560e80502a024b06802295010983a0700a808341d00c1d404265284402a020d074b02e50e8045e16832808441100945404f60d0ec02a020d07470015010304d0500a808181104145404321304402a02190683a015
  | 5, 1, 13 => 0x1004522f3fa878181d009d94041a0e80616a150d0ec021650106c1c1d00a80a141a0e8054481d008bc2ca53010882201501030341d20280818260b8054041a0e805a8a020d0740309501224341d00a8f8041a0e819405080d07402a8a01074022f5
  | 5, 1, 14 => 0x1160022917a808340114ae94050c2c0045ea025186876145012dc341d15a97404a51d805404440d07410a0213045d201557008340114a8f80229178594041a2787402a0206255f0015010303a0110a808341d009394040e0e80472a026b0683a015
  | 5, 1, 15 => 0x11f04c1100aa28041a170a5405100d00452a5301030222b587808341d00a808340114ac14040c088b8a2a020ea00022f501438343b00a80a1a1a300054a602060456aa3e01098024350d074b0010b28096e1a0e8b9514020d0ec02a020604456515
  | 5, 2, 0 => 0x1030220800a830580117c0954e15160045ea025a004522f511004522f0b28094a3b008bd54e0c0d00c02a020605c025158a008181a0a2a9c1913008bd5121a0a0042ca02220683a2b51f008341d04294c040c088b9405120d07402a020607003115
  | 5, 2, 1 => 0x3a808181c00a94c181100859405180d07402a020d074031750a87426010b2808341d00c59404221300486a0c08804a21658a808341d00a808189500abd404b30d00452a020d004523955b8683a010b2808361a008a54042608804f0a02220683a2e5
  | 5, 2, 2 => 0x10541c0114a8081826008854040c2b804a2a028d0683a015060b8522f0b28f80426088b94881a0e8042ca020d0740319501088341d0428088801148bd47c021a07002a020d0b0b00151f0084c1115a8081801578254040c0880622a0206254f6015
  | 5, 2, 3 => 0xa6020615c02a02060985c4356c8683a010b2808981a0e8214040c130ac86b1b0103022015
  | 6, 0, 0 => 0x8343b078054047c0d1643a01629808441a0e8058040c0e804527666c008181d088b98040c0707426766538092c1a0e8059b0020625402296011f03401148598000c0e804ec165010304c1d0e0058040c1a06822016060983411008598003e010745c2f5061ec3a011785999e0206074262f6
  | 6, 0, 1 => 0x1030f61d08805800020a86876015538081811008bd8040c0d0763c01600008481d008bd4040c0d0045281629808180e0e80587c020d0440229601030341d1710d9763e01074022f60036004a50e8054040c0d044031d68e088341d008598040c0e870022f65380818260880599e020609822016
  | 6, 0, 2 => 0x1068761d009e18041b0d0740302601031581d008bd8040c3d87402096348303a01179a18040c13004522f600008348e008a5404320d074024362e8f804a50e8058040c132b03a016010312a1a0e805a4002060683a016010301c1c008a58040c0d074031f66c008181d098058041541074022f6
  | 6, 0, 3 => 0x10683a11009fd8040c0d0048629601032421d008bd8040c0d4883a016000303a13008594041a588741e01600008181a1d8515b0023e0680229601031401d008a587c020d0740e016010306826088058040c0d04402096010304d210e8058047c0d0745c296000f80401148bd47c020e84c022f6
  | 6, 0, 4 => 0x91808180e0e8058040c0707402ce60000834a10e8054ba020d07402786060383401148598040c0d074565166c008348e0e8058040c8186802296538303a2c008bd8049f0d07402766010303a13008a58cc3e01074022f6012a0f81a0e8059143e010683a01600008341d4d8054ba3e010383a016
  | 6, 0, 5 => 0x29b6018820e8058181a0e8042c81653808180e008a58041a1d8741e0168a008181d008bda48020606876016000082a3b008bd47c1a0e84402166010304c950e80587cd801074022f629808181a0ead588c0c0d00452166010303b1e008bd8041a0e804f0b0601030340114a5194e021106802296
  | 6, 0, 6 => 0x45008f81a008a58040c13068ae01601054343b0e8058180e0e8700216606074022f0b495800020e8045e7f5012d0341d00c9d804150e960022f634808181a0e8058040c4a874022f60103035260e8058007c0d0045216500008341d2c00550e0c0d0750c01601030341d7c0059b00c0d07403256
  | 6, 0, 7 => 0x29808181a0e8ad87c020d4a43a016000f83a01178594ba020d0741e016010691c1d008a58040c088045e0961f008343b008618040c0e8045f28601030681d008bd818260e8045e166010301c95008a58041a4587402786000691c1d00859404224a8680229601030341d00aa58040c0d0745c516
  | 6, 0, 8 => 0x11f04c1a0e80587c46010683a01601054347b0e8058040c0d0ec3a146060683a01218598040c0d2b07601601436561a0e8058040c0d074032a60000834b10e8054040c1a038022961f0083a01148bd8040c0090c522f66c0303a11008598040c0e8045f1d6002b8041a0e805404850d07402af6
  | 6, 0, 9 => 0x34808181d008bd804220d044022961f0084ca50e8059760211074022f6010304c1d00825800020e960022f5002ec041a008a5400020d07402ba5010303401149458040c132082201606074022f0b20587c87010683a01629808181a0e8b98047c0d074022f6010303a11008bd94e020606802af6
  | 6, 0, 10 => 0x10312a1a1d80587c020d15c3a0161f0084c0e0e80580002448682801501032581a0e8058040c0e8440281601030343b8f00588c023e06802296332ec041a0e805804893e068022963e0683a01148598040c0d074027a61f0094a1d008bd804151d874022f6010301c11008a580002130681e015
  | 6, 0, 11 => 0x10304c3b90805818260d0ec02166060d01c1d00859804153d874022f629808181a008a58ba3e010683a2e653808181a3d80587c020d00452af601098341d009e19b002060682801601030341d0400587c0207074022f696808181a0e805800020d07402b05000084401148bd47c026d0683a016
  | 6, 0, 12 => 0x10303a01179e98a6a701030220165d808341d008a594e020d8683a016012d0341d088058441a0e844021666c00818570e80594e02060ec022f6060683a012885994e02060685c296010300229179458181a1d8045e1661f008341d00c09800d80620802295000096e1a0e8054041a0e8045e786
  | 6, 0, 13 => 0x834a50e8b94040c0d0ec020962980818ac0e8059b0020606802186010325c1a0e8058d20206068760161f29c041a078058040c4a8685c296010683a0f008bd8040c133cc2201600008181a158a562802060ec022f601098341d078058180e0e8440216600008181100945400020d0ed42015
  | 6, 0, 14 => 0x1088341d00cbd8040c0d074031160127c1c1a0e805804260d07608016010300229228bd976020d2943a01629830341d00859804220e804522f600228041a008a5400025a074022f5000883a0117859400020a87426015010303401149d98040c4a8740251601224341d0a00587c020d29476016
  | 6, 0, 15 => 0x10304c11430058040c0d0445c29600009461a008614040c0d1ec0209600009661a0e8054041a0e9c00278643808441a0e8058040c130ec220161f0084c1a0e8ad9b00c410740229600008341d008e54040c0e8700276623008441a0e80580053010302201500008361a0e80540489110683a016
  | 6, 1, 0 => 0x10303a1300a6187c020d0740331634808183b008bd8041513074022f623008181a0a00580530110683a016538304c1a160058040c0e84402516060683a14008598040e638683a01601031401a008a5800020d2940229501031e61d008bd8040c0a004522f6014ac341d3000590e02060383a016
  | 6, 1, 1 => 0x1032641d008bd87c020d074380168d808181a0e80580002060b8522f500031041d00a054040c0e8055e2f6060683a013b05987c020d0745c2f600008881a0e8054040c0d0ec027a6010307601178258040c0d074562962e8f8341d008598040c0d04c022961f0084c1a0e8b9800020607426765
  | 6, 1, 2 => 0x10303a86008bd8a602060742201601030f601178258000259874022f5000081c1d009e1404220d0740302699808181d008bd8000295874022f51f29c041a08805804240d074022f645008341d008a587c020d074029c6538303401148599b0020d2943a01600008341d009bd404220d00452af6
  | 6, 1, 3 => 0x1030681d009d99b0020607438016000694a1d008594185e0d07402166010694a1d038058004606068024550000834e60e8054181a0e8445c166011f0341d0091587c020d2b03a0161f0084c1a008a58c8020a8683a0160103002291785994e020603838016010301c1d00c09a6802060683a016
  | 6, 1, 4 => 0x10303a0121abd8000c0e8b85e16501030680e0e00580002060683a06500008341d38005404b30e8045e096011f0341d0a00587c020e8045e78653808181a0090d80002070741e015010303536008a587c020d074026e66c29c040c088058040c3d874022f6010307601179e98040c9a874022f6
  | 6, 1, 5 => 0x23008181a0e8b987c024a8683a01645118041a0e80580064010683a0159c808181a008a58181a08804521666c0081801148bd8040c0e8440276601098341d009fd8040c0d0740338601054343b008bd8040c0d07403376010303a2e148bd9b002062b03a0163a808181a0e805800020a8383a015
  | 6, 1, 6 => 0x1f008681a0e80587c260d074021661f0083a0f008bd800029d0680229543808181a0e8b994e023e0680229667808f81a008a5800023e0683a2e501030343b00c459c83e010683a0166c00819210e8058041a0e8045e7f601318441a008a5976028e0683a01601030343b00abd8040c0d07402656
  | 6, 1, 7 => 0x1030343b3d8058040c0e84426016012344c1a0e8058040c0d07402816010327a1a008a58181a0e8042d3c6011f0341d0085987ca701074022f6000300229178594181d098045e1669d808181d008bd8040c13044022f623030341d0091594e020d2383a0161f0683a01178598003e0109822015
  | 6, 1, 8 => 0x5d808341d009e18053e0d0741e0161f0081cc70e8058040c13074022f60000818260090d54e020603822016010303a13008258040c0d0745d0261f008341d0082594e0211068220161f008343b009e1800020d0745c785010303a0117c9590e020606802296010683a58008bd8040c0d0b852af6
  | 6, 1, 9 => 0xf8040e008a54c86901074022f601030341d0090d8040c0d15c022960606876010c05980066010681e015010304c0e008a5a8002060683a0166c008f81a0e80594e460606802296014e8341d008a59b00206074220160108834ac0e8058040c074fc3a016010884c1a008a58047c0d04402296
  | 6, 1, 10 => 0x1f008343b9080588c0c0d0740216601030341d00a518040c1a03822016010303a0117a05800020d00452785230081801148bd8040c818683a016060740229178598040c550683a0160128c343b0086187c020d0ec1e016010301c01148bd8041a47074220161f0084c1d088058040c1304402436
  | 6, 1, 11 => 0x10301c1d00c7d804224a8683a0163a808181a1d805a860206074022f6000091c1d008bd4000206074fc2f543830341d008598040c0d0768401692008181a008618007c0d074021650000818d7008bd4040c0d076820161f1a4041d008bd80415318683a01600008f801148bd4cc3e010383a016
  | 6, 1, 12 => 0x93e1a0e80568e02060683a01601030341d00ae187c020d0753601656808181a0e805804b4130683a01600008181a0e821444260d074021660103035460e80580545110683a01600008340f008a54040c13074024366c008341d009e18047c0d20802296010303401149a18040c0d07688016
  | 6, 1, 13 => 0x53808441d008bd87c02070740229601030341d0a0618180e0e8045e1661f00834a10e8058cc020d0741e016010312a1a0a00587c021a0687601690008181a0a005804b40d074022f6000082a1a008a54181a2b87402166110683a0117859800021109822015010996e1a0e805a903e010683a016
  | 6, 1, 14 => 0x53808181a008619b0020a8683a016010304c1a158a5a66020607402766011f03a01148bd8040c0d3f002296010304c11009459b0020d0741e01601030341d009458040c818380229601054c61d008bd8049a0d0742201634830341d00a05800020a8745c2f50108835490e8058181a008a55e166
  | 6, 1, 15 => 0x29808181a0e8058041a5287402786010683a0f008a5804150e84c022f60103034ac0e8b98040c130685c2961f00834b10e80587c020e8045ebf61f008341d00d29976020d0742201634808180e0e805804220d074020966c031041d8f00588c023e0683a01601224f81a0e80587c020d0ec22016
  | 6, 2, 0 => 0x10694a1d07805818260d07456166011f0340114abd8040c131ec022f634808441d008bd8041a0ec1002296012cc341d008bd8040c5506876016000081814008bd4042411074022f6060683a010b32d8040c0d0ec02436014ac341d008bd804221307422016298081826088058181a4107402816
  | 6, 2, 1 => 0x1f0096e1a0e8058cc3e010680229601088341d4d8058040c0d00430a9606098341d170598040e0d0741e016014302a1d008bd8040c0d075aa2960000818340e005400020d0740e015011f0343b008a580444130683a016010312a1a0e8b98000206098222b501030341d00bf99b00c4107422016
  | 6, 2, 2 => 0x5d808341d4d8058041a0e8440e01653808181d170bd8181a0e87002166010903a13008bd87c021d874022f61f008348b0e8058000206004302f5010541c1a0e8058181a0e8b85e166a4008441a0e8058000206098222e5010543a01148bd94e0c0d0b00229653808181a008a58040c0d074222b6
  | 6, 2, 3 => 0x10304c1a0e8198040c13074222b6010c8341d088058003e01074027651f00834a50e8b987c023d874022f601030341d170258181a5607402166010304c1d009d98040c0d0ec02516010304c11008598181a008a42d256a42ec041a0e80580002190683a015010305801148bd804266c8683a016
  | 6, 2, 4 => 0x1030354b1d8058d2020606802296010312a01148bd8040c0d3e0022960103034991d8058040c13074222e60606822010b47580002448683a015010301c01149d98040c1a07438016010694a1d088059b0020d074027f6678081801148bd9143e01068022960033c040c0e84d4040c0d0760a016
  | 6, 2, 5 => 0x538303a011785987c020d074026f601030343b0a0a58040c0d074033c6000081834088054000c1304402165011f0341d160058e23e01068760160103069210e805818340d07402166a60f8041a0e8058003e010742601534808181d170bd8040c1307426016000683a013f859418950d07402166
  | 6, 2, 6 => 0x10683a0f00a718a60c798683a016000301c011485947c020d074e00161f008341d0090d804150e8045e6861f0694a1d008598181a0e80412166010329a1d009d999e023e0683a01601030022917825804440d0740251623008181a0880594e0c0d0b003026010683a11748058040c08804522f6
  | 6, 2, 7 => 0x1030341d00d3d8040c990680229634808181d0082597602130683a016010304c57088058040ca706822016011f0341d088058040c130683a086010301c1d00995804150d074580160000818262b805404c611074022f6438081826088059b069060683a01643830341d1600590e02060683a016
  | 6, 2, 8 => 0x1088341d0090d8040c4c874260161f14c041a0e8058040c130683ab5667808181a0e851a660206074380165d808341d009bd8041a0e8440278600008189500abd4040c070740281600009461a1d80547c020d0745c786a8008181a0e805800020d0740327501088341d009bd87c020d07402516
  | 6, 2, 9 => 0x8a008181a0880587c020d074222e601088341d009458040c0d074105161f008341d009d980002060983801501054341d0082587c020d0742801601030341d7e0058040c0d07402cb6
  | 7, 0, 0 => 0x818340d07402c0006098341d0085994e02060683a1100b800181a0e8042d25600000041a0e804feacf01030341d08805c000206254341d00b000040c0e8b0022f600450040c0d07402cd801030341d008bdc003e6c008341d00b000040c0d0763c0166c00818260d07402e0053830341d16005800661f008341d00b000040c0d4843a016
  | 7, 0, 1 => 0x10304c0e0d07402e001f00834a50e80580002060683a0104b000d202060683a016002ec04220d07402c00010301c1d009d9800a7010303a0117b0019e0206074022f601030341d008a45ee001f008341d008a580002060683a018eb000181a0e8045e16600000040c1304402a00000f8341d008594040c130683a0114bb60040c0d07402817
  | 7, 0, 2 => 0x818340d0ec02c0000009681a0e80540000110683a010b2802280206068760160103034820e84402e00010303a0117825800d801088341d00b0014e020606876016001a4040c0e8045ec0001030343b908058000206074220117b000040c130742201600000040c0700452a0206038341d008bdc003e01038341d00b00000021106802295
  | 7, 0, 3 => 0x1030681a1d87402e0001032641a0e8058000001030342e14a80004150d074022f68a008181a1d87402ea701030343b0e805c040c0d074022f343800040c0d0500229600008181a1d84402c536c008181a0e805c040c0d0ee421d00b800040c07074022960000818820e8045ec000103034011491580000060383a010b280004220d07402296
  | 7, 0, 4 => 0x181a008a42ca0000008181d009d959e0206098341d00b800040c3d874022f601030341d008a42ce02060683a2c008bdc0002060ec3a0117b000040c0d0745c296010304c1a0e8b002e0000030341d170594003e010683a013c3008181a0e8450c01701030341d0a00452e0206068761d08805c00d801030341d173000040c0d00452166
  | 7, 0, 5 => 0x818260e8045ec0000008348e0e8054040c0d074022f04b9a4040c0d074022f700000047c0d00452a0001030341d00a058040c0d074220117b8007c020d07422016010304c1a0e84402e0000008181d098054040c1a098341d00b801b00c0d07402166010301c1a0e804ece0001470441a0e80594e02060683a0117bb3c040c0d074022f7
  | 7, 0, 6 => 0x1b00c4107402a0029808181a0e8058040c133cc341d00b80004220d074220160000176020d07402a0001030341d00945800001f008343b00a800040c130687601601030341d0880486e0053808180e0e8058040c070683a0114b808181a41074022f7000301c1a0e8042cc0001030341d0090d800d8010303a1100b000003e01074022f5
  | 7, 0, 7 => 0x21c040c0d07402c0000008f81a0e8054000206074022917b000181a0e8440216653808180e0d07402e00000081801148bd4003e01098341d00b008181a0e844021676c008181a0ec7802ed853808181a0e805c0000010694a1d00a800040c0d074222e60029c040c0d00452c0001030341d009d98040c0d1ec3a0117b800040c0d07428016
  | 7, 0, 8 => 0x40c130683a010b3801763e010683a016000007c020d0745ca00010304c1a0e8b98000206098341d15b4cdb002060683a0172980818260d07402e0206068ae1d08805c0000010683a013c280818260d0740251700008180e0e8045ec000103034570e80590e02060683a1100b8000422130683a016
  | 8, 0, 0 => 0x30341d008594040c0d0740216600008181a0e8b940002110683a01501030341d008bd8003e010683a015010304c1a0e8058040c0d0ec3a01600008181a1d8054040c0d2083a01600008181d008bd4040c0d0742201653808181a0e80599e02060683a016
  | 9, 0, 0 => 0x2060683a015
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe903007e481803fa5ec1fffa06c0fd47a67fe0010000db13f002d09f0
  | 0, 1 => 0xfeb83007ffe3fe3fae0c01c7ff200febff9fff5fd8fc00a006006df9ff
  | 0, 2 => 0xfe97f8781ffefff8ffe47e06df9ff036fcff80a00303fa41e01ffa0ff0
  | 0, 3 => 0x36c4fc7e001003fae1e61fd70f30e3ff967ffe83f03ff40c000007007
  | 0, 4 => 0xfeb87987ffc3fc3fff0c01c7ffbff016807871ffefe005a01e1fff8ff8
  | 0, 5 => 0x2f81ffe49d81ffae0c61f80040003684f87ffffffc051e19e005f93f
  | 0, 6 => 0xfe907807f49fc1c0000001fff8ff8feb879871ffcbff8fe05e03ed8df8
  | 0, 7 => 0xfebbf9bffffd8000dbf3ffffa06c0fffc7fc7f5c3fc000bf3fffd70600
  | 0, 8 => 0xffffb67fea3d33c0000001c7ff20f016f87fff5c18c3fff0d91f920600
  | 0, 9 => 0xfffc7fc00b7e7fc0da13e1c7ffbfffc0069800a20323f001b81fff8638
  | 0, 10 => 0xfffc7fc7e17d0fc00bf381fff8ff8fff87f871ffcbc0001e01fffa063f
  | 0, 11 => 0x7ffc3fc3fffff81ffa0fc0fe97f8780b603e38f40581c570230
  | 0, 12 => 0xffffb187ffffcc0051e19fffff63fe000000000027fc000f3fffd70600
  | 0, 13 => 0x3800024c07001a7fc7a02001c006fff1ebef3ff0be87e0000000
  | 0, 14 => 0xe3ff9000001c01ffff1ff1ffff63fe3ff97ff1ffef03ffffff006d89ff
  | 0, 15 => 0x1c0020381b627e0000019fc7ff2cffebff9f801600e000013f000009ff
  | 1, 0 => 0xfe907807e0010038ffe580000f9ffe3ff91ffe00100000be07fc570b30
  | 1, 1 => 0xe3ff90071e82f03fffec01c7ffbf8feb87ffffffdb3f8fff7fff800400
  | 1, 2 => 0xe3ffdfff15c2cc3ff5ff9e02800c0ffd030071fe0b23fffec0fc7ff207
  | 1, 3 => 0xe3ff903f1ffcbff8fe0580028f9fffeb87987fffd803ffffffe0450930
  | 1, 4 => 0xfeb879800a3c33fff40c01c570200e3ff903800027e3fff0c01ffa0fc0
  | 1, 5 => 0x1400607fe83f03f00e80ffd20f00feb87807fe9ff1c0000001fffffcf
  | 1, 6 => 0xfff83007e00133c0da13e1ffff600e3ff91871e80b03fff1ff000009c0
  | 1, 7 => 0x2f8000017c0fff000801ffaf6cfffffffc0e0010038aff670000f00f
  | 1, 8 => 0xfffc3007fffffe3ffffffe06d89f8e3ff91c01b627e3fa41e01ffff600
  | 1, 9 => 0xff6c6fc000000038fff660005f03f03f85f80e0010000dbf3ffc7f0230
  | 1, 10 => 0xfeb879871fe2fe00db13f007ff2cfe3fc11c71e82f038ffe591fd7f600
  | 1, 11 => 0xe3ff91f8e17f4fc0db13ffffff607fc002007ffc3cc38fe17e1ffa0fc0
  | 1, 12 => 0xfffffffffe81800051f3ffffffff0e3ff903f1e80b038ffe581fff0ff0
  | 1, 13 => 0x1c00200715c08c000a1261c7a0200ffffb1801b7e7ff8a41601c570200
  | 1, 14 => 0x1f6c6fc7ffe18038ae040006d89f8fc002000e0010000fff6603800dcf
  | 1, 15 => 0xfc002000001c01f8ffe58006809c0e3ff9180ea3f73c051e19e06d89f8
  | 2, 0 => 0x48001ffc8fc0dbf3ffc570b30fffffff80a3c33f8ffe47e0000930
  | 2, 1 => 0xffffb07f1ffc81fffffe61fffff3f03404e071ffc8007000801c7ffbff
  | 2, 2 => 0x1478678001c01ffffedfffff8ff8fc002007ffe3fe0000e00fc7ff200
  | 2, 3 => 0x3803ff483c000ae1661ffffff8fc07a07f1ffc81c00013e1c7ff20f
  | 2, 4 => 0x4fffffc3fc00f41781f807407feb87987ffe3fe3ff41f81fedfdff
  | 2, 5 => 0x3fea3d33ff500981ffaffcfffffb0000a00303ff41e000000000
  | 2, 6 => 0x16f87ffea01303f0be87fffa0fc0fffc7fc7fe83f00051e001ffffff8
  | 2, 7 => 0xfeb87987ffc3f03f0008000520b00fc2821871ffc803ff5ff9e02df0ff
  | 2, 8 => 0xfebff9fffe83f03ffffff1fd70f30ff6fefffe1410c00dbf3fffff8ff8
  | 2, 9 => 0x147867ff5c3cc3faefe6ffffff00ffd07e0000000ffff41f81ffffff8
  | 2, 10 => 0x1fadf4ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9200400366cdd4e4819019a782842b6e14317f9322b24c91150dbf37f3
  | 0, 1 => 0xb638c106df2bfaad8e3063c7ff00092267965b1f60f490e2063264c8ac
  | 0, 2 => 0x9206786006cdd4f9ffe07bb7ce8eeb73ec5eb6ecc34e4801e01b782fd3
  | 0, 3 => 0xfffdc7dff9f62f6d8e3e632440f20e3ff8216de0bf0b6f051849186046
  | 0, 4 => 0x92204107ffcffce4c91151efff8bd6dff87ff9ffe2a1b7e61e7b7ca8ea
  | 0, 5 => 0x243e81eb66ddd5ffcfb17b6c40820932045049933eb1271c19c487d73d
  | 0, 6 => 0x920040049013c11b3660a7fffbffbb638c18f7ffc3ffbfe61e72e48fb9
  | 0, 7 => 0x92227927fffe2b24c91151b7828c2b73cfdcdb1c7dcc90faeff2440820
  | 0, 8 => 0xf7ffc317ff3a3b92418119c7ff00c6dff87fdb1c60c76f951d4d9b7757
  | 0, 9 => 0x932445436ffdfffffe71e7e7ff8acff267deb6eec36ffc99fdd6e798b9
  | 0, 10 => 0x93247d46d8c624490faeddb7ca8a8ffffffff7ffc3cc0018019b782891
  | 0, 11 => 0x388edecff4ffffffddb782880920078036fec3ef2f041854c71031
  | 0, 12 => 0xf7ffc18fffffef5b77e1bfffff8bde72601602001dfc906aeaf6471800
  | 0, 13 => 0x3a980001c445001e7b978204214007b9ede3a33bfcfb17a484c02c
  | 0, 14 => 0xe7ff808920d4057fffffffefff83debff86ffdffe30bfffff7b2648ffb
  | 0, 15 => 0xc003abdb9322b00000085d7ff0ceb63ef9e921e40e40000e220000753
  | 1, 0 => 0xff267d649002003affe184000c75fe3ff808ed80220000620236c71831
  | 1, 1 => 0xe7ff81669e0a203ffff141efff8b9b638fb9ffffe3bbefff1dd6e4c8ac
  | 1, 2 => 0xf3ffc5cf99f62a36f1df9c938e0ce930044065f2832bffff1ddc7ff004
  | 1, 3 => 0xe7ff80af1ffc14fafe6184938e7dfb638c1079ffe002dcfbf7b6c71831
  | 1, 4 => 0xff3efde80609d4f6f05101d67d08cebff82300001d0adcf3151b78efce
  | 1, 5 => 0x49c10617ff3a2b3fcfb17bb600f80b238f806de1bf192304085f7fffce
  | 1, 6 => 0xfff9c507f9323ba4c91151efff820e7ff818e1e0810adcf31500000742
  | 1, 7 => 0x243e816369f42f76c99159b78e8ceffffc5604001d0ac8fb0500000000
  | 1, 8 => 0xdbe54547bfffee7ffff1dd6e488a8e7ff81cc9923fab6c01101f7ff88c
  | 1, 9 => 0xff26456120c4047dfff062487103100d9ba982001c46dcfbfffcff3031
  | 1, 10 => 0xb63ef9eedf2a3ab6c9915801b3042a73c81cede0a30baffe1956c7d82c
  | 1, 11 => 0xefff83f9a1f7cf66c911ddffff8bdff267f77ffcfec7cfe7141ffcefee
  | 1, 12 => 0xffffc5ee9e0a001371cffffffffffe3ff808f5f3833b8ffe085fff38a0
  | 1, 13 => 0xc003a9f39f40f490e2e63cfce02cffffc5ec99e62e648010014c71011
  | 1, 14 => 0x9b247f57ffee2a298e20416e798b9ff2045000001c000366e223000fce
  | 1, 15 => 0xffe7477366dc15faffe19db7828c2e7ff81eace3bf39b79c1ddb7ca8ea
  | 2, 0 => 0x380006cc047ffff1ff6471820dbe77f70060810b8ffe03a0800731
  | 2, 1 => 0xffffc5671ffc10bfffff63effff3d93007e175ffc1083000e8dffff8ff
  | 2, 2 => 0x49c73efa4619d5fffff1fffe7dfbdb6264167ffee2a00008009d7ff080
  | 2, 3 => 0x18808db103c800062e23f7fffeaff2645677ffc15c0000ea7c7ff000
  | 2, 4 => 0x8003efdb7cfdcc0304e85ffce8eeff267d65b923ea24c01f01ffce8ee
  | 2, 5 => 0x40000aede3a33bff9d1ddb782fc2fbffc400060810b6f05f004840020
  | 2, 6 => 0xd9829ede0a30ad8fb07bfe4cfacffe77f77ff0bf89271c119ffffffb
  | 2, 7 => 0xdb247d47ffcff8b6c191180000700ff3ec5ef5ffc233ff9dfdc93bf0df
  | 2, 8 => 0xff3efdedb923ea3cffff516c40f20ff3ec5edb1c60c64f951d5fe4cfac
  | 2, 9 => 0xc70277f9c7ec6d8ebe6bfffffacdb007c0000000474f05f01fffffee
  | 2, 10 => 0x1ffff8ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 337 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 337 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 337 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 337 then wireAt i else 0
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
  | 4 => 35
  | 5 => 806
  | 6 => 1298
  | 7 => 318
  | 8 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbbfa3e3fb1c50a5ec6afa8ddc76d643d527471db4995f4ca94709e9a5d3c0799f40533190b5332e888dbecb8545d8a8851a755b7f2237b07bd9899478fed709708ff8ec630218195e944fdf5e68ec9257e8738e535a3c6d51de0c8735b56aef34dec975327be5b028a748691dcb88b91c7f26c01baa38761af0a08a0de50faa0d4c1a03057b6aff03285f0c
  | 5, 0 => 0xb7508100b68eb000b5c9b4a0b024f5e0af45d310ad2025a0a68cc4e0a3d20a709d4586509cbfbfb09906673098a93a0098a75fc09684eea09451a3209441b210942315d08edd12f08b4c00c0856842b08381516083179fb08098a0207a86ceb071f597b06ff484a062be37d05d4d0db05d374fa05af9a7d058efa8b05665a21056213420550f614054670ef04db872004ccf4a404a1915704902215048bae9704837466047d06210405612203f20d2603ca9e9703b5435e03af41b5038ba2ac035f573a028ce58102759016025aded801f51c0e01d86a1601cbdcec01b26e9c01ad06c901a83b880163b3230129541301145d4100c2c93100b8ddc8007b4010
  | 5, 1 => 0x15b3981f15a11f31157d75ec1569aaba1560f5a715368cd914f2a2eb14ced32814963494145be1ad1412e96d1403e54f13c242f113acc60f13513ecb13388f011333811212e1c87d128d883e1261ea1012499c031244068c1227e944120d80e21208f67411fcd5af11fc85f711f8a58711f16dba11c60a6d11af4443119d529b117c48a311302933111a782c111354cd11100f4410e44fd40f7cf09d0f568ea00f550dcd0f518d500ec6d3160e60316b0e58f58b0e1a95f70e062dbf0dd241fa0db2d3f20d4f12330d247e990d0f63510cd961da0cc266fd0c9cd21d0c99170a0c399f850c0934760be4786e0bdd41b40bdbbd4a0bcdeaf50b9732150b8a3c5c
  | 5, 2 => 0x224f1300224e086c2200683421873cf6216ba2a4211e7e2121124cbe2109bd1421005b161fa59fed1f53caca1f3291ea1f28495c1ee82b1b1ee1fe1e1edff9181e91e1621e7d507e1e3eec201e18d2fb1e1865961dd81ac61dd50c931d8376781d6d83e71d16f00d1c9ff4ef1c6afd931c6a5eed1c5beae01bf228bc1bac1a781b690d701b6508371b4780e91ad8108b1ac6586f1abfa3c51a3d9d911a3c67ce19fc3c7d19b72d16198f60b6198e45f619707db719282ae318e2058818e18caf18a822ad186c51171863ab2c185dbc7e1820f012180d52d517c4e41717c3188d179b8b3917087dec1705fa5916b2e6ca16af3c55166e82281656032216439c4c
  | 5, 3 => 0x2dddc9b72daa67232d7bd95a2d4a6e112d4a26742d3b23412ccb42452cc4a3222cab6a0e2c557f202be3d90d2bbef35b2bb63d502bb0570f2b8ec8ac2b6b9a112b4b71cf2b120a6e2b11cf152af641ad2a53839929ff4c9529f8237c29d624d9293098b828f9a02b28df703c28d3863228abd8a1281cb32727ea656527dcaa2927d362b027bf021827948777278e912d2685a0112679d7a0265a5950260831b325c4ede325a3009f254bb198253f4681253e0981250c02b624d30ad224c6b60d24c106f624b120e62495b66f247a8cf324752b37246e8e7c2427e29023d761f423c4d2ed23bd0cf6239d981423581ea62348600822ff834322d0ec0b229c16a0
  | 5, 4 => 0x3bff2d533bc020d13b4e22153b48b0243b0dd7453b0965173aded33f3a405670398325c1397530d03907e21438cbf7aa38a271dd387e69a4386c56bb383aede537ed1b5e3772244d3759bdad374d9ff23727dd0236d2698836a63a363672765c35e8a88c35dee61b358130b03563181a34eda69a34d3375733a62bd833a14a6a3398e09b3320ba9332f8cbbf32e3cd0832b7f5ad32b5d11532b4da3232905a0c327f558b32644f5d325eb274323e6ecc3233f48631b1c287318e54a330e4c26030a79d20305bab173024a1102ff1753d2fef427a2fdcb4872fb46ad42f96d3ab2f4ec5162f45835b2f07da9b2f016bc82e73fc5b2e5a7b6e2e159a262e087b05
  | 5, 5 => 0x48784d36485aeb99482203a6480a21c147662d0e46c370e846854f15464f8dee4620f3484612398b460942b145d8ec2f4542147545350be8440b27f043d4c4eb4397999f434eb9e8432ca45b43085e1e42e06bc242c8013542acb7294283c30e42736f00426de62f4222204641d8791241756c314135bcec4122230940d7907b40bf7108403118e73ff85f943f7ee56a3f524af53f3c8ffa3f17734f3f1239f43f10c3253f0f45473ee850853ec4255a3e32555c3e1c780b3de5d3453de537df3d93c9013d8fd3fb3d6713523d22dcc93cfdf7173ce18b533ca6f2203c82628a3c7736663c6a5e163c6907f93c6617373c54ac7f3c3c26e13c2448133c17ba9d
  | 5, 6 => 0x59acf2e5599f9e68599be62f595316f558f5dd5057f0bcc357e9520e57d686e757b9db2057b682ba57b42020572b3bd35729184e56c9cfc656aaed4f56983139568f453155e602135583fbc35520dbb9551c698b550c0437550ab39554dc1ebb54a4ebbf5498b03c53f41475537d72b6536a86325366babd52c9f366520fbfa4518528c1515af2aa514bd803514b49f650f3406f5039bcf44fcafa854f724be14f34fdda4e75c4594e63f78f4da3490e4d9ce61b4d49d6c44cf6d17c4c9e50924c72c4c94c6d04214c14fc034bd6dbe34bb708f84b92ff184b5d56734b36f8974a70dfc04a44cb874a3afce649f9330649f00e7a496b1ac048db06f0487bc86a
  | 5, 7 => 0x69be318a69b38fb069351388691b756468d453f968d141b768a0cdff6899cd4067ec53cd67a3c79d675eba6f66be5cd4668a718d6653d39f65d423d265c5185165758c7365460bfc651aa8af6459927b634c224c6336bf4b632aac816329195e62e6bebd62dc68886272fa6462638ef6623798a3621d263561dcdb6561714175615ae948615ac9c66124213b611fd294603e1a9d5fc430ba5faed8785f5c7a9f5f0e35915e3ecbe15e0d3e325df0d2065df097245d90aac05d753e565d5a7adf5d1071805cb8d54a5c5e52565bcf53a95bafe37c5b1af45e5af788095ad2bee65ac5907a5ac07cd05aba53885a9a92aa5a5899485a3fdd605a33b39659ba33e8
  | 5, 8 => 0x7c9e25ac7bb44e5b7b6952927ac312f27a76d1fc7a7553d57a6609277a2bc9337a16cf2d7a0c621379fadf9379bc34c179ad9a0a79365e3c786d6b3e7803d67a77cf05bb77cd3421773d1d1676850fb8764554867642d36b763953ff75c0efaa7535a95a7529b57c746b9dbc745c26807401fb0c7314664172db6f1b7279b1e272630437723474fc71c9872e71c32b3570e692936fd182686f98a51f6f8038596f2fd5c26f23125f6f1f4e756ebfe2306e92501d6e8dc7736e8881cc6e61b0036e5d69246e2235556e07bcde6df7c2f66da76f876ca808606c5f99176c56590c6c27f01a6c0913836bd021ba6b93cdb26b71176a6ac7156e69e7350869c339f8
  | 5, 9 => 0x93770c8092df4ddb92b3e77191b69014915cd877914478169114f09c902ee17e900a6fa88fe2278f8fd3f41e8e3aeb988e268a5f8d5f77018cf865438cf53b688cee738f8cad0b488c7cae718bf59eaf8ba7ef988b7c8c4b8b4a68e28b0fc5e88b02a8c489ce325c89cb4ea38828f792870d1ebd86f4891a86bb0cd486a02f2f8670c836864a40148648b546863e8df1863af48e8633815c8628ee4585cf89bf85607aea852a383e8523983884f55a9c83ff8b0d8399601783823dc182f145ee82c16cb08272908f82607e6181dd5b6a81dc98e681279d688102b7b680faa6a380a4d589800940ec7fbaf07a7f6d55227df6e6bf7da2c07f7cea84947ce88bdb
  | 5, 10 => 0xac37d359ac35d769abc8ae41abc294deaad46931aa239c3aa9965d78a992325ca883bec6a84df00ca7e14681a7bb110da795fa40a64e0da8a608a323a5ccebc9a5c35ee6a5ba47e2a58fc22ca391a664a31dd4b2a1a0228fa110b174a0a8e962a042938c9fe28e339fbd36369fb4a41b9ec973069e5e3b069d86193c9c2618e49c1522b29ba496519b9450e99b7762af9ac7ff24990929c9989379709856e9b398532ea097f848d997c5ea1a9787779997715cac974ec20696f1fac596b4367996996945968e5c79966e10b896693bfa9633e29895eb494095dfbc8d95b459409520201594e175679477f72f946f47a2943ecda7943bb25293eb919193d19c70
  | 5, 11 => 0xd105dcdbd014b77dcf3d7073cf167859cdf87e45cd96ffd4cc0e6fe5cb389debca2d440bc8e32e59c8955b84c770cee5c689b21bc5f87da5c5e65f88c5d5401cc5b4fe26c4e57ad1c4e1eb32c4d6801fc3dc1bd3c27dee03c268028fc1ed3a8fc1506351bfa380f7bf476f53bf01f5e5bebf9172be903955be7cf138be37e141bda4aad8bc81951fbc780ed6bc37fe07bbe2d388bbda02eeba89d057ba559800b97af452b976e998b8287883b8142a80b8065222b7d9df03b7a82f47b79df0a3b7790af1b756bbb7b72be140b70d44e1b6d83e82b6cffbabb6bcbc28b66da45eb627bfa0b584361db201393bae825710ae824c16ae070378add7b115ad8913ad
  | 5, 12 => 0xfca1db15f9613cb2f7de6946f7b765a4f6cac03cf6490533f5784920f2c65d66f1b61ebbf1002392effa36c5ef0a9841eebcba66ea27bbf1e99c3d41e57362a2e4a8091ee479c5b9e3289260e1ca29ebdfe11802def82f22deeb7da7dc70ca99dc41b716dc3600bfdc1a07a5dc173503dc1560d5dc003f03da6dfc99d9c74e51d96b1455d896b972d78cd72cd5ae3e69d3b6bb60d3770895
  | 6, 0 => 0x756ade8074f154e073a248507231fcf06e54b9706d53a6e069e44e2064abe9e064369ff061d769606083f8805e1d71b05ae739b0577b48a0560efa704ebd86b04d582b504a5157c04a311ae04a1915704a05ba2048d4e330488738c04294a4904206e24040f8ba003fb84a403deceab038ba2ac0361ba81033794160331300002d2178a02bccb62027bf7960274067a026b085b02679778024652ac02274ca8020aea2c01ffeb6701faf53b01dd375501d86a1601cbdcec0192db44018fa1c0018ba6460184a2dd0127f365012686ba0103fc4600d35b1000d1582c00ce354800ccb4500094a4ea0082243e0043a3ea0043396a001d9a03000e4d6b000bfeef
  | 6, 1 => 0xde7900f0de22c090dc52b460dbd9e5c0da2fa620d63118a0d603d620d448b8c0d232e080d17547d0d0c25610cffd4420cfd5a8c0cfcb6460c99170a0c878cdc0c6b0b150c6952100c5d09f90c4a8db40c2087a70c12a68f0bbefc5d0bb1e14d0b83a45c0b77c0220b6cddc10b5e997d0b332e2b0b139cd20b039c260ae767d10ace5dce0abf12bb0a97b53a0a68cc4e0a609f890a2442ce0a1e92060a0cec2109fbd9e309f3cc5a09e0b10209c9ff7b098fe0db096f6a81096a61c9095a65360920e143090390ad08e46fa308bbe3ad08b6546b08a7709b085149890838bf6e08265c8f07ec759107d79b6d07c11244079ed2f6079867eb0790e7d607846f6e
  | 6, 2 => 0x14f39bd514dabd0514c9bc0a14561a161442e082143dfa1e13eb7c0713b705dd1397d12f138372d1137e0ae513677a97135f2e65135e8d1f1339f8f71326348a12fc19d912ad228512ab824c12a2e18012919c9b12612c231259244311eda14011bdc91111af444311ac0e5611a5dc5211954790113b7291112532ce110625aa10d8c9f710d8c4d510b5fd991072c227106b51af105bf7c2103012ac101cc54c0f968ca50f73eee70f73aadf0f518d500f412c350f39cdb30f3428470f302ccd0f0a69510efa62fd0eeed6aa0eec0f610edf19570ed223170eac80ce0ea882cd0e75deb30e4da2350e4ce8b10e46ac9a0e40d0c90e2e76500e2276d90ded9a93
  | 6, 3 => 0x1c50682c1c4d59e51b52e8331b4780e91b1217ba1aeed33d1ae909701aad37031a7efe611a46889e1a3d9d911a353a1c1a2ce37a1a23ec0d19bded8119aa5ef61992754e1965a1f8193c2a4818efc8df18e1198a18b5d2c9188be98d186c5dd0184ee6d8183fd8cf182aec661820675c18205e821816456817f86ab917f4878517dfa02517c8301817bffa62179f9fec179982fa174f7e0c1730ac0f17241abf171e7489170c9a5f16e88dbb16d4ca3316c23c9a16a63733168423701642f2de163ed43916073bde15e83f1315e6269215cbf4fa15b533ea15b3981f15a3d981156f8ce6156edb21155afcbc154b657a154434ba1533d58b150f07d514fb346f
  | 6, 4 => 0x244abdba2406f7b523d5027a23b97cfb23911cba235b38e22359ba71234c314a233f3a98232494f222db36ae22c958df22c72bd0228f759c228500312279bbad226f97cb22474c02220fe44d21e6644421ce070521bfbc862188820b21720eab214d28f9214c2bb02145b73e21241d38211feada20e421f620cc5aad20cabb1120b8053b2045ccf7201c04ba200097081feaf64a1feaa5371fe690091fa59fed1f5b853f1f50756e1f20294a1efdcc631e993ead1e5dafe41e1776901e0f89491e03f1c71df5f4fe1ddc9ad41dca61691db6ba431dab13001da055f71d76f0e01d6d83e71d3e9a801cd6153f1ca9f0671c9a30e21c76a99e1c62e90c1c5e0657
  | 6, 5 => 0x2b4b6c122b24826e2b0e93232b0bc6c52ac08a502abbcce82aa9c1ea2aa41c0e2a97a91f2a67ec762a33170b2a0df2f029df10e429b5428a29adfd1729ab90f429a6e4b82998429729804a332957f7c7295396c329350dce290dabdd28fa8eab28eadec628b3edc0287a5d622863fa642851b309284422052842a570281a5d2427965c08276274082759ec60275790002742a8a02732fe77272af6b7270bee1026e8400426d6c1b426bd120d26a7d8c8268f78e82689dce6267e0f8926665ea22610e45725d2e1e925bacbef25b8a1e7259810682583e21c258251122577a8ba255de003255adc752546760425327cb6250d57ec24f05ab824d30ad224ba2bed
  | 6, 6 => 0x328c9260323ff2e9323a51f6323280b532303e3c3229529732117f9c31f2a49931e2e5fb31a690853173b69d3172ecc8316db36d316c3c9e311f9ed3310ba35830ecd8fe30d5410e30abf9e2309fe7423090d5f6307ad911306fb576303c0434300ad86e2fe977eb2fa467f42f90ac422f7b71f22f728d8c2f5eaf252f5d5ce72f1f7d7e2ef0b2372ea292302e990e142e5c8bc22e55e4f62e3d808e2e159a262dee50bd2debba182d8b32a72d7a7f0b2d69fa4b2d4875b72d3a4cb82d26624a2d2095b22d1d126a2d17d6712d1655172d08085a2cdb1c992cd4f5ee2c60eea52c41571c2c0fc8bf2c0cce602be2d4772bc532f62bb6d0f42b9099ca2b704f76
  | 6, 7 => 0x3c2a4d503c23b2963ba06f293b90409f3b63c35d3b3680693b2bc0433adae44b3ac03c993a78748139bc5beb39710a17396d1f0e395eac61391acb9d38e437323870b458384f3a0e381c1c0337fa522337dd65dd37d75f0537d1c2d937868d63372806df36c831cd36bcf4db368ed2a736854018363ea1a236163d903609387b35d29d3235980e7135527be33544f35235202604351acf92350734af34fb18e334e3130434bf02443494fb793484217c347e0d9d347955b33458400334335a4b3430462c3429a5a13402a09e33f4014f33d25d6533c2a1cc33c17dc333b1d433339b156f3378e9c7331c857633126f6132da5bb732b221f232af39c532a4cb33
  | 6, 8 => 0x44d81baf44d7bbfe44832e7f446cb85444489535444660d744461b7f443c7ecd43d393f1439662c643950166437a164f436e60994366b93b4354f8eb434eb9e84348c0ba4316717442f2d18b42ad4f86429964564236b4084207d3ae41c2ee9641a9607c41a084364199e8ef4193c88b41782dc64176e3ec4176714c4164a37e4112174c4104171c40e5cac440d54fd8409dfb854082b7d040349f503fff155e3fe9f4e83f6de0e93f205c603f1c20c33ee1380b3ee011903ed999b13eaea4453e9ac64a3e9922b43e59a1153e4ef0c73e32555c3dfba2d23dbb050d3da32a103cee3b223cc0757d3c84a7053c839e733c7c8d253c7bb87f3c39e95b3c2f2c4e
  | 6, 9 => 0x4c49e4e84c2645064bd84eaf4bc103c44bba876f4bb9f4bf4b9c0e494b86bb114b79d56e4b5e89f84b5cf3e54b3c7c314b2b99ad4af25fe14ac6cbd84abed99b4aa7f9254a96939f4a82b9ea4a77746a4a3dfcec4a2d65e04a1b356a4a0f999949fa03fe49cc1cbc49b920b14996ab2449844f91497c75294959e1b7494826674947f22b4920aa2748f9162848ad984f4890fd49487a49d747ec848d47cbf68147c77b774775d45847662d0e470fd2bc4700653846eb9e4d46c0f6b94695c573468fb42f463f7de1461ee3f945f541c145ebc7d445d8ec2f45cd20d545bf9dfc45bdda7545b084c345ad915645a0a56f457296df45715c37456f6e67451431a6
  | 6, 10 => 0x559d74af55954844556c01fe54e0e293549c6b2f548f5ffa54341ecc542d0d7e53fcd6d653b6c012536a86325363c8275345dd7e530cb3b452edac9c52b1416d52adc3c752a7e7165291ffa35280a6f05202bd0451f4bec351ce90bf51cb147351c4ee765183c216517e50005115cfbd50e2172f50d9be5350b6b30350790f265049f760501f154c501dd5ab50026b9f4fd4a9d74fa9292c4f8e32e34f85b29f4f56d4db4f5259324f5199564f450abd4f3b76724f384f124f2cc5764ec929fa4eb7a65d4eb1a8aa4e6560284dd9d8bc4dd65d884db1f9424dacbfe74d6c80084d605c294d3b76774d1a39c34d161f204d15cd014ceb065c4c89cfa04c6e8fc7
  | 6, 11 => 0x5ff6bcdd5fd0dee95fafcb415f821dc75f47b3f95f3dc0b65f32b75e5f200fbb5efde54a5e7365b95e3005405e2ad3935e1d44b05e1246ad5e05ede15dd695665d70bcd55d4eb48c5d169cf55c9c145d5c1e8db95bc584c45bb4a2405baced635b9cf5045b8951055b6e1b275b083c7c5ada11035aa7ea2d5a866d6d5a7161d65a4954de5a38622259f957d659ba33e8596cacad595b8f7f592f25375910d8c9590e81e058f064ae58deddcf58d3158e58c4cb0f58b5c9d8588b0df7583577ed582b078f5821cf9757ca377c57758ce357614d09573eb996573eb5d05701267356f97eb9567ec68c5646b64d562a26dc5600a49855e65bb455c76c0e55a2865c
  | 6, 12 => 0x69abc669699cd107697a82f1693fc9ea69378f3e68fb0cec68d3fc0768a0cdff6888bcd3682578886816db2667f9de9067ef0ea067c19f4867ad30e966f9edb1669102eb667de2e6667daeaa6666dc74664ea613663f92a4663aad9665fc072565dab99965d0a3d865ca7ef765a5e81c655bbeab6522410c651aa8af64967a236481377c647a1d1764458f3b643b7e2a6434fd9c6427abb7641054e863ea5ffd63e02b2263a9af9863a539886358dad962c09cc36274ba25624a60d0622d1044620f562461ff3aec61dcdb6561b8373d616ad6cd612dc7736103ad1860e3fb4560d21a0760cce30960ba511360ab55ce608615b7605c756d603c9ab6603297cc
  | 6, 13 => 0x770573157705250076d1c53b76c67e8f76a4ac2176624c7b7659ac6b76192432759a9bf97551b7707548ab18750af48174fff23b746e34ba7454483f73c6f366735bf56b731d1299723474fc71dfbc7671dcf10e71b2bd01719aff787132935570e54dda70e3721470d40adb70abbd7c70ab7443707a42ab706953976ff5cc8c6fd23d056fa992ac6f84e9f86f521a546f4405546f27c8d86ee903246ee2a9f66eca3d306eaf6fa36e9323da6e730a6c6e2a9c3e6dcfc16e6dbaa7c26d8fbfa36d7d85bd6cc9d2026cb2bc186c8815b16c1c0fcb6bed62dc6a9193c46a6c73d46a4ff6426a3724176a2c69756a00182569dbf29569d1430b69be318a69ac5d59
  | 6, 14 => 0x8609b88685bcb4e685b617a78576946c855faebc8513088184dbb36384a5fdf884997640848c20078473ff378462fab683595e8182a76ffd823b139f82313e7f820fb05281f728af81c0355d8199a64a8112a1c580ac3c668077e1a58075473d806ba1ff805354a28001b3697fc98cc67fbaf07a7f0e61d27ef9b87c7ee9505e7ed792ea7e8f0f397e7001bc7e2ceb177dfe037e7df0acd67dd902e87dbfdbf57d991ba47ce565107ccc4f5f7cbe872b7c2561697c02f0897b754b027b597ee87b3e03167ab272337a8c166f7a88a8f47a84710b7a2fde807a0d45bb78ea5ebf78dee95778aa91a77835483c77eeb3ff77cf2b9a77c25c927741578e772f56c3
  | 6, 15 => 0x9442e2f4943bb252935ce4609359115c92fe4e2892d6926b92d1b51192c988b992b8a635929d19d29284610092739566922eaf8c914a00fb9108908290f8d48d9046c04c90364a40902ee17e8ff3b6008fe113f68f64bbe48f1df8f58f0c42bf8ed9891c8e620b7b8deda76c8db50cd18d99ad0a8d3148ec8cd69a938c83f8ac8bfdda678b9191ae8b816fd58b4762898b4597c98b32a04a8b21b6708b1316088b0949aa8a98989b89f341f789e7fe1589494df2891539c98906aff288f1c89288cf05b787968b148751f0e5873aa938871d08cc8715513f86eb0e1586e09c9386c5c08c86c28f18869b1a258689eef68653632d863e8df1860cc44c860cbc9a
  | 6, 16 => 0xa00b92559fca45639fc48e2a9fb962df9f855c839f4583279f2d7bef9f1f5f1e9efc99819ed165439ebbc3fb9e9d53929e7b792b9e78a8d49e6f956f9e21ffda9de5d6529d8ef5799d40fb9e9d1482589d01a7a99cf0c7a79ce3e2039cdeac879cbe94699c9a718e9c6dc9c29c5980089c1879679bd79c599bafebd99afa99499ae3f94e9a6493579a13dc1c99cb3bf5994b0690992facc29921664698a91ab89874d695985b488097decf9797b0645797a41a7997a0fc31979de8129790d5bc978c849c976156b3975466609718b1139712f78996efbbeb96d44580968e5c79967f6c9295b86a16959fd6a294f0324294cd9c0b94cba56894b0bdf394721966
  | 6, 17 => 0xb3b32d8cb3a21ea7b3520403b220c45ab1a3da30b11fdd3bb07abeccafba7ce7af09b02fae1bb934ae159b0bad9e12c2ad67e6d2ad479cfcacfddd14ac9f28e8ac85ccc6ac234649ab68348bab5d056fab261b9eaad46931a98e952ea97e2a1ca941a11ba8dcebcea8d64b43a8a3a1fda7dd6ef3a7b49738a7b150d2a7a461b3a75a1b5da6a6bb5aa67c1c95a66a4e0ca64e0da8a6324e71a61a590fa615f95ca5f53b71a5d6654ea5cbf150a58fc22ca503cea2a4e5cfaca4dd7e81a459e054a318b0aaa304cd06a3019b92a2c8fb70a27d9a6ba248c500a1fbc160a1d307eca1a98f88a187c23ba1659b5ea099e5e9a088c8bba07e329da0474fa5a01cbcfa
  | 6, 18 => 0xc79a7315c74b6eb9c71375abc6e534e9c6cf3312c666839dc5bf74dac560da41c51f3e35c4c88b2ec45faa35c43091afc3f2941fc3ee49a7c3abbc83c317a23cc30cee65c2867e5ec268028fc2596589c1cecea6c17c4a4ac1660499c163dd84c08f2109c03e3912c0365336bff883c9bfcbf43cbfc30985bfb50dd3bf21d3b6be6ce4c8be3b8545bdc63b2ebda1557cbcd8682bbc57d1debbc468fdbb91f9bcbb4a859fbade4529ba6cfbd9ba58aa12ba0fb9d3b9eecfd8b9bfc0bcb961ae38b94b6165b90b1695b8f21cdbb8dcd45db88e7d9fb8817721b8065222b8039d1fb7dfac50b78eac39b624d368b5f1e438b58631e5b4c4ea7eb4896e06b4473421
  | 6, 19 => 0xf04a527def206f5fee358b8ced559ffbec9e12dbec781e65ec4d819aeb2cba45ead69ea0ead172f4e9b58c03e9744500e93c9ddbe7aac1c5e68996b0e5e03275e3de8d89e3620571e1ee14d3e1b79949e16488a5e0b36170e0798811e058267ae0263539dfeac8fddfdb59ccdf8881bcde66fa38db68eb8edac6ce8fda7fb1f1d8d82e45d88cd0c4d88a7091d830f2e6d8172687d7d93fa2d670ba5dd530cd1bd50d5121d49b80c5d266cc1ad26519f1d1207b33d112f85ad0f32546d0323828d00b47e1cfb11723cf993659cdf897a3cd9a0b5bcc8cb90ecc0e6fe5cbf5fd9dcbdb6ac9cbb21133cb7175c0caa3dce8ca438b23c8e32e59c88c7c80c7a494d5
  | 6, 20 => 0xfe4a2963fe23783bfe197c94fd93582cfd92c49efd3c7998fc989a20fbebdfecf9654372f930b3e7f7286e1df70d2403f67be79df55be01cf51610bcf4bd65a9f4ac8325f0539d12
  | 7, 0 => 0x1fc573c41f7c0f2b1eea002e1ee62d651eb9d5f81e20ac6f1dec13431bb1da701b5608241a9e1ee919b565d919a66dcb1992754e1943b97d186c5dd0185a2a2b1816456817b655ee16bfa5e916463ad9163958e91619e36c15b533ea15ae8ff1156fc061133c174a13281ecd12a1467012777e3312461eb011b6feb811abeee7118c6b431110da7011100f4410b53ee2106662df0fc70db20f9ab6450f0569e00df60a700da2fa620d4089fe0d3a6d8c0caf43010c99170a0b1203990ae763060944073408579eff080324a10718dce906c15cd706605fe6064f7d62059b0b8a040787cf03b345850381888d036994cd01dd375501ad06c9018fa1c0005183e9
  | 7, 1 => 0x42275fbe41d8791241add2ab41453e9640d4c2e94082b7d04031f7c54014b6a64003d4223fe85f393fd77cb53f8c99f43ea55e613d8f87223d76e5f83c04803e3bb55b303ba36ba43b4d48c63a5fb8e938fce69d38eb2da8389af75a38289a4e370f05cb36fe234736fc7e4e36c831cd364db46035c232b434ab6a4a3490b0e33484217c345551e23441efc133f562683330c95131c95a622fb477982f6c03422eb68aad2e57c6452d4f1bbe2d0b3c932bcc83902b6896532a9c8e8b2a7fdd4329fd525229e206dc29186e5428b7b11127dd5e9b267fab5425f45a0a258313ae2495b66f23bc3a9b23777857226651e721db51da214c664420f4878d204ce38f
  | 7, 2 => 0x69be318a69ab8c82696f52e96769268a66acff7665788c1265460bfc65007d2a6304fc6862c4cd1061ad93cd616ad6cd60bfae8a5f0e35915e17858c5decdf255d844b105b9ef24d5aa8de4d5a7c86e05a55580958aaf50d582b078f581a250b57e2781e5645d976552343ac5467a6c853dc7c3d52feffc1528e1145523f3cd552013f2e51a32d725157cf37509a8c835089a9ff50071d664f6fd5cb4f6c36f74e0866dc4d6c80084ce1e6e64c93db9b4c7fd29a4bb708f84b4bde274ad47ae34a86810849656ec4490f2e31490a7091488395094822e58747fdffd546d25122463c5ecc4612398b4563143144661717445e367d43df3b8f42348857422df7a8
  | 7, 3 => 0x9d20215c9d0f3ed89b89bde99a47addd98532ea098029d5f97a0fc319774de7896f7d6d196cb22e996c7b56e96126d1995ba35b49578a35a93dd575c93bdb5d9928f593e916e546f916a777190f8d48d8ee57db68e9b850a8c8569708c7b4dc38c26b56e8be7ff488b32a04a8b03fdee8905b24e88911e0387e10ff6879923f1876dc0a486b9d3308634cdb685fd3e04857d86338337133a818518767f28e16c7e29b78a7deca0477db42a847d1800dc7cb5547f7b35d1fe7a8c166f7a88a8f4793996e07811912076e7eac776bb935a752b6af7728c1fc37284e5f0725c78906f0a97d76de239ec6d4e52e86c5211896c0304246bf221a06b5a17776b2eb42a
  | 7, 4 => 0xff679edafab9f06ef9fa4c6ff930b3e7f89ee378f67be79df66b0519f5a862cff4aca09bf2cf5b43f22af4d0eff19a92eea23994ed559ffbea4e3e79e4f63585e36f554fe3289260e2d339aae2c25726dc5800a5da3f6721d9c74e51d86d9421d7c1ea25cfbca813cd81564cc4e163c0c4193c32c17fe893be623699bdb6f6c4bc7c23c6b90b1695b6e1c6c4b6cb362eb38cb732adf05bd0a962e3a7a904a889a8270bc2a75076e9a6c29ad1a62ee4aba62453c0a544bec8a5170262a4e5cfaca2c7f440a2c23fc8a21ca4bba1bc92ada196db97a16944b8a1460fe2a02e17639f91547c9f5840cb9f475e479ed165439ec973069e9f8adb
  | 8, 0 => 0xfd6d7d12ef945754a21300479c08994085d3f3cd8159b5297d2307bf651aa8af4a8681084a759e842957f7c71a38d8140c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x226081460000000110388000000000010808000000000001000008019240200000d1200804002a12203180000953400a300000000301440000000d10088040000000400818000000000002000002801440200000c90188040000000050810541102806400000002008240211054060290002a2402424a000000001802201422a04280480048540490090000000000010818000000006102000000000000995310123150032a4202442a006508504884400ca9900919280000510d1028c000040822051800548404885400
  | 1 => 0x2806890a600000004003880400a0908051800000000006103001080910a6000000000000000000101403180000002000e20100122480826000000000028410006402464980000c4048c5300000000401c40000000020388000000102051000000000006104001220100c6000005412204c00000008264100000001040a200001924080c6000000002038804006281407180000153400630000004420146000000002028800000020864900800000440a200000006280440200000c9008804000012203100800852040e300
  | 2 => 0x1088010a6000025441210c0000001a2421008005520448300001a28010a6000012448038c0000a8890031800000212406300000a22801460000000c9104804004200c0518000000014c920100000629904000000006038804000881403180000852100e300001a2680146000005412104c00000001407100000002040620000000208804020000091008804000500c071800000021006201000a228102600000001232480400a00920318000149104063000028a6499060000000050108040000188071000000030406201
  | 3 => 0x12a030146000050085028c00000002420900000840280e3000012a090826000020406038c0000a010a0718000000048842000028a4081c6000021050028c000040a08649800000a04841300000000101440200000410188040001014071800008521002300002a0428046000035485008c0000050a0071800000020006201000000800c402000000002840c006499003180000d52040630000000000000060012450204c00000000c07100000004100a200001aa429086000021490104c00000000a01100800412140a300
  | 4 => 0x2282099260000340d1028c00008a88264980000003140a2000002c4081c6000021412210c00000020a6490080000048c4200000920301c6000021412204c00000019264100000c8410c9300000000100c400000000a038804000898203180000854048430000202248906000000011018800000000024081800810180a3000010a2090860000514c9120c0000002020510000000000841030019220814600000000a00880000a2992031800000232406300000002801440000254d0018c00004a80c07180000850080e300
  | 5 => 0x20988400001040a038c0000a21020518000015048853000010a689086000000012314800006482440980001491040e30000000080144020000806038c00000000805100000153400a300000004081c4000004485028c0000a21920118000108048413000000009102400000000000840800000000308080000018022000000028804402002040a038c000048920031800000032440201000000100c40200000d010480000209080718000081420c5300001aa4281c6000000101324804000100c05180000553400a300
  | 6 => 0x1a2209086000015490038c00000000c05100800000000e104002902081c600000000032041000a418a0318000000140022000012a6201460000314c4028c00000b08207180000d51040a30000082288146000001890038c0000a210207180001443240e300002906888260000214c5210c0000000a001100800d52100a3000018a621086000001812204c00000899205180001453200a30000202429086000025411018c0000288820518000000314c4200000006400c4000051081018c0000a2192031800015120406300
  | 7 => 0x292608146000015090038c00000002460900000161400a3000028a4080c6000015490018c00000018803100000000004110100000680144000032412104c00006280403180000111440a300001022400c600000000a0188000000190011000000001480201000144801c6000050485210c00000008207100000d524406300000226480c60000000d02048000000010051000000024006200002824880c6000032485320c00000000062082000000140e2010012a2801c6000000080008804000a814071800000030402201
  | 8 => 0x1aa420046000054441028c00000010a64100000150280630000290208146000030500324c04000018a03100000112100a300000002081c4020041412204c00004202440980000d104841300002824201c60000514c9104c000000190071000000224406300001080101c6000032406028c000000024429000014021484300000006880c4020024441018c00006280c07180000001040a2010010a68108600000001101880400000a007100000850180a300000004201c4020012012124c00000a80c071800005504881300
  | 9 => 0x6810a40000000002004040000082031000000034481200000006489040000000d1214800000018a40900000001440a2000000000004208000000003840400001200710000000000c1101000000000820000000851048000000000648808000032402200000006281c4000000000320400000020242100000003040a200000002400c40000000c9028800000000062880000000008110400000408904000000000010404000010a421000000001006201001aa4201c6000035490104c00000002042900001502140e300
  | 10 => 0x4098a400000004001880400001a220900000000000d104000000018a202000010131480000000a0409000000031441200000004808240000000c1018800000000020080800001200e200000002099240000000000084000000092409000000021002200000000001420000000840388000000000620800000000041104000004898040200000c130080400000000308000000414c8200000006480c4000000000038400000018a01100000000400e201000004281440000000c92048000000122031000000000005101
  | 11 => 0x6201440000000c42108000000000608820000000084101000006498240200000850388000000092011000000032449200000006481c40000001001248000000208649000000012406200000008418a40000000c5210800000000040880800003040e20100000428044000000101120800000020042900000001244820000000209084000000051204800000020a64900000003240e201000000919240000001013248000000122621008000034484200000006889040000000000284040000122209000000034406200
  | 12 => 0x9020000000003004040000000248800000000085100000000019220000000002044000000000620808000000084100000000008220000000c532480000001824290000000124c42000000000012200000010121480000001a04210000000424c4200000006488240000000d00088040000192629008000031002201000006800c400000000030440000001a20510000000314c4201000002481c40000000c80288000000182421000000030002201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x58140a10000181e0e00034160c02024080b0501812090401c0a05030140802018080200
  | 4, 1 => 0x2c0811
  | 5, 0 => 0x150a4501c138984a240488c44211007c3c1d0e06c34070906430150b8582a140484c2409
  | 5, 1 => 0x2288888431810882401f8f87a3c1d8e872381b8d86a34198c8620c180bc4a2e16844582b
  | 5, 2 => 0xd830445726958aa420e05c601b28150a652289409e4e26930963a259289248238e81246
  | 5, 3 => 0x329a8d215239a0ce66329906c1b31830280916188c24b3017cbc362e884b85b28168b258
  | 5, 4 => 0xa0509a793c1dcec751e1d07825399c89408389c0426f371b4966c049ac42221e0c87421
  | 5, 5 => 0x3d149061441195026a400e8fe7e3e854f47c308d8367b049e84a300a19c36110e994245e
  | 5, 6 => 0x1e23d1c8d460e01821040d916260913874884504874890487c0e671e2206c4943a190a84
  | 5, 7 => 0x4f2386c9d4e26d34992588530320425c8496250212a3a4a12d263c2e0d89692489312002
  | 5, 8 => 0x2529d4c2652979480f28138182e518840e1c5108474250b86d42a02912874094f9bc3842
  | 5, 9 => 0x1d2dc12075b0496ab43d2cc103a0389564a012ac560af572b558ab552a404a8119281288
  | 5, 10 => 0xe2f9067226928e2bd062f1763c1d06cd8090bacd740915174120712ae41252322e0ceb6
  | 5, 11 => 0x638946c124731878c5561f464c41712cca4b2519d107a61a6984521a12d824c07b017e7d
  | 5, 12 => 0x6815c60881e0c0440910918e46f4192c9a2867b399acc1d0dc9609388719664653259066
  | 5, 13 => 0x12948be9b6c35cd62223055ac4a1e35464a912a6c64491e2f0a29b6a2b9a6363e989a4d1
  | 5, 14 => 0x32b81944b5b1c1be824992874936f129badc6d91d5c22150249621193689ad9048845414
  | 5, 15 => 0x74024cce7121a8ca15730dc103f3f385cae4328e874147199c844a70b884a50250f1c236
  | 5, 16 => 0x1e01dca30623bcbeee25030124676bb09aeb150f0424a10825d433352d08c2144119d209
  | 5, 17 => 0x7c108961c393ddecf57a26c10361e119ac65038e878f379085e2704f20860f0292203407
  | 5, 18 => 0x34939fe3a6e1c036157f3f4421110898ce3a7e195da4a210f0a4520bbedf44a04be44452
  | 5, 19 => 0x1e2b8a4881ac18781c77414a0251b412066a0a81c28461dc0a021180138686c7098c607d
  | 5, 20 => 0x33918944810c30ce0f22884363a10b56163a852b442220981d148a03850181b848b21107
  | 5, 21 => 0x1e0ec13143e86c786108a2227125b445dac70dbc8751087850d4670db9478520e43a1a42
  | 5, 22 => 0x40a0a3519538f2301525928283a0a12438678bb8c791645124128a09129941b0ab682915
  | 5, 23 => 0x37c7c84a71b054ca21170e82a3a33024291e1d2695e7a778b19aa119474791c8db1c5c21
  | 5, 24 => 0x228c8bf0c25abe49232326910141d020123291484104690030fa49092bc74650e0944246
  | 5, 25 => 0x1203a382f14e6a
  | 6, 0 => 0x76cb95a140e01c38ba32cb658ad95ca86007124a64e1433874432833c9c742c934951c07
  | 6, 1 => 0x9c01e68099b8da5f3656a543b359a076662c55cc910265999e3267291343b310e9f6612f
  | 6, 2 => 0xecc52b050481e7cb32501ccb3d9e4ec10e803ce8133a9a01e753533cae632b269f6721d
  | 6, 3 => 0xa3c148d31a30709b45a20b2861ca119c754149be2781d941f55f050e0500f4004cfc652d
  | 6, 4 => 0x3a395e3a185364c1c9bd0298170eab46c24328c9f305a5870983c10cc694eda48700f48
  | 6, 5 => 0x1b4d95a1d98d465f4e1852e63500e4d83a2425d395d2b7c0720b400ed055b4f1853a62af
  | 6, 6 => 0x49d5aab0598d3a635404cc6552649a0c8c8e0d81df06761870cb53992bea53557ca64b38
  | 6, 7 => 0x35238364dad4967d4c328c09a22acd615a6559abe4cba26074594d0ed5c741456d1a6d19
  | 6, 8 => 0x618f1e40704d7a783a1e2b4121baed4256b39b8703b5056d74fb5c0a5066a26a6ab6b607
  | 6, 9 => 0x41844cee09e5855a1d338f0ce67185800f41121f5275f1655cce07338700e0793cc92a24
  | 6, 10 => 0x4ab42f2f19582bb5b26a56cd059f19cca241b594783c260ea6607b20980f6398d88741d
  | 6, 11 => 0xb6824496ca981ed76aacda6604b5699ec44c985a03a1c3381e56260a0c257313eacc7967
  | 6, 12 => 0x76ab498311b19eaaeda0ab4614ea1cb4754956db9893c33d840f5157cf2d01c26d242e67
  | 6, 13 => 0x76ca028ad039e0ce65a9896de321d070ce95931958867ac8243b3b0b89042e8a50b0cf55
  | 6, 14 => 0xe81e8c14264d1d0b3a3dc412079e0d8ceae47554293d038700ef803872e10549bde6c22
  | 6, 15 => 0xa05d2b0ad110eae6b376d8aae521d0503b4fa70745543a72b6904d150c89b72618266267
  | 6, 16 => 0x1d4c438f2b501c3a6776934cf4503bb43a246d4c4fa931d5580e30038aab60733ab43807
  | 6, 17 => 0x56d85663c33d92ef3147046a22cbb50d5c67b05d6b61d56872d03a180484c07328d9883c
  | 6, 18 => 0x56d1a5493568524f551d0511d40aed6ef1265685ea465b201c636aadabdef26a4c36b64b
  | 6, 19 => 0xbdad26073399c957aa9bb51c4b92cdad136250d812315699d5ac49b466eb7966ab45926
  | 6, 20 => 0x74076e54903ce8ce07a08c6f8120a0f012099b0747959968c8754d33cdaa37b1d3103936
  | 6, 21 => 0x18090483aa2dccce1c338b0fa1c76ae8ce241e5565067395c6fd724a8480f7d989182936
  | 6, 22 => 0xeab4ce140ea725ebac03c9114fababe9007132b4383a3eab6641db005df26733a56fe4d
  | 6, 23 => 0x1b19ccf36bfa3af5569c0eaba677c55a6c1cbacf8faafb2874984d0e4da1a3662604583a
  | 6, 24 => 0x160e9f15d3edb5da3cb560d1d0d32936c8070e19d5b7c26872b63a33d266b5b0e0f2f582
  | 6, 25 => 0x33891da30578f28549934c704ad1d5384c14545555af7621f4cf250e5b3093a98d407541
  | 6, 26 => 0x959f5da4d9b20e996d1d4beb21d568730b6103cc44c26a54d82867b78743b3141d2e9336
  | 6, 27 => 0x399c6125b4cd098144e09ae76fba4f05531049340e2a9cd715a6703d1823720e99d5a2c
  | 6, 28 => 0x98be00f46ac50a4a67c419d0630ac0b2f417c38eb0d499f24c0e939a55c7867c2cc44932
  | 6, 29 => 0x982cc101c25508cf1db0d19f17a568da4a95b65309a6733d065c8857ab42e3aba0f2555d
  | 6, 30 => 0xa5424c1203876db371d62462a712df1382603cc6f12682d3c0e1d26dac9b25038eb0e14
  | 6, 31 => 0x328b074f87436b16ad57929e555625bc3a07b0e2838b341936f561ac9304a1c0e496d61d
  | 6, 32 => 0x162eaa4a7296346c561d072693c0e5483b34538524af82619e68ada63e0cf55039031951
  | 6, 33 => 0x7c2b4ce24194e1f1314ad48cf7c190f14e30babe1f1600a2cc2f58928c29aafc2cd11157
  | 6, 34 => 0xaacc66267970c6b3619551c603a0e196aa93ad936d7251d4c1661d33be15a1d4e1aa4b77
  | 6, 35 => 0x33d5498c433d18581d25610954c33932d814b0df5db7a191f4741c04876aa1c2619e6c17
  | 6, 36 => 0x328f8cf36addd064460e2725d31a10e84c070381ccf3432cd8297292870135f9a4d5337a
  | 6, 37 => 0x790c8fa14be99c59386e518ce0733cb4653112d643b591d5b6a58e3399c8c4c0a1e15b60
  | 6, 38 => 0x9d5ab237db781cce0756d54486718d855b2c0b640ce6a0eb129207c78866c073c0e88d6f
  | 6, 39 => 0x25b0df21c3381c0f62039e3253d92bb6be3a92d5f1d7a33e300f310a0ca4e1c568b04207
  | 6, 40 => 0x2c92586d8a9d500e0ea6d46a84c464f8a329c2f17
  | 7, 0 => 0x970728d961d4a70d52a7d180f96338ea9f93cbe54ce67a68732d460e657299356d240f4f
  | 7, 1 => 0xcc07327340e51a9393a919e934633d180f5533d4b2c07a301c3807a35483867a4870ce1c
  | 7, 2 => 0x3d183952a4d1b2755a4cba8c070e19e9f49cbd1a8c07a78729f971d66439490e65f2d94
  | 7, 3 => 0x56e5b2d291d01f2f34948730c1ca48732b98c9870cf46cb0729396cd5355a670e6629a67
  | 7, 4 => 0xcc5340f55ca6629207a301f261cc98e8741ca95240ead98d368d40cbe4f2ead0e4c4cef8
  | 7, 5 => 0xa4d368c1c975187407a9070754f33d4b2d969487253860e6595b4fcb19e9f963399c754f
  | 7, 6 => 0xcd8700f49a96507593568e80f469a618cf499705253860e01f0d4da7d368c670e64f299b
  | 7, 7 => 0x7c6626c070e01c29867c61a9331a34b8395bca01f0c07cb5366d940ee503a67cb5366d94
  | 7, 8 => 0xcb8703807c35243867a366b29930a01ccf9603d1a521cca54b2f860e4db30ada7cc43993
  | 7, 9 => 0x741ca301c3936a35573186cc073301c0e0729e3a9b51aa407cb6626d98ad81e6c3a
  | 8, 0 => 0x3a0e0e8743a1d0e8741c1d070743a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 8 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 2 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 3 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 101 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 101 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_560 : ∀ i, 560 ≤ i → i < 566 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 560 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 566 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560))))))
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
private theorem z6_656 : ∀ i, 656 ≤ i → i < 666 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 656 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 666 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_128 : ∀ i, 128 ≤ i → i < 142 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 128 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 142 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 14 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (14987926781380180922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126458__k11_aux

theorem PEqualNP.Outside.V_meta_126458__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987926781380180922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987926781380180922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126458__k11_aux.upper, PEqualNP.Outside.V_meta_126458__k11_aux.lower⟩
