import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130563__k11_aux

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
def goal_11 : Nat := 0x77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x770c770c770c770c770c770c770c770c770c770c770c770c770c770c770c770c
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc77cc00cc77cc00cc77cc00cc77cc00cc77cc00cc77cc00cc77cc00cc77cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcff0c000cff0c000cff0c000cff0c000cff0c000cff0c000cff0c000cff0c
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffccffcc77cc77ccffccffcc77cc77ccffccffcc77cc77ccffccffcc77cc77cc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaaff000000ff00aaaaff000000ff00aaaaff000000ff00aaaaff000000ff00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc770c000c770c000c770c000c770c000c770c000c770c000c770c000c770c
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xff8cff8c770c770cff8cff8c770c770cff8cff8c770c770cff8cff8c770c770c
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xaeae8c8c0c0c0c0caeae8c8c0c0c0c0caeae8c8c0c0c0c0caeae8c8c0c0c0c0c
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaeeffcc00cc77ccaaeeffcc00cc77ccaaeeffcc00cc77ccaaeeffcc00cc77cc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaaaeff8c000c770caaaeff8c000c770caaaeff8c000c770caaaeff8c000c770c
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (11, 3), (11, 9), (11, 10)]
def r1sG : List Nat := [0, 0, 1, 1, 11, 11, 11]
def r2sG : List Nat := [2, 8, 3, 9, 3, 9, 10]
def mpG : Nat := 0x7f
def pool6G : List Nat := [12142057226754]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x68659dd021e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa00505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9a70d326883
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
  | 0, 0 => 0x3803e1c3e0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1443aba9e2a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (24, 8), (26, 10), (16, 18), (26, 18)]
def r1sG : List Nat := [0, 0, 24, 26, 16, 26]
def r2sG : List Nat := [2, 8, 8, 10, 18, 18]
def mpG : Nat := 0x3f
def pool6G : List Nat := [28699407811074]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (6, 2), (7, 3), (11, 3), (4, 12), (5, 13), (6, 14), (11, 9), (11, 10), (15, 13), (15, 14)]
def r1sG : List Nat := [0, 0, 1, 1, 6, 7, 11, 4, 5, 6, 11, 11, 15, 15]
def r2sG : List Nat := [2, 8, 3, 9, 2, 3, 3, 12, 13, 14, 9, 10, 13, 14]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 3
  | 4 => 34
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7160256c6c335c1a2b0cb8b3
  | 4, 0 => 0xffb2bb38f5162e02f320d3caec162ad3dda4d552d09aa7e5ca7ea1d2bdc329b4bcbbc5bdbc66d40baef72980a0fae5aa9c77ee4996e0c42a94c51dbf8052d4d17b9564e8793384525d53ac4449b13a9a46a4896c35e79d2531fa6da827969dfb2001c48e1f3844161cb7e44e1b9424ab18e2740f132589eb11004625094d85be088a973306d20bb7
  | 5, 0 => 0xfd8d7772ef2c2d88d5ebc126cb5d2961c43dd8e2770e408c61952de6612867f55a09177640208292366ccbf522bb940816bd3049129291b90c3cc1b2
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaff3333f3f38888ff00f0f088cc00ff
  | 0, 1 => 0xffaafff0ccc0aa00faf0aaaabbbbcccc
  | 0, 2 => 0x8800000faa88fcf055557777ffcc5500
  | 0, 3 => 0xeeee55ff4444aaa0cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3290c620988203
  | 4, 0, 0 => 0x18912418907419546472140488c4441891041208047890c470d4641a1aa41218041ad0c41ad0a4189094120e04188864
  | 4, 0, 1 => 0x18b8441891b41891a470d19488b0a41891741a1564128c041892641950a41891541d10a412260470d04418a66470d0c4
  | 4, 0, 2 => 0x18986470d134
  | 5, 0, 0 => 0x625190624614a01891341890a228c4853140e1a14911890a500c4822006243106242a6a312146518b885280485011e31214a3121405
  | 6, 0, 0 => 0x1890a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc18fceffc60f1033b0f9c03bf
  | 0, 1 => 0xf5b3ff0f9c3c40ffc3d6cf7bfe70
  | 0, 2 => 0xf10000ff183ff00a4c39ff9c0000
  | 0, 3 => 0x3f7c0efc210f583c40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f558ade28064fe2b38001d4075
  | 0, 1 => 0xffbbf8aa801508de2156c57baa75
  | 0, 2 => 0x7555b3b80aa4ff9bfffea82
  | 0, 3 => 0x3f7dabdea115422a00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xebcf1a94e47242fddd52f27ed765aba7bcc3d395b5a483169a070b5180d7527a7ef65bf272589be959359c2e5928e31257e3d3b0512186813dcfb88b31872cc6
  | 5, 0 => 0xdb2daeb8b37f3f509a7ddb1072cf6ba857e3d3b0365e6ce42c89b5bf251558930fdaabe907006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x401008010006100000000a10002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x565b0b443488
  | 5, 0 => 0x12492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_11

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (6, 2), (4, 12), (6, 14), (24, 8), (26, 10), (28, 12), (30, 14), (16, 18), (22, 18), (26, 18)]
def r1sG : List Nat := [0, 0, 6, 4, 6, 24, 26, 28, 30, 16, 22, 26]
def r2sG : List Nat := [2, 8, 2, 12, 14, 8, 10, 12, 14, 18, 18, 18]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7a2802e
  | 4, 0 => 0xecbe9476c84f0f71bb1a8375586372363bc9e20836044e10
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaab55115512a800000505050508888888955540002a802a8051515151
  | 0, 1 => 0x15401548888888d5505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x243a42149428134143742614415434
  | 5, 0, 0 => 0x21434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fdf49e059cd54fe09e07bf
  | 0, 1 => 0x61f2abdfc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fffff000198f55e001fa1ba
  | 0, 1 => 0xe050aa1fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91ad69f77969d5859a34c5e7fb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_11

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (24, 8), (25, 9), (17, 49), (25, 57), (32, 40), (33, 41), (33, 49), (56, 40), (48, 49), (56, 57)]
def r1sG : List Nat := [0, 1, 24, 25, 17, 25, 32, 33, 33, 56, 48, 56]
def r2sG : List Nat := [8, 9, 8, 9, 49, 57, 40, 41, 49, 40, 49, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584833544]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x795c82fd
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30303030000000080808080808080b03000003030000c000c000c000c0202020200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc01bae3ca2c180
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0dbad30aefdb0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_15

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (6, 2), (7, 3), (11, 3), (4, 12), (5, 13), (6, 14), (7, 39), (11, 9), (11, 10), (11, 43), (15, 13), (15, 14), (15, 47), (32, 34), (32, 40), (33, 35), (33, 41), (38, 34), (36, 44), (37, 39), (37, 45), (38, 39), (38, 46)]
def r1sG : List Nat := [0, 0, 1, 1, 6, 7, 11, 4, 5, 6, 7, 11, 11, 11, 15, 15, 15, 32, 32, 33, 33, 38, 36, 37, 37, 38, 38]
def r2sG : List Nat := [2, 8, 3, 9, 2, 3, 3, 12, 13, 14, 39, 9, 10, 43, 13, 14, 47, 34, 40, 35, 41, 34, 44, 39, 45, 39, 46]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 27
  | 5 => 295
  | 6 => 202
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x174a2129
  | 4, 0 => 0xfdaa6f1cf743abf9e305f071d56ff3bbd2d60b1dd03147a0c82fefd5c1440c66b180bcf4aef8cc61acc47fd6aa642ea99a223da29715b9da823f2b1b74e741be5ff27b325d472877519ec0c743cf7f12405ffc0b3e463830287ce984230dde7816facf5f1049e68108c4963e
  | 5, 0 => 0x30cfd21d30cb70143067b25b3029c4c72e4fc5ed2cca1d522a05c55e299040e92847ab8a2838446926a805ca24fa53742460e883241bc66b22222721219451131f95e7c21ee5d9171e8a96d01e0629901dee7a9c1d8e9c481d4209d41bc9bf551b8af34b1b64ce531b5333741aa6f51a1a79a95f1a6894871a54bfdf1a0220501979372e18fcc35f17e430ae17db246a16e96b4a169a85fb166a8fff163312ce161b5d491510fed213ee7a0413cc57db12c15dc71265ac17112f477a105835600f3c15a00f20ab7c0c7dd5fc0c678d7c0ba16f5c0b871e880a3e437e09d1063807adea4006bd446704048be203df5a6803c40ae502c4fb2f01bdc441011ea060
  | 5, 1 => 0x68bf73a268ad80c3688b6ab8644160ac64175001638bcb0a62a9565a6247a64461e303766166ce16611226aa5fd6d4a35f9de47a5f82b2495eb40a685e81c4ba5e21cc095cf636ca5be839b85a894f895a5d35a85983f2985960b3be5958a1c158771c2f586b5fe7586253a357f11c1d57708a57573bf77355fbd572552f9ff253cdb3a4532dc0ca5119d11f509d891750301e9b4fb1a4e84f40c1424e3a87504e337eaa4d754bd8492b551948f71bbd4894f7cd474473a046f6d18e46d0e47845441ba342620123405ffc0b3fc757a83fb0a4863eda9a1f3eab37e83e2c55fa3ba04c2739ad65c638312f9e3605aee4352d223034e4229131b9e72c31276d65
  | 5, 2 => 0xa3bdab51a31362bea2c9ff05a1209b7fa009e1829e105a449c6f68f19be783459bb53fb49ba48df59824741197dd9008975ac5a5954fc74a92479c9e921878a291c772c090f5ae678d26087a8bbd31948af0014e8addf9c68a6666958a3bd7e08a2428ec89b2845286ea4c8385925003856f64c9843d4245840211648393d09e833cd5ec808ef39a806a81137fad61757d71f8a17d67b6d87c8759b47a3a3fb278ac52a578470d6177e2ecb57662900675deab6e756fb461744e8909744376e47283540e725cdb3b7241166570b0f4007031aa086fef987c6f130c416f0739fc6ed965846ed6f5266ec688d96df8b9b26d7b1e896d4bd8aa6a8be7206a67e36b
  | 5, 3 => 0xd98186fad95cdc98d87e5f8ed864bf41d82c6218d45fdb92d2cfb92dd24ea1f9cfe1f5d6ce48ed2ecc80fe59cb0f10c5c9b71445c6197f3cc5245a88c4b3b7dcc489409dc444ff07c3943823c2ed928ec14f6434c1369508bfe9a7acbfb6f597be5965ebbe108a12bd5c0f4cbd21de62bd1f9dc5bcf9dc1ebcb967f3bca814b6bc6bd1a3bb7766eebaf40b4bb9ec1dfcb9aafa28b99cb93cb9844959b95abca0b8de65ccb8683b26b6e9bf3fb4caa61db4505e97b2e40a74b2c8f2bcb24ee3c8b2213450b1ef0574b076c7b5aef8cc61ae73dcb9ae52318bacf24c17ac7e7982aadc4c68a934affca6f177f0a674ab1fa54dcdb6a5047a27a49e7f3aa42af012
  | 5, 4 => 0xfe555edffe536ae6fdb80f76fbd99af9fabd5c1dfa7e330df926368df645f892f45cf358f3239960f3147394f048a2e4eefb0bf2eed960c4ee8e549dee438d4ced737a77ec9100aaec5a9d0dec2723faec198860e9118f75e8bd0804e8380560e7ea1009e7d75d6ee78e29f6e6c3eac8e6574a84e507f589e43a963ce330404de1974ddfe14a81d3e10d21dae0ed3e26db712380dacc043bda65d28e
  | 6, 0 => 0x51914969518dec9150d3c3544f36a8fa4da2ae7e4d8837c64b8a6aaa4a4e5b5d49b4a8a7472615bb46595a234617139e44e8359044653e40443e8d7142be05b73f84ea353d6e2c573b28c1d23adc66a73aad941437bfde2835ad773a31b9e72c315a125c30e710b830db26713029c4c72ac1145c2a8e380128b930c126cd203e265a0f5323f7e92422bc7a4a2222272121c360111e8492181db20a241b5235001a02205018d172881825760717fa5bd4176629e41638716614f61bf814bc681a14abc546115886ef0fa8ef620f7bb9480f49110e0d8a78630bde243f0b40e5b709dfeacd09c790d609bd6021097b22780641460f05552d3f0352024a03015179
  | 6, 1 => 0xa145a79a9dfb7ec59d0893a99bafae679b553c2b98fa57c19812195e9774e46f96690573958f6af294d83cf5915af28d907824a98f977ff88f6d2d8d8eb098a68e7b60388e29ddb78dc1bdf58a2872cb8a2428ec89bd03a7897d8e168872538e86ea4c8386e30040869b2c728592500384db3f7784021164836770ce819f81f9802d94657df55b907c986e8c7c8fff5c7be4a26a7b34c34d7b0c15be79d23b7c7923caef78fd1a207855a138759fbe6d756727aa744376e473774c1c71f6c4627167d63b6dfce96c6bf371d968028e1465d0755f643bcb1264175001626ee82d5f507eba59033146573077e955c9319b55659c3d5551b951532edde4522bbfd4
  | 6, 2 => 0xf34f8eabf07ad64bef72843cee03d179ec42ee19ebe312b8eba23452eaf55d81e9dd8801e8457dafe7827e65e645f105e412e5d9e1e8a0f2e1ccd6d3e179e4b7df16e2f0deaec489de5a4849dd076d0fdc5b3683db97fcc7dacc043bdab582fad9e1654ed99c8040d8bda17ad7c2ee4fd6b34f7ad2ad1fe8d08351f3cf73437fcde1c7e9cd6708c2cc33711ecb1ed0afcb17515ecaf0158ec6197f3cc576b900c1d923f7c13068fdc00361f4bd30e03db912fa03b83c4765b7e37ecfb784616ab751b9acb603d9b0b4931f91b2d69316af9cb6adae73dcb9ac6dc0fdab4660b2a8d0f915a892be35a848e060a835d8cba7a8cba9a67bfd7ba522d89fa49e7f3a
  | 6, 3 => 0xfd31b98dfcfb5a7dfb6b3818fb1f86a4fa8c0fccfa629f43fa30de8bf6ff7fe7f57e7fabf4e5db48
  | 7, 0 => 0xe2354b11ddfd62dfd0d157b6cec1e1d5cb56f506bcaa8a54aeeb5503a7be4e76983672418151f4be7f7c32bb7bde9db267219c70578aea25499cf9b33f42ac8c3c08d02314de6d04058fe465
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x999900009999ffff00000000f0f00000f0f0cccc0000cccc55aa000055aaffff0000000fff000000ff00888c0000888c
  | 0, 1 => 0xff000000ffffaa00005500aa550000aa557777000077770c0c00000c0c8888000088880f0c00000f0cfff00000fff0
  | 0, 2 => 0xf0000000fff0c0000ff0cfff30000fff3cccc00004444f1f10000f1f10e0e00000e0ef0f30000f0f3f3f30000f3f3
  | 0, 3 => 0x333300003333000c0000000c33cc000033cc666600006666aaaf0000aaafcc330000cc33aaaa0000aaaaffff00003333
  | 0, 4 => 0xfa000000fa004444000044440f0f00000f0fffcc0000ffcc33ff000033ff333f0000333f030300000303c0c00000c0c0
  | 0, 5 => 0xffc00000ffc0555500005555ffff00007777ffaa0000ffaaaa000000aa00f0c00000f0c0aa880000aa88bbbb0000bbbb
  | 0, 6 => 0xaaa00000aaa0ffff00000505050f0000050f555f0000555fd0d00000d0d0ddcc0000ddcceeee0000eeeecc000000cc00
  | 0, 7 => 0x550000005500ffee0000ffeefcf00000fcf0e0e00000e0e000f0000000f0f3f00000f3f0ffff00005555ff550000ff55
  | 0, 8 => 0xffff00005500ffff00002222ff330000ff33aa800000aa80ccc00000ccc0888000008880557700005577555000005550
  | 0, 9 => 0xfefe0000fefebbaa0000bbaafffa0000fffa00cc000000cc88cc000088ccffff00001111aaaa00002222ffff00000033
  | 0, 10 => 0xa8a80000a8a8330000003300fafa0000fafaff880000ff88030f0000030ffaf00000faf0fcfc0000fcfcffff00000055
  | 0, 11 => 0x55440000554455ff000055fff2f20000f2f2aabb0000aabbdddd0000dddd005500000055003f0000003fa8a00000a8a0
  | 0, 12 => 0x880000008800fffc0000fffc545400005454fef00000fef0003300000033ffff00003300aaff0000aaff00aa000000aa
  | 0, 13 => 0xccff0000ccffc8c00000c8c0222200002222eac00000eac0111100001111575700005757ffff0000444488aa000088aa
  | 0, 14 => 0xfc000000fc00c0f00000c0f0f8f00000f8f0eecc0000eecca0f00000a0f0ffff00000303f5f00000f5f0aaa80000aaa8
  | 0, 15 => 0xee000000ee00f0ff0000f0fff5f50000f5f5eeaa0000eeaaf8f80000f8f8eee00000eee000c0000000c0abab0000abab
  | 1, 0 => 0xc8c80000c8c8050500000505cc880000cc88
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x615010a40105140a40601100c40105140c40601130a406010a1240601110a406100a0f40e010504406010a0b40605040d406010c0b406010a094060801004060105074060504034
  | 4, 0, 1 => 0x6010a1e40605191d4060a0b0f40601051c40601050040201041b406051a1941801100a40601001740601100a40616010a4
  | 5, 0, 0 => 0x6082430195062f01042e52d0105040c5062c042b2550601190a0b506012a04295060801281f50608270419506010426255061004190f506240519235060104192250601040a0b50601050a215180120191f502080104195
  | 5, 0, 1 => 0x10504142e50601042825506013a04195180105042e5060504260f53938010504506010437175360105041952d010504195060104191250601041935506010504345060133042e506011104195060105322e5060801310a5
  | 5, 0, 2 => 0x608010442506010504415060804370f5390801042e5390105040a506010a1f255060105044050604202e0f5063805043f5063e01050a506013d191f506013c042e50601191f3b53901052e1f50624010a25506010419175
  | 5, 0, 3 => 0x1805191f0f5062f01044450608040a0f506010504295060110042e506050a1f0f5060113041950624050a0f50601040a175060504280f5060443190f506012a040a52d0105040a506010443425060804190f51801191f255
  | 5, 0, 4 => 0x601050a4c5060105194b50006010a0b4060131200a54a010504195010519491f5062430201954801050419506042e250f5060120281f5470105042e50601191f0b518450105195460105191f5060105040c5064501050a5
  | 5, 0, 5 => 0x39080104195062f01040a5065204190f506015143195390105191f55001050419501050414195060104432e506014f050a5390104202e5060105044e5064d0104375390105042650610191f0f50601053219506042e0f3b5
  | 5, 0, 6 => 0x601041959506080104575180105040a50601191f175060801510a50601281f25506013d04585060105571f50645051956506013a191f51801052e1f5060801043450601550437506012a191f50608540419506010419535
  | 5, 0, 7 => 0x605281f0f506015d04195060105045c5060854040a5060110041950601055b2650608191f0f50624012a0a506160104195060801044050605042b5a50604200a0f50601310a2550615010419506013c040a506243019255
  | 5, 0, 8 => 0x601050c265060110040a50601050c1f5060105291f5392c01050456201050419506050461605062401050c50605310a0f50601102e1f5060105045f547010504195062c05045e53901042e25506243d301950601041b175
  | 5, 0, 9 => 0x39010420195066601050a50601044337506040a250f5063d04190f5060105046553905042e0f5060110190a5060152042e5060105371f50601640419518011004195060801040c50601050a6350608010429506010504265
  | 5, 0, 10 => 0x1808010419506013c191f5690105042e5060105041b51824010519506040a0f3b50601050a2650608012e1f50601050a1f50601054e1f5062401050a506010504285062f01191f5060504680f50601044319506540504675
  | 5, 0, 11 => 0x601042029539010419255060110196d506016c04195061501191f50601050a6b51801050a1f5060105046a5060105280a5020104191750604190b0f518010504285062f0430195062405302e5060104430a50620191f0f5
  | 5, 0, 12 => 0x601050470506191f250f5620105191f5000601100a4060152041950601100428506056f194c50601046e1950601520437506015d191f5062f2c0419506242a30195060104200c506013d042e5060110191f50601042e3b5
  | 5, 0, 13 => 0x60801371f5060504570f506660143195060105045850601202e1f506053019635062c052b1f5062a04190f50651050a0f506080104265180110191f5060105261f5060105310c50601100a1f5060104191e5390504190f5
  | 5, 0, 14 => 0x60143191f5060105286d506010429255690105041950624014319518010420195062405302950601042e0b5060419730f572010504195060171042e506082c042b506191f0f3b502010504195060152040a50604190f175
  | 5, 0, 15 => 0x6012e1f255062405300a506017504195180105281f5060104190950605040c0f5060504290f5180801191f5060801041b50608010a1f5060105740a5060824010a506080104285060105281f50601040c255066608010a5
  | 5, 1, 0 => 0x601040a3b506050a0f4c506010420265062f04190f5060175040a5060877041950605194b0f50601042e175060476190f5060105046850601313c0a51801041925506012a042e50601050442506013d04195060504370f5
  | 5, 1, 1 => 0x60801047054601050419506017104195063c04190f5180504190f5060152191f5060110281f50604190f79506010504785065405042b5062c04202b50608042e0f5060110050a5062c52042b506013d040a506052e1f0f5
  | 5, 1, 2 => 0x60151050c5010504194950601200a1f56901050426506017a04195062401200a506010420285
  | 6, 0, 0 => 0x601050461196060105192e1f600390105041950608015104196000601191f255063801050419606015105191f6060105040a0c606017b0504196062c0504190f6060105042e266060105042e1f606240105042e6060801044319606014f05041960601050419376
  | 6, 0, 1 => 0x6080104192b606053104190f6060105192b1f600060804190f506010504302e6000605191f0f506056f04190f606010420190f60006010419175000601050457506017b05040a606013d05041960624012a0419600060151050a506080104192e60601310419256
  | 6, 0, 2 => 0x60105041926606010504196d606010419250f606550504190f606010504195660006010504375066601050419600060105040c5062c0105042e606017d050419606240105042960006010504295060105041960606010504196360601057c0419606450105191f6
  | 6, 0, 3 => 0x60420190f518010504191f6060105042819606010504195a60018010504195060105040a1f606010531042e606240105040a600060801042e50608010419376060104190f3b6000601052e1f500062f010419506010420192e6062c0504192b6062c0105042b6
  | 6, 0, 4 => 0x60419250f506510504190f6060177050419606011004191f606010504300a6060104192e256000601100419506015505042e606080504190f606080104190a6060105041917606010420192b6060105190a1f606015204192b606010504196b606240105190a6
  | 6, 0, 5 => 0x608240104196060105191f6d6000604190f3b506240105191f60006080104375060105191f5660601056f04196066608010419600060104202e500062c05042b50601050419676060104192b256062c0105040a60006010504265060504192e0f6060105042e0f6
  | 6, 0, 6 => 0x62405043019600180105191f500060801040a5067e0504190f6000601050a1f5064d01050419606010504281f606010420190a600062401050a506080105042e6060105040a6760006010504285060504192b0f6000601044319506080104191f60601057404196
  | 6, 0, 7 => 0x6011005041960601050480196060504190f4c606080104301960608010419176000601042e25506010530191f606010531190a60601313c0419606015105042e6062401053019606010528191f6060105041923606010531040a606012705041960601057f04196
  | 6, 0, 8 => 0x6050461190f6060105040a0f6060105041981606010420191f606240104201960006015204195060105042b2e606082c01041960601510504576060105042e3f6060104190a256000605042e0f5062c0105191f606015505040a639010504192e600060110191f5
  | 6, 0, 9 => 0x64d080104196060504190f60600060105310a50601043020196000624053019506080105040a600060105281f5060801310419606010531191f6060105044319600060801191f500060104200a506080105043760601055b042e60601050419216060504190a0f6
  | 6, 0, 10 => 0x60105040a2e606240504190f606010504193f6000601040a255060801550419606540105041960006013d04195062c01042019600390105042e506015105040a606015505191f606380105042e606010504195e6060104191f256063e0105041960624010419256
  | 6, 0, 11 => 0x601050482196060105042b0a600060120191f50601055b04196000605040a0f506080104190f60601520504196060104301925606540105040a6060105191f0f606017e050419606450105041960601050419576060504191f0f606011005191f606015105190a6
  | 6, 0, 12 => 0x6080105191f606010504190c6060105041929606017d05042e6062c01041925606010504194c606050430190f606013d043019600060104190b50601310420196
  | 7, 0, 0 => 0x601041925506015105041960608010504196000601042019506010504190f606015505041960601053104196000608010419500060105191f5062c010504196060105043019600060105040a506010504191f6062401050419606010504190a600060105042e5
  | 7, 0, 1 => 0x6010504192b600060504190f506010504192e6
  | 8, 0, 0 => 0x6010504195
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8ff9c7ff80003f0e3d8621fe703300a59ff8003c00fc20001fc60
  | 0, 1 => 0xffc0f7e660000333fd69ffe039f0007080007f180001c207e1fff0
  | 0, 2 => 0x3c001e007e103ffffffe200210fcf8f66060e133ffe3dffffc7bf
  | 0, 3 => 0x3bc031e00000031003187b8031c33ffade77fe73cccfeb67fe018f
  | 0, 4 => 0x3f08188008400f1c27e21fe70ffc0f7e778063c0f0007e21c630
  | 0, 5 => 0xc43fce19980a4fff01cf999fd6c003f08188718c000fe301dffdef
  | 0, 6 => 0x303fac1ff8000c0f0007e7e029fcc38d61887f9c3dcffbe001f840
  | 0, 7 => 0x1ee7fdf3f0fff87a1c730fc00f61f871ec3ff0149e67fad3
  | 0, 8 => 0xffc0001ff80430effce7801fc60c43fce0007f183ff01cfe600290
  | 0, 9 => 0xff3fff8667f5b3fcfffe6200630c43fce1ff8020ccc00867fe018f
  | 0, 10 => 0x303fac00000003fcfffe001fc6003c001ff87ffc3f0fff87fe0293
  | 0, 11 => 0xc400421ff81efffce3de1dffdefccffde79980a4cef00c7981fd60
  | 0, 12 => 0x3f081f87ffc33001487e1fff03bc031fff80003ffffff998052c
  | 0, 13 => 0xfffffff887f9c0cc0086621fe7008c01079f80a7fff0108199fd6c
  | 0, 14 => 0x3f081f871ec3f0fff8621fe70fc38f61ff8003ff0e3d8181fd60
  | 0, 15 => 0x3f081fff1efff3e3d9999fd6cfc3ffe1e87fdc310031819ffd6f
  | 1, 0 => 0x1887f9c0030001801fc60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x59a49cdffc9003e0e3c06abb675d992dcdffc91d6aafdc52ab2475
  | 0, 1 => 0x55408ebf76da0899b48cd76db9b05460eaa2491901f1c3ffd5ff8a
  | 0, 2 => 0x5400eb5ffefffeaffc56abb611f8b8f040e8e1f7e0e3c07d5cf8a
  | 0, 3 => 0x2a893140a801d5ff26ffd32db19776dafb006c801ccb6b67ff6d8a
  | 0, 4 => 0xaa3d71108a48441f1c3ffffffff7fc9bfe5f927fc0a04056818600
  | 0, 5 => 0xfabff1519a4a4fffffcdfddffee222d211f071e01ccb6b63dd6dee
  | 0, 6 => 0x722da11ffcd04c17083bc6e92f7d830d01bbedbdfddffbec01b200
  | 0, 7 => 0x8892505fffffffe0fbc0781c7005000801f573e2bffdb49d77fb9b
  | 0, 8 => 0xfff6d05ffdb422aafdc53916d08d036c00a049002334949c449282
  | 0, 9 => 0xff7fffaf75b7bbeefff72aa047555648ebffc9209ccb6847ff2400
  | 0, 10 => 0x712cac8551262becf7f67ddffee07c10fff47be23f5fbfafff2411
  | 0, 11 => 0x8cd2527bba5bdfe8e7c43996d6cddf6dee088004415003ab816500
  | 0, 12 => 0x24001ffffffe314948fd1ff880000001ffdb629ddb6bea880464
  | 0, 13 => 0xd576ceba069800882484791ef0808801051da6a6fffdb08a892464
  | 0, 14 => 0xa83e701a061803e0f3c07bbff7d7028a01ffcb02be2ebc13996d6c
  | 0, 15 => 0xa23f611faf1fd7f3ebc9f99ff6cf93cfc9e47fc2140020039d6d6e
  | 1, 0 => 0x1a269990130809e89b664
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 131 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 131 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 131 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 131 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 322
  | 6 => 241
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe2d84ee6de7e3b16b86fc93eab001057a1599a3f743f7e904da604bd4d170b6c32c0c9e927089994
  | 5, 0 => 0x2a20ac0629e6c6b0295e023028cce7d728674c2e284267f72800360326fb22362523fb1a25088b8e241ab50a23b08f0e235206c1228a92a5226216a02220506f21f6eb2a2022709e2008ff501fefc8e01f81288b1e2cc11c1e09a7b41bf291b11bb371851ab6ad971a720e0c1a02e175193779d518d1728818b0ebd618993ce2174209fa171b592b164522a2163871661482f4ff1261b5ef118dabdf1187b91710f8c70010e6ef9410e55ff60fa8ef620f8615460efb49170eab86c00c62ee2e0c4fc2560b3240660987f25108993f44077d7f0606bc2157062f89f505d18b28058fe4650291f4ec02358f0c0233f61f01a9deec00c52afe0062d5420012f3a3
  | 5, 1 => 0x6437be47640f930e6409474c63c8a4195e21a0ff5cbe01245b4f1f485b3f2d405a1d4a6f5900d0c556781ddf560d30125601a9a655173a4252fe54935264149d51757f4a51694d664f16b2dd4de1a2d54da2ae7e4cb0f50d4c921bc44bfc22cd4be860374b791dd44ae0e5994adae0e14a2496634a17f3eb499cf9b34888e7db46f8577d46d1af08465417d645bf42a244e83590446fea9044433e5143f217474328939342bcbe4540ad272b408a4be73f515eae3e9166553c7d11883c3114443c1576853b6ef9b93b576e793b1f6be53a0922de396f66ea3877e17c37bfde283749036e371896cc3540ad702e6ca5592db83c572bdffd002bc397a42afcb5a4
  | 5, 2 => 0x939cbeb69184aa6a8f03a4f38effa5238ef81e878e483e998e31abb18e29ddb78d90c3478c6559128c433b9f8b8311df8b5b259f8b5a897e8ab891e78a612d2489cc57f08570cbee830b378e81bd3d6080228bd3800c92c97fa074737f7c32bb7e85d5257d9fb1987d942b2c7d49d47a7c986e8c7c84f6ca7c5490267c08e4227be4a26a7bde9db27b25ac1a7a4f239879f6962379d621c5794b1a6178ea434678c7b81577f31de176b18e8f7662df4272104d4c7026a4b66f36f0fe6ef93c6a6e72b8436e4570486e3f6b906ca921ab6b9f60ad6b9134b16b8498cd6b5de7fe6a51b029693590696813567f66a444c266040078659969b164b0ba196452bb4c
  | 5, 3 => 0xc3c538b5c1a1407ac155fc66c0e98955c0734fb0c040662cc02da864be943efcbe6740cfbe03ab71bdefc885bd7fabcfbd781f3cbca2d123bca066bcbc5c9e7bbb2f9346bac9cf08b971d288b87a4d1ab8205f5bb7e193e9b6efb193b6544563b456b071b2642fd2b252021db077f111afc424efaf91ae1baeeb5503ae3bda25ad97e301ad675019ad034d74acf9a60eacea080cacdc9ca5ac3be5e4ab53c4b2aa491925a9c9b45fa9be45e0a9a2e4c2a822f969a81ca85ca65eddcaa5c2a7c7a54758c0a17f6f94a148ee09a0d4aa97a0b02b829f84c9c29e638d649e5c61f79cebc8a09be339809bcdf1409a96a6a999d71d229845a47797f6d28696ff4d18
  | 5, 4 => 0xfef6d3e3fe0a371cfcc33ed5fc8a108efa6469a4f9f901c1f823fef6f78bffeef57e7fabf3ee6ae5f3e2e479f11e6a50f11062c2efaf8874ef72843ced794eabec1bcf77ebef3afbeb8d48c3e8fe637fe7df4d89e7d2e7b2e6fa31cce5c2026ee50f6c6ce44287ece4404a37e43552a9e306749be2535f3ee1d3521ae0f3b06ce0b53806dea3bbf7de3dcda1ddfd62dfdc155b50da5e4c5bd9f27a26d9e1654ed8d053bcd87e01bfd5de1d33d5bdf369d52a6487d48c2794d24569e3d0917d70d05050edcfd82637cf683aedcec1e1d5ce7419dece4803d2cd2cd219ccd9da46cc0a4118cb2a5184ca032d45ca01fcb3c994d2b2c842ad08c630b6b0c5ea423b
  | 5, 5 => 0xffc986c7fefa19b6
  | 6, 0 => 0x45e89c5645dc8d8145812a0a3f42ac8c3eeadb903c699caa3bfdc7913b576e793aac697b396f66ea3752c90a36dbc1003654b14c3645a900362a5f563602a4dc33ec86d53321440531a37a6a303e70de2f9f757d2f3d66202e699e012deb890a2d6c228f2d532f8b2ca0dbd52ba0e59d2ac37c4c29ce8d8629035a3d27ff33012512194c233f255621de4b0821b621621f7033c91f5500e11d9a71c61bd883b61bb76bd81a35c4a819fcdcbd179fa9b71720d1bf16b4c83a166f1c2e1614cd96140214ae13cdd30613a6f85712a2c9fe11dce5640e7023560bf0396e0bca58cb0af1ee9b0a53b1a8073f3ae206a6168f053fdb7b0514ee4f04b0da3b02a1645a
  | 6, 1 => 0x888d80a6809264e580538a1c7fec20777fa40e6c7dd631057d7c7c387cf4cfdc7cb1d1a97c3a39737c1ba1ea7b86ccb67ad601e67a0fba2a79baf3737620d9db73b2c29c73222f1171dd0099708ba2836fe852a86eef96c16e3f6b906d13ab906cee0d7a6ce020e06ccdcd166b4aab856a6fe8176975341167cd6ed1676f700466e558d1641f6b8160e5074d5ec168625cdb44d75ac8c95f59b5b70159826a4e5929e4ca591e5e5e57be753e5752861455d9e0475580c95553e31fd3520a4c4050ec74e0506e7f2e5014fdb04f45f8dd4e7875ea4d09940e4c7768a74ad35a454ab32bdd49ebb80349ad0c0e4986315f4970cc8e48bdef89470ecbff460f7705
  | 6, 2 => 0xcf99e309cf0cd2a7cc52e996cc15f4c6caa52767c96dc6d1c8a5e75ac6174aa0c35d1ae4c3322594c20ac5b3c1acc6e6c122afb3bfbf85dbbdb7c2e4bd1a7810b9c6c625b98a0a69b8b5244fb79f8e82b7640795b6cca5e6b6522288b56b9880b5317743b49d7906b37fd439b3673bacb35bb540b2fcac0fb120c0deb0b497b9b0165ac6b001872dafeef332afbe2037af0b5832aecc753fae962dd4ae223ad8ac515e29a91e7c5ba8640d78a82e3c32a8076183a7be4e76a568b28ba3ae2370a14c22e19db35b619bc5e5059b011ef59a1f1c5499d71d2296ac91618ebfa1028db76d598d9cd6c78d7de1dc8cee3a378bed52b38ba6cd838b6a6caa8a97401f
  | 6, 3 => 0xff8aa1b4ff36778bff34a24cfe6d716efe0a371cfd811e5cfae0e8cefa5f37d6f7f0b243f78ce987f71d06d6f69f542df5aa73b3f5a92930f43b1f08f3adac55f365579cf2cc3d2cf1ebed43f0960363f08a0cd9ec8120f5e975c7d9e7bb38bee6fff9e6e4de95fbe36264dde35cd0e7e34654cee2cad788e1c070afdfe511e1df5e157adf321008df139509dd60eb97dcbcbfbbdbed0874db9dd0fbdb51547dda270f2ed9f27a26d628af5ad49618efd3ae3228d0d157b6d05e30bdcfd813ffcfc0bdb8
  | 7, 0 => 0xec19ac9ce9475e4ddb303c9fd975ad84d37ae575a2db35a47f3856a26f36f0fe6bca2ef03c6da0a33b576e792db83c572c66de4114f99a1c0bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210022000004406200003240e2000014002200000000000100420c5200001000a200000180e2000000002100000280e200000000610000244c420000048c92000000040101004008520000304c02000021440200003440220100400c920000324852000032440200000080e200002140620000244062000010006200000180a20000404c920000314022000010440200540440e300401400a3009110006300
  | 1 => 0x3244120000244c02000010406200003240620000340022000000002101002100e20000048c0200000000610100304402000034440200000080620000000801010034484200000080a200001400a20000414c920000000000000021040200003404020000314402000004840200002100620000400c520000410c92000020402200001000e2000024041200000440e200002400e200000000a1010032402200
  | 2 => 0x2040e2000030402200003000e200003000a200003140e2000010402200003040e200003140a200003040a20000210c020000244402000014402200001040e20000314842000030484200001040a20000324812000020406200003004020000324c02000021402200003000620000000041010010484200001000220000324c5200003140620000324c1200003040620000314c42000020440200002140e200
  | 3 => 0xc410000000c51000000085100000008110000000c9100000008410000000c0100000000e100000004010000000c11000000041100000000a100001440e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x102080010400080
  | 5, 0 => 0x3e40f123a70d9a2464c172c54a13244480f1c3460b14244070c14203
  | 5, 1 => 0x1a9d81b5e1d72d58ad51e52a0aa74c952232884b92368908d064900b
  | 5, 2 => 0x766453a36ac1b90c21b9b70dd0b640c972e6a5da3364c56a75c2d728
  | 5, 3 => 0x3ce9416782d6ae5c484253a653986e6df932a45f3a36f46bc743d29b
  | 5, 4 => 0x1a60cc668b9594647a2a788dd7228634aa31a40f900709b9c82aa025
  | 5, 5 => 0x606e6bc983c915524a5ae632a4a524e59ab16b9713911d023421d98d
  | 5, 6 => 0xa618f9d5c4093336aa912384971b2d4493e42448d01f3c18a3738408
  | 5, 7 => 0x1a2ebae6e74683ac1df2e8461721aaacf1e269c8d41ef14221ab5cbe
  | 5, 8 => 0x3696e1614dd117b62069eb4810d91ea8c965ca0a313ccd717b0e9742
  | 5, 9 => 0x846f01bbe7af0b361de1d5ae5bdd5c85d136080dae5cb873464f94ac
  | 5, 10 => 0x172b
  | 6, 0 => 0xd39329bc46f4376e48ae8366f3e62a4b261cb9709b5cbb217c788be1
  | 6, 1 => 0x2b97295379b22ec85cdebd3857172a6ca9b36bb5aed1a9b9b5c5742e
  | 6, 2 => 0xc248b9bcfa31e35da171b3654deac46cde5d19dbe6c9b0de82f933b7
  | 6, 3 => 0xcfa331b2e87215c26f29bd9935e5c457468d65ca972b84d9537a9764
  | 6, 4 => 0x5d9f415d06d09b2b930a1cb95d17ce5d763ca6d721c26f264cba3669
  | 6, 5 => 0x2f971e9ca6dd1bd05d764c25751b438cde5c8cdd17c5a4baed19322e
  | 6, 6 => 0xcf97368364b268d05709bcf933e72f94ae95d94deb36eb32e2f970ba
  | 6, 7 => 0x67d584d9b5c6c917c9acb9bd9a0d95
  | 7, 0 => 0x1b5c6d72e5cb972e5cb972e5c6cdae
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 295 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 295 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288)))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 202 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 202 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (6, 2), (7, 3), (7, 39), (16, 18), (17, 19), (17, 49), (22, 18), (23, 19), (21, 53), (23, 55), (32, 34), (33, 35), (33, 49), (38, 34), (37, 39), (37, 53), (38, 39), (48, 49), (48, 50), (54, 50), (52, 53), (54, 55)]
def r1sG : List Nat := [0, 1, 6, 7, 7, 16, 17, 17, 22, 23, 21, 23, 32, 33, 33, 38, 37, 37, 38, 48, 48, 54, 52, 54]
def r2sG : List Nat := [2, 3, 2, 3, 39, 18, 19, 49, 18, 19, 53, 55, 34, 35, 49, 34, 39, 53, 39, 49, 50, 50, 53, 55]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [40781002900007]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x127e3791
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000aa00aa00aa00aaff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000036edaf80fe0e78f1ca48b1c036000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc90cf6edafa4fe0c70c10b5bb7fcf6c90
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (11, 3), (24, 8), (11, 9), (25, 9), (11, 10), (26, 10), (11, 43), (16, 18), (17, 19), (17, 49), (26, 18), (27, 19), (25, 57), (27, 59), (32, 34), (32, 40), (33, 35), (33, 41), (33, 49), (56, 40), (58, 42), (48, 49), (48, 50), (58, 50), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 0, 1, 1, 11, 24, 11, 25, 11, 26, 11, 16, 17, 17, 26, 27, 25, 27, 32, 32, 33, 33, 33, 56, 58, 48, 48, 58, 56, 58]
def r2sG : List Nat := [2, 8, 3, 9, 3, 8, 9, 9, 10, 10, 43, 18, 19, 49, 18, 19, 57, 59, 34, 40, 35, 41, 49, 40, 42, 49, 50, 50, 57, 59]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 8
  | 5 => 95
  | 6 => 147
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb85f676cb550de6bb51771ab7d2ca52171e10e636e6b5eb3376262f41c213b57
  | 5, 0 => 0xae6d86ddad32a242a90ca648a86e0279a76308f6a6f5d5779e3d16699dcc49169da0603b99fdc88a999b26b29179596a9054c1e38b457fc98b3fa4ad84e5d0f28469bcaa8330e1038108e5de80fb9e5b7c36fe927bf4df69765a738774f507887437e15c6ee96c316e5a87dc68876cac67fe672b65c7be4160c3122b60784b955e1c458f52f21bb6518fca974a7a9e0549b9836346d2c5db4586913d43a8503140fa42333d8a7e9e3c55f347392fdef538718e22380571b4356d9d3b329a2e7430c6c19f2c570ca22a1210ca27882bf8253c66e621013bc41ed770c41c2b91e0187107f614dac1cf14554aac0d5704520a3568b70970e87a06ada57b03cba63e
  | 5, 1 => 0xfec35a75febdf495fd0458a9f8ed7376f840a0b2f4cf0e6cf4ca37ddf33f8349f23739f3f223f341efcf89dae296daf9e1813b6bddc13115dd0fde50d5f85369d4d13000d33081cdcf620141cd430eacc95f21bec28dc01ec24164b4bfddce8dbf65ff26bcd3013cbb87914db9cdf561b3b99276b1591820ae877c75
  | 6, 0 => 0x6b26dd0e69e39a5d68b6b4d4670c46a4629c355a5f4ab62b5edd3ff35e63dae35dd032dd5bafac8c5a1c0919592b2ba858f63c6558f1d00356fd873c55576950523241d6518fca97511efd445096e820501b71054c2eb4744bc13e3c4bbcd94546fc9e7343e5a6ea3f6af7753e7591563e70bac73de9876c3ce606333a9ef4f839760cc4385ec8e5380242eb37bc70d83483af6e344e52893416765831a80ded2f4793972b7939922adb6a2a2ab476292476f5f62313ceb71f65d2121d5d7cea1d328cd31c2b91e01bc5544f19c45e5415ba0beb15862d3b134e83c40fd568ce0fb6f6d10e5af45c0d6ebd470a8b09b90a625f7c090c821006a72c5f029e0a34
  | 6, 1 => 0xeac8395dea01995be3671ea8e0908fa9e021f484ddc13115d9ec5d2dd88f1b14d6e04b7ad5fe7452d57ca830d579ca03d50c53cbd4ec02b3d0fd7416cf7e460ecdeaa29bca1aedeac7a7fedac60e5da7c5dd817cc0b515ecbffd4df6bf8fd7bebf67a6ecbb78fa15b71e5a6cb62466a4b5f0be62b1857134b0a92a8dac2d6267a60b8ae6a5a38837a576a76fa30732c0a2bbd5e8a24e5fb09d1f6fec93cd76c5925c6e2e9257979f9113e543907948c58f8041d08be91fc38b8e71108850daf3883e11d28823e42e8747e98181abf49e81729c49812576f37cb1d5ec766ca3b67493c4e072bd89e372b8b35470baf5a57025b56a6eaf9cda6dc3019c6d380ad0
  | 6, 2 => 0xff8168a2ff7f26a1ff13f26afeea19d2fe8d4fd5fdd207b7fd61eb87fc9147a8fc34942dfba20aa8fac9d792fa257a09f6194ea3f61500dbf18240daf0dd32ccee82f3c0ee6432c6ec490353
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bcf7e460ebc640ccdbc5f363eb5f0be62b23cce00a967b5099d544d899374a8b29113e5437d6da2187a230fa47407ca1a6ecbae435bafac8c43cbfcf33d5622630f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0af0f00000f0f000080c080c080c080c00f000f000f000ff000f000f000f00c0c0c0c0c0c0c0ca0a0a0a00000000000070700000707
  | 0, 1 => 0xa0a0a0a0a000a00303030303030303909090909090909f0c0f0c0f0c0f0ca050a050a050a05f0f08080f0f0808f0f0f0f00000000c030c030c030c03
  | 0, 2 => 0x505040405050404a0a0a0a0b0b0b0ba0f0a0f0a0f0a0ff0f0f0f05050505505050505050505c000c000c000c00003000300030003f0f0f0f00000505
  | 0, 3 => 0xf0a0f0a0000000000000000f0f0f0ff000c000f000c000000f0f00000f0ff0a0f0a0f0a0f0aa000a000a000a00f0a00000f0a0000f0f0f0f000c000c
  | 0, 4 => 0x505050005050500f0f0f0f00050005f0f00000f0f000ff0f0f0f0000000fa0f0a0f00000000d0c0d0c0d0c0d0c808080808080808a0a08080a0a0808
  | 0, 5 => 0x505050504040404f0f0f0f01010101f0f0f0f05000500e0e0e0e0e0e0e0ea0a0a0a0a0f0a0f00500050005000500000000e0e0e0ef0f00050f0f0005
  | 0, 6 => 0xe0e0e0e00000000a0a0b0b0a0a0b0bf0f0f0f04040404505050505000500101010101010101a0a0a0a08080808c0f0c0f0c0f0c0f00c000c000c000c
  | 0, 7 => 0xa0e0a0e0a0e0a0e0000f0a00000f0a00000000a0a0a0aa0a0a0f0a0a0a0f00000000f0a0f0af000f000c000c00404040404040404a0a0a000a0a0a00
  | 0, 8 => 0xf0e0f0e0f0e0f0ef0f0c0c0f0f0c0cf0f0f0f000f000ff0f0f0c0f0f0f0c00a000a000a000a500050005000500f0f0f0f00000303f0f000c0f0f000c
  | 0, 9 => 0xf0f0f0f0c000c00f080f080f080f08f0f0c000f0f0c00f0f0f0f0c0c0c0cf0f0a0a0f0f0a0af0f0f0f0f0a0f0af0f0f0f0a0a0a0a000000003030303
  | 0, 10 => 0xf0f0e0e0f0f0e0ef000a000f000a00300030003000300f0f000f0f0f000ff0f0f0f0f0c0f0cf0f0f0f0f000f00f0f0f000f0f0f00000000f0000000f
  | 0, 11 => 0xe0c0e0c0e0c0e0cf0f0a000f0f0a000000000000f000ff0f0f0f0e0e0e0e000030300000303000050500000505202020202020202f0f0f0a0f0f0f0a
  | 0, 12 => 0xe0a0e0a0e0a0e0ae000e000e000e00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x121818d40c0c085414301814121810b414080844121840740c04284406080804
  | 5, 0, 0 => 0xc309073ca2430c3a1d449b3208d289044c21c51218d9a1ca24c83044d4c06041c22890c0c98e512181822ea2430304594a06061c728604540845281811308a243120e45480606083a890c0c78e5
  | 5, 0, 1 => 0x280c11338a25403041d4486044c22890c0c1275281810708a181813439530606083a894a0c107548181820ea1838e08794302461c22890c08784512181a20ea1860302854486180d02863e0c38e5
  | 5, 0, 2 => 0x12181b21ca243310ec144860e1422860e0470450c0809a08a181931c79448606097aae0c0c10750c3090702ab4303044d4486588422890c0c12b50c7c10708a241820e0144860469528606083a95
  | 5, 0, 3 => 0x5a181820ea24c830e39448618e83a89320c11a50c0c10172a246120e714486263822890c0dc0e5280c10738a181b70e3944860609b2890c3091356a1818226a181822a0544860609a2890c0d0b35
  | 5, 0, 4 => 0x121813f08a503032639448604e022866e083845120c1077ca181871cf544860609e28906b109c50c0c10776a18181263944860680728914083845121813208a2438e087143022610f2893608d1c5
  | 5, 0, 5 => 0x1810708f5448a180c3a890c301b2512181a226a243022b0d430202842286040498450c0c10184a24302401144832638e280140c1014126410708b04303041d44860e38228980083845
  | 6, 0, 0 => 0x131a583041d80090c0c98e59424303041d8483041cd1c60c301820e79a4890c083846120c1071c71848606083c861218107090d84868e0c107612181ac041d84c60c0c12068a243020e118486061c98e61310303041d8486180c38e6
  | 6, 0, 1 => 0x24503041d69090c0c38e612186020e1180090c0c13251344303044d8006041c08451228303041d8009061c71c50018182267944c60c08384612181820f41a7890c0c1076121a703041d84cd0c0c107698243020e11830304483816
  | 6, 0, 2 => 0x12181ba041d80090c089845002430304e1449b320c1076120c1120e718486061c70461218d830e39830358dc10761218d830469a9890c0c10761218603241d8486041d08461218107261184cb0c0c113612181820f09848606089136
  | 6, 0, 3 => 0x135c303041d84c60c0c113612181b1041d8009041c21c5982430c061d8303041c21e60c6c1820e798486075810769824303044d80090c0c38e512181ac0e39830c0608381612181820f5584d40c08384612181150e11848606b011a6
  | 6, 0, 4 => 0x12181820f6980140c0c113512181820ea98486180c3a1612181871d6584863608384600181820ef54486180c11361360303041d800606080a150018182024d44d10c0890760024303048144c60c301876a4243020e118303580839e6
  | 6, 0, 5 => 0x12181820ecd8486061c7556002418226716e090c0c10760c0c1070211831b060838160c0c1071c79a9090c0c10f6120c10742718483041c99c600243020e114486061cd0e612196020e11848c060839c612181820f6da2890c0c1076
  | 6, 0, 6 => 0x12181ac044d84cb0c0c38e60050303041d66090c0c13261218107341184d10c0c38e6121818226118486360c113612181071c118006061c71e50024303043d44d10c0c13861218603041d848606089b960c0d6020e05a9090c0c1136
  | 6, 0, 7 => 0x12198820e11a6090c0c38e6120d6020e718303041c08e692243030e3980090c1c70450c0c1120e7980090c6c11a51350303041d831b3e0c1076121819d041d8483041c21c6126c1820e7184860608a876002430c241d40090c0c1135
  | 6, 0, 8 => 0x18187023944860784107612181822639848606089c2612181e0041d848604483846121810708c18486077c10760018182026944d10c08384613183030e3984de0c0c107600181070879448606083dd612181820e4580090c0d6215
  | 6, 0, 9 => 0x48606083846132c3020e118486360c1076
  | 7, 0, 0 => 0x12181820e4d8486180c107600181820e0544c60c0c10769824303041da4890c0c107600243020e1144cb0c0c10761218182241d84d10c0c107600181820e7940090c0c38e512181820e698486060838e60024303041d448606b01076
  | 7, 0, 1 => 0x12181820e118486360c1076a424303041d8009060839c50024303044d448606083a16
  | 8, 0, 0 => 0x90c0c1075
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1ced773f83faa0000a154067c380fe60f1fc2902c75001c0000007c000f
  | 0, 1 => 0x1ce17416fd38af5a3a35cf983c7f0183e374ff83fff0fff00002f7eff5f
  | 0, 2 => 0xfe012880073bdff19fef77fffc4a23fe31288e902c75019f0e03fffc0003
  | 0, 3 => 0xe7c00000003ffffe60f1fc007c055fe7cfdff000385d0e60fca83ffc0000
  | 0, 4 => 0xfe012883ffc0803fe0feabfffc000f19f00003982c770000a1540003b5d0
  | 0, 5 => 0xfe310803ffc0823fff10882973f7dc01cef77c60c0803000fdf73f8ffaa3
  | 0, 6 => 0xa5c0000007fb5dffff10803f8c42205a30208c0728550bdfbfd7c0000000
  | 0, 7 => 0x1ced770070055c000ed77007fb5df000fdff3982c750a4010800003b5d0
  | 0, 8 => 0xe7cfdff3f83fff0fff0e03ff83fff001c0c0339804220fff0003ff83faa0
  | 0, 9 => 0xfffb1d43983c7f0fe0fffc3ffec750ffcffff3ffff7fcfffed77000138af
  | 0, 10 => 0xffcffff3983c7f042040283ffffaafffff1fc3fffc7f0fe0fffc007c000f
  | 0, 11 => 0xa40f1f43f83fff00000e03fffff7dc01f0003c00c000301c4c233ff3fffc
  | 0, 12 => 0xa5cfdf72903c7d0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc9ced373e43f800b05b7054e54f815c6ac1faad16df15c9cc90001ac03eb
  | 0, 1 => 0xc9cc93212e920ea826a50dbdbfdffff09d3327e53fc14fffc90023422700
  | 0, 2 => 0x34112c07273b4fef9dff377fff6f2336312c8e102070009008003fff2723
  | 0, 3 => 0xcfec9000000dbffc40c1c001bc07ffcfeedffb02304c8c90ec003ffffc15
  | 0, 4 => 0x36212c8bfff6c01f90fe057fff2415f9dc9002d9edf37804a5053253b414
  | 0, 5 => 0x36312c07fff2422fffc9c8bf77ffddc9cff374c04480100036f77e47f801
  | 0, 6 => 0xfddc90032fbb4fefffdbc04d8c03220220008b273b414bd5bfc54c14d815
  | 0, 7 => 0xf9dff3741b807fe00024373277b4dd00024ffb1ab070034112c07263b4c8
  | 0, 8 => 0xfffffffff57ff15fffff057fffffff0942c0501880322fffc93abe57f815
  | 0, 9 => 0xfffc9c031bb97fefd0ffc03fffff15f9cff373fffb7fefffed37000000ea
  | 0, 10 => 0xfddfff7702304c842a403abe57f815fffffffffff27eaffafffa80140015
  | 0, 11 => 0xf4df7f77e63fcc800036057fffffdd02a003a818c032349848323ffbfffe
  | 0, 12 => 0xcdcedf7312307c8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 98 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 98 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 98 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 98 then wireAt i else 0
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
  | 4 => 4
  | 5 => 180
  | 6 => 236
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x88f34f0a3f773b863c7cd5ac1214a4ec
  | 5, 0 => 0x608556705f93a7405e0122335cfaedf45c88f1885bafac8c5b794efd5a58c7b2556e89b052aa374d511efd4450a8cb805034b3544e91cb7e4d50896b4d507cb84c1250dc49cd2bb548b5eb4448b114b54696f283461e16cb4512bd9644e7bba83e978ee83d61c83a3d2dbb4039ce784a39760cc4396654973858689d376fd858344e5289338667e631a80ded2f4793972ed5a54f2dec53182dd58eab2a971f5129de22a2276613ed27175ea52348de1921d9a551216a8f861e03d84a1ac5590b1979d5c71717e8fc16e7a7f516bcaf5d167381c414bd57f90f62a9e20f0260ba0dcc620c0db4d2390d3ea61a0a46b3ea0658de2f053ff4f803bfc3b602f57739
  | 5, 1 => 0xbe8f391bbdffdea6bbe54403bb78fa15badb6f9fba446ebeb5d8a3b7b5271f1cb4d8843cb29e13d6b23cce00b0e84acdb0c9d09db0c56063af799cfcad6be26fad34ee19ac83e7e0aba36134ab4b065ba8f74b21a7dbbdf0a668c7f6a576a76fa3db0f5aa1baec9a9eedcefd9d3135ed9a996174993f5a4d9785be61967b719a953928c19502a4f593443e5591715b769113e5438fd7308a8f8370998dcccfae8d16bbcd8823e42e8623589683f6043581d2e59e80746b007f7fb8ca7cb1d5ec7bc9885a7b6127ac7732ef6b7731055c766c204b715d64c87025b56a6eecf4856ecbae436eca8d4e6e76d6a3670c46a4670125ba63508bcf623e14e26183fb34
  | 5, 2 => 0xfef76155feea19d2fb64177ff9f1f218f945d06af8c512bcf8071f16f4a8dc1cf0dd32ccef2fc12eedcc4aedec490353ea6ff36ee7d78a7fe778ff23e62e0954e5ece2a2e5cff3aee4fac21be3f08d34e2457025e1cc03b7dd95f141dcb07a0adaf6de1eda75e7a6d88f1b14d831238dd6f88327d6440ce0d6146af8d4e27b33d38c09e9d0fd7416d01ddb6acfef02f3cf7e460ecd16b6b2cbdfaa51c9e58483c9617b07c8b97788c7a7fedac73c979ac6d5942dc4034cd6c2653b8fc2606500c0ccab5ac04ea3f9bfb7ce64bf6ad5b5
  | 6, 0 => 0x3dffed743d5622633d45a29b3cfbeaba3c55fb053aa69dd83983e33f396d0f6e38c9eb16378eeb7936af15f834c5507734996d1433c71f2e30d9886e3060454f2eb3dbda2d2ec19c2c72e1272c4877812b11d46e29dfe90327a96b34251b493a24bd8a78249d6108240767322397bb5721f45fcd21c98ad1213b338820a80f5e1f67255c1e4484171c69f4651c311d641c2d5a561c2883c71afd6b9b1a7060ed1a4d736b1742376016d7f0e01550288014ecd21f128d66fb125ffa721227ae88104786801036f8d60f0260ba0e6d31dd0e310d2b0bbb60490b342cee093102920911589f07e169e406b4a1570620e99a0447e2470387678202ba013b01e47fac
  | 6, 1 => 0x795292f678f12a1a7713062575b96b537504d45e74c3f4f97407ca1a73f2fc8a734caeea730a829271f4eae16ecbae436daaec266cb2dc48696d0a13641c84cb638b81de61acb038608556705fa23d215f9e7a135f99a3845f90f1ee5f5742815f4421ba5ebcee5f5e6e8b585d6d0d235d0e41fb5d06a59a5cf4d2525b25c0045af908cd59092ccc58550ce054a8fd2553f08e0653de03915366037951be722550fd74fb4faa48a44db527d74d507cb84ca2224f4c2c264e4c0bcfb04b7aca9c4a2a97a34a25c1144a002b7b49ce25c8495a244b494e4b35485e7ca74638bc0344c40fa44446364143cbfcf34370c8e142ab7d4b42ab3da9408ebacf3f647938
  | 6, 2 => 0xcdef792ac9193029c84a408cc75c9e4cc6d05b76c59e75ecc5700b44c4261685c3c051f7c1a9de74c03d848abd59f062bc640ccdbc5f363ebb341e12bb2aee5ab960281ab8ac1506b6285ee9b3e83135b2a3e9edb23cce00b0895a51b038cdb0aa1a58f5a967b509a62f7472a4a5e337a3ff4a9ca3f04d9fa3954a7ca15648f7a01711039f150c9a9db359149dae82859d544d899c1bdd46961dd611949eeb849374a8b293621e3d92e607d592cc13e392590b09903d756d8eebea598da572488a001e7389a9dbc08902944a88352f6182d598f58114018c806d0a777f60166a7ebb14a77eb9f2877d6da2187cdff2217c8bfab27bb003667a230fa47990861f
  | 6, 3 => 0xfe78a72afd1d9b12fc4496c0fb02aea3f9248aaef7ceb243f33df63bf1098be0f0dc2aa3efa8af33ef6113a7eec460d1ecb908c5ebb17d13e8c92918e7ec2142e7066a39e6d7b8d7e5ece2a2e59d0667e4fac21be17805f1e13f0746df9b2bafdd36efa1dd329d31dceac13fdc502ae6dc3b20a1daf47542d929f383d7735298d6dc53aed6572792d413f5b4d3d117a3d39940c0d2dbdfc6d2502e8fd19287c9d0c36bd4d0b1d339ce1d5439ce10085d
  | 7, 0 => 0xdf9b2bafdd329d31bb341e1289a9dbc078f12a1a771306256cb2dc48638b81de4638bc0310478680
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc11040003840000c01040003841000c110000100400400e20400018400000810400008410000610400008400008010200018408000a104002004100040104d1008810008010000000004000810200000010004010200000000000a102000284000002102000000080000003003004074440200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20
  | 5, 0 => 0x2d6939444281de361cee6ad8b5a849120e629062
  | 5, 1 => 0x4cb090de8c98de2bdc47131040bac2230555c443
  | 5, 2 => 0x164312a041909653c4a7144493c1d539a3049859
  | 5, 3 => 0x7e47729ccfc88f2a1842221976c855310e110b37
  | 5, 4 => 0x22dc2cb84f125711ae48988b21104034f3338e81
  | 5, 5 => 0x5de029a5272904b41d7038922
  | 6, 0 => 0x19d3d10b67e0d2bda44b49d27a97435d26711d27
  | 6, 1 => 0x12e1b5a7b53d4e258ce23cc743d16f38a673a4e3
  | 6, 2 => 0x4896b14d2348d2719ce7ccd274a4e71a4474f4fb
  | 6, 3 => 0x4a529179291a4e749c693c13d108498278748a29
  | 6, 4 => 0xa89d53a47039ee232ce249ce3e1f8959d223d56b
  | 6, 5 => 0x58ca25d047a0d6758927b9ce759d37ba5691244b
  | 6, 6 => 0x39e8b12ce54a4e91a56911c4bddce3e084c224a2
  | 6, 7 => 0x19c50808eb12ce5
  | 7, 0 => 0x12949d2939ce3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 3 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 95 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 95 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 147 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 147 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (6, 2), (7, 3), (11, 3), (4, 12), (5, 13), (6, 14), (7, 39), (24, 8), (11, 9), (25, 9), (11, 10), (26, 10), (11, 43), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (15, 47), (16, 18), (17, 19), (17, 49), (22, 18), (26, 18), (23, 19), (27, 19), (21, 53), (23, 55), (25, 57), (27, 59), (29, 61), (31, 63), (32, 34), (32, 40), (33, 35), (33, 41), (33, 49), (38, 34), (36, 44), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (56, 40), (58, 42), (60, 44), (62, 46), (48, 49), (48, 50), (54, 50), (58, 50), (52, 53), (54, 55), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 6, 7, 11, 4, 5, 6, 7, 24, 11, 25, 11, 26, 11, 28, 15, 29, 15, 30, 15, 16, 17, 17, 22, 26, 23, 27, 21, 23, 25, 27, 29, 31, 32, 32, 33, 33, 33, 38, 36, 37, 37, 37, 38, 38, 56, 58, 60, 62, 48, 48, 54, 58, 52, 54, 56, 58, 60, 62]
def r2sG : List Nat := [2, 8, 3, 9, 2, 3, 3, 12, 13, 14, 39, 8, 9, 9, 10, 10, 43, 12, 13, 13, 14, 14, 47, 18, 19, 49, 18, 18, 19, 19, 53, 55, 57, 59, 61, 63, 34, 40, 35, 41, 49, 34, 44, 39, 45, 53, 39, 46, 40, 42, 44, 46, 49, 50, 50, 50, 53, 55, 57, 59, 61, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 62
  | 6 => 610
  | 7 => 789
  | 8 => 206
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3a7f8708
  | 4, 0 => 0xd0d0fbbbcdc1729bb55e726c538649e23c7fa5b4
  | 5, 0 => 0xf9caff42f87df5a4f5a24a7af0a2df9ee6b10120e0466f08ddb85b28dcea0772dcba8921db8a9d39ce653546c87bfb1cc36d1bfdc3566e32bf51d2c8bbfec185bbf1f845b3769c71ac631f14a9d9b1f0a3ae8595a2c34f359d4e9e639a7d0dc58bbcab0785bbcf57820bcf07779cd88b73f853777336fc38711259116d96aa3d6bcedebf6a3e564060d95c645ca4c32f59a21c8e54aee8e4526094964bafe71f4b78bc3a48a05dff413b778340ba5b353d4f6ad73bf60004377c4b013766a846303480ad2b10c73623b91a891cfe77ee1b21522d19aa2d7519a6f3ee195e22e10e91ca1f0c3dfa7306fdb5d0035f0241023990d40220a92b
  | 6, 0 => 0x1fa5f7b51f843e561dd04b341da23a991cc77e8a1c640a9819b7bcc7191c1d0918da50a1180de05017de6fd817b9006f174ed7fd171691611589f5f61584a14815268f3614f7d9581417d79413bcc61c1381f85f1324e9aa1314630812aa2150125aa63b123931b211c9dc9710c60eba1060ff8e10416c160ffbfffe0fb28dd10e91ca1f0e529c610e052fdc0d0639500cbf84090c73e4640a6a20e409802f0808b2ad0707a8aa8806f562a306ee3f23061e846305db8193058df8c00572ac7c0557ba80054c2c58051c37b704ebb28c04e9c2810431600703a6c29202ddebce02b3a1c401fbd1ad01f2e33a01b70fed0196fffc015b005a00c829180071b45e
  | 6, 1 => 0x366c89ce35ef20c434ff4fa434c628cb34702ab8340af8c033347131331bed9932907ee4326332c9322227e531bfa50e319c765c319bf51e319302f930e807a02fe102b02fdf1a732f910b522f33428c2ee513202edba3672e5587d52e2fcb802df61c272dc512d82dc27f972d6a99f42bfc24612bf78e742b9c6ac02b533c9429bafdef2954dc342948c0e728f3c2a8287b697b27db95df276f684427608b4c27420a7826fd7c9726ecf13526d81ed326d59cbd257608ce24e6e3e22462f26423faf71423bbb74522fe4cef22f5214a22c0d6cf2264ed6f2246464721fd2f8721f24bb821815bce212acd6b2105011d20765c6320689d7c205a95701fdd23fc
  | 6, 2 => 0x4d2576db4cc706e34cb302b94bc3b6b94b7efa684b6c53aa4a85b65f494fc69648e58c7a484ca3df481d910d47ab0a8547a88ea04799e881479893a0477263a3474fc3054741da7547147146466e6e5b464b1a8e44f60d5544df4fcd44dde637443f215344320e504418a12f43a6031e436cc948431cc0664273376941d4ce3841204cd840c8468440c06ec94064dfc4402ce84d40125d583f98aa6b3f6014503e83a7693dd7cf823d02d4383ce774a63cda61a33c56fc513c151c9b3c13538f3bc7d7653bbf824e3bbb77dc3b3a508c3afc6f893ae12a243ac12caf3a8c1dde3a7d218b3a691d2739876b1538e37141383ef5c9377c4b01372f8feb368022d5
  | 6, 3 => 0x6b47800d6b4469306b31f2bd6ac899386a5e57806a1d90d969686b4a69322e8068e732c868db5e16683054d167fca0fa67e9aafb64d017a264c6af3b64854501631b857c62dd466262ba083162adb87e61da81d361cdb893618fec84615c11555fa1b2065f932b0a5e50b32d5dac5d4b5d22f78b5d0062885bf0e2135bce51b95b9a3b215b5af8c25b5625325aee633a5a76dc9b58806bc457bc37985799748557180b2f55cb4ade55c11952557e24d6556230c9555b70a55531f466547a1997545f6119541fb71e5396b68d52e44c6b529c079451dd630c51d84bdf519a394851769627515dae7e50f70cec50348e094fe40d094e5a38bd4e09ebc54d94fecd
  | 6, 4 => 0x86a3ad99866bc471861c37dc85aa525785232900851dd9898373aa1f82c5c7c082bd658282b8d5e582460141820bcf07819d6a588159f4d780ff69e0807044f4805c0b0b7fdbae267fa6d8737f7186007f31549b7ea194957ea18de17e857cb47dda44bb7cff948f7c44547d7b22af707a8bf7257a5c966a79e01f3e7982d6af794029d0792ee9787863c769784190d1781acecd772dd0077728179475b395bc7599e22a753fe9f37517afc474d8a36c74b702d8732f8f0f72d8390f72887291723c68757221156d71753d86708135de706869f56ee453ac6e5d80296e2223bd6dc003176daed7776cc290fe6ca57cca6ca343866bd38e1c6bcc0dc46b89d175
  | 6, 5 => 0x9ebc5f909eb0932d9e53d84e9e0a2df69db8a1379d3c1a939d13f6189cd88bc39c81fb169b6dd9ec9b2003459ad897799ab5c18d9a36ce5999c97037999bd0b79960aa759898cd119882dad497e7c1fa97dd635297c9589797c70b9b9685d09b967df8e09538a81f94e49265932bd5f092d235369208fdc890d646a790bb94c390787cd690672e7e8f7d3f358f35e3838f346e288e953daa8e8404e58de0fb728d8aaf428d717f488d26ad948d199a918c7ad5ad8c5455898b937bba8b8c64198abc5a798a45c3a88a10829289502b4e893ca7da88f3d6cd88ed96c388a8def38888c9e78883c73b881c3b6d880c8fed87f4a24f8745418286e6ffce86bf5bc3
  | 6, 6 => 0xb5fbb771b434601db407c49eb39d4d71b31e8fb2b312af53b2839210b219bac1b1e46f6db0385554afc4a668afc2ded1af3a08f3aecc415fae780f94ae3b3197adb0c883ad99732dad8469f4ab5b0998ab204553aaffbc94aa7c8eadaa7097a8aa45d825aa3dc2e0a9c359c0a83062dca7d37a36a78fde93a73178eea727a24fa68c6787a672709ba655fa48a60a83cca5f08968a5e4f2aea58525e8a575bdd9a539a9f6a5167b44a4d96687a47b3d13a46ba2c5a3ebee37a3d5ef7ba3ad53cda3932412a37a9f93a2cd6300a2a590fda28b4a27a1e7fa53a19d99e9a1708b40a10f4afba103fcc6a09dbec3a0673f139fcff5a29fa6bf909f73f7109f36a405
  | 6, 7 => 0xd4f8d4aad3f7ecded3e83490d3c7d58dd1ec7174d1948ab7d123433cd0df5a23d0bc9dfacfa2bb7ecf8dd448cef9e76ecef6e397ceb8f021cd3f7ffacba49ca0cb4ad41ccad539dbc8f48f19c8dc35b1c8457d66c839097ec828edccc7c04ba4c79f36eac76d08f5c6d9dddec6ac2a7ac69889dcc66735e2c65b8d8ac5cdb790c4ad9bd3c47934a1c37d8d2ec2d9e198c2c7ab7fc274018bc237c5d1c10ee1edc0eb765dc086234fbf287fe2bdff3c05bdd5bfc6bd53641ebcd3af90bc7ae56bbc1a62e7bc10531fbbf76778bb976f3cbb76f023bacc42f9ba5cc9c7ba2ac0c4b9f0950cb98d145db97b5b93b8a03c6cb792a617b721f18bb6643872b601bc64
  | 6, 8 => 0xf0986daff00f2e90efe55df3efd3246aef20db62ee15e79cee067dcaee05fc0dee05844eedb36c6aed079483eccff5e9ecc39b4aecaf96e6ea80acdbe9ed97c2e9ba1318e9a8f2a3e97ba688e9141054e87595a1e85928dde81f06c2e6e8a458e6525352e642e44be5fdedc5e5f41726e5afe7d6e53ee572e339de26e3089b9de2db15eee25145f6e24836b6e2277c6fe223f9dbe1d334e5e17205d4e0a80cfde03fb521de9c6a79de203460dd955d2cdd580b4fdd033ff8dc9c8da1db76a5e2da4fa832d96302e4d8aa02eed8a7a097d83bcf6bd810413bd7ff49e9d76e165ed74f4fabd6bd811fd65e95e1d63d4d7cd62d2854d6280d2ed589d88ad581c069
  | 6, 9 => 0xff3a14abfe1affcffc1fd8f5fba02467fb9358f6fb3df035fb2395f0fab5201bfa16fc6af95aeb05f95a1690f8b942d5f8b52b37f838c097f7a5846af72ad117f7245ff6f71c3989f678880ff5ec7cddf52a4ceef4c82c48f45bd89bf41b47f7f40f8089f3aa0fa9f35c166ef305544cf2beae2ff2ab5983f221ca1bf1eb0489f15449a3f0e113ea
  | 7, 0 => 0x13e81e5613b639f4138eec7e135a76ff12e4a74a1264f2e01235f00a1205328f11f47fb21174cb24108dfb000fcf05c80f83d7b30f713d840ed218e40ec4bc360e9a082d0de050250dcdde670db0d3410d8687440d512b330d4e55230d43751f0d2f75e70d15d59f0d0ad67c0c9069710c8c3c3f0c7dfb360c76b2fc0c6465da0c1b94cd0bb7eabe0b9db11b0b57683a0b4d58720b0d46330ab3f5760a9cd3050a64209209d9cd94095e84ee092d9a5f0918ed400801277907ece02907bfab4607885541077a6c3707493bb106e9109206a471e5063c79fb05f81c9c05eae67805b329cf0331cac603255ed003145e7d020b38b501bf50c30104b42a00a0b27c
  | 7, 1 => 0x298901d72935e746292ec3ba292d555f28b6c721275e2983273c4f3c269e6fbc263223d325f197ff25c5372925a2fee7256a2da72565128125613c15238387f42304dae022b7fe0e225902f922488b2121f0ebfc21451415212acd6b20fee97020814bc420067cd61fe54a321fa9b9161f5033921ecad99b1e4b4b4c1e0db6df1d05ad701ce99b8f1ce5e0771ca7f7bd1ca711891c7c854d1c198c1f1bfc1fd61b8f4bc21b4d7f1e1b01564c1af0de7419ed676819c939fa19bfab7f19763e0f18917f94180af30217e5a7ad17e17fa417bd68531765f31f1716916117103fa916cbbec015e3d4b91561ff3b155c5723154ef3781537fcd214a47329145317e4
  | 7, 2 => 0x42e485104222f01b41f8e2d8417c5d42417ae7e74173da3e4171117d411b3e6b3fe1dd833fe11e263fd129013efbbcfe3efb16aa3d52ecef3d16b1353bec9c393bb88a8e3b3a508c3ad8ad553aca73853aaf31163a99cd023a8e31643a5309ac386dc6753827a0bb38168c59380acf4537f723b837b29af43755888f374b4bd1374100aa36595b0034f2ac5c34770d1b346f1f543403b3df33e910233357dbf832a284ca327951d131ed32dd317940ed314fc4ae30af0b273098c3813039d3cb3020be7a2ff39f242ef0ffff2ecb96122e36b4d12cfda1512cddffb12c727c1d2c002f4b2bf88c202be357312b8818f22b5e9cb32aecf3e82acd3f0129bfe79b
  | 7, 3 => 0x5827cd6657e37e5757b9a52556d20c5056b21c84569ced4156951586565e118d563267f6562ee55155f262bd55c913fe5522f61054ec0abc54465654540471a953f6003c53b9ba095375f2bd533d603a52adb8d252166f615158431f50dee51150c1a5e0509f8ca35028c2034fc4d3114f5a6fd74eb7ea484e7a72fa4e3ea2d24d3699634d19e5974ceb75384cba213e4cacc4fc4c7d48184bfbeabe4b5cde484b59e9114b5012d74b43dff14ae809a44ad05e494ac954934a3c31bd4897f058485a8312476239784741da7547398a30472aea9146b17d45461ee95a44637b7c43f8662a43f299ad43a70ae54398ddee4362abf2431cc0664307d93042e714fc
  | 7, 4 => 0x6a9e64de69f45ddb68badc8d68832f49685576ae68423130684124c667ac52be67a99ec767a5dec467954cdf67833bf8675684366722c013670627f3664bb3f965ed81a46594865565650971655cec2c6506604864e3ac1764ba2fd8642ae92c6412729763cfcafd6365f14962befdb26287a97661a87c956197ab8e618082b2615975f4612d715260ad9e0d6051f21a603da0325ffed7895fae7b465f993e9e5f4dc09b5f1837695e7bfcba5e214a9c5e1f89135e053f7f5dcecf725dbecd815da183575d42352f5d32d82e5cdf1b195c8e153c5bcfb5ce5b7034a45b4c7f215affc35a5a19f3f559cc583a5977f2ad596e1c0e5955f16058b8ea5a5842b2e6
  | 7, 5 => 0x7c9655797c3f68397bd6da417b08be407acca4a27aba2e2f7ab727927aa4be5f7a6f678b7a5931837a2c025e79ff987879f15f8f7998894b798c309f796d3e7d796641d978d9e79778ba69f2783581f477863a78774c34fe773a3b4c76e30130767f0fcb7672445a7655fd2f7629f68875c406ed746f8f6a73ebaa1473b11193727e079d726581d4724243a371e21fda71bad2167162bd457155f405713d0e35712a743f70be61217045b5c4701c39857012893a6fe4a1f76fd038096f99dddd6f987e2f6f68f40b6f45d2e66f29ed786f1a294f6e9f61156d980ae96d71deff6d1f9e616cec33026c85efd36c5e9d666c4760526b50ade66b408f3a6b301762
  | 7, 6 => 0x90f9e54290211671900c104f8ff880668ff0a8ab8fedd4588fcac2898ef536da8ead3fb68e46ca478e29d7d78de28cee8da11cc88d0b17a98cb5433f8c98d2ec8c9621f18c839dfd8c5f3fc28c120b358b9401a48b5736538b5058e28b04dcb88aec56818a45c3a889fb74e689a6aaae89a6227a8903fade88b6d63c887bae828844fe92883ae8648743940187377158868e67f0866c953e862eae4f860c2be685a98f218568cd8f853c0fb48507931583ff89a683db04768394a9d481d44e0781a29664817f34c4816d22cc80fcaa6180b8c97c809d3ff58099c1338032d8127f7cb5047f54d9f77edde7257d928d287d6cd0d37d1bb39a7d197eef7cd889d6
  | 7, 7 => 0xa54ca654a48b9291a47fefc1a3b71eeaa3591f5ba2dee76ea255a84fa22151bea20c5869a1e7ef97a15def42a11a685fa10922f39fa7fd749f9d3cf39f71935c9f166fa89e99c5e79e99574a9e5912e49df4f9a79d7ab9039d6250469d36a0be9cebfdea9ca75a479bafd4dd9b5a8a139b52b2589b25ec229b1d24529ae8c2cb9abc0f609a3ceae499d7264b99932e839990d194991ca95b989a6e7d9851bf2298311a6597e19414977cddc19729b94e96f4423d96517699959ee85894fb60b6949c57809489f60f948722919419aea49400e2b093f07f9993db4aaa93d412d5938fd2ad9356b0179350940a9323bdfe92e53e379270e190924e0332923924e7
  | 7, 8 => 0xb7d4727fb7b9263bb792a617b619a837b5faab07b5ed3c51b5d3bf43b59cf503b5784485b54ed320b4e99feeb4c9c506b4424b6cb43a73b1b403b48eb40181b5b3d08424b3c24a54b33c0441b3246ad4b312af53b1fdac51b194a214b18017d5b0c810ccb0912b08b07cd920b061798eb03e1077afedb434afdc0396aeb1faadae58d5c6ae44786dae43e66cadf72673adcf2e45ad6ee3eaad400959ad05f863ad02f475ac637f17ac5d7629ab4af440aa98a15aa9952a4ea98ae791a7ba5f54a78974f5a77db8c7a76199bca73ab329a72e8ba0a72b3a68a6f39e0ea6e55fc2a6d679d8a683dfdba655fa48a5f87e3ba5cc6a95a5ca07faa5ae4bb6a59d0498
  | 7, 9 => 0xcc67d89bcc3c99e2cc23c59acc06253ecb5012d4cb13796dcaa8f2f0ca132d60c9f8ee7ac94318e6c85246a6c82a4e78c7c57366c7b9162ac7482359c71fc81ac6936dd8c65e5153c6033fdbc55adcc7c53be89dc4f3c18dc4f09b0fc4a0e81cc47ed87dc46caf09c447e9a6c3f04a81c3638169c3559500c344729ac23b429cc1a1f633c1052965c04ba99bbfbe3b31bf4ca0e7bf1b0a34bee03f94bed6f643becb0aa5be620e8cbe4929dbbe36b069be1300c5bd40c60fbcf03cf9bbecc5edbbc6a8c7bb091317bac6d6c8ba98f8e2ba3f7614b9f8d31ab9f6f76eb9839c69b9713336b90f9e2eb8fa157bb8d7c482b8cc0d4fb864fe22b857eb1fb7d57de9
  | 7, 10 => 0xe3866ba8e3247725e2c8a1c0e2a08cb1e2785dd5e23a18e3e1d78511e13a07ffe12b8cdfe1103658e0b7f111e0a57a9ee02e78d6e0063acede90a8c9de429e20dddb82e6dd580b4fdd4fc2c2dd2587bbdd13b8c0dcd80bdadcc2d6ebdcae8f9bdcae849bdc79afd4dbb7db00db48e004da7c49b4d9d071cdd94d87e5d9336af4d9095fbbd8346240d7e5e446d730eb34d6827ea1d546cc03d5220327d4f0f799d43ec294d3d3e2c2d3c35b2dd3bf8548d338bdb8d2a7bf81d278c520d26b5dc2d258f48fd1cab815d1b3cea8d1b1b30ed148d45ad0cbddadd01d5adecfa9f353cf6ae6fbcf2c5a36cf144009ced1b316ce9d354ace6005decdaa44eccd43454d
  | 7, 11 => 0xfabf7ea4fa2bdd19f98630cef966a265f9592829f95815e4f9552142f9008fb6f7de38b0f68924aaf62f3c0af60d4914f5ed84a4f5dbf51af573e595f5373f08f52d8ebbf4e61d0ef476af49f42bd9dcf3a8a818f39639ddf367d1f7f2d02965f2c10465f2ab5983f24e026ef1f12114f1e2e744f1e29650f0ccf46defbe5965ef4c5592ef37a9a1ee7e9e40ee5fdd46ee343295ee2ae944ee05fc0ded90dda1ed105b43ece046c1ec61014eec3b58c1ebb44423eb8f80daea997467ea8b3a97ea59e197ea3d9d77e9fa5532e991c590e93d8c93e904bd6ae8d6aa93e891b4ace83107c0e7065deae5fb0077e59b1a55e51820dde4b2c0f1e437d42de390b449
  | 7, 12 => 0xff0d80a2ff0402b5feb76febfe770e46fe365f61fdf307a1fd682a30fd1a758dfcbd4b15fc7b2fa7fc02cecffbfba3a5fbc1bc8dfbbcb1d0fb964055fb88b486fb8694d5fb77b89bfb6b568bfb5bab6cfb138c2f
  | 8, 0 => 0x4c8364a347e5621746cd9c504621c469452bb7f643cfd0224323f83b41cd32dd408d44063eca17bc3e22f7d83d32d0403bcc4b8e3b6b92a33ac2284138d4e1af386dc675376a4f6935db2393352b3a5934bca48e33c5ae8332c6a5cf327c9e7a31c32ec32f1583e82ea7d59d2cfda1512ceb381e2c4612372c33b3742bdf030a2974afef2870704726b6092924c4815c22b3913a220a9a9b212bd5321d3ebfa81a507ec01a44266019728323196939d2159b56a6128177ed116093e1106602d20f88aeee0ed48efb0eccb7400e62c7b30db6ae630b203b970a6e472508165c680801277904be9b5d0426a541026f3bc2020fff7e01c0cf2f00851c91002f4827
  | 8, 1 => 0xa4c9dd97a429100fa156df129b8406529ad82e6b9a8d182a967edfc8966e67f0956af0e4938081be92bd46099244de83907613239021fca58f0950aa8ca877188c5ba5cf8c53b6888c0b847c895dd9a188c8f8608899f1fd868acfaf861b4d85861a5c81857f3777841693fa836cb1a683490ab082f7f5b381f06d128130b34b801c3ae37dcefbd27d57e2b57c1b05047a98c06579ff8fe9773a3b4c76abcfae768e6365708219686f36b6b86ee55b736e04382c686021f66722ad0067103ec56616fde36608c41363e033f761318505608a602b5fb55da95db7a25f5cb7917b5975055f56c669805619d07f53fb90b353ebb6ee509f8ca34df64e9c4d2f3c8a
  | 8, 2 => 0xe9f914b3e9877a69e76e1fb8e72b167be4386609e3cc9162e3bfbaace3963e6de1120fd1de2570bcdc06615adbcf7b96dbbb29aedb7c6105db2c04c2dafd40e0d982c8fbd4d37adcd2c7c583d1c37e0ed111535ad0bc3a17cf7791e2cd93f8ddcbbcb7cecad7f953ca2c216cc9d81675c9ac6cdec8f91191c82a4e78c77e7691c638f60bc5af49adc2d474bfc2157f87c026c9e4bff74d00bf75efa6bed6e330bebd2cbbbe620e8cbd4946fdbcc844cbbb5f66ffba2b822db6b375dab41a71fab35ff266b34b2de9b275c1e6b14a7c74b141b29ab0bd8805afabcd08ae08364cadcd0e94adb8d1c0ad1f9a1cab7128a0aabb0592aa70fe3da77db8c7a5ef21d7
  | 8, 3 => 0xff7d1322ff123350fbcfa734f87f3071f8350b36f54e52eff46969daf303c3f4f1419069ef2e9b0fee82c328ece046c1eb8687baea5d0618
  | 9, 0 => 0xf61649e1f56a71faee12c54deab44034c0a94172ba47a138b749d50ab40748eeb158ad0f8302b3d662a89ff75d017f51448b58423e51fe3b3ba45360358f846f196926bf0efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888f0f3f0f3f0f3f0f3f3f3f3f3f3f3f3f3aaaaaaaa000000000000777700007777ffff8888ffff8888ff00ff00ff00ff00aaaeaaae000c000c
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaa0faa0faa0faa0ff0f0f0f0f0f0f0f0cccccccccccccccc000f000f000f000f000c000c000c000c00ff00ff00ff00ffffff0000ffff0000
  | 0, 2 => 0xffff0055ffff0055aa55aa55aa55aa55333333333333333388cc88cc88cc88cc5555555555555555ffffffff00000000fcf3fcf3fcf3fcf3cc33cc33cc33cc33
  | 0, 3 => 0xffccffccffccffccf1f1f1f1f1f1f1f19999999999999999ffff88ccffff88cc33cc33cc33cc33cc00000000fffffffffff0fff0fff0fff0888c888c888c888c
  | 0, 4 => 0xfff0f8f0fff0f8f0ff008800ff008800ffffff88ffffff8800cc00cc00cc00ccffffffff111111117733773377337733333c333c333c333c0033003300330033
  | 0, 5 => 0xffffffff11551155fcf0fcf0fcf0fcf0ccc3ccc3ccc3ccc3aaaaffff0000777788ff88ff88ff88fffffcfffcfffcfffcaaa5aaa5aaa5aaa5ffffffff00550055
  | 0, 6 => 0xfef0fef0fef0fef0eeeeeeeeeeeeeeeeffffffff555555554400440044004400ccc0ccc0ccc0ccc00003000300030003ffff00ccffff00ccdddcdddcdddcdddc
  | 0, 7 => 0xf300f300f300f35500550055005500ff0aff0aff0aff0a000e000e000e000ecc00cc00cc00cc0000000000aaffaafff5f0f5f0f5f0f5f0ffffffff55005500
  | 0, 8 => 0xaaaaaaaa888888885555555544444444000f000f030f030f33ff33ff33ff33ff000f000f333f333fffaaffaaffaaffaaaa00aa00aa00aa00eeeeeeee00000000
  | 0, 9 => 0xfff0fff0eee0eee0eeeaeeea000000004444444444444444aaa0aaa0aaa0aaa000550055005500555550555055505550ffff0000ffff00550d0d0d0d0d0d0d0d
  | 0, 10 => 0xfff3fff3fff3fff33330333033303330f3f0f3f0f3f0f3f0ffffffff55445544aaaaaaaaaaa0aaa0eee0eee0eee0eee000000000aaaaaaaaff88ff88ff88ff88
  | 0, 11 => 0xaaaaaaaaaa00aa00fff0fff0fcf0fcf0bbbbbbbbbbbbbbbbeecceecceecceecc00000000bbbbbbbbaaa2aaa2aaa2aaa2fff0fff0ccc0ccc0bb00bb00bb00bb00
  | 0, 12 => 0xffffffff33333333ffffffff44444444f2f2f2f2f2f2f2f2f4f0f4f0f4f0f4f0fff1fff1fff1fff1f0f0f0f0f3f3f3f3aaaaaaaaaaafaaafffffffff00ff00ff
  | 0, 13 => 0xaaaaaaaaaa88aa88f3c0f3c0f3c0f3c0aaaaaaaa88008800aaaaaaaaa8a0a8a0aaaeaaaeaaaeaaaeffaaffaa00000000f0f1f0f1f0f1f0f1aaaaaaaabbffbbff
  | 0, 14 => 0x30f030f030f030faaa8aaa8aaa8aaa8aaaaaaaa88808880aaafaaaf00000000ff33ff33ff33ff3333003300330033000005000500050005aaeeaaeeaaeeaaee
  | 0, 15 => 0xccffccffccffccfff1f3f1f3f1f3f1f3aaaaaaaabbbbbbbbfaf2faf2faf2faf20000ff330000ff33ffff0000ffff00fffffafffafffafffaffffffff00110011
  | 1, 0 => 0xaaffaaff0055005500000000ffaaffaacccfcccfcccfcccf00000000ffeeffeeaa88aa88aa88aa88ffeeffee00000000bbaabbaabbaabbaacc0fcc0fcc0fcc0f
  | 1, 1 => 0x333f333f333f333ff3f3f3f3f3f0f3f0111f111f111f111f00000000eeaaeeaaffffffff0005000500000000eeeeeeee0077007700770077aaaaaaaaaaffaaff
  | 1, 2 => 0x2222222222222222ffeeffeeffeeffeeee00ee00ee00ee00ddccddccddccddcc0c0f0c0f0c0f0c0fbb33bb33bb33bb33aa22aa22aa22aa22eeaaeeaa00000000
  | 1, 3 => 0xff0cff0cff0cff0cffff0000ffff0033fff2fff2fff2fff22233223322332233ffffffff00007777aaffaaffaaffaafffffafffa00000000ffffffff44004400
  | 1, 4 => 0x1111111111111111fefafefa000000005555555555005500aaffaaff00000000eeeceeeceeeceeecfff0fff0f3f0f3f0fff0fff0fff3fff3ffff000cffff000c
  | 1, 5 => 0x50f050f050f050ffff3fff3000000003333333333003300ffffffff000c000c00aa00aa00aa00aaffff0000ffff000ffbf0fbf0fbf0fbf0faf0faf0faf0faf0
  | 1, 6 => 0x10f010f010f010fffaaffaa55005500000a000a000a000affff0011ffff0011aaafaaafaaafaaaf0a0f0a0f0a0f0a0fc8c0c8c0c8c0c8c0bbbbbbbb00000000
  | 1, 7 => 0x5555555555445544c4c0c4c0c4c0c4c0000f000f000c000c5555555555505550eec0eec0eec0eec0f3f2f3f2f3f2f3f2ffffffff55505550aaaaaaaaaabbaabb
  | 1, 8 => 0x55555555440044005544554455445544aabbaabbaabbaabbf0f0f0f0f1f1f1f1ffff0005ffff0005ff00ff00cc00cc0088aa88aa88aa88aae2e2e2e2e2e2e2e2
  | 1, 9 => 0xaaeeaaee00000000bbaabbaa00000000f0f0f0f0f0f3f0f3eeeeeeee44444444aaaaaaaaaaa8aaa8bbbbbbbb1111111100000000fffafffacc88cc88cc88cc88
  | 1, 10 => 0xccccccccccffccffffffffff33003300ffffffffeeeeeeeeffffffff00cc00ccffffffffcccccccceeaaeeaaeeaaeeaa3322332233223322eeeaeeeaeeeaeeea
  | 1, 11 => 0xffffffffffeeffeeffffffffff00ff000000000033333333cccccccccc00cc00ffffffffccc0ccc0ffffffffaaaaaaaafffffffffff0fff0ffaaffaaeeaaeeaa
  | 1, 12 => 0xeeeeeeeeee00ee00ffffffffffaaffaaff11ff11ff11ff11f300f300f300f30000ff00ff00cc00ccffffffffffccffcccccccccc00cc00ccffffffffee00ee00
  | 1, 13 => 0xffffffff000f000f00ee00ee00ee00eeff00ff0033003300fff8fff8fff8fff8eeeeeeeeeeaaeeaaa2a2a2a2a2a2a2a200000000003300330000000000ff00ff
  | 1, 14 => 0xccddccddccddccddffaaffaacc88cc88ccc8ccc8ccc8ccc8ffffffffcc00cc0000000000111111111133113311331133fffefffefffefffeff00ff00ff33ff33
  | 1, 15 => 0xff44ff44ff44ff44ffffffff003300330000000000550055fffffffffcf0fcf0fffffffffffcfffccceecceecceeccee0000000033ff33ffffffffffcc88cc88
  | 2, 0 => 0xfefafefafefafefa0011001100110011ffffffffeeaaeeaa00000000000f000f1155115511551155fefcfefcfefcfefcfffffffffffafffaff22ff22ff22ff22
  | 2, 1 => 0xccccccccccc0ccc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x1004080a401014080940400400074010040c0440081408034
  | 5, 0, 0 => 0x90201a1007a8203201020614380d0205012a080683c081b5040341e1b0d2848040507825432010601006a0800810300b50905c1a0c0b2848100d0b0554100d0205012a12040342013509020221007a820020c0203941a0c0202406a0200830080b5
  | 5, 0, 1 => 0x9020320c0b280832010205544608008343aa08068104409504004180007a848100107885424080c8043aa02068102a095010041a0410282002040382943e010681006a08028100e095000080205022048100d0e82542408008783aa1c0083418045
  | 5, 0, 2 => 0x4034082b1228201a100786942408030401ea02150640204501064180404a8481001060a5438010681028a12010040c0f5140201a0c0b28084e0106011424010283c06a251303418045040041a040a2894041906011424080684c36a020681012245
  | 5, 0, 3 => 0x2408170401ea080c830082b5010643e0102284810011683d404010681048a0200834182c5040041a0411284810190803d4041f0681012a010683058035040040c0403a8701a0c020254020d0205406a08068401e045
  | 6, 0, 0 => 0x9020020c078f182417008341e156040643e3b0786982408008346c1d604034180f048e987008008e4181361c020020d0985582408008dc6c0760900854190083d86a080c8041e156040041a0c020d1824080083444136090200233078c986201068301e1a60902032011803d85e0800834180f6
  | 6, 0, 1 => 0x201a040a0254100106830082b60403408410a82582408008301e4360905c840d06105810190f8ec1e046040046e400603d81019009001e156188041a0c07811824080603c123f6000081a0c020254101900830083e6090205c0f0a825824080c8f4180f609020023907855810011703c08156
  | 6, 0, 2 => 0x9020021e098558100127030660f6040041a0426855824080084c2a0b6040041833021318500806830824b6090201a470a825824010683c2a03604064020c021298244900834180f609020020f0a92182408008348e206090201a0c2302582408008301e45614020020d0604d824080683c88206
  | 6, 0, 3 => 0x902032012d055824082c8041e156040041a0c2c01182408008181e07609020ae0107959810012a8301e1a62a020020d0604d824081c830260960905c1a0c098258240800830665360902002520604d8241c068301e09604004183307945824080c940180f61a820320c098258240827804180f6
  | 6, 0, 4 => 0x9020020c1997d810012a8301e0460902002620611d824080c8041861609020840c199058c00800834185f6090c432010603d8101f170ec1e1a609020bc010611d8100d2e8102a09611820020d0603d8240800970660f6090201a0c0b12d81001068301e5b6090203e0d0786d800020c80418045
  | 6, 0, 5 => 0x9020020d061a18101f170ec1e046090203201061198ce0800834184760902002620604d8101f008cc1e1a609020bc010604d8cc0800834184660406418040382582408328301e0960406402042085581001060cc261a60902002640604d81001028301e5160407c1a3b079458240831804180f6
  | 6, 0, 6 => 0x9020026e07855824080f8cc1e09633020020d098558101f008cc1e0461c020020d0785582408060cc26096040a832010201d81001060cc0813609020020d3685582408008b8186c609020020c3582d81001068300814609020320123855824020f8341e09604064d40c0782582408009a4180f6
  | 6, 0, 7 => 0x4064020c021d9824081500466136040040a0c09869824080c804187560407c1a3b0986981001061d01e0b6041cc1a0f39069824080083098716090201a140982582408008dc181360902002050617d8100d061c008096090201a47048918240800834de156090203e0d1d97d824082101418416
  | 6, 0, 8 => 0x407c1a3b0204d82408008181e15609020020c2982d8500800834180f604004180f0594582408009f01e15609034180f049ed810730683c08726040141e1504869810190097408156091e832010603d824083c830980963c020020d0603d8001204034200f50400418042602d810010603cee1a6
  | 6, 0, 9 => 0x90201a7f0989186a080c8301e0960902032360382582408008781e15609020027e0603d8240800830260a6090201a0c3e825824082b8041813609020180f3b825810010603c08776090200a0c098258102e0603c121a60415c020f0a8698100102830081360b8041a0c07869804010683008036
  | 6, 0, 10 => 0x4208020d078558100106830ba046040041a81020558240821030820b609020020c4003d8a80800834180f609008321f0083d824082b83c2a096040b8180f02025810570083c081560905c1a0c078258460800834261560b8041a0c078118240800948180f61c0201a0c0982581005078102a096
  | 6, 0, 11 => 0x40041a0c098e9810010683c2a8a609020320c07a25824080c80418886090203201061ad81001068310e0f604004181305869810010683c2a86609020e60d3f83d81019200301e0960902002850782982e6a00834180f609020020c2f82d86a080083066136040041a0c07a11824080c90818836
  | 6, 0, 12 => 0x40041a9007855824080c9cc1e72604004180f478698100d060109a09609020020c078398100106010260b6090203e0d1d9b582431008341813609034180f0480d82402008301e0b609020028e0603d800020f8041a04509020020c07a3582408008b826156040041a0c07a31916080c804180f6
  | 6, 0, 13 => 0x9020180f47825870080c80418136040041a94020f9810010603c088f609020020c07a4d824080c804187d6040041a0c490118101f068100e096090c41a0f0a825810010683c281a61a82002050604d824080f834766f6090201e15048fd824080c87c761361a8203e0d1d84d810010681122156
  | 6, 0, 14 => 0x4264320107855824080f8ec1e0b6090212c0d1da0d82408150041e8f604034760f1006982408030ec1e206040041a0403891930080083418136090203e061d83d8240800834181d609020b20c078258106a00830660f6040041a0f02051824170c804180f6090201a5d4b825824084b0352a076
  | 6, 0, 15 => 0x1a820020c0982d8101f35034760f6042083e0d1d83d824080c8308e09609064020c0780d810012a83c2a1a6090213a010603d8100d1d83c0820609020020f0c02d8247a0083418136040041a4006175824080683d380964d8041a0c0780d824080c9401e156040041a04418558100d4d0102a096
  | 6, 1, 0 => 0x90203e2e1d84d824082a83c2a09604004aa0f02055810190f80408076090201a0c3782584608008341e156330201a0c09825810010683c2a5b6040641e15048698249e00834180f6090201a0c368259360200834180f60902002550604d8106a00814180f604064020c02135810010696008156
  | 6, 1, 1 => 0x90214401078558240850804180f6040041a0c078e98101f06a40760f6090203e011984d810010f0301e1a609280020c0782d800010683008035040045c0c07945824084f804180f6040641e040a825824080c804ba97609020ca0f0a825810010283c2a5161a820020c1983d81001030301e1a6
  | 6, 1, 2 => 0x9020020d528558240800814be156090c41a7f078918241c0683c28096090203c0c07825824082b8041e97609020840520855810010f0301e04604035480f0a82581001060100e0b6090200a0f4b82582408008301e3f6090200c0c078258100120030660f6040040c0c078118240800a8c660f6
  | 6, 1, 3 => 0x902032010786182408008e528136042081a0c07825824080c804186d6040045c0c0986982408008780ea7609020e60d099c9824080c8ec1e206040054c2e0603d810010284c2a1a609020022e0617d80008008340814509020e6010691d8106a008301e0b61a82002050603d86a080f834760f6
  | 6, 1, 4 => 0x90200a130a825810010683134046040040a0409855824080c804186f61405c020d0603d85008008341e1560902002a9078558101f068ec08836090201a07538258100102900180f604034180f04a19824085403c2a0960407c1a401d83d8cc080c8041813609020020d06059824080083026776
  | 6, 1, 5 => 0x4804010283d4500821034184160905c1a0c2092d8240806a682aab6090201a410a92d8240806840760f6041a8020d062698620d0603c121a6040341e150494584a020083418046090205c0c09825824082b80426156040045c0c0204d82417008341813604034180f04a29824aa0c804180f6
  | 6, 1, 6 => 0x407c1a0f021118100d062c01e09609020020f0aabd82408008786c076090200a0f0382581001060cc08416042b832010785586a08008301e0b60902002360382d8620d0603c080960928032010603d8100d480301e09609020020507ab58101f0683c881a60902002520785595808008301e0b6
  | 6, 1, 7 => 0x92d0020d0603d8240800a381e1560400418b30202d81001200301e0b609020840d060598240800988187d604034261504869824080083066476140201a0c09825824080083026b26090203e0d238258100d06010560960907c020d0780d824080697c2a0960902018b1078258cc08068301e096
  | 6, 1, 8 => 0x403418044182586a080081426156042d8020d060f981019008109815609020022e061b5810990c8301e09609008020d07881824080c8040ea7609020b2010611d81019008301e86609020020c59ad5824082f0041e15604004660f0a86982408170ec1e206040043c400603d80012040341e1b5
  | 6, 1, 9 => 0x9020b2010604d810190083c2a51609020020d06221824080083428136040040a0c0210586a08008b818136090200233078818100106a4808156040041a0c3801182408008348e246090203e0107a3d81019008301e8a60403408130a825824020683c2a09609020020c09a3d82408008301eb76
  | 6, 1, 10 => 0x118201a0c078258240800aec180f60902002ba0603d82408008dc1e1565c82032010604d824080081418476090213e0c0782d824080f8347647611820021e0603d870080083418a5609020020d062e1824080083c2a93609020660f0a825824082c87c020f609020320129855810011983c08156
  | 6, 1, 11 => 0x406402130a86980012040041a1d509020321f0091d84608008340ea760902032012f8558240800834187d63302032010603d82408068ec26206090203242208558240800834269c604004720c020f9870080083528136040041a041f055824310c8301e0965602032010603d82401068301e7b6
  | 6, 1, 12 => 0x2002050201d410190083166046041a8022e0603d82408008301ebd60400418042082d82408068401e20609020025509855824080f908660f60403418040a0258106a008141e156090201a0f11025824080f834200f60905c020d0603d824084e8041e156090203201062f1824080f8041a6d6
  | 6, 1, 13 => 0x90201a94098258100d0601182096040041e15058698240800b001e1560902002060604d824020683c12246010041a0c02025824080083418bf609020020c5f04d82408008308e0b6090201a0c52825824080c84c2a0961a8201a130a82581019008102615609008320107855810190083008836
  | 6, 1, 14 => 0x90203ec20684d81001078102a0b6040045c900603d824080083c2a3f6090200c0f0a825824080ca7c180f600008020d0205545008068301e09604004a40c078698240800878181360909404190603d82408008301eb261182032010603d84608008346c07609020660f04891824080fb081a476
  | 6, 1, 15 => 0x90944c0d0603d8109900830660f6041a81a0f0a8258100d06174080960902032010616982408008348c1561a820022e0603d8247a00834188860902002c40603d82408290301e0960403408070a825824c30c804180f604004a40c0781186a08008141e156040041a0403881800120403418165
  | 6, 2, 0 => 0x9020023909855824080c87d900f604064020c07b258100117100180f6090212c0d64105824080c80418a56040041a9a02055824080083418c7609020180f5782586a080c804261565c82032010603d81001029001e156040041a0c0231981001068318a0460902032011804d82408069c00e096
  | 6, 2, 1 => 0x90201a0c0803d8100d07850121a6090203e0d0991182408009b8180f6040046e0c078698247a008341e15604064180426025850080c804180f609020c40c078258100c1983c121a6090c41a0c09825824080c80528136090201a3b0788182408399541e726040041a0c6503d82408008341e9c6
  | 6, 2, 2 => 0x90084e010603d8100d0781028096040046e0c0781186a080683c2a0960406402040385582408008d8a4076090207a0c0782d824080c830824b604035600f0a8258100106b30184d609020320c298258100c1983c08096040a8023307869810190603c125160902032010632d824080f805620f6
  | 6, 2, 3 => 0x4034800f0a82582408008cc261560400480520603d810010603c141a60415c020c078698100d0201c122460403418041f0258240800818180f6040041ace0785582408150cc1e096040a802330781181019350041e15604014180f048698101900830ba046091e8020d0617d8240800b34180f6
  | 6, 2, 4 => 0x415c020c07811846080083418136040041a0c0996d810190604c121a6010044c0d06011810050603c0809609020020d4405581001028108215609020020c199d58100d0633c1e09609020020d0803d8240800878180f609020020d0ea9d824080c830be096040041aa4078558100d3f83c481a6
  | 6, 2, 5 => 0x4064180409825824020c8301e0960107c020d060118240800ae81e15609020022e0611d82408008141ed1609020f2012605581001068310204609020a00c0782d82408008148e15609021840d078818100d3f83c0824604264020c0782d810010603c080a609020ae0c078258240800b40184c6
  | 6, 2, 6 => 0x406402b007855810011703c2a1a6
  | 7, 0, 0 => 0x69848101f0083426e08008b8183b07869c24084b0352a0c07b820f2990c804180f709020020d6b8301eed609020020d0603ddaa1204064020c07bb50240800834180f7040041a0c0789034e12040341e154b825c24080c9cc020c07b8203e0d0603c0809769848101f008348ee12040041ad20604dc0008008341e1528b0002408008b818136
  | 7, 0, 1 => 0x9020020d0785496e1204064020c07a0dc24086c0041a0c07b8002408008141e076090203201062cc1ee080f834183b07869c2408008301e4105b820020d0604c121a7040041a0c1d83ca2e1204005a00c1983dc001218834180f04b048100d0603c2809709020020d3f83c2ae12040041a3607855c6a0800834180f0ab848100106830be097
  | 7, 0, 2 => 0x48101f008348ec08210041a0f0a869c24080c804b80c07b800240800834be15600048101f0683c88c1204064020c07aadc5008210041a0c07b800240800831620f6090203e010684c2ae0033020020d0603d81001068301e0412384810190083c26157090205401060cc1ee080c8046c400603dc0012041081a410ab0482e01068301e4b7
  | 7, 0, 3 => 0x90203e0106b701ee1204034180f60825c240821034184125b848100106830fadd709020020d0637026e080f834183b07811db61204064020c07b848100d0604c7c097040041a0c0204c12e12010041a0c07825c00080083426150d336824080683c2a0976c84810190083026e0800834800c07855c100117030760f023848100106a50180f7
  | 7, 0, 4 => 0x48100d0985412cde09020020c1983dc00080083408130ab37c240800834180f7090201a7f0603c48e0009008020d078558001204064a00c07b048100106830765f7000201a0c4d01012c12041081a0f0a825c00084c864020c07b0481001060cc1e0976f048100d0604c12e08210041a0f02055c10190f804180f0d384810190083c2a727
  | 7, 0, 5 => 0x6c84810010603c16ee009020020d0603dda612040040a0f0ab84810190f8301e097090201a7f0604c12e12040041a0f03881c24080c8041e154bb820321f008301e047090201a360604c12e00090200233078558100106830ba0f0d38203e01068ec1e1a7040041a0c1d84c34e1204064023606131c2408008341e1556b820846a008341e157
  | 7, 0, 6 => 0x90201a0c2e83c12e12040a832010604dc100106830ba0f0238203e01068ec1e047090201a0c1d84c12e0800834183b0204dc0023040041a0c07b048620d0603c122477104810010683c2ae0004064180f048698240806831c20f04b848100d0604c124b7698481001170301ee12040341e070a825c2408008d8183307bb6424083c804180f7
  | 7, 0, 7 => 0x902032011983c2ae12040041a9507855dc412040041a0c2fb848100d0603c12e376d04810190083c2ae0004064180f020258240800835340f0ab8481019008301e2476f0481001028301ee12040041a0c098d1c240839834180f103b7824080f834760f709020020d0603d8ce12040041a0c6283dc24084b0041a0c09b8481001028301e097
  | 7, 0, 8 => 0x201a0c5203c12c08398041a0f0a869c24080f805500c07b8481019210041e1576f04810190083026e12040041ad20603dc10010683008410ab8481001028d8180f7040041a0c07a9c34e12040643e0c1d83dc24080f8346c3b07b848101900830260971a820020d0604c12e1204064020c098f9c240800815c80f0ab8481001610341e157
  | 7, 0, 9 => 0x69848100d0785412e1204064020c09929da612040041a0f1038481019008d8181370407c020d0603ca2e1204034180f53825c240800834180f68b820020d0603c08a77000481001068314ac12041cc020d0604dc24080083418470ab80024080c80426156000d410010684c2ac1204064180f26025c240800878180f53b848102a008301e0b7
  | 7, 0, 10 => 0x6f04810010603c16e0014020020d0603d824080c804183b09b848100d06268260971a820020d060ec26e12040041a0f0a881dcc1204034180f04b8002408540301e096090203e010683c2ae0009020020d4a04d8240800834264d0ab84810e500834180f709020e60d0785412e1204064020f03855c240800834183b36b820e6010683c08157
  | 7, 0, 11 => 0x40041a0c0792c34e12040341e1504aadc2408008d8180f05b80024080683134ab600048100d0610496c12040041ae70603dc106a00834180f04b848101f00834185f7040041a7f0603c34e120407c840d06105c0008068301e0928b19c2408068301e0970004810010785416c12040341e0704891c100106830080704b848101900830ba0f7
  | 7, 0, 12 => 0x9020020c1d83c16e00041a8020d078558000800834185d023020020d3f8301e047698481001310301ee12040346c0c03825da61204178020c07bb8824080f834760f70407c020d0604c34e123d0041a0c07ba1c2408008342615393848040113034180f709020021e1b0301ee000902002520603d800080083408070ab04810010283c82157
  | 7, 0, 13 => 0x902032010785416ee209020020d061bdc24080c804180f53b8481001068d80ea77041081a0c0782434e00090201a0c2f825824080f834181304b84810190603c2609709020020d0603dd2e080f8041a0c0204dc24080c805a00c07b848100d0603c124b7090083e01068301ee0009020020c07abd81001068301e0425b848100106831020f7
  | 7, 0, 14 => 0x6b04810010683c2ae000902002620603d9cc1204064020c07b848100106831344b700048105e008301ec0004004183307869824080c804a40c07b8481019398041e157041a8020d060ec1ee1204258020d0603dda61204064020f0ab820020d1b0301e8a7000201a0c0982434c120407c020c1983dc106a00834180f25b84810790c8041e157
  | 7, 0, 15 => 0x6f04810010697c2ae670902032010603dc2408008b8183b09b8481001028301eea7000201a0c0204c12c35040041a0c07825c2408008346c0704b848100d0603c12dd700048040d0603c12c12040041a0c443a1c2408008341813123b4c24080683c12247090212c0106b201ee0004064020c021318100106900180f53b820840d0603c08097
  | 7, 1, 0 => 0x4810011b8301ec12040341e410a825c240876064020c07b848101f00814180f7000d410010683c2ac1204004180f05829c24080683c2a09123848101f068307613709020020d758301ee00090201833078258000800835600f0ab00024080c8041853600020020c1983c08c0800814180f0a869c00080c804180f28b020846a068301e097
  | 7, 1, 1 => 0x90200a0c0785412e000902054011983d81001028301e040ab8203201060cc1e1a70002002050603c34c08008352a0c07869c00080f834760f0d30481019008d81807771048100d0603c12e23040041a0c07a9dc24080f834760f103820020d200301e0970902084010684c2ae0800834189a07869c0012040341e1404b020020d48030760f7
  | 7, 1, 2 => 0x1a820020d060ec1ee080c908020c07869c001204064020c2fb020020d062681e047090203e0106830dee12040643e010604dc6a080f8041a0c09b80024080c9081841600020020d2003c2ac1204064020c0792dc0012040041a9407b0481001060cc1e4c709020020d0603d12e1204005da0d07855c24080c804180f253800100106830083e6
  | 7, 1, 3 => 0x481057008301ec12041cc020d079c9c1001069741e150d384810f000834180f709020320c1983c12e0004064020c098698001204014180f04b3bc2408008301e0b704064020c1983c08e12040041a0c07bb9c000800814180f02336824080c8301e097040041a950603c08e12040041a0f0aba1c00080f834760f023048101900a8c180f7
  | 7, 1, 4 => 0x9020020d0603de6e12040a832011983dc24080c804180f6eb848101f00818180f7000480419008301ec12041081a0c64105c24080c908180f04b820020d20030760f709020020d0603de4e080c908020c07811c24080c804180f2b38002408069fc1e24609021e219008301ee0009020020c078298240800834185d09b848101f0083476137
  | 7, 1, 5 => 0x3004810010683c2ae120407c020c0782dc24084b0041a0c41b88c1001068d8180f709020e6010683d2ee0800834180f10069c240800818180f10384810010283c2a09704064846a008301ee1204034ba0f0a825c001204064181304b0006a080683026096040041a5d078102ae1204004180f05ad5c240800834185f74380010190083008136
  | 7, 1, 6 => 0x90201a0c0782440e120415c32010603dc1001068301e04103b8824080c804180f7040041a0c0791034ed309020020d06119c24080f834180f04b848100d0604c9a09709020320c0781c12e080f8041a0c0201ddbc12040045c0c07b84810190083c8215700020020c0782c34cf409020020d07855dbc12040040a0f0ab8201a0c07854121a7
  | 7, 1, 7 => 0x9020022e1b0301ee12040041a0c09a9dcc00800834180f7438201a0c078102a0970407cd401068301ee084107c020d0603dc240800835a40f0ab8481050008341e1570000004010683008a1204064020c7a83dc2408008146c0f0abb4c2408008348e157118481001068301ee0009020022e07855824080c804180f0538481001428301e0b7
  | 7, 1, 8 => 0x9020020d07855a2e00040041a04208558240800834188807b848100d061c01e09709020020d1b2540ee12040041a0c23825c0012040643e3b07b048107300834261576984810010684c2ae12040041a94098f9c1001068301e04223848102a0c8041e07709020020c1983c26e0004004180f0202d9bc12040041a0c52b800243100834180f6
  | 7, 1, 9 => 0x40041a404a8301ee67090203e010683dc24080c804180f38b99c240800834181370004810010691c2ac1204004180f2602dc000835034180f04b180240806830260970902032010603ceceef0902032010603ddb21204064020c29b820f219008301e1a704064020c0782c34e0009020020d06119810010683c2a090d3800100d060100e096
  | 7, 1, 10 => 0x4810011c83026c08008346c0f0a869c10790c804180f02384810f600834180f70902002050603c26e080c804180f0202dc240200834180f01b848101f068ec1e137040041a0f0205412e00040041a0c4d0119c412043081a0c07b8482e4200834180f70902032012e83c2ae001a82032010604d8240806830760f103b6424080c8041e157
  | 7, 1, 11 => 0x902002550603c2ae12040041a7f0604dc500800834180f25b8d4101f00834180f7090203e01068d80ee12040041a0c1d91dc24080c804181326bb4c24080c8301e09709020020d7b8301eede090201a0f0a825c240800834187d07b998100106830264d70902032010603d6ae12041e4320c07825cce12040341e1504b82032010603c2a1a7
  | 7, 1, 12 => 0x9020320c0785412e12040041a0c6e17dc2408068d81e1504b800247a00834180f6140481001068301ee080c804180f02055c1001068d81e040ab84810011b148180f70902002650603c2ae12040040a0c079c9c240800834fe0f103848100106830264b7040041a3b0785434ed4090201a0c07825c24080c804180f1038201a0c07824481a7
  | 7, 1, 13 => 0x203201060100ec0800834760f02055c24080c8301e0955bb68240800830660f704034180f0202448e12040041a0c23b75c240800834760f103bd024080f834760f70407c020d0601106e000902002550603d8101f00834800c07b848101900a14180f76f048100d0617c12e12040041a8107855c2408069fc1e1504b80010010697408156
  | 7, 1, 14 => 0x20326a008301ec12040041a0c09b75c24080f835a43b07b8481096008341e157040041a0c6403c34e00090203e2e1d83d9e812040041a0c36b84810012a83c2a72709020840d0604c12e12040041a0c07b8dc240815064020f0ab8006a08068301e09600048100d1b01c12c1204064840106131c240800814180f4bb848100d1d83c2a097
  | 7, 1, 15 => 0x40041a0c6403c08e12040040a0f75055c24080c8041e1504b84810010683d2215700048101f008cc1ec0004034800c078258001204004183309b048100d0603c9a097710481001068308ee120407d840d0603dc24080f8352a0c07b84810010603c260b77c0481001068301ee1204108020c1983dc24080f8041a0f6eb80024020f8041a0f6
  | 7, 2, 0 => 0x7104810010683026e12040041a0c07a9dc240800834180753b8481001068301ef976f04810190083c2aeda090203e0d1d83dc24080c87c840c07b8481001540301e157090203e0d0781c12ed309020020d061f5c0012040041a0c443048100d063201e097090212c420683082ed309020e6010683dc1001068301e720d399c24080c8041e157
  | 7, 2, 1 => 0x902002371b0301ee12040041a0c4d04ddaa12040041a0f0ab80010010283c2a1a6090208401028301ee1204064023607855c24080f9081a3b07b820020d0603c08727090203e01170301ee0800834180f0a945c0012041e4020c26304810016103418477090203e010283c2ae12040040a0c09855c106a0083418c807bb68240800814180f7
  | 7, 2, 2 => 0x902032011d83c2ae1204035340f0a825de81204034180f04b84810190603c1224700048100106830fac0009020020c079dd824080c87c023307b820020d690301e1a70902002c20683026e1204064020c1984dc0012040040a0c09b0001001170301e1a609020020d4a83026e00090203e0d1d84d9bc1204064020c2fb8002408398341e726
  | 7, 2, 3 => 0x4810011c8301ec00040045c0c07811800120b8041a0c07b0481001069701e1570004810050785412c001c020020d0604d824080c908020c09b84810010683c2aab7090201a0c07a5c12e00040040a0f020558101f00834180420b820020d1b1001e157000d41019008301ec000902032011b01d82408008341e830ab8481001310301edd7
  | 7, 2, 4 => 0x203201200301ec1204064020c07935c240800834b00f0ab84810790c804184c709020320107854ace120407c020d0611dcce0800834180f6eb848100d690301e09709020a00d0603c12e12040041a0c2f855c240800834ba130ab820020d690301e04769848100d0611c12e00090205c0c07825800120415c020f0ab04810420683082157
  | 7, 2, 5 => 0x9020020d0604c40ed309020020c1983dc000806830084104b04810190f8041e07769848101f0683c12e12041e4020c1983dc24080c80418c807b8481019008301ee8709020020d1b3201ee12040041a0c0792dda61204034181304b848100d7d0301e09709020020c1983c16eda09020020c0782dc101f008341e150d3820020d0604c2a1a7
  | 7, 2, 6 => 0x9020ae190083c2ae00040041a0c021358001204004181305b0002408068308e096698481059008301ee120407c1a0f0a825c001200834180f01b0486201068301e09709020020d0603dfaefc09020022e0603dc101f008341e040ab848100d0604c2a0977d8481019008301ee1204108020c0782dc10010683008130ab84810960f834760f7
  | 7, 2, 7 => 0x4034fe0c0782434e1204004180f0382dde81204064020c07b8481001068301ead7040346c0c0782434e000407c020d0201d8240806831b80f04b820020d69240180f709020020d098554eed309020020d07891c00080683c2a090d30481042068301e09709020020d0604c88e1204108020d20855db21204064180f04b848100d0785412207
  | 7, 2, 8 => 0x90203250008301ee0009020b2010603d9a61204064020c23b8201a0c1d83c121a70004810010683c28cdb09020020c1983dc24087f8041a0c09b800100d078102a096000481001069752ecd30902002050603dc001204004180f47b3f8240800834180f769848101f068ec1ee1204064020c07a5dc104200834180f433848100d079102a097
  | 7, 2, 9 => 0x4034183b0781012ed309020321f0083dc24080f834760f41bb4c24080c804181376f04810010684c2ae12041e432010604dc109600834180f0d399c240800834261570902032010604c16e12040041a130a825c2408008e418131f38201a7f0603c0809709020020d098f82ae08068d8180f02025c102a0c804180f0d3848101900b48180f7
  | 7, 2, 10 => 0x9020321f0083c2ae00090201a3b07881824080c804180f47b8481096068301e097090200205720301ee1204064020c09855c2408008346c130ab8d410010683026157090940401068301ee084b0041a0c07811c2408008b8180f09b82032010603c121a70902054190603c12e0815064020c07811c2408008141e130ab80010190083008416
  | 7, 2, 11 => 0x9020020d4a03026e12040041a3b09855c24083c804180f05b82032010603c08097090201a0c0982448e08398041a0c07869c0066040041a0c09b00010190083c2a1a6000e01001068301ec12040040a0f0a9c9c1096350041a0c07b8212c8200834180f70902200010683c2ae1204064b2010603ddbc123d0041a0c07b80024080c80418476
  | 7, 2, 12 => 0x9020020c0785416e12041cc1a0c07825da6120407d840d07b820e601068301e0470004810190785412cf409020022e0603dc2408008141e154bb80010190083c081560004810013283c2ac1204004183307905dbc1204064180f04b8002408009541e156808481019008301eed309020020c0782dc1019008d8180f0d3848101900831b80f7
  | 7, 2, 13 => 0x9020022e690301ee120407c020d6403dc24080c804180f8238481019008301e32709020020d0632026e12040041a0c09ba1c0012040040c0c07b0481001062cc1e0b76a848100d0603c12e12040041a0c07881c240800834180f81b84810191b0301e097090200302540301ee080c8046c0c07811c101900830760f0d38201a0c4d03c121a7
  | 7, 2, 14 => 0x902002050603c82e1204034b80c07825c240800834187007b848100d0603c12ee7090201a0f0985412e08068d8800c07825c10010683c2a720d3848100d0603d06097041a8020d0603c2ae0009020021e0603d82408210352a0c07b8203201060ec1e04704034189a0781012e1204064020f26055dbc12040041a0c4438002408008141e976
  | 7, 2, 15 => 0x40041a0f02054e4e12040041a0c09b19cc012040041a0c09b848101900832100f7090200307170301eed909020020c1983dc240800834185d53b8481001068301f0676d0481001170301ee00090203ec20683da0a12040041a0c07b84810194b004180f709020020d0604ce4e1204258020d1b01ddb412040040a0f0ab84810010683c2aa77
  | 7, 3, 0 => 0x90208401170301ee084b0041a400603dc70080083418131f3848100106830824b77a048101f008341ee0009020020d03a9d9c412040041adc07bb982408008341e1570407c1a0c0782434e00040041a0c07a1982408210040a0f0ab800240800aa01e1567a04810010683026e12040341e1539025c24087f8041a0c07b820020d0603c12517
  | 7, 3, 1 => 0x1001068301e8a630048100d0785412e120407c020d07a5dc2408008341e3e0ab80024080081426156
  | 8, 0, 0 => 0x48100d0603c82097000006a0800834180f6000002408008346c076000481001068ec1e15700048100d0603c122476f048100106830760f800378240800834185f7000481019008301e157000481001068d81e1576f0481001068d8180f8090203e01068301e4180034c24080c804180f709020020d1b0301e098003782408008341e1570004810790c804180f70019c2408008341e157
  | 8, 0, 1 => 0x2408008141e156000481019008301e417003d0240800834180f700180240800834180f7090212c4200834180f809020020d0603c2a978000481001068301e72771378240800834180f800048101f008341e07709020020d0603c2a72800048100106831900f7000481001068301ee87000481001068301e4d709020020d0603c2615809020020d1b030760f80004810420083418137
  | 8, 0, 2 => 0x48101f008341e157000481001068302615700020020d0603c121a76f048101f00834180f8090208401068301e15800000100106830084160034c24080f8041a0f7090203e01068301e0980034c2408008341813769848104200834180f86d0481001068301e15800048100106b48180f700048105000834180f70034c2408008341847709020020d1b254180f8000002408008b8180f6
  | 8, 0, 3 => 0x20020d060ec1e04700048100d3f8301e09700048100d1b0301e09700020020d1b0301e04700020020d060ec1e1a70000024080683c2a0960000010010683c08156090203e0106830760f8003782408068301e09700020020d1b0301e1a700048100106831b80f700020020d0603c080970000010010683c2a1a6090203e01068d8180f80036424080c804180f70000024080083418476
  | 8, 0, 4 => 0x48101900830760f700048100d062681e0976f0481001068301ee8809020020d0603c2609800354240800834180f7000481019008d8180f700048107300834180f70000024080c8041e1560037824080c804180f7000481019008301e097698481001068301e1586ab4c240800834180f871048101f00834180f800048109600834180f700048102a0c804180f700048100d060ec1e097
  | 8, 0, 5 => 0x73048104200834180f87a048100106830760f86d0481001068301e09809020020d0603c8215800000100d0603c121a6000481042008341841700048101f068301e0970004810010683c2a977000203e01068301e04709020020d060ec1e138000203e01068301e1a70004810010683c2a727090203e01068301e20800048100106970180f70004810010683c2615700020020d1b100180f7
  | 8, 0, 6 => 0x90208401068d8180f809020020d0603c0e0980000024080083426156000481042008341e15700378240800834181376f048100106831b80f800048101f06830760f76f048104200834180f8000481001068302609700048100106830263e709020020d69030760f8090208401068301e098003682408008341e15700048100117030760f700000100d0603c08096000481001068301e247
  | 8, 0, 7 => 0x698481001068301e098000481019008301e4c7090212c01068d8180f80000024080c8301e096000001019008301e046090203e01068301e13800048100106830ba0f700048101f00834760f70004810010683076137000001019008301e1a609020840106830760f80004810010683c0e157090208401068301e4b80004810190f804180f7000481001068d8181376d048100106830760f8
  | 8, 0, 8 => 0x9020020d1b0301e158000001001068301e5160019c240800834180f7001802408068301e0976a8481001068d8180f8000481001068301e3e709020020d0603c12ab800398240800834180f700000240800aa0180f6698481001068d8180f86f0481001068301e158000481073008341e1570034c2408008341e15709020020d0603c2a098000481001068301ea7700048100d0603c26097
  | 8, 0, 9 => 0x7134c240800834180f8090203e01068301e07800000100106830261a6003682408068301e097000208401068301e1a700000240800834185f600048101f0083418137000481019008301e1370000024082103418416000481001068301e4b7698481001068301edd8090203e4200834180f8000481001069fc180f7000481001068d8180776d048101f00834180f869848100106830760f8
  | 8, 0, 10 => 0x48100106831340f7000481001028301e15700388240800834180f7090212c1f00834180f800048100d0603c0e0970004810010683c8215769848100161034180f800000240800830660f600020846a00834180f700000240806830260960000010010683008136000481001068301edd700000240200834180f609020020d0603c12248000481042068301e097000208401068301e047
  | 8, 0, 11 => 0x481019008301e0770034c2408068301e097090203e01068301e83800020020d0603c2a1a7000481001069741e157090203e01068301e1580000024080c80418136000006a08008341813600048101921004180f769848101f00834180f800048100161034180f700048101900830660f700000240800814180f600048100106a54180f70000024080f834760f60036824080c804180f7
  | 8, 0, 12 => 0x481019008301e0b70004810010683c2a0976f0481001068301e09873378240800834180f809020020d1b0301ea78000001001068300807600048100d0603c12ab7000481001068301e447000002408008301e0b600048100d0603c2a09700020020d0603c08157000481001068301e20709020840106831900f800048100106830264d7
  | 9, 0, 0 => 0x20020d0603c34c120407c020d0603dc240800834183b07b8481001068d8180f70004810010683c2acde09020020d0603dc240800834180f04b8481001068301e41709020020d0603c2aed309020020d0603dc240800834180f03b80024080083418136090208401068301eeda09020020d0603dc240800834180f09b80024080c804180f6
  | 9, 0, 1 => 0x1204034180f04b0001001068301e046
  | 10, 0, 0 => 0x240800834180f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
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
  | 0, 0 => 0x2ac155518337cfffcd7fe07bfddf7fff75ff8befc00039c0000000000003ffc000000e7ffff000ffffffc60f23c003ca1ffe10000039c000000000
  | 0, 1 => 0xe73fcd75d5b003001ff23dd704fcd33f83351f81ec2acac20abc75d67000c007c00e00003c0000000000000000dc3ffc35e001efffff000fffaaa800
  | 0, 2 => 0xffff18fffeaaaa4c370c63f24dd72d354d4f7d50e28a63c240c20ab4555670ffff18c0328a2a4fffffff000000000effbfffbffff5ffe9ba3dfa6bf5d1cf
  | 0, 3 => 0xfb3f083ef1fff9c377dfe3cd4fe0fb354d410eac35d738ffffc20ffffffe70591708165028b8c0000000fffffffffff3ff83ff1ffffc0000000ab0555460
  | 0, 4 => 0xff3ff83ff1ffffc3c8f000f287ff840fffc003ffffff180240c20094000630ffffffc00208220fdbf3df54baaa98f5414f0150028a6001303df04380018f
  | 0, 5 => 0xffffffc012082a4fbcefe0efc7fd7f0abeb0feaffd759fc000fff00000039f0dc3ffebdf555ffffcffe0ffc7ffff000c0e0ffc375d58fffffff004800293
  | 0, 6 => 0xef3bf83ff1ffdfc2acafbcfff7df77cffffffc0328a2a4e88a000008208000ab2b082af1d759c003001f00380000fffff083ffeaab8c3fcfc60abc77def0
  | 0, 7 => 0xdc3ffc35e001effc8f000008228800f23c073cadffe13000001c00300000ca2280028a1d74100000000ff7dd77ffff3ff83371fa3ec3ffffff008228800
  | 0, 8 => 0xe72ac1555183fffc6300c20821000c007c40e00a03d775fff5d78a2fbf00c007d50e28a63fc8f39cffb7ffd6c0000003c8175c102acafbc000000000
  | 0, 9 => 0xff3ff83ff1f7ddc2acafbc000000000ab2b080030820840000380ff05d75600dc318c012000a4ffcfc6000c228a90fffc003ffeaaaa4ccb300322881d843
  | 0, 10 => 0xfffffffffffffffd5053c05400a2980dd37f83751f8bec3ffffff00c228a100000e73fc175d582acafa0ffc7df7700000003fcd75d5b3c8f000fb87ffc60
  | 0, 11 => 0xe73c8175c103fcffe0efc7fd7f054d4f7ffcf7df7beacac20fbc7df6700000003fcf7df7bc00039cff35d756cff3ff82af1d759c1405000f205f7840
  | 0, 12 => 0xffffffd50e28a63fffffff00c208210cd33ff375df89ef3bcefe0cdc7e87b0fffff8fff3ffffcf34cfe0dd7fe2fbf0000e73fcf75d5bfffffff0d78007bf
  | 0, 13 => 0xe73ec175d18364dc20d947e2e300000e7288155410000039cef05d55600000e73fcd75d5b3c8f39c000000000cdf3f8f353f81ecc00039cff7df7fff
  | 0, 14 => 0x10c407c40e00a03c000380ff05d75600000e72ac155518003039f000000000f6fcf7fdafffe73d4050005000a280000c000c00200000c240fbcff75d777c
  | 0, 15 => 0xafebffebffd75fff77dfffcd7fe0fbf0000e73fcf7df7bf34cffcff77f77fc0000f7c00155473ffff000fffaaafbfff3fff3ffdfffff3ffffff000800083
  | 1, 0 => 0xdc3ffc012000a4c000000ffb7ffd6cabeb0feaffd759fc000000fff7fff7c0000003ec175d183ecffbc0000000005014e73fcd7df5b28ba01fa2bf5d04f
  | 1, 1 => 0x54d4f7d50e28a63f77dfffdd47e2fb054d417c00e08223c000000ffb7df56cffffffc00200000c000000fff7df77c0dc3ffc11e000e7c00039cff7dd77ff
  | 1, 2 => 0xe7150c208433ecffbcfff7fff7ca228003ca1f7c103ecfc20abc77de7022c807c8ae07413d5353dff63df79cf0000e73d8d75c53288a39c000000000
  | 1, 3 => 0xf23c003ca1ffe103fff000fffaaa98fff3fff3ffdfffff01303df54388218fffffffc000000e7c370fffff7dd77ffff3fff0000000003ffffff008208000
  | 1, 4 => 0x54d410c00208220fbceffc000000000ffff18c0208a2000370fff000000000ab2be83ff1f7ddc3fcffe0dd47e2fb0ff3ff83ffffffffffff000fffaaa800
  | 1, 5 => 0x32cc07c02e02203fffffff00000000054d4f7d40028a003ffffff0000000000000e7034c0014b3fff000fffaaa80fdd37f83fd1fdffc334cfe0ff47f77f0
  | 1, 6 => 0x10c407c00e00203fc8f39c008228800000007000c000033fff043fffaaa88300c0e7ffcf75d5bc03001f32381704f8923082ad1d559c15353df000000000
  | 1, 7 => 0xffff18c0308a2842acac2089c74863000c007c000000003fffc6300c228a90ab2b083ef1f7d9c374dffcdd77e2fbcffffffc0308a2a4000039cff3dd75ef
  | 1, 8 => 0xffff18c020820003ecfc2000c228a1004c0f7ffcf75d7bf34cfe0cd4fe0fb3fffc00fffeaaa00fc8f000a2875d0400000e72bcd5555b2248fbcdd77c273c
  | 1, 9 => 0x903ef000000000140539c000000000cd33f8335ff81efeacafbc00c2082100000e73fc175d5815353df0008208830000003ffdfffff288a000ab875d460
  | 1, 10 => 0xab2b082bffd75fffffffff5000a2800fffffffffdf7ddf3ffffff094000630ffffffeaf1d759c288a39cffb7df56c5014e7150c28a432acafbcfff7df77c
  | 1, 11 => 0xfffffffffdfffdf3fffffff287ff840000000150e28a63eacac20a2875d040ffffffeaf1d759c3ffffffff35d756cfffffffff1ffffc3c8f39cffb7df56c
  | 1, 12 => 0xab2bef3ca1f7c103ffffffffb7ffd6cf6fc10fca3ffe30f40d000d007e28000dc3ffc2500018c3fffffffbc7ffe70ab2b0802500018c3fffffff287df040
  | 1, 13 => 0xffffffc00e00003c240fbc0d700073cf23c00140028a003fcffe0ffc7ffff0ab2bef3fedf7d5b000039cdd35c252c000000010e00063c0000000d78007bf
  | 1, 14 => 0xafeb18eaf3d75bcfc8f39cab875d460ab2b082af1d759c3ffffffa2875d040000000000208220d5353df04382098fff3fff3ffdfffff3c8f000f6bfff9cf
  | 1, 15 => 0xfb3f083cb1ffe943ffffff04380018f0000000012000a4fffffffefc7fd7f0fffffffff1ffffc2acafbcaff75d77c000000175e28beffffffffab875d460
  | 2, 0 => 0xef3bff3ffdffdff0130043000800083ffffffffedf7d5b000000000380000f5dd718c012082a4fbcefe0ffc7ff7f0fffffffffdfffff3c8f39cf6b7ff94c
  | 2, 1 => 0x2acac20abc75d670
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa801212ac504119331cfd0cc27e0780dc77f6b709f8fe2bf1079cfc2410400003e5ac000fbee6fff0694fffc10464f03e52bc01ffee2bff07bdfffc10475
  | 0, 1 => 0xfc41e73fcd34d5b3cf013df3fcd317dcc33f03301f81e02aeaca5abdf1c67503c00d40fe0001d40e002503d8000750fc1ad43fe0011d7ff0210fff800000
  | 0, 2 => 0xffc08c7ffe000047ce0129f0ccd31195454d6950838e62aae04a5abdc1047503be18c032cb2a4ffffffffc2410400ec7bf43b09ff1e0291aa10a4271c200
  | 0, 3 => 0xfbbf7bfef7ffffff30dfc2cc07e0f82a81531aac50c339bff06b5fffc104755b957bd6f638f7fc00000003dbefbfffc3ff2bf01fffe2aae04a5abdc10475
  | 0, 4 => 0xfc33f03f01fc1e03c00000f00410000fffff7bfffffffb82e04a50bd800475ffffffff090c320951fb5a5423efb8a5794dbd5f638e7fc110210042000000
  | 0, 5 => 0xffffffff3b0c324fb0efc0ec07fc780a86b242a09c71803f1fffffc27fff9bafc1ad6bff0411d7feffefffdffffffff81ea7f3334d467fffffffcec10411
  | 0, 6 => 0xfc3bf23f01ffde23ffafbdffffdf77dffffffff3bcf3a4c00a80000030c200a82b202a01c71800010010002000000ffc1ad7ffe0011d6aefce7abdf3cef7
  | 0, 7 => 0xc41a4030800100000f84200032ca82f07e57bccdffefb80f003503f800075a02a002801c7080000000003d8c317dcc3ff0b301fb3e0bfffffffc273ce82
  | 0, 8 => 0xfc41e73fcd0411900ef86300cb0c21103c00d40fe00e1fd7f57ff5ff8e3dff03c00d40fe38e7fff1ffdeff37fffeef000423c0134c423ffafbdfc2410400
  | 0, 9 => 0xfc3ff2bf01f7dc23f1af9cfc241040003aa084032c30847f00788fc04d3508038008403200004400f84200032ca82ffc0843ffe0000448e302723d81c877
  | 0, 10 => 0xfc7ff6bf09fffe2950534a5400e398adc37f2b701f8fe2bfffffffcef3ce93fc41e73f0934d423f0af88fc07df70800000000c430c5b3e0fdcefb17fffee
  | 0, 11 => 0xfc41e73f0934d423f0ffcafc07fc780fc55f7bfcd3cf7bbeeadadfbdfdf77d00000000c438e7bbf10798fc24d3508fc3ff2bf01c71803c0514af004f398a
  | 0, 12 => 0xffffffff093cf62bfffffffcef1c611dc73f63709f8de2330efc0cc07ec780fc3ff2bf01fffe2b30cfc0cc07e3f8afc41e73fff34d5f7fffffffffc10475
  | 0, 13 => 0xfc41e73fcd34d5b360ddcad807e3f8afc41e73f09041003f1079cfc24d0500ffc1ef7fff34d5f7f1ffdefc2410400cc33f03301f81e03f1079cfffcf3dff
  | 0, 14 => 0x13c40fc4fe00e1fff0078cff14d356cfc41e73f09041003ff07bdfc2410400f47ed6bd09ffee2940514a5000e398a0380084032000047ff07bdfffcd357d
  | 0, 15 => 0xafebad6bffc719d731dfd2cc27e0f82fc41e73fcd3cf7bbf1cfd8fc27f3788003e528001ffee2bff0210fff800075fc7ff7bfcdffffbbfffffffc2410400
  | 1, 0 => 0xffc1ef7f3b0410440000000313efbeeabeb2d6affc719d400000003dbefbfff801633ec534d5b3fffffffc2410400fc55f7bfcd3cf7ba8fa835a3ff1c275
  | 1, 1 => 0x57d4dfd5fe38e7ff71dfdadc27e3f8a03d41dc0fe0823dc0000000313cf36cffffffff3b04104400000003dbcf37d07c08c413a000047f1079cfffcd357d
  | 1, 2 => 0x5440c6150830c423ffffffffffffffff02a423c01f7cc22aefce7abdf3cef723c80d48fe0701d7d1535af424f398af440c63d0934c423f1af9cfc2410400
  | 1, 3 => 0xf3be5bfcf7ffefffff0210fff800000fc7ff6bf09fffe295103185420c3108ffffffff09fffe6fff07bdfffcd357dfc7ff7bf09041003fffffffc271c600
  | 1, 4 => 0x1410800008220bf1efdcfc241040003be18c000cb2a0bff07bdfc2410400ffabeb7ff7f7ddf7f0ffcafc07f3f8afc3ff2bf01fffe2bff0235fff800075
  | 1, 5 => 0x3cc0dc0fe0321dff1ffdafc24104005454d6950838e62bfffffffffc104750c41a503cc001193ff0210fff800075fc37f2bf01fcfe2bf0cfc8fc07f3788
  | 1, 6 => 0x3c40dc0fe0021dff1ffdefc273ce8200400500cc000193ff0210fff800000ffc1ef7fff34d5f4cf003d33f81307da823202a01c41803f157defc2410400
  | 1, 7 => 0x3be18c032cb2a4e20ac8088070c60003c00d40fe0001d40ef86300032ca82f82b623e01f7dc2371dfdadc27e3f8affffffff09cf3a0bf1079cff34d356c
  | 1, 8 => 0x3be18c000c308000ef86300cb2ca93fc41e73fcd34d5b330cfc0cc07e0f82ffc08c7ffe000047c0f94af0071c200ac41a52bcd041193718f98dc27c3708
  | 1, 9 => 0xffc1ef7f09041003f157defc2410400cc33f03301f81e03ffafbdfcef1c611fc41e73fcd34d5b3f157defc2430c8200000000c4fbefbaa0ac84ab171c664
  | 1, 10 => 0xabab296af7c719d7fffffffc24f3d8afffffffffff7ddf7fffffffffc10475ffffffffffc719d7f1af9cff37df76c5454d6950838e62bf1af9cff37df76c
  | 1, 11 => 0xfffffffffffffffffffffffc27fff8a000000000038e62aaeaca5a8071c600ffffffff09c71803ffffffff34d356cffffffff09fffe2bf1ffdeff37df76c
  | 1, 12 => 0xffebef7f09f7dc23ffffffff37fffeef03e52bc01ffee2b40d94ad007e3b8a0fc1ad43fe0011d7fffffffffffffffabab296af70411d7fffffffc27df708
  | 1, 13 => 0xffffffffff0411d43f06b50ff800475f03e52bc013ce62bf0ffceff17fffeeffebef7fcdf7ddb3710798dc24c3508000000000000000000000003d800075
  | 1, 14 => 0xabab296af7c719d7f1ffdeff371c664a82b212ac5c71993fffffffc271c6000000000000082208115252042020882ffffffffffffffffc0f94af007ffb8a
  | 1, 15 => 0xf3be5afc33ffee6ffffffffc24104000000000032000047fffffffc27fc780fffffffffffffffebfaeb5afff1c67500000000f638e7ffffffffff371c664
  | 2, 0 => 0xfc7bf73fcdffdfb0000000000000000ffffffffcdf7ddb000000003d800075039418c03208224ffeefedffdfff7fdffffffffcdffffbbd1fb5af427ffb8a
  | 2, 1 => 0x2aeaca5a8071c600
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 265 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 265 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 265 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 265 then wireAt i else 0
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
  | 4 => 5
  | 5 => 106
  | 6 => 1442
  | 7 => 2815
  | 8 => 742
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd01eb2b3ce553712caa331dd47e94c2d223e676c
  | 5, 0 => 0x97265180961603ae9598c155940f223291fcbd9f9141ff828ead06a98496649b812364047e2718977ce07e4d7a6f678b7986fc88793c01f5719f9a79653a2c4860fcfdaa5bbd010e59f24d9f590abbe556b685a5562a28aa5542ad5b553c97b5502713244bdf9eda4bb2bbe84afd9e174934227645821d413f87658f3e3636853a53c8b138b6d6a137cb12d636915c6e364ed476332ce0a532d325a231377df22962955027798b7826c5fa0226c5a6ca24a6c38123df3e83200e010e1f5bb8061ede97f31c52a0071c3680fc1a085ddc18b8c72f180d162314faf35a124f6a36111c5fb30f258e960eff0ab10e08e00009e0dbdb02cd554b02c5307d00e013e5
  | 5, 1 => 0xfd6b39c2fadf2db3f49d68ecf3f90d18ecb606ddec0b1d84eb341a86e8452fa1e7f8528ce5e1719be590b6fde49ad751e05dcd92de73119fde2b984fdd4e4d98dd1a5b1cdd08dd43db702c34d86599f2d37dd682d30a92bcd0c93276c8b69c9dc337f034c2c83791c2c627eebfd39ad7badec5dfb5a82bdcacf6e38baa0de4e6aa093dcba92bddb5a821ab87a794c802a77f1741a22682d79f36a4059d317e819bab89ae9a0209a7
  | 6, 0 => 0x9bd31cf09a1aeb2098bf20d095e84ee091159e808d3adba08c77479088f7f680888f0ea087ab52b085d7afa08548f17084687ce0838a80b07d03541078cb6090789271a07263b9b06f6773106e5e1ca06e1271606c0935606ab488906a5dad8069fb249069eb3ad066c6a5e064552b00604c1e905fcea2e05bbf34205675343055b804c0512e68e04ef07d004ee307904e4340b04e26dec04dfaa6304886966046be6db045c9f36044d69630421600703d201c103cfb04703b34bc003a3bf20030c4a570280eafc0271765d02607270025835f1024c628a024a020502270b9101ff57b101b9ad3b01467f080104b42a00cc3594009aa721005219b1003d46f1
  | 6, 1 => 0x13864a0f138581fe13810b8212d555981275ecd51274f58712688b211262c7fa1214548412053ce412032d4111cc59d711be47031143fa85111ee2ff111898751115aa481100321e10f7781810f4ef12109fe1c8109c820d1077acb9103c2c9f0f9054b80f6b2c8f0f3b72930f14b91e0f10a02a0efe0b3a0efd143c0eee0d960ed48efb0eccb7400e98f4530e8ed81b0e6880cd0e47373f0e46ee300dee402b0dec23f80de44c3d0dbf77d60d891f440d8687440d15d59f0d139fef0d091ee90cdba9030cae0d710c4670c90c20eae60c12d1f90c05aa5d0b6afd030b3d440e0b10de740af3286c0acab2400a65fbd50a5cc6ef0a3573290a1bcb320a0cea5b
  | 6, 2 => 0x20f2bbd020ef7ff020dcd592209fa9bc2099d46d20977427208a8efc2085ec57207fe9661ff3d1d51ff2102c1fde388a1fd528dc1fbbaa661f8b04051f68c48d1ed891c31e6703e11dca59811dbce7291dafaea91ccdc64a1c9659e41c23e8ea1b4b6a371b38f3c41b09fffd1a97ec0a1a8fe4ca1a0ca399195c3283190dc63218fb8c0b18f3b45018e7942d18b71c4c189c2528187585ab184f24c5184636a51837b361181069e51809ab8717f5bf3e17f3a1f017de9cac175f83371734d7dd16cbbec0169f6270165c81861658ec56165701d01654c0e91615b49115bf0d9f15708153154f4f5a14e0f50b1492d8731469f1a5145691c613dae28913b1fbd8
  | 6, 3 => 0x2d88a0c02d7a99cc2d7109772d27a7602cfe99a32cf5607b2c45e7eb2bdf030a2bae0a622b77b51c2b5452852b4bb68d2b2f97822afba8a12af5e1712af417682ad870cc2a243ffc2a06a45829db6eef2974afef2946a22928fa71b928aa1930288252a7287ed636282a191f28003a5427e4d59527d65a7527d5ceef272cd58926d60184268628a426305b6c25a44938253be3bf24ed6bb624e8292f248bac2a24678f2c2402d8e523f5c1e923f409e02399624a238ec989238aa09f22d64b5222d2293422bc3e9b22b87ca422a9b3942293695e227f4e192273b3662247980f223cdded221520452202135a21e7917721a63c882172ee6e212c7be52107b2e3
  | 6, 4 => 0x3827a0bb37fba35637f3398937ec76ac37a87f58379a7acf379525d737887a15378234f43709ba7436c5d756366926fb35ee067335bebd5035bdb143359390ca351c3ce234cdbc5034b0c9a333c5ae833392dfa5338b07ea335f367833401dea32fc7e7c32ea998932dd438032dbf56032d8550932a284ca3297d7d332603d5832301d7931fe3ffa31da6223314fc4ae314e408a3108892930fec5dc30dfecad30d9f7c6309a2b903072394f3015bee33005149d2fe8a1862fe85a292fb380192fb20dc72f9ad2e52f7db9f32f4c27a32f3c82422f16dd022f0f21d02edbd5562eaae0a32ea6c05d2e8e07ac2e6c8d8a2e33740b2db3b9962db016f22d8ccb18
  | 6, 5 => 0x440f21f243dbd8c143cfd02243ae95b043436db3433a90414323f83b42fbdebf42b448c742ad9c65426892af42410deb423b8d384231626b41dc807b41b0a6354195c1e0419326e5417ae7e74111da784096596b4040df19401496e240130cc94006e98a3fd129013f2faed63f0ce6833efa70103eecd2843eb68d7a3e16db983da513523d33f2403cc3814b3c5eae943c56e9033bf30c303bed57f63bcc4b8e3b7b2ab73b7a7d2d3b4822d73b173d003ae3e08b3ab2863b3a711fd93a6041273a542b293a47bb8a3a3c85f83a3931883a151ed139ec9a3e39d5927239a6d15b3956271938f119a138efeb3838d4e1af38d4220938bcea353837995a38308024
  | 6, 6 => 0x512f3cd1511b4c4e50e4481950cabe4050c31e4750b372c750acd7f95005e8cb4fe9a5344fd1e1f24f6c4aa64ecd1a174ec31ab64ebeaf814e875dd94e64d4424e33ef464df6cd324de765a94d8bc97f4d65692a4d56dfa74d4af54b4d34f5a44d1ff2134c81bce74bd5c4b54ba81dda4b5304974b47feb14b32e1e84a5629304a0d855a49f8261149dd534b498233624973119348fbc5514878fb4b481b4fe54802432547bafaf747af81c047740980474b801247184a7246892586468652ba46341cd245f969f545f3489e45eac13245e65afc45b84e3845a97bc24584bb71456b35304553d4144503f0ff44e12cf744d61e4244d2e5ca445a6d974443375e
  | 6, 7 => 0x5b7027a85b450a2c5b3dc5035afcfb605af05dc15acf5be05a1c02d45a19f3f559816ce7596e1c0e5951fd03592a4bf958c9d46e58b8ea5a58b5dffd58a3698a5883ff2d587d5a0158601b6d58575cbc582d38fc5814241057ee3515576033cc5738c89656a445285661ebb5564d2e99564522785629f48556165c2e55fb2c3055cf9c6255cec7b85544d5c3553c4d62552376a754779ec054691ef6545ba0d75438c247543154da5430ea8c5419937b53fe3b7953f7bced53ee42b553ed5d7f53c0a33553bd26c4537810e2532b517f5321809252eaba90528a8e9552893af3527c0f4d52166f61520235d051fff3bc51f8e62951ed403851c773915134fff8
  | 6, 8 => 0x66ad06a5667f5934664d2a836640782b6617a20d661305ea65b9660c65529d7b65190e9864f83f6464550150643c3b91642ae92c6412729763f6538c63f097a36365f149631e845a62d8cb5d62c752cc62c514a461f84cb4618082b2617a848d6136b10661335c80612d71526103113e60d9199460c19c0660a45f32608edbd9608a9c3860596506603da0325fbbf4c75f3c4d2a5ef29a6e5ecf30895eca945e5eae1f6e5e9075435decbc2e5dcecf725dc15ef75da4db465d9e8de65d9332595d8901135d768c565d45e5535cf3a2995cc3b2e25cb7917b5c9eb12d5c8e153c5c86ba0f5c715c465c1eece45c0cccd15bbd1fa25b8637f15b78fe175b725774
  | 6, 9 => 0x73d81f1a73b42dba73964e0f7387b8b9738645cd73298ab072d061547225ecb671ed6a2b719f1a877137ba83712650247065cd79704cef9f701c39857017d87b6fbb999b6fa1b55e6fa117b86eeef9706e9468b46e4321896e27da3a6e0b38006e08f7196e03c0bc6ddb96a76dd9e4066dc6dc726db187f76d7530a76d3902616cb37e446c5c810d6baeec006b73864f6b50ade66b4844506b30d6276ae8b0ed6acf1db86a9e64de6a6b4dbf6a1cc1516a16fe2a69e7d47269b7b87869904ec9691abe8f68a7e3c668496b0b684124c667fc0bdf67f5cc8267e248e567d59b0167954cdf67792dd467585c4367313bee66eb74dc66ea08e866bdbfc966b14a6c
  | 6, 10 => 0x7ffd1d6b7ff146b57fddb8997fa76f847fa5f8127f084ce17ed26e517e8444517e5fcb207e3a5ed47e3914fb7d3736b77cd889d67c60469e7c0984507bf653c87bf01ed37b987c967b901b097b86d1db7b4651597b3832d67b0b9b2e7b06baf17a98c0657a5fe6b27a56c64c7a4336957a275230794d5260794ac515794440037929e1cf78e96e7678a570be78a3b620785c72d4785b0b177830bf1a78240e8377fa924477c00d7577a6465c77a096e0774bc0517720ead276fcf4fb76de190176cb8c1076b690cb76ad48e97669297e763dc50975da851875ab743b75924c2d756e7b687566191c75205b577440cfe9743342ce740b2af17408bcc473fef701
  | 6, 11 => 0x89b2a6c689a5ff9c8990ce048989ed48895d58a58944c8998934b0f88934036e8903fade88e7cb6488d226a088aaea4488882b878827ea5888272ad888263da48825b57d87dcf200877bc5568760b8068759faf88708182986ff86e686c3580086994950867bf697862eae4f8620c3ba85c25d3885bd760185b7a7b285a5e4408536eaec85281c1984e3aaff84bfbd7584b20fc784acbde38407cb5b83db0476833bb76a831f94e582ddbc4b82aebb3182a1c3b4828fdf83826347db8228b27882102af581f06d1281e51e228175f696816a7cf381397cbe81307eda812ba212810be0fc80fdd74280f792258099c13380854553806b5bd780426d2680090b59
  | 6, 12 => 0x973c23ce9733766097318b6b96e098e7967355c09632818c96053d6d95dad0b695545d609511974f94fb60b694e7494094d1d0b394b2937494a214589408d82093bc6750938081be9368dc1a9367470f932815ae931c7eb192ec018792c431c49244d4409241ee5a923349c591c5eba39198fc599174222990fcf3f490f92980908858399055ab5f903e3572903221268ffe288c8fd9debe8f2f69968f1475508e7a0d868e439a818e0d070e8df4610d8deca80b8d622b388cc814f78cc353558c9621f18c78e2518c7501948c176a228c110a4d8c0b847c8bfb4b178bd505418b9adeed8b2319798aebb1528a7741928a414fac8a1f796e8a16b9ce89c78dfc
  | 6, 13 => 0xa2fe7b27a2f0b492a2d49587a2d1d891a2c2c863a2c29491a2b2585fa271aea1a255a84fa1975ef1a1751bcfa173404aa10dfefda0c4c18ba07725d0a04bfe0da041bc51a022c043a018e9a49fcbdfc19f9e76dc9f63b7f09f5b50b09f03f9359efde86f9ed2a53b9e0b50bc9dccd3d09d9709359d7ab9039d5f2b019d5cea1a9d4cbca09c8f176a9c86a0589bf9fc849bf6e11b9be869a39b9907e59b96d8529b8406529b721ad69b5a8a139aecec729ad82e6b9acaf6509a9e13579a77817f9a742b5e9a64879f9a3aa36a99b24a8199999b07998af672997dc32699588668991d985098c13cf7988e34309850d62d9841ba0697f0f81b97e194149795e21f
  | 6, 14 => 0xad05e47eac6a5b3fac5d7629ac41a57eac269518ac251fbdac139749ac0fd707ababf31daba6426fab581427ab572258aad5b6c2aaccb4ccaabd402daab93aa0aaac3c40aa7b60d7aa7810b9aa10bedfa9fd4afea9f8b6a3a934e2d3a92f52f2a9190e3fa90d95b2a9032beca8fb202da8cb6c5ca8a1335da847c138a843fe72a82b5048a7d83ee8a7d19d14a7c6e200a7b0e629a6e86dc8a65948dca636e042a5e48862a5addefea5818723a579af68a561647ca5341eafa512ae92a5045fa4a4ff673ca4e416e4a4799d08a44c50eda449e919a3f9f809a3e5836fa3e57e4fa3e15e93a39ac362a387c9bca3591f5ba3548f93a3401650a338e2d2a323f745
  | 6, 15 => 0xb724fb4eb71ac20db701a295b6f0835ab6c7071bb6782dc7b6616a07b644ab73b5faab07b5ed3c51b5e9db12b5b59220b5568563b54ed320b5359e55b532b415b4a4fb1db477e912b4424b6cb42fd091b40df727b40c81ccb34b2de9b324b0d3b3096afcb2f443b5b2c16a2ab2b1c5a5b262c2e6b20c714eb1fb7b7cb1ec124bb1b40769b1808e6ab1493274b13c9edfb0fb773db0e39820b0c9d526b0b490c2b092519eb07cd920b0109bb7afee1e00afd73875afc010c2af2cf0e6aef48215aeecfec6aeebf25caeeae887aeea7d7dae5de573ae401a75adf958a8adf72673adcd0e94adcbea71adb31d13adb21106adb0f589ad85d67ead40f3b4ad10fda6
  | 6, 16 => 0xc4e6d6e9c489ead8c48008d7c4769010c43fd580c3df14a9c3c68130c2e50c57c2e2fbccc2d474bfc26d549fc2211295c1ec09bcc192e9b0c170d21ac15c545ac0dc9fccc0c29569c0920075c068d010c0577498c04356e1bffcf3b1bff74d00bfcfa53fbfc58ebabf80a1adbf0ee1fdbed58030bebd2cbbbea15291be4baae3be2947dfbdcbd83dbd722af9bd5b3b9fbd2750a1bcf2b732bccd44c8bcaa173fbca87fb1bc9bb9fbbc6ed483bc52f9d8bc397b31bbfca7cabbaa89bcbb8062b3bb4278aebb2cbb75ba04a7adb9f3d35db9d3745ab96cb55ab93fc994b90a3427b88bcc6fb888a3f9b857eb1fb8431209b7d4727fb79d0730b72aadcab7277fee
  | 6, 17 => 0xd0484447d02198bfcfd53b85cfb0d25fcfaec874cf81d9d7cf75db8ccf4bcb17cf1faf21cf144009cebcaa6dce7c253cce7a27e0ce57ec36ce1921fdce10291fcde3d880cd93f8ddcd568073cd550b18cd393586cd1536bfccfb71cfccd97be5cc84567ccc488516cc2aba88cc20604ccbf7331fcbb32d31cb8111c2cb24ea6ecb13796dcaf0bcf8cad7f953ca921017ca85d20cca72a6abca58b31cca2c216cca1e4a10c9ac6cdec943b669c8e4a9acc8c401dbc89d7b8fc87f1b9dc8790748c82a025ac81e3506c814b23fc754a05ec7448ec9c7384d12c689107ac65e5153c62d2cddc62ccc73c5fed3c6c5fd5e6bc5bbf48fc580f48cc52966d7c5127b93
  | 6, 18 => 0xdb53152fdb2f1a2adb2c04c2dad2612bdac6715bdab4de7adaa73d48da80889ada2e87d5d9d49600d9d0f063d9afbb96d99f30b5d997c1d8d979c1ced9336af4d8cca263d8c886e6d8beb047d8576b49d83c308dd8097e93d7d02f1dd769e892d75aa907d7302f56d708d53cd6a40c7cd6a377c4d5f78b2ed5c6639cd5ac7f04d5383424d4fef663d45b9a04d4531e7cd43c9ef5d4147cced4121c97d3d369eed3cf3014d34f909bd340ef87d27943b6d27785aed2526e28d240152bd22b0b99d1fe4d0bd1cab815d1c5a1a2d1b05fc9d1934c55d1885a34d16fb7c8d167039ad148d45ad11b6b81d11892ced0ffbe9cd0f0913ed061f1fed0606957d057efc7
  | 6, 19 => 0xe687db9de66f6ee8e5d2bd8fe5c13d3ee59b1a55e55215dee5199f61e51701ade4d5c6a8e4b59daae46ace27e4258699e3cbdc13e3bfbaace3963e6de3311f07e2add36ae2812748e221046ae20c8b27e205ca4be20557a9e2052491e1fd7feee1f06c1ce1d78511e1caeffee1c2487ae1b97780e166dcf6e1559b8fe12b8cdfe0d4816be09f8e93e07e058be07d6e60e03e931be01917acdffef380dfd685f5dfcf95f8dfa68eb3df93dd3adf33b3eadf1c4d41def0374bdee57e85deddbc76ded30812de8c61aade87dc03ddfa6931ddc03ec5dd71ac31dd6be0eddd4d4ba9dd201725dcf21790dcd7c593dc21e8aedbbb29aedba62e4cdb9de923db678a4a
  | 6, 20 => 0xf0fd0739f0d8e625f09e1d2bf006fa02f0050c5defebec61efc7b09cefbe5965efa23a5aef6a23bbef40147aeeea7216eed2ecb0ee9a4241ee8b8f1eee853c4cee3224ccee0960d0edbd3b7dedb6f254ed2bd102ed24aed5ed010170ed00c7deec9ce3f4ec7f91eaec7e85ddec29dc6fec29c6ebec296c9aec27a291ec1f75a6ec01f3c9ebf7e90aebed4b1aebd840d3eb865a11eab519b0eaa1421fea40328fea277e6fea23aeadea03ecf1e9f5fe91e9eef917e9e77ff5e9cfbd4fe99929a3e989b504e978b117e90075e5e8ad5fb0e875c587e80a176fe7e867cde792c569e782c1ace74590e0e72e32a2e72d5d70e71d30cde7107349e6ea19b3e6a1fdec
  | 6, 21 => 0xfaf44c80faed1902fae54147fad82d75fad3ffe0f9bd7ce9f9a8b337f9963cc4f94b9521f946431ef942fa74f92001d5f8e91d84f8c04834f8af6135f8adc0b4f8a879e7f89b71d0f867c458f839c25df7d6a8fef75eb0daf727a6b6f71f5d49f70c4724f6bc1c94f69881caf68924aaf66c9e5bf66c2e0ff61462c4f56a71faf56a42d4f55cc843f551e780f54e52eff5149b26f4effb7ef4af0c6ef4a1f409f492c1a1f465e7ecf4434d9af4310520f41fe782f410cea9f409828ef39c9fd3f393c881f3772253f367653ff357bd81f30843bff2f600f9f2eb8ae8f2dcd32af28e9132f1fe4939f17e3a7cf1750596f1419069f13f2ca2f1389fc6f1373511
  | 6, 22 => 0xffb73292ffa5988cff916f0aff754fffff2ee50eff0fcbb8ff0d80a2ff02b8b5feec4facfec3e67afe9d1e61fe7f4015fe6e1703fe63f3d1fe4d1684fe365f61fd7152affd6dc768fd03f230fcf5bcb6fcd75d8dfcc1ef81fcc13280fcb39d6cfcae0856fca5789dfc9809e7fc6c47d3fc02cecffbf9a0b6fb964055fb95b7a4fb6ed06dfb08c5c3
  | 7, 0 => 0x63e36ac0620bd3c060d74be05d9b31a05d2cb9505c6c8a205bed92805b5331a0581b0c6056af0ba0567fa5105555b1f055450540544cdf60540afd10533590b0532d237051860a3050cdc2204e70ca904e6013d04e531a904da22f204d4101c04bf18d30499b2c1046fb968046f34830402805803bc375b03afd08103a822f40389d5a80335143e02f9ec8602a36d9d028c367e0285f2df027eb622027dd2a4024889ec023de7c80229321f021dfac8020a349501ace790019aea8f019520ef018e690b0183aeef01417d710129179e01271ba701189fc600fda5aa00d64fc300af5a5c008e8ae400851c91008147840059d3fb003d46f1002f4827001528ba
  | 7, 1 => 0xb4b37440b4595710b2284d00b1b25c60b077d2e0ae8e6460ae4e73e0ad0b8df0acbc8520abbeaee0a6e47250a5ec5710a5db90d0a5a9dcf0a4ac91e0a3643350a17f4570a01adfb09ff5a9a09e350fe09ca1cde09a5fecf097f42550975e90a0971ca1b0964659509393060093426e0092828ea09280bb209169efa091079ad090001d508c04d1d08a9baad088b9c37087d456408788030086df8bb0826f04408165c6808161621080df7c007fc8ac907e5086e07cb813407c8d1c20780175c0749dc20073daca10706a01307040e3606f02b1e06e0c14b06da0c8306d1977a06bdb89706a5dad806a21a96068d4b1306858b010672c3e80657c76006487f4b
  | 7, 2 => 0x122211aa1204974311d9279b11b565ba118defe21182c6e911664cfb11595aa811514c771149f222113c00b6112ec5f511110e1d10d6ef0210ae9f6f109959ad1082e40b107fb85f107f4f4a1068fb73104dd56b1045aef00ff5943c0f7df0cb0f7d0cdf0f747f2a0f7290de0f5e8c8c0f4449ac0f250eb00f232de10f203bde0f0a2ca10efe0b3a0eed89e40ed51c0e0ed48efb0eb3ce750e78c9aa0e6bfd880e41de8b0e375c160e2944270e1565440df69f850dbf77d60db6ae630d52fdb80d4b6ee40d08dd900cfdf2310cf7c80e0c92a34f0c7e4ac30c66ed320c4cdfcd0c2ff16d0c1f09b30c1de1fe0c12d1f90c0600430bbbbeee0bb355150b768084
  | 7, 3 => 0x1880bbbc185e1bcc182bf8cf17ddab7317bc20f017919cb6178e4e9e176707ad175f88571751b7921747ce40172babbb170d28fa16e3f63b16c7550716c4ecbb169bf659168f70151674e95d165734761656f99b164e2115163ccd4b161dea57161b6076161328e015f03c1c15d61f6415befc29159b56a615907a5115653d6815554fd014f8f9e214bb851d14b7c4bd148d3aeb145be6f1143ec673143441dc1425a52614236703141a49b2140984d713eef65413cfeb2813ac2e7a138d3d94138bc72e1383ce79136087ac135dacf0134ffb8f130c627a12d5559812d115f71289117b128628ed12841267127d3d8e126785641255565b1229b7271227f09d
  | 7, 4 => 0x1d9ebe2f1d9c03851d774fe61d7597041d6fd3dd1d64beba1d4c9f771d1ff9bc1d1a31a91d1011b41d0839f91cf1ce071cd8d0e71cc80f721cb5cdd31cb356241c9385c61c92106b1c703f311c54452b1c35b3981c166f5f1bfd0e981bf4b44a1bdb1f341bd07d241bc15bcf1bb7adc21bb76f1c1ba9074c1b9b06e31b8f8cf31b7e48721b67bfdb1b10f3781af7262a1ae373db1ae2adb71acbd2a21a63bf4d1a507ec01a47a0421a28c2a41a2448241a0f52ac1a09535519dee4d419afabfe1972931919728323196c97d4196926bf1954cdfe194a9f6819324a89192f3fd619123bbf190eaf2f18f4e10a18e0f11418cd0d0118b26e22189a75c2188672a2
  | 7, 5 => 0x23da0b9123bd59272399309c239023cf2379a448234f21ea23457a6623439c8822f4630822b12ef022a6f5ce227a492c2265f7442261afbb224e6b1f22272e9b2217f0e521da66e821d6d25821cfe53d21a80e7621701c68216300162156469b214d3e85213b82992132c46a212bd5322126b5152125b1672118d8ca2112506520e11eae20c55f8720c4448120b6d82820a238c72099d0312090380e2086ec83202d9691202b40b22020be44201f4edd1fcef5c61f6d4c5a1f4c90d61f2f304f1f24e3771ed2190f1ec8714f1e9a33da1e8358681e56cbc31e52b2131e2935d41e1f01b41e1c99681e1b2e8b1df5c4f81df565bf1df400891dd645d51daa8895
  | 7, 6 => 0x2959a0af290c4662290b076528f2496d28c5433128afa33d28acf73c28ab86932892c935289037b8287632fc2870857728707047286f84522864c1e22858c61b285080302846f408283f6a79283185772808992627f1edfa27efe90a27d27a5a27c003a927bcdd6727af0de927a100942794709c27872db92773e4862730f4cd2726a2732724f3bb270d63f0270504e826db802f26d06c1026c8b5c626b6092926a6ede5264570c026144d3626099ed525ea529125e5b38a25dcc7ce25c57f8825ae787025a4c1fc25836aef255fdc5825075bcb24f7543824d5ba0324c4815c24aceb8624a09ccb249b166e2485e17f24719a2f241a19e7240a406323dc1659
  | 7, 7 => 0x2ea6c05d2e7ade792e5969022e4aff5f2e47ef152e43c3c12e1add622e11824d2e0d38922df100e42dd5e4112dd5ba392dca65fb2db8ca292d930dd02d9059d12d7eac952d723a112d48cd4d2d0b08af2cf146302ceb381e2ceadb072ce182462cc710002cbfb75d2cbd1c122c724fad2c60eef42c47baa52c4612372c0662362bd487d02b67fde22b48fefa2b3d17b42b1178802b0c7fba2aff1c0f2afe093c2ae3339f2ad101ba2ac377a92ac1bcd92ab0e0152aa184d62a9ff2af2a9e670e2a9d27132a71ab6e2a71985b2a6a88422a660cc12a410c032a3e98622a20277c2a14a16929ecb9ad29db6eef29dab518297cc0d42974afef297400f829676491
  | 7, 8 => 0x344d90dc340c055d33f8bf9833b89ba133b5a96033b3dc6c338b14573376f899335987b83344fbd333102a5c32d4864e32d41c5732c69f3432c4a66332c2068732b863c9329581b0328aacd03288e6e53276ea7c324f851832447a0d3228d0673228ae6732243258321a0be2321767923207898b31f9fd1831ceea5331c9450831c427d7314ec6a0312d716f312262403107d3ae30fb29e030f3a87130a3e249309c69a13092a0e230730e6b3071a999306461c73062345c30523152303247ff302284993004a3e9300333402fe14a562fd90f922fcef3112fb4080e2fb2927d2f953ec82f3d7c162f2664432f06ba962eef37182ee6a1a12ee11b4d2ededa66
  | 7, 9 => 0x39e2597d39ce972939bb472c39b2b87239ae918a39a731c539a6d15b397b55ce3933b08b3909eeaf390162f838f9f1d038de45a838a48b9f387cf5323865c14c382a570f382685c93803efc037ec5dff37ba5ddd37b2cada376a4f69370a73e836f914db36f8386a36f1a5a336f03f6536d40a5d369528c336817d763666efa436669b4a3664453f364c80133601f30235dc57f135db239335d968a535d7765e35ccf2f8359b177d358f846f35823129356fcab035660ea4354c0f9d353ffe89353dab283535d36d3532e67c352d90be350e8d4334f20efe34d6594234cfa5e034c730bd34a7196c348f1b31348ee9a334824e4b346473883462b55c3456a4b4
  | 7, 10 => 0x3e45de773e41d5433e2a98cc3e2777693e22f7d83e209aba3e19f81b3dccbcab3dc8296e3d92073c3d82fb2c3d71fd593d6f2a1f3d6b71c53d6993383d4d45463d43831d3d32d0403d249fa53d21d1683d01db403cfa499c3cbdbb513ca51e343c97ab363c8a93293c887e7e3c7eb0e93c6ee10e3c69b05a3c5fea2a3c5d338d3c59c13f3c3e06c33c05e1c63c0502293bf920853be696503bdc24613bd58c493bd23dc43bd1ee373bbb8b303ba453603ba180cd3b7a7d2d3b6671ed3b1fa0fa3b1437703b0bddbf3acea5463ac456db3ac228413abbe85d3a9e17353a7a6f103a2e61823a1fbb533a1a85c33a12271c3a1010763a046aa13a009a2339f21f03
  | 7, 11 => 0x45f2127045d63c9845cb507045bd00e64597060b45595f6845516817453f38bf4537953244e281d044c6720f448b58424479c384446609b644462f21442d00d1441fad5c43ff470e43e12dec43db200343ce55d043c2fb0343a2ed3f43662798435959b4434dd3fc433fa33f4310269143063dc342f8136942e8b0b94270df49425bc2514201313c41eec1fc41deef1b4194b8954183d82441588a44415846d0413b4e8c413841894109df9d40bd4a354090bf74407c31f5406eef1240623338405a2ba340557fc2400220a33fb6817f3faaa6243faa646c3f4211b03ebf5c103eadf8b13e7a10553e6b2c483e682fc53e66eb7f3e51fe3b3e4fe5173e4e51b3
  | 7, 12 => 0x4bd170314bc43ce54b6d7f204b634be14b4abf9a4b3362094b3060ba4b2460544aee95694ad4adef4acc8af24ab441164ab106614a974fec4a6005a64a4d8f334a4cd7ba4a4cbebc4a15e6ad4a1532c84a0a94454a08a7134a07ce4749d837ae49d23e0049c16cfa49983d2949678662495faea7494f19304949f5b5491a09584906e25f48fae86848ec654248d983f0489ad180489a53d64878fb4b487273a6486b9cc54807b8db4804f0f947e5621747c69bbf478a6e5d47629fd24759cd50473a6d92472fea2747124188471064684702e8f446da15bd46b0993046a5aa934697f60b46781b2a4627e0b8462698db4621c469461df00c460ee11d4605a55e
  | 7, 13 => 0x512fe88d511914bb51004d2d50fece0850f4996050b530d150a7d0d150a6c5dd50a59c725051ca7b5037a9b25008758d4ffb3acc4fd966fc4fc4320d4fbc89ff4fbc45a84fae83b24f968dac4f94cfd04f7d1a7d4f5c9da64f47ef4c4ee29ddf4ed591294ecd1a174ec129fe4eba17464eb255524eabf50f4e97fb3f4e8225634e68e09d4e5aaf8b4e5a8cf94e4076434e2ee3624e2e2ce84e1aa7d54e10be834e0dfaea4df6d1214df6cd324df64e9c4defa2b84def43ed4dd9d0574dbd9ea74da41fa04d4c34e14d20604a4d0e53624ced57874ce48d164ca150a44c8b8f134c6745984c59db314c48e6984c1462e04c077a304bfe37d34bed02054be67604
  | 7, 14 => 0x5627d852561e2c69561160f855fd98a955f8209255e2aca655dcb79c55ca845455b239a6559b09525593c9de5586900f55825803557f5c91557784d655725482556a710455686b305544f4e6553eb09b5539a68b550d954955073dee54fe18e954f2807b54d197f454983620548fcd225473c0445466d4b054617bf9545e5daa5431b23f542a337e53ddd8b053c56eb953c3f8a4536230695344c02b53272c7c530dd6955302965c52fe543752f219fd52d861ad52996d67529076df5277ab615271f78f5270ec6c525ccee8525043505248d3f652464216523c8439522f6d7b520c5f27520b52db51d54e5151cea8ce51c6070151a46b69515f7af45144eb74
  | 7, 15 => 0x5cf2b5ff5cf0c0825cee9ffd5ceb768b5c965d485c4de8f15c47f1045c46243c5c4539315c19144e5be1456b5b791fcb5b56f5935b540f715b212d615b200fcf5b10def85accf53e5abb7be85a9cf1fb5a8a78315a799ce85a757c235a64b4d15a4dd5195a2ecab05a2b544f5a10c59a59f11a1459d8d2e559d88ff459c9a43c59bcb060598f6cca5949efae5943b165592cfafe590f36fe58ec85ee58bd7e3858bd1c31588c1fad580aba2258039e4a57cc84bb578e7901578a7e975789f01b5756399a5752e779574a3c075745e0fb5735f67a572f6f4b5710d06856d3c25556c6698056c33a9c56b838e5566340ee563d1d97563a363756337c84562b4476
  | 7, 16 => 0x61d9161e61c7627361c034f461a5907461736aa5616dfee3615f64c061597ca7615159d76130f73c61145d0d610981d0610788a560fb4c5660dd91ac60d269d360cfe67b60cd237060c5e8bb608a602b6088d7de6062a40a60399b3d601d50b9601407685ff996d25ff88ac55fdec53c5fb4b20c5fb0237e5f8be16a5f83829a5f7fb7645f71edf25f71e0a65f6c6cfc5f455d895f3dfddc5f13a1b05f084a655ef7b5895ecd5a0b5ec5b8745eb338c75ea1e8b45e88f3ec5e7afffb5e26fa185de69a595dd95d565db7a25f5dadfbca5da5e68a5d9e8de65d93c7dc5d8fa1b45d58f1855d4fcd3f5d48b03d5d470a605d1815015d132e8b5d05a0265d017f51
  | 7, 17 => 0x685f355268353e5968025c1d67e36ec267e0848b67dfecd467d6a2c867d1992867a5ef28679cff2267767087676ae4a96742a7d3672c096467287c616722ad006708c7d367068df5670425a966fb03bf66f41fba66dc1d7666d7641166ae5133668c7880667312616671fa716667449e664a2e4d6616fde36608c41365f614bb65f1537665e5a9e965e0a09965dc67c3659ce0e765955dd9657bce9e656cb2106564da556543d53e64ef0a7e64d9641d64d4e9f5649f79ed6493563e6457a1db64545b1d641b23626407a75663d45e7463ccaf2163b6b60c6354dce763303bd6632405df63104ee562d8cb5d62a89ff7626edda762415fa3623567bb62125aeb
  | 7, 18 => 0x6e0b83d76e09f0ed6df1abd96de554006dd8d51e6dcabf0e6d60d6bf6d113c856d0d50876ce5ba546cd1684b6cd163926ccf9d076cca26066c81d66a6c6b07056c55ce416c453e1d6beb50a26beb02eb6bd9db566bcf10026bc7b2ce6bc738476bab9a0f6ba8875c6b9c99216b8022566b6f4ef26b58ddda6b5844706b453a186b3af8516af0fd6a6ad97ffd6ac987926a9e81306a9257286a8a1f796a5f38936a4b76f66a38ec4f6a161b4269dafde769cae70769bc6b2669a77bb769904ec9698f8f77698d5dcb698d146869800097696e78c469548d246949a8ec691f0f2068f036e668e2fc2568e1164068c5faea68bee2ec688c5c72686734ab686021f6
  | 7, 19 => 0x739214897384b354736b23c97367d916735b37157334bc727333c13d7328641772f0dfcd72d87a3472c7a5f272ba3b1172ab5f4f728a2c6b7289d0a0725a230c7254582d720f2e87720a6bd271d3a02871cfa26f71c71b6c71c312f171afb55271a3cd35715adeae7152b6dd70e8ab9670e7cc5070e73c2470e680b970e3dc6970cf873f70cd5ae470cbec1270ac39d1709224a2706fc19e704b1802703aa8d27032d0ab702fc12370261a7b701f7d856fc2e2136fbe06486fa45a446fa224ac6f9250e46f2eb18f6f1b3ddd6f035f6f6ee8d5556ee55b736edf7c9c6ecf3bf56e83e6036e7b8b376e7696f56e6656486e58a5ea6e28915f6e27620a6e1198fe
  | 7, 20 => 0x78de9bf378d0df7878cd0efa7887bc037881ab0478734632786dfc59786a66567862d6897860e639785978f078405843782ad91b782507917816a501780bf53678026e4e77f9fe1677f91bf477ee46d777ecd18a77df76e277c76e4b77c666a777496a0977323623772d50a8771a8ec076d0c1e376c48da676abcfae768fb0a3768d3e1e76865e3c76864f3f7669dadc765f42f5763a672e7637294975d337e475cc0e2b75c58e5675be02f5757b653c7579e84875619d9a75187efb74e27ce574d9759b74c083f074a8797d74a86c37747932367452691474381a6274252e8273e5a4f873d9220e73b943f073b74bd973a86ee773a76150739d6ef2739605b4
  | 7, 21 => 0x7e84a2407e6bc8717e62c7897e59fda77e4c27237e296a9b7e151cff7dd1f9c17dc78b817db6efa27daf3cfa7da992dd7d77b8657d5ab2257d4a419d7d3736b77d2dc3587d05f6f57cffe10a7cf70da37cf4097c7ca79f477ca027e27c9266867c85f1297c3b9ef67c26f8bd7c0175567be76f357ba82fb47b9c82b77b8fc70f7b8f407a7b8e0cc97b75fa407b73a8047b5f89e47b5ee8917b2108ee7b103aa87af3b7bb7acc1eb87ac9b1e87a9eb29b7a92c15e7a8266317a707c197a6c9cd57a5b2bfe7a32e6c47a18dc6179cc443a79c38216798544d4797ec6d17976ef1679717365790cff8978ed3ff778ec302a78ebe05e78ebb70b78eabf8178e74afc
  | 7, 22 => 0x84430e138420218b841cbaf9841371a883dd9dd683b99a7683b647ca83b63187834bdbd4832f88fb8302b3d682f7f5b382f79cb782f711c782c9e5be82b6236a828ebe06827719248268127e821a48d381f2ce9281eb3d0c81bfcffb817f758181741dcb816cf5d781684513816628e08161385c815e512581397cbe8130b34b8119fa02810886ac8106891180fac72880ea1d7680c29efb808da29880576af38048484880458e7c80438d0b803bcb2f8030d109803070bd802a692c8024bba780245b577fe457a97fe1132b7fd996ed7fd5b0ca7f89bf0c7f7faf457f7439d97f4abd9a7f21f4997f18940b7ef0856c7ee133647ecda75b7eb5102b7e9acbe4
  | 7, 23 => 0x89af8da28998ffc9898c341e89772619895dfe56895789e78945ac3a8944bb8889403b9988e7509e88d4431e88c8180d88ada85088a99702885bec338856635b8833f551882e1ef4882cf08b882173db881a7216880cdd5b87f2956287bb51d987881d6a8778d80887749ead8766f0a18738119c87303edc87276c6e86f1b24686ed36cc86d42db286c32c0786bddedc86bae939868a74a68687ba56864f2f86864345b386355d73861a5c818617afb18602dca9857f3777857e9c2b8574e55285721f6a855f32808515b8cd85134b9785079a6384fab69684ebd5bf84cdc56e84c8f40284bfbd7584bdff6d84b1beab8498e7e7847d00f28469e184844692f5
  | 7, 24 => 0x8f98755c8f95f2698f6eb9328f6d04c48f519c358f2f8aec8f088a868ef342fb8ef0bda98eaa8e168e902fad8e6302838e61a9a18e5cb29f8e495ef38e4637628db35bec8d9af2608d7aed198d7869e68d76345a8d53e0eb8ce218a58cd297818ccc91ff8c89107e8c7501948c3afb688c176a228c096b588c041d088c030e3a8bfad3b78bdc7e198bd6858c8bd60d088bc03b8d8bb9cc5e8ba1dbf28b81e2f68b7e8f3a8b72b9708b61a7168b57b05b8b3b80918b2f2b7f8b1b39fd8b16173c8b0df4778af2be0a8adea12c8ac0422c8a7ad5648a7a9db88a5e23ca8a5dd1988a34c1dc8a2fc0b88a1656d289f3be1789ef8b8e89d0fe8389cf608589cec5d1
  | 7, 25 => 0x964d688c964c72dd96486a56960d6e469603bfef95cf62b695c62ad995aba2849559c767954c1bfa954a07bc952f9fbe952c1b279523604f94f20c5594e8795694a11c329493f2d89492ddb29486a72a947cc7b29478ee58941fa722941f45fe940b25729408ca4793fff13f93da0a2093bd6f17938673f4936f4b1e935f4f1a93508c4c934f2dc4932e323993241b2a926dc3e992646ea39263d17092352ad9920b519791ecb7d991d3f18391cac90e91b8a0d191aa754491950952916f7d5c916040ff915985fb915246649129b39191248d7d911fadd99103db5190ca81e490c02f8a90ae28009084abc190415991902befcb9019f77c8fccc2048fa1464a
  | 7, 26 => 0x9d7137169d70dda59d4055a89d3f16bb9d246afc9cd5fbe69ca6bdbc9c6d66999c44bee19c4026039c14133a9c0635639be5b0659bce6b549bc071759bab3d6d9ba41e079b62d21f9b56ad2d9b2dce579af1f8a09ad9e68b9ab8455a9ab180269ab0844d9aa6da719a8bf7aa9a67f3379a557ea49a4707359a1e8be49a1dcd2a9a1c8ce899e4c7d899bc1b50998e521e9947a30e993a663298d9e14098c6cc9598b5e8a798a2066198718065984429e79836ef269809b5f297fc608297d861f897a7d92797956ff497941ecf9785ee3497561b41974a88e2974a5a3996f04a0d96d72ef996d0132196ac7d51967edfc89677bd2a9663bef3965c958996554fc5
  | 7, 27 => 0xa280c122a27497a3a265b29da23cc043a21667e8a214873fa17579d7a14856ffa13e3f1ca13deac6a11bb6aaa10849b1a101dc92a0ee3faea0e18795a0ca5129a0a58af5a093d74aa09212dfa091e7eea0855b69a07e6740a0789e8ba072054ba06bbb55a03a73baa028cb9ca01fd2f5a01e7942a01338aca0086c999ff9b30e9fbbef0b9faa0e599f8f3b369f8e9bd39f846c869f7cd2039f55c7409f2debc79f0ee7459f0c24059ed7ac1c9ed42a8b9ed2f5449e9987a39e91afe89e7b41be9e7211cb9e6fe6599e6e1c509e6a3a109e672afb9e59e0c39e4ff7719e33d4ec9e2ffdbd9e08b2919dfb40999debb0569deb9d439dcf69d79dccd3d09da41f8a
  | 7, 28 => 0xa7c10480a7ba6418a79c234da7930264a7778458a765494ba74ac3dca7352dc1a73369e3a7017424a6fc1e87a6f93ceba6f57586a69d391fa6768364a66aaf8fa6602b3fa6574868a640a41ca6375980a632cacda62aa1f1a5ef34eaa5ef21d7a5da4240a5d302cca5bed7a8a59e3740a58b8199a5802367a57de989a5583fb4a5435d03a54349f0a53f8738a50bcd0ba4a77657a4a18db7a49c6728a4980255a4626ff5a454c8a8a4484375a3f6f2dea3f3bc78a3de66afa3d38329a3a12717a39c6b8ea39ac362a37f1985a36289c6a3625f11a34c4589a33be304a320cff4a317fe4ba3178211a30f43b0a2fae475a2f67344a2f4105ba2e496eaa2a0d34b
  | 7, 29 => 0xaea402e0ae8c1e47ae7a07f8ae5de573ae4d2233ae08364cadeb24c1adce3011adcd7a96adbb0c5badb29ce0adb1d04aad74bff1ad642a73ad5c62cbad4fc582ad1aed5fad1760b6ad06ab7eacf2e6cbacc1cb79acb391a9aca46ad4ac9733e5ac7f3eb5ac08012babdbb680abae6199ab7128a0ab667b94ab387fadab377bdcab3462c5ab2f9743ab20a736aaff605aaadd0185aab28a67aa932a85aa820f7faa6baa8baa076f32a9fbe94ea9744f92a967bb29a946f7e0a917ebcda8ef89a3a8d0e661a8cd2faea8b4835da88f0256a86cbd78a862bd1da859893fa84ff4dba84a90f6a84135a5a82101fba80cd343a7eb83f7a7df1306a7dd0816a7ca4bdb
  | 7, 30 => 0xb53755eeb52bb7ccb506dc05b4fddd0cb4f8b10bb4f66b5fb4de6d1fb4d28f2cb4cc6c9eb49aea04b492032db464b532b44a9378b426fbacb40748eeb3a27437b37940e4b3687d88b3510a55b34b2de9b31eddebb3129c5ab2aa8f41b292ea5eb2902c5ab28f99edb275c1e6b274a0a9b234ae32b22e5d43b2069b61b204581fb1cb87d8b177d426b16daea2b15bb1a1b158ad0fb156003fb14a7c74b146c193b11da415b11cca9ab118dd33b0ccf1d7b0cbfc3fb0c888bbb0c74a2eb0bd8805b0b491bdb09ea48db08e7f29b081d339b0728791b0443e12b0161ee7afd5efccafcbe12cafc46a25afbef052afacb969af7e5c2daf78aea8af4456e2af0aef8c
  | 7, 31 => 0xb96c1758b95f3635b95bf854b959c6a4b939a897b924d9c5b9223513b920dd7cb91f90c3b9043256b8f8b8d4b8e55231b8d3c4d2b8c55b4fb8c03314b8c028f6b8b4c543b8b38436b8b35e4eb8a93c44b8750d6ab85692fbb8388016b827d0a8b8203568b7d97460b7c51bbdb7c03409b7bd51dbb79bd4deb79ae05fb7869644b7630317b749d50ab7491c53b73f38ddb72f4b60b72d9c79b71a89dbb70e3c8bb6e02c80b6c4937ab6b63327b6b24b4fb68b64efb66e4141b6616a07b645a547b63f02efb6270e3bb6187b80b5e1844eb5df9bc7b5dd57e7b5b59220b5af91d3b5aa4304b5902909b58b1f69b581834bb57ac8adb554a760b5527835b5500b3d
  | 7, 32 => 0xbe3c4fb4be2e45febe014fb1bde508e2bdb59ca2bd8cffe8bd619f85bd575833bd569d44bd3930fbbd1d9d66bd189bfabd16353ebd0264adbcf98975bce8c5d2bce0ee17bcd904bbbcc92f26bcbad1d2bcab7dadbc9e6e98bc878051bc836479bc7607b4bc50a508bc3e1591bc1fcf15bc08914dbbf296b1bbe89d11bbdea910bbc2fc4fbbbb2494bbae10c2bbaadf54bba3fbb2bb9f5d81bb9554cdbb8894a4bb7faa1fbb7c85dabb7b7f1abb717984bb5f66ffbb53be6abb49c479bb0bfe56bb067030bb047345bade97aebaac00b6ba76fbfcba6ddb7aba506113ba4dfb32ba47a138ba4714d6ba301858ba25ac1fba12bc7ab9eb0398b9cec865b970d61f
  | 7, 33 => 0xc50fba8ac4cf5180c4af04e0c4a941b9c489c356c47c4c2fc4775350c46e9e48c421d5b9c3e22da4c38b53ddc38aa72bc3665b6ac3633153c35cbd48c35a0575c358794fc33655bdc3312688c3101f35c30f82eac2c4be0cc2a56e5cc263ab03c232b877c1ffad26c1fdb18ec1ce592cc1b1a64ec186b0a2c1828587c172ca31c170d21ac14db770c1438dfbc127140dc124aa0ac10c93d2c108c354c0e82d6ac0df6e12c0aefa8cc0aa5d7fc0a94172c05bdf03c0324461bfebd318bfccba17bfc0d66fbf851e63bf6dea7dbf449ec5bf2222c2bf14fe88bef99761bef59e9abed6e330bec8c63dbebac425bead66f1bea0c900be937088be766b2cbe54e56b
  | 7, 34 => 0xca4c8fcfca3c38fdca323dcdca30e3fcca08f644c9fd1b09c9f3d846c9a2c349c987d658c96eb512c949a14ac92b194cc92a98a1c90b667ac901db04c8e7f68ac8e5c16bc8e2cba9c8c8ea72c8c6510dc8c1c799c8b2c915c89d7b8fc89b3aa8c899da57c885a4f9c8833829c87ec0bac87d6749c872647fc866e722c861da35c8607001c8439af0c836f3c2c836a0a6c825829cc8144c74c8122111c7e4a317c7db80e1c7afaf7ac77e7691c77496fac7625786c73f73a1c722d832c708d5a6c6faa50bc6d9a3e1c6b06b64c6ac4a0bc6a40ad0c69e7be3c69c4b72c69991a3c66f499fc61b1e54c5f87b2fc5957b2dc57aca5cc532c1fdc524134fc523cb63
  | 7, 35 => 0xd10eeb0ed0b92cb0d0b2fbe9d0b17bf4d0adb31cd07fa50ed06fa9abd06ac56ad0631327d0493c44d03db7cad0170cb9d008a737d000bef7cff10b82cfed2907cfe27d44cf8d9593cf8adf10cf73c5f6cf34f992cf0fe20cceea398cce924676ce8a9911ce6a62a9ce4ad0efce32cfb9ce317d5ace137925ce05c0bbcdfbffc3cdee9d5ecddbad98cdc149a4cda55937cd93f8ddcd65b544cd5027dccd46e2d5cd359d45ccf8af74cce6e03eccc52a17ccbf29a0ccbd92f6cc676737cc4fcd14cc476d78cc3c7c97cc2a050dcc26775ccbef02fbcbd3f8dccbc8b130cbaa415bcb9f0c58cb914436cb69ce5ecb4689a3cb3a78bdcb349801cb000b6dcab0cd56
  | 7, 36 => 0xd7076ef5d6e2b88bd6ccca3bd6631d43d616fdb9d6005d53d5e245bed5d51448d5cf0959d5b41e40d5a17583d56b25d2d55dc90dd5443201d53d1000d53a39dcd52c7513d4fef663d4e7b833d4dfb9a3d4d37adcd44455f0d420b052d41890d1d4130060d40806fed3f88ffed3f580b8d3ef151ad3c82579d39eec29d39cc05ad394c8cad388e184d36d52f2d36c2b26d35f5289d35d4250d33b83f8d335f9afd330990cd31bfa10d30a59ccd2fc88f4d2e8f0e3d2d82b2fd2d53f1ed2ca2b1fd2c7c583d2c17b0bd2b65212d2a90db2d2a899a4d26b7512d2514b88d23889ebd227a095d22379dcd20e21eed2098388d1cce4d6d1ba769bd130e37ad10ff778
  | 7, 37 => 0xdbd7e2b5dbd29b3cdbc5bda8dbbb29aedba5bc52dba270bddb814f86db7c6105db5fb3abdb38506adaf698d6daf1bbdbdab5fe11da9ae02bda753f05da45c6e8da2b4f54d9f339e1d9e0ee8ed9b44a16d9b446e5d9a1d8aad99d2432d98f9349d98d0ad2d984ba31d982c8fbd969b20dd961c045d95b6233d94644ced93d87e6d93b6937d9137c0cd9027bc7d8efac19d8eb00bbd8df48fdd8d69c0bd8cd705ed8cca263d8c59998d8ada960d89a5df8d8889027d867a425d824d0b7d80bf947d80bcde2d80abb2ad808765ed7f5b952d7f0ecd4d7ee481dd7e7ef97d7ad4458d793416cd788e6c6d7539f65d73d32fed734ab98d72b6c0ed71e836ad719f753
  | 7, 38 => 0xe24c8d19e244b55ee22ed3e8e1e99779e1e47322e1d9e55ae1ca8d02e1c8509de187d3eee182fc01e176f558e16bb0c1e1560784e1559b8fe1410c7ae1389b3be0f9e26ae0e89392e0e4ad7be0e0bbd7e0d03496e0b41bd7e0b30749e0953493e057fc0ce03c95e6e00a998bdffb16f0dfb8b3d0df99d6a4df86cf84df6e211fdf6ad04adf659b42df5e7ba2df38302cdf138139df130c3cdf05f1e2def54073deeaee19dea768b3de9849e3de8c5845de50ece8de4dbcd2ddf77be3ddf1f4bcddb712d9dd2cc0f5dd29ad5edd1a26dadd193586dd09945fdd083698dcc9eefddc9bdeaedc56894adc21e8aedc15be7adc0b8b92dc0825b4dc06615adbea5838
  | 7, 39 => 0xe91ffd4ae90c5115e9060583e8e13f4fe8c7fbc5e8bab8e2e89b9af7e86cf0ede86005fbe7da0a89e79d5b38e78ddb80e7750cb2e7464db5e7410002e72b167be71705cde6f18351e6e91886e6e3c11ce6d3c175e6c7506fe6ba44dde6b6f618e6aaed47e6792921e66b2de6e660692de6343ff9e5ff1560e5c34f03e5728106e567921ce54f2890e54da510e542f83be52648e8e51e4760e50cd6afe5059c48e4c791c3e4a9c7bfe486cdb1e461410ce44a5e60e4386609e4370962e42f31a7e40ed606e3e26edde3c6f487e3963e6de381f648e31ed1ebe31c2994e30df211e30c55cce2e75c7ce2ca9982e2a3a791e27b5cc0e26d9beee268fe58e2664f93
  | 7, 40 => 0xee12c54dee10cbb9ee062d9aedf34286edde2550edc1f2daed8d83bded8bc5b5ed5864ebed531e88ed2a5a4aed19e3bfed00522aece2987aecaefd5dec9aa4e8ec99ef6dec9129ceec83f7cfec7c8a23ec65e546ec64835cec4ffe10ec4713e2ec309f4aec20b13cec15bfe8ebdaeb21ebbb6a07eba52384eb676dd0eb2fc48eeb1a9bc8eb00fb13eadc87a5ead47602ead3dda5eacca4d1eabefb5eeab44034eaa78c21ea76f9e3ea5d0618ea41b05aea33ef28ea2c176dea159cccea074306e9ed1c0de9e08265e9cf9874e9cbd531e9c3c2e1e9b130b1e9a0ee09e9840b59e9799f20e96d3b16e967877be964c3aee946cd10e9414426e93d90ece93d6993
  | 7, 41 => 0xf46ab02bf46969daf460b5d7f45333b1f44f1ff8f43a4527f42435d0f422fa3af4211c37f4081177f3de57a4f3c24d30f3bd91f3f3ae7779f3aae1f6f396896af382a184f3785de9f3754450f3733036f346e419f303c3f4f2fcd031f29cf8fbf2713ad7f26c7b8af260fc98f224517ef21bf636f2119adaf1e406f9f1d2c214f1d1c126f1cfaefdf195bf85f1770418f165d328f1411580f1382f12f1350785f1195156f0e61da6f0d81ed1f0d31038f0c49457f0be3d76f0953d99f07522b8f0296f4df012658fefae69a2efa783c3ef95be8def5ce72fef2e9b0fef122e32eec3e4faeea663e9eea09446ee985603ee82c328ee66a41dee2bf35aee28865d
  | 7, 42 => 0xf9502422f93a5051f9208f7cf91f3fb8f91c6994f9091736f8fc8d2ff8dbc959f8b07366f8abf666f870fe03f85be198f8561392f84408b9f839c25df833c14bf82ca004f82530ccf81ff185f810d15cf7f54a0af7dd01ccf7d3daa6f79f96bbf7919134f7813a1af768559bf764c7eaf74885ccf721c153f6f0fbb0f6bcfca1f6bce05bf6b5bc52f68f2ba7f67ab570f66671a5f642186cf62f77eef6259a27f61649e1f60f6f16f60e6587f5daa495f5956cdaf583a007f57ec026f56a71faf563e839f51f7575f517e2e5f4e5306af4db3d44f4cc96aaf4c9d0acf4b8af43f4b893baf4b5a4c8f4b303e2f4b2c32cf49e69cff488d54ef48206f7f477dc2a
  | 7, 43 => 0xfffec726ffd54ae7ffabd484ff9ff7b5ff92aea0ff916f0aff7d1322ff4da10aff27bc33ff123350ff01abbbfef2921bfed72a56fe9d1e61fe9066eafe846103fe82066dfe69f639fe5b2822fe46076bfe15900afdf4da4cfdcbce57fdbe1e52fdb3f8dffdb13b06fd997e56fd90beb6fd8da695fd6ada13fd676c26fd42905ffd321fb9fd03f230fcef1659fccdb787fcbec070fcb40c74fcae0856fc615586fc510e04fbfcccbffbef7386fbab290efba57992fba0428cfb8746a9fb5a9245fb555d47fb50f6a5fb3e4a8ffb2e4632fad3ffe0fa8a4467fa5d4e62fa11d0d1f9f779d9f9f5fb7ff9b38880f9963cc4f96b7c3af964d1c6f955981f
  | 8, 0 => 0x141f8fdd140ddc3213ec0a3313b478a2133606d912fd05a512d88d1712c7ac7e12a036a6126f593f11f546a611c9fc59117fcfcb111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719108a8de80f970d4b0f1c517e0edcd7070ed133ec0eb2ba8a0e532e160de1f81f0cda57470cd4669f0cc838990c9500f20c041eab0b8daa5b0b15b6280af1fed60aeb16150a9f6c030a5133e10a4a180909efeca509d69a7109703723092808eb0907828d08719fb807f0d02407e6419707a3890607852a5a075d3abb07540f0806940e5505c078cc0544cdf60499b2c10451cc9a03e5727603a5f4b30346c6ec0327c54501dd076b00f26ece003d46f1
  | 8, 1 => 0x2880e0ed280c081527d93e0027a4a9782698e2d32547379b24f1d90e24c639ab248349f2244d7067241a19e723ea46f422f2b390226d9e5f2205790021f40ce021d460ea214b274120bd10b4204508b5201138cd1feab86f1eb180c41e21c84f1da3c2791d42c60e1c91f0b51c8d2d2f1c7f660e1c1160c61c02e4e51bd38e271b9b06e31b6588df1b54b30e1a3039c419edd2a919e4b47719b15e68196926bf194d07b418ed5c0818b98c2018097fbf1803566017c2485d17c02815179ba5681773f9151742223f17416487172371541703b38d169f5cd9169ad4dc1658ec56161ad833155b070714f312d414c25be714b7efae147be17a144456111439cce4
  | 8, 2 => 0x3fd242ec3f643da43f1911403e0800243da3a9703da141243d9cd9ed3d41059b3d0bb5b13cc117773ca49d893c5cd0913c153f903bbd9fd83b8c25f93aa5adab3a9cdd1a3a4a87f93889bf723860df7e38495668380b1a5e37fc88ca375c328c36fa74a836aa1577368987d236209e1535a8333934bd92e333ac494933740dd1333adb5732db8bcc32c96d1e3263f9b8315f0dca3116eaad30a941483092a0e230797d6f3069bd2d30187380300d39e92ffd69612ff1212a2ff00c9c2dbb214e2d7c3bfb2d6782ad2d2b64b72cd93b1d2c8995d12b5379482aa950482a9cb8fe2a339e2929db6eef29ac8396292c0d972900b4f728f2496d28ca102528a5bcb4
  | 8, 3 => 0x538ed0be533d435d532569085310cae852c6dafb52b23514526f455b5264f30151bfab7251bbbb7551a2f1b551529dc450c1bb7d50ba5f8b506e3a1a5046c4425015e3964f85907a4f4e6d214f1c75a54f01e97c4e14e5134cfebf194cae6cf64c8d80f44c6505a34c50a0f34c02950f4b0d46544a1cb69d4a0c99e049e5240849dfd619499102a1490e14d748be36e948a30f48482cc71147aec13b479295b9477294e64749554c470ecdb246e757da46d9577146ce9687465f78f8464f4406455fb1d044aae8624488eff644333198440fed9243cc419643cb072843a4cbbe41a234a6417604ab414c6349411da5b740f62fdf3ff9d5ab3ff1a89f3fe16c1f
  | 8, 4 => 0x67e36ec267a3692b679e3ab8679b211f67360e8c6724e6de6716b47367108e52664b1a33664a2e4d655e0be164f1090064d6e24c64bb1a68644d15206438425e63e020e463ce023662a89ff7621b7fc562125aeb620d6f8d619f6a45618ad0a1611f665760f5b64260c081b760a45f3260965ffb6091d258604bbc7e60364b426014a9d06013f4555faaa4325f6ce3e65e6214035e4e7aea5e471a635dfdbd4f5d6720f55d45da195bf8a09c5b8a9b545b1760205a910ab55a5fb9955a4482815a24f22f58bcfd2358871ddb58652e3d57c4634856cff38d567ab1f4564cc3ef563d6c9d55e7a0d655b00d5b55a8d8d0555e780a5516b86d54bb116253fc1e26
  | 8, 5 => 0x824f20f681d287038077f71980067e947fbb0c1d7f2d59fd7f1e4fa97dd7bdf57db0481d7c3a52057bdc910e7b901b097b84bff87b4367897ac3e1087a7938dc7a5ac6337a51c3047a076bf278e4f5a276e1ad9c7673e45e7663a7c676374ac775a3370774e1c74f7414985b73e927a173b74bd972f58c2c7278be2071e3fb2170e422b0706ffaba70227bd6700149d46f321f156f1f7e7a6f014b916ebd78496ea16f056d97aec66d6ed5cb6ce0bd3b6cb455396c96dad26c8cdfa26c7692176bf5ec266bf2d3266bd02c766b3d020a6afb3f026af4746f6a866f276a20792e6a0e5a8069a97cd669904ec9690b0d3968f8c50e68a7e3c6685bd80f67fc0bdf
  | 8, 6 => 0x964fc4fc960bbbd995f9626495cb9afe95c8700795a7016595546bd09542aab194ea215094acc9529492ddb29452b81d94213f9093080b4c92a93537928a057692427637923c767591505196913e368f90dec3a290943691903af60b902d5b0c8faa1b9f8f9730f68f66a91b8f0252678ea1b5b78e4e9f738e3118c78dbf9f568d4f66ca8cb80d3c8cac4f718c8c40a78c27a7848bfac0a48b3625d88b1d15ca8ac1d3288969c3558911bc2488a3b6dc881c49d687a84624878389bf877f470c8726336286bb27768646d6de85db428985cf5b4385b3ccb185a3bc0f852f6aa28513d73f8507f4ca84fccbd184d0ab2d84135e95836a9b7e82fc963682843189
  | 8, 7 => 0xa9536d8da92e1f67a906a98fa8fdcabba8fc3611a8aceb64a888922ba86c13e6a8211e54a7de7870a7787976a70cc526a64e8b36a5dd0329a57263d1a54e664ba549f6c7a54349f0a4a77657a42a80b8a3dc3944a3ac4ce7a37ea8d1a32c9765a304b735a258df4ea203df1fa1f4e361a185d949a10a5eb9a04f7c21a039bc459f36c9de9ee8568d9ec303e29df24a1a9deb9d439d3b975e9cee05e09c26fc249c0a3ca09c08a19f9bea8a5f9bca85189ba44aeb9b4c7f429b237b579b0e75849b0132a19a7af97c99f9d8c399d4553f991cda3d98fd6fd798e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b897941ecf9790a9e097181da9
  | 8, 8 => 0xc52d073fc4cca2acc41fa15ac3e57ed0c3827a75c3753fb4c242cba7c18ac36bc169a7a0c0edcc81c088584ac02126d4c016ba9bbfd6d0e9bfa320febf942fc8bf3e41cdbec4c482bead66f1be2c3e52bd95ab3dbd541193bd4e9e51bd124211bbec788ebb7faa1fbb67486ebab4727aba7a062eba53eca2ba11faf3b9fc0058b9c192a0b940c30cb8b93da7b806c79fb800f691b7acf0edb7794bf6b71cf227b6e02c80b535655eb51da5ecb399a266b1f1f8aeb158ad0fb0e39820b0b06ff8b0049811aff87daeafd73875af8e44b8af359018aef48215ae6ff2a8ae35ed45adf473f8ada97aa9ac584a90ab8e1314aaea7c7eaa7319c3aa6baa8ba96bd003
  | 8, 9 => 0xda70651bda1ba67fda067d68da025fd3d99ad6ebd992242bd963f390d916e5cfd7cf11d9d7c1c93cd753c3f4d6494dafd58f793dd53a39dcd4ed6f8dd45050ead428db12d4034cd6d3ba0645d35f5289d358ca24d271ba71d175aa0ed11892ced0c9d227d0ab1f49d0657b73cf931936cf54f589cee4c42bce16f6e3cdef810bcddc3d11cd9702facd79adfbcd52d7cdcb78c448cb694c08cb41d630caccec61cacb121ccab0ad57ca965058c9ad816cc9983151c98e47ffc972257ac92fe007c9123a57c90dcec6c8e27018c88323f1c7fd48dcc7abb727c77d5d96c753aa54c73f73a1c66c1ee5c6579413c613a061c5ca4838c58557c3c5742e9cc5547d17
  | 8, 10 => 0xf029aa86efb5a3deeecba126ee9b0dd6ee9a4055ee18b783edacebacece124ddecc677f9ec9f0221ec663512ec58a0dbec4ae460ec4713e2ec01c0ebebed4b1aebeba476ebc5bbfbeb7d2b56eb6b0ca8eb5881baeb500845eb406b8feac36ef1eaac3b0be9e3dfc4e9b88a37e8f3ed30e8dba282e8a9e5dbe892c0b4e7125d9fe6a45857e68136c5e6527f1ce5856fa9e5685c65e5563db7e50d18f3e4ee680be46085a1e45de151e3a3bb46e27df1c3e1f09bdde183f5d5e0b0bd65e07b3ab3e042b81de010dfbadffd34dddfcb65f5df5c7d15df0b1436deae0fc1de9c7c68ddb2f137ddae2572dd44ebefdc851221dc5b1b28dbff73e2dabcacbbdab6ff36
  | 8, 11 => 0xff652815ff33d146ff257e59fe09dc14fdf4a2a0fda9c5a0fd76da79fd1304b1fc4e4806fbadfa39fb3c38d9fab21684fa4e329af9a8b337f8efc2edf8ec2452f8037aa5f7fa7a3ef7af6be0f78cfa2ef6b22f67f63e7977f5944dbbf4da989ff4c886ecf4643038f452118af39ec08ff29f8f19f29bf981f2894adcf26d989ff24622c7f2084b3af1dccc71f198da04f179c596f071128b
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308dc21e8aed43a869fc708d5a6c68acfd0c43bc065c02871debc1d1430b03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae77cbd18269904ec94e31041e46d9577144efaef63ef2c9303d084ce7242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2322001c605d93101631500fb24202c42a004001a35440400002322000c605001601503900c000000005082000951000630200000000042080053100100c0fb24002c40a000000000000004000000020020a0000000038410004a880031818000000000001ec8800b0828010016015029000008a98a201810000014402204ec9800b182806d940040029000002c02a071810018c454403026a90a80080801d821416211000000d22a2018125500100064030022a648806040000000300405b280080032002551910006402
  | 1 => 0xb24a0046000061115028c000000004031000000032440202000000010220800000001244100020a0005180000812148030000230408146000046441028c0000c49aa03181800c93040e303000006488040600450c9104c0c00649828018180000254062020032a6480c606000000a048800000022a20101000d53500630300000420244000026406038c0c000002a0310100095400063030000040014401d91001610500cb80aa0005200760c5058c44030031a8a8806040040040018c00000000000002800d910006300
  | 2 => 0x6488240400000c9008808000002c64901000d521440300001aa800806000000084028800000020005100000001000e20200000422004000000000000000000aa00051800008552105300000006280c40400000540088080064a2a01181800003240e2020010a010246000000000018408006c8a805180001003000e3030022a010146000032500038c0c006c82c849800000000000002002002a0046060032514304c0c000aa0003181801190080a3000008220014600001600a048c000000000428820008550109300
  | 3 => 0x30a6080c6060040006038c0c000a828031818001a510c930300000649824040043544324c0c000000064082000000080e202000002000c4000031500100c0c008680407181800190590930000000a60804060021500100c00004280405180000854000230000000030144000021416210c00000301c091818000030006202000820100c6000050540324c0c000018a07101000001500a20000230208146000046454008c0000800a80518000002058c9303002300a80c6000060105038c0c00000800310100115058c9303
  | 4 => 0x4030146000031544324c0c000d0a807181800d9058813000012a8680c6060035500018c0c00c219201181800c5434c430300000a01884040021540414c00008c92801180000000080620200192801806060000000018410008a1926098180185304c0303000320b20a6000000144324808004290801180000d90181230300192800806060025494018c00000010a42100000004540e202002b064a0a6060000085200800000018a2010100099058c5303001920301c6060016015038c0c000002a07101000c9454c1303
  | 5 => 0xe0005402028c0000c020a0518000000254c4202001326202460600068d5100c0000a0a8864981800c940006303000000b1824060026414018c0c0000082421000010010006303000000000000c00654c9104c0c004c9a80318180000350022020020040014600003250d008c0c0000028031000000001812200003008a90a6000045485008c00008c8a801181800c901812303002326a00460600000c9314808000019260101000c950105303001880b18a6060060485008c00000aa00071818008405885300
  | 6 => 0x1aa6480c6060026454028c00006c88005180001000180a300002300a81460000604c5310c0c000a828031800000000000003000b20a00c6000026416104c0c00c21928018180059200063000021a0b19260600264c4400c0c00801800318180095050063030002a030146000030544324c0c002c02a051800011532402303000826488060600000c1038808000a82805180000060281230000000a099240400000c510080c008ca8a64981800c10080e303000344a9886060040054008c00000018a62101000c1500c9303
  | 7 => 0x3084a9806060050416324c0c00609800318180000210022000000026080404000010010080c006481c09181800003000e20200082010146000036441048c0c0060992011818000a0501230000000010144000001814048c0c00629926218180099310023030018a622006060065041048c0c00c099201181801950180a3000012a0100c60600254c1018c0c0062982621818004005841303003286082460600264c0018c0c002a80c05180000020588430000228429026000046141214c000062a9882981800550080a300
  | 8 => 0x28aa021a60600000c9018808008000403181800d532440303001b20a01c6060021441210c00000000c0710100100058c930300200a010a6000046141324c0c008a10a20980000061500a30000004050246000030416324c0c00a2a28609818011835441303000000b0804060061509018c0000801a80118180002018123030030084814600000005432480800c2a1a031818000013002202000042a0146000041406028c000062a8082981800d91040e303001b220a006060031416310c0c002090a201800018043406303
  | 9 => 0x2320100c6060020480018c00002c90005180001180540e303002326480c6060035514104c0c00c022a6498180095434c430300000628044040036406038c0c006a99220981800d910440303000006080c4040040040038c0c000c814091800000605012300001aa0100c6060015454028c0000ca082091800011905841303000008000c4000040140324c0c002002c20980001942041230000200200146000031495310c0c000010240100000000000e102003086480c6060040002028c0000a2a8084980000020180e303
  | 10 => 0x132030246060043406038c0c00ca19220981800000380620200232a099260600324d5018c0c004280c05180001843240e3030010a8000c6000005414038c0c006002c6098180000500c92020001c0a0246060001816324c0c00c022a629818010000806300002320b1826060021406048c00004c98007181800554000a3000022a0301460000164d4008c0c008c90a421800000201812300000006289840400464c5310c0c00002922610100085400803000032886804606001640a048c0000c021203180000c900806303
  | 11 => 0x18203024606003250d018c0c008c02a03181800c905012303001920101c6060041402018c0000c098a01181801000080e30300328848046000061481018c00008c80403180000990590530300312a620a60600610c9048c0c00c020a03180000191500a300000004a00c4000015454038c0c00c4a0a05180000020381230300328828046000016016324c0c00c6a0a0718180000204842000012a60988606006010d038c0c0000000200820001a254c0303000000b20a40000460c1018c0c0000128011000011905841300
  | 12 => 0x3026480c6060010406048c00000009a261010001a32412303000000000c20c0046402038c0c0064a0001181801193240e303000002080c4040046081018c00000aa0003180000000590d20300000000122080032402048c0c0064a2a629818008521100300001000b1026000032540434c0c006080c07181800c1324c0303000002000c4060046041018c0c0060a000318180000314c02020028aa21926060000105210800000002c42900000c531012303002320b1026000021484048c00004c9a8209818018520480300
  | 13 => 0x2304a8826000036414018c0c008c98a01181801050080a30000132208146000026441400c0000a4a808298000000400802000029aa020a606000004d100808004c8820918000099350023030021a0100c60600001484148000042804031800011810406300002322a014600000014031480800c020a03181801183040e303002004a004600000008401880000ca20a01181800854000a30000082030146000010500018c0000c2a0203180000c930406303003024290860000264c4018c0c0042814091800011930406303
  | 14 => 0xb24a00c6000025514104c0000649820918180019059053030010a0a0246000040016210c00006298801181801813241230300132208806000030402018c0c000029803101000001040e20200034420246000000140018800002c828051800008541484300000320b21a6060040080018c0000a0a8062981800001000e203002302081c6060030500038c0c008aa8864981800993100e30300328208146000000002048800006081c09181800411000e303001928681c6060065105028c00008c90a011800014545081300
  | 15 => 0x101c40600000c130080c00000006208100000414062000000042804400000000001840000002000110180000325052030000080080400000000013040800000006288100000400c0203000000a014400000011521080000000aa071018000010402200000008a082400000009531080c000002a0310000000104402030000086882406000000020440000000a80710180000254c020300000000142000000115018800000002c209000018d4040e303002326480460600604c9038c0c0020814091800018132500303
  | 16 => 0xa020a40600000c140080c00000280910180000000411020000000004204000010503880c0000280829000000025406200000006080440600000c404880c000012a601010000005905203000000008020400001404248000000000648810000003812203000008a80440000000140488000000192031018000000812203000008a80c406000010103880c000028864901800004140a200000000a80c406000010d31080c000018209101800003500620200000a021a40600000c500880c000012a031018000032402203
  | 17 => 0x301c406000014543480c000022a4090000000514c9203000008000c406000011521480000001800310180000058c5203000008a81440000000c531080c00000a80110000000454c120300000620044060000014018808000008220101000003100e203000008081440000000810188000000188801018000032412203000000b192406000011430480c000019207101800004000e203000002080c406000000604880c0000200011000000032501203000006498a406000010d00880c000000060081000003040e203
  | 18 => 0x4082440000000d501880c00000a8011018000005881200000008a988406000011532480c0000000400800000035406202000006098840600000c930480c0000182011010000035440200000002a814400000004140080c00000004208000000500c920300000a620a406000014442480000001a820901800004240a20000000608824060000145204800000002a071018000030406203000008a80440600000411008000000182601010000000806203000008698240600000c940080c000022a629018000035441203
  | 19 => 0x8290a40000000150288000000082011010000041402200000008681c4060000040028800000010003100000000500e2030000000212200000001631080c0000082031000000031406203000000008020600001412108000000228409000000042441200000004a8824000000085028800000010a80100000001040a200000008280440600000810288000000000608810000020500200000002a81c404000010d31480c000022a07101800003000e2030000040804400000001401880c000010a0910000000324c4203
  | 20 => 0x6a88040600000410488000000228209018000031412203000008a88240000000851048000000212031000000050505200000008480440000000c910480c00001a803101800002140620000000a2182406000008510080000002020310000000414c52030000062a0040600000c943480c000028a8490000000314c1203000006200c404000004103880c0000000428800000041481200000006200c406000014131480c0000192601018000005884200000008680c406000004104880c0000282649018000025041200
  | 21 => 0xa4a0a40000000c4008808000002c20901800004144120000000829824060000000008400000010220900000005050d203000008080c4060000145324808000020a03101800005008520000000649884040000055200800000022a2090180000514c12030000020804406000014121480000000a80710100000154c0203000006201c404000001403880800002884090000000059092000000042902400000014443480c000012a201000000035002203000008090a4000000041400800000018a0710180000504c4203
  | 22 => 0x32440c0000000828800000000100103000000002420600000001004000000000628818000000002103000000018020600000001044000000000808818000000105103000000000c206000000030440c00000008088000000000c4103000000021a206000000003840c000000080080000000004110300000a6a0a40600001092148000000000268810000000012100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20000000400
  | 5, 0 => 0x8170580f0540b0040d0501303c0c048110401003c0c0300d0380d0300b02809020070180501003
  | 5, 1 => 0x800301c1f06c1b07c0a0381e0741c0280e0280c05c190700e0141806c1a06409018020601801415
  | 5, 2 => 0x3806070020600d0500c0400908c0c07c1a0082201c0701c1400c1d0041b030030101d0840d02400
  | 5, 3 => 0x14260940c038020281c07c24
  | 6, 0 => 0x1003f0403e0f4190f0190ec3a0e43805c370d8350d0330c8310c02f0b82d0b02b0a8170a42805c27
  | 6, 1 => 0x168591604d15c211585515053148511404f1384d0b4021304b128141244811c46040451104310841
  | 6, 2 => 0x110431b0211ac6a17469110431a0670846619447184640f06118c6215856184600405f1785d1705b
  | 6, 3 => 0x1e44d1e014158101846c04c77170211d8191d43a0a4740b83c1cc101c8711c06f1b819170561b458
  | 6, 4 => 0x110431d014220871645021885210832085d2048004c52040671fc7e1f47c19c7b060191bc411e856
  | 6, 5 => 0x1541b04088258950647819c88250930644824821148912408f10c10238170501404c8d2308b22889
  | 6, 6 => 0x298172948f19ca408810084a31043b040a228485008a027c9e2748d0f00c2702926c9a2649825c4d
  | 6, 7 => 0x2c8410b46f064102c42b1a8142c03b0ec6a2bc192049c2b8ad2b0ab2a8212a4951a4882a0a70f019
  | 6, 8 => 0x2048e0e81730cc20ec41304c02fcbe2f4bc20c132ecba2e45e2e0b705cb62d41405cb42cc1404010
  | 6, 9 => 0xec14050bd0d4780a4d32e8d2344d00403b1c8cf338cd210af330cb328c9320c72bc8131814314c4
  | 6, 10 => 0x1c8e1104e00e8cd150c837cde0403232072374d0370db204da364d8040d7358d5308bd05c41104d4
  | 6, 11 => 0x2fc413203a3a841370bd3a4e80c0e7370e63945604056064a6040b01042d39019224e3388290c002
  | 6, 12 => 0x2ccf4160eb048103cc19280213c8f13c0283bc290b80c320c1104ee3b4ec30464158eb158bc0842d
  | 6, 13 => 0x3e08705c12050173ec2f280fa29456050f90507c2246f16c593e010370f73d866254581b0f50b88e
  | 6, 14 => 0x4185b4145641103199002a90240481259003fc172a495148fe3f46e164f32f02b0445d3f03b2cc58
  | 6, 15 => 0x1741704810064101585a44c5700841448414451024c301210f2150e3050d4310b2cd0a4250812907
  | 6, 16 => 0x2a0dd2b01f4811f0a51e16d1d0bc214710a46ca4468a1170c1464ac460170651705d16454414502d
  | 6, 17 => 0x4a448295282512704c1918448498414941705c2e0ece7490130f1230508e3cc5422441489212b017
  | 6, 18 => 0x5d314c00c04059474854bc104b83c294024b4561506f2306f4accd2e12c4ac020252a2b002470f9
  | 6, 19 => 0x104554c002051390413805d2d030414dd360642926c302686f4a52b4a1351285d065342cc214cd32
  | 6, 20 => 0x5114350803051411b9404fc66178194593e4f4174f0210093b0ec414784c1053a2fc0c0ec17134fd
  | 6, 21 => 0x530f052c660413e528134a4412585613417155491340c158190414851c4d3204b0c0445194351496
  | 6, 22 => 0x31c5d16c2e16cab4b81427d485442d0515051cc1080dc53c554b456538960854d0408905c1050417
  | 6, 23 => 0x2d0290415c1555b56959104725605b55c0c5591955417550170647313441085530648b2cc1706552
  | 6, 24 => 0x104372b0520840c05d6324c105882d114880401058519158590414849d6031c9f0455057cf85795d
  | 6, 25 => 0x3496e0316d3cc9f5b16b5a969008850a1160bd685802e2956759885215660a8421b1650a1643a817
  | 6, 26 => 0x5dc175d975084171052a0b8f306410164db48cad21574040121946c46573595725c4171bd705bd2b
  | 6, 27 => 0x5f8411043f0654f36d1e3f06c04030479585f44810539354bf2057c064b35ec145e814140895e578
  | 6, 28 => 0x43587041866155f6103060c101104304d7760954250782098105180160815d4db580895fc174fc17
  | 6, 29 => 0x19d90494ca3258f2cd8e638356340c6318b6283f624f41494a5e188084ba3e8cf5540d05cbc3351e
  | 6, 30 => 0x50b30bd942cc3d500104643d28593360101f8566482a04d622b028644ac09d8305c223bc2d3045b
  | 6, 31 => 0x2c03b2397b668761bd991bc950092b3952b660022b050104f33258f3d0775b821105973d1965a995
  | 6, 32 => 0x6785e3d030674170f1931bcbe6704104d2b1059b1581944d96654023e0101152f04041584020f50b
  | 6, 33 => 0x69419030636900c46199041135745044cf81bd223745b465a3205a26850b224bc6810b0658f67d52
  | 6, 34 => 0xedaa44c106a4af6092242cba488e0374d84c8cd344c72e1a83c5752c014065a70641905da61ec8f
  | 6, 35 => 0x5c6108554144bd104925d4106c06c014146bc3f6b82b064196b4cd44dac104616ac0c0418c1bd54
  | 6, 36 => 0x6d8f30a5224a8416acdd051b56d0c805db3608215cdb225190064026c57233410360f82849433414
  | 6, 37 => 0x6ec2c60809110196e8eb1bc3f370296e590479b805139354f80c17c6dc5b2f5454b9b02483f05c10
  | 6, 38 => 0x508161c3d0400c0fd310ec210c0217052e700196fcb1515546f84164dbd105816f0562b04529414
  | 6, 39 => 0x239b0178915bd5416c191718e031261e1c61112411107714195519a595c40646670dc22508b05095
  | 6, 40 => 0xec581584105cb05a9cd084412782d0bca543dcc72dca264410641764d92135c91543072050085c7
  | 6, 41 => 0xc037478101042174dd20304d64d99224b043d6b05dd1111ac7408516dcf73c1949c2d041ce05d42
  | 6, 42 => 0x7602c23527670550c15f4cd271048e305ce75c417594c0414b1a9d50401008413750780b8a55c410
  | 6, 43 => 0x104cc32c41051dc0dc482942057d716883776c1030c854282e1a00c3adda2ec11764c15acad04c48
  | 6, 44 => 0x16527795c8050352f0490f5b4040d27903d78de2139e1155e004c5e77c2a29d1805c28051de065dd
  | 6, 45 => 0x4195
  | 7, 0 => 0x7dc14051f67d4177d1f37b8141e1f27c4147c089799ef7b9ed224890b5ec5bdeb7a9e97a1e7798fc
  | 7, 1 => 0x80e022241422414804c6801ff7f84e050147f4147f0412dc140848e7edfa7e44e04014051f8051f5
  | 7, 2 => 0x2260a040d8121e80f6097ea08120fc0404e81c413cdb849014818f3042050c04880e040844e0ec89
  | 7, 3 => 0x80215121fa05014852138341084a11840560502e0501483e0e1220d8320b041ed1bc147d0bc041ed
  | 7, 4 => 0x49056052200501479c5613a1f87830874681a21c86c418684e8460d05e198601085c48859fa06421
  | 7, 5 => 0x8022962e28165ff7c0147d5fe89e26845f9050f3850bc8962486e0e870210841488e222b1b813a21
  | 7, 6 => 0x494178ce3217e318261989c1408630086138bc210522e0522d360300522c8ac6f80cc18a9ff829e5
  | 7, 7 => 0x3ce1b8e8687304e8d63984e0d1bcac0523805cac4ae12085fd8de0105213862078ac218da358d1fc
  | 7, 8 => 0x805611792505124238140ec1490889796010502790410718f39003d8fc2b3e23e832208ae3d8f23b
  | 7, 9 => 0x50107e613885ff7f1e64920f91a12805f58a1240641915a1b914148263715a44105257dc3d71a43
  | 7, 10 => 0x92810894485863d224579244e82601718218446f14a481bc144ac148024705d2b4923a838c12dc21
  | 7, 11 => 0x21650040f3941618b0140864f8ee098064e1424d0524c8da4b890f391de614a341696f7e6184643d
  | 7, 12 => 0x8942d80c481486c121fd951fe3ce532ddf883817052527fc68798109192494410104140512487637
  | 7, 13 => 0x865c0c0ad96e5a840411764c139199665884c211e014826577ba117dcf305e56814210661085e55
  | 7, 14 => 0x8adfd8a6008908e86de881e5f0525e0521215a5d909240660083e471bdfb6a8147e9e57c1fa84125
  | 7, 15 => 0x50190505d806454920b05253898108fe3687e28718307fe6198014084101222f91a0e898148662d
  | 7, 16 => 0x2252506667976669703349014844149966415a1a7ea28104fa98c1498a207c44e9761e84e4436228
  | 7, 17 => 0x504e3623b9b0148e2613622a9ae6a0423f064d897c149a61289814616009a237835fc7eca505019
  | 7, 18 => 0x80670802119bc2e8fe36492118bcf30edc60501483e468423b9b9248960f4922f1061b58e3f9b654
  | 7, 19 => 0x9a63b05e1b9d8149d60f0c1e7042441a4c12b2749cc890522b7a4190f67209c4e064190504e05271
  | 7, 20 => 0x84a54122213ea1b08554910149ea5f7de6e9e5259e0149b4489de6a0523f83e44944779a27447814
  | 7, 21 => 0x864482b2007f6697ccf3361e80523a05dfd3ce530845949014140178941405228918487a5630f67b
  | 7, 22 => 0x8b1b89a4568b1e97fd1e0845e1581083c418b1f50098b0ba2f8ae3d10524051248004e7d5c613a71
  | 7, 23 => 0x94c899aa3f0423a08524050149fe7a885619967e122089f6348ae7c9e919106790521d2d659839fd
  | 7, 24 => 0x93e8490810106563ce29a0e83a082190819104593ce81042191220b6ca44492428ae808723195014
  | 7, 25 => 0x8852405c4e8a41913810a0a1905e4c10414050140425f1044197a512b0487ba868a6477b02ea15f8
  | 7, 26 => 0x5bd2513a0f0521c8b02ea00891be894904884489a220d04124a1e0991c4800a1f3ea7e174218adf7
  | 7, 27 => 0x8603a2cad9b2039f8597327c0528a840410521f80c4805e1208652799ed050568345d9ea276c9fe
  | 7, 28 => 0x82014884194960d1584805e3e05e8a1220c80e3c718b01226a7de52a324e94c6f2b02129a684ac48
  | 7, 29 => 0x83e29a3c140ba719744e13a050641481e477b24205059a38179ae878d6120ee8d9a5fd9684e7a48e
  | 7, 30 => 0x2b0d8950144ac149f814084ad05e919f889614d816a287d61b0860b85d8579e5d08410a404899021
  | 7, 31 => 0x87a538d41905d1e8da5d8ce087a1e593c5686e098d64d7a1ff844563ccd8891b81a0107e46f04225
  | 7, 32 => 0x8461361448086197ce78491fb042547d414362118da8004284052207a021824598d8140427308563
  | 7, 33 => 0x9d4ac1bc178a244875ec0862a4ae070b8c60ae37120210c21c7da5687693650147dcf3a49940503d
  | 7, 34 => 0x5010050143e284a520f91a2186c4884c218420f9e4418068381c10040bc05200490aca06692b014
  | 7, 35 => 0x16457085f37d9f7a54107f4567d43d490108203d84c170f5f305221845f5064ac7b9b80525108611
  | 7, 36 => 0x7da3679889a620117a811846fa5e151bc6f08456840334ae473f0940cd2ba5a2c16a117b0217a014
  | 7, 37 => 0x80d240861d8052b96e9a08603361fe1bdfd80e991e23184e28a5a0f496467f9ec826019942105c56
  | 7, 38 => 0x8da9ca5c948ae9ea76422267e84e0183203159e92069ca16310516f050d87f8411bc147d0c7a6df4
  | 7, 39 => 0x8ea001221f91e9d83c5687d24925f19d6987b8109d8107cd19120d89060c1bc140420ca06288a608
  | 7, 40 => 0x1a28f958198984e050417e52b0502149124848c1122016e1fca5699050778e04104056a802115a9f
  | 7, 41 => 0x9eaa11401915a6c9ac17250685bdf99fe8f7dc5d0523c13a1786611a89ff0baa1159f93603005c17
  | 7, 42 => 0x401305014052a446663a8cd8041ff9d6097d03b908276e0141581483e46a41aa9a5ff0641410612
  | 7, 43 => 0x295ee8fcfa05c149129479e3b1218b846097ec5686e138482e79c109129f84019052018c20913814
  | 7, 44 => 0x4dea78ae9308621042a01a2350643b0ee2684450a9aa505014a042187c41051cc9d0210522b051f5
  | 7, 45 => 0x83601aa6a88a274859fb84de809e5198c21052440522684c2715a437e2760865a1220f9ba4615868
  | 7, 46 => 0xc27b83a19041ee49056139fd3cc148e5618a6827fc14920fa042927dea60402e0504e88814a9a73
  | 7, 47 => 0x904190512b224bc138218d8810b814876012b6838fe098d6368d8140525e8ee111060d9ec1487211
  | 7, 48 => 0xaa0108596f84630252018e85687c6804246052158b63604df48a63f9d5b89792405c10a4a378063b
  | 7, 49 => 0x7b60f8de1910644aaa5a8860e7c4198444884414a1c4e86e8a7f810a484e949fe15a7c1644eaa5e7
  | 7, 50 => 0x40148b61d854acab125052268001988e47918417c8d89a6460851980e456e20091cf316623aac14
  | 7, 51 => 0x84dc6884d8aba198d81480c4e86e5d1dc41050148f2ad2b293158107f8d80651e86e305be0084810
  | 7, 52 => 0x494c64acf37ca9c1a0ac7be9e086af83033051ec9caa5121248de0d902190662f05010898148fe01
  | 7, 53 => 0x8a67f8843d9503d1227c9841413a45040610525e1201984aaf8dc1013ab01581498c6f1203d8ec14
  | 7, 54 => 0xa3a139c9f99bea58ac569cc6f864190ee477b23f83db8052462b2003cdc68ac481592471a3b05225
  | 7, 55 => 0x106759fcfa1583d05119052a18362b0b8fa1206f9b02ea3c4e0b81405019921ff4ce8e4ac210a6a2
  | 7, 56 => 0x492250ba54952601222197a7c9b84e13a65918949b448864fa8362190427a521136021824148467b
  | 7, 57 => 0xa142191417ac814106b186e1e804100b6a42b06fa59b88fcf30503b490f385c194ac568962105e7f
  | 7, 58 => 0x7a5ee8369423841084170511e0f69e05124162838ba4eacc100b84e16613910481e294165fe16410
  | 7, 59 => 0x224141bcac0b6699512b9129d5502105017aa12405014824419824988459042b58aeb4042197f64c
  | 7, 60 => 0x866c0529e0b8148dcf3804fc94410a8a1394d61939248d9f5051253cc2b05c591064086c78836ac
  | 7, 61 => 0x86610490d886421139ff052611641410421aa2191062184448932a4138297f6531383d238140f421
  | 7, 62 => 0x834ac7d4141e0577ea0f1206f0403d226501be1b8d0100529c0860e4ae1c05295040d8970170867a
  | 7, 63 => 0x94e6c9184180410800109f03091c10120143602dade11a88143044e84eb084c5aa94d80ac4e15ab6
  | 7, 64 => 0x91dec3e9ed7b9240528e79e516ca37084149be2c1201405c1494e448fcbfa78b047a23968147fc21
  | 7, 65 => 0x524cae6a186c147ea1398a8f0501912021052477b1977d5fc8266e58e2873014ae0149666d05205
  | 7, 66 => 0x1be628429e13a02179ef885f07f82b0c06f7a0c1169c680a1184c570520fae8481060f7d5ec15819
  | 7, 67 => 0x4926484e21aee160526c15a207d5f47b1b8250198221e9bc488a4107f642a543c2c23179e0e7b810
  | 7, 68 => 0x1785986e211583d4929b7a6119a62a052599ec484926f158108ae4484421a0017830bc0edc615821
  | 7, 69 => 0x4922908648065fdaddee142477f0199b0ac1a01405019085f7040413622887e0b042a20f61921a18
  | 7, 70 => 0x8461908468946ac7e63c8d92505dffaf41449201af22fa92472262d93414492262b27e1229b490fa
  | 7, 71 => 0x1be109f8107dc21910564ae181385e92014ab9e7040219a62205222040d81741405212ad62c8edff
  | 7, 72 => 0x8fe441be180bab78702d7de9baca6f8ec3b142a97d52b911861221b9aa1b051ee04dfd0f5ef0b9c6
  | 7, 73 => 0x501488e018a4411742e052af15a420ce10a1dfa7b0f3362917e81095124159c69ea339525971856
  | 7, 74 => 0x804f30518b8a2691bdee0528e96a7e16625a4814084d8af9240425e950100ba010521f8168108417
  | 7, 75 => 0x58c89051fa7b8f37e8218967a896b2120584906c8b1ee9860e0f5ef7f56f7dd24086212389483a9e
  | 7, 76 => 0x139f4af22083295a58ca166269121e3604e8460ea145981c108da1097a568a21c15a333ce0d7f414
  | 7, 77 => 0x83e468a62c9b9f4106617fa425bc212b4149b26d84414870146e1f43eaa282c14a38560c25f08456
  | 7, 78 => 0x982114642e4961587275afd25846280641091dec8041497814478147a6992069b8a83d05078159aa
  | 7, 79 => 0x9b5f40f5f005e2687c147a27e9a817361fd940ac7fe6887e00a6e2191e448fdee7e6127c63b87e7e
  | 7, 80 => 0x524988a1a940149e261898568d4bc83e46084568a6260526ea643b8b094809ef2265eaca42718ad
  | 7, 81 => 0xba296ca91874290ba128dc210b84884414918597fd257ee0d0521c8d6c0064ac8c4688481705271
  | 7, 82 => 0x83e698e524ad4f38ec8984248050f33ce3f8944e5863b05e54900211bc3b8ec3d050194ac028b2bd
  | 7, 83 => 0x1201983e54ae0141be530662e7d868052084923f0f12b86e979642105c2184a1105c14978418fe42
  | 7, 84 => 0x9b83d138d889a948a44e0b81491691086423cc5958609084599ba2b83e8413a018d010085f5165e8
  | 7, 85 => 0x7f9ff82e36225fe14078944f38a2219cc140ba2b9e417959619947b2fe7b04e0aa9247884140865e
  | 7, 86 => 0x86c4113877894219fe94120d8b0e2e845d413a08a5c5eac41005c1480d9414e46875f0122c2b046f
  | 7, 87 => 0x20091e9a4960d165e79260f1bc21122010f5f3050148fe897d6098a6bf8ec14aa621a0e130420c
  | 8, 0 => 0xb1814b32cd9ce77052c9b32cbb2814b242179c1405014052c8b1e1b0504e79ec6b144808414b11e7
  | 8, 1 => 0xb3ac0052d0b21fa122cf966cbb2eba12289b2a77b26ceb2e89052cb7a814492c779dfa052c4b31e7
  | 8, 2 => 0x86ec5b20489cc56aeaba05269b0259b4856872cc052ce946c47a8149644836289b104eb46c07eac4
  | 8, 3 => 0x122c5b1aba9ded1b3aca9a5e7491e786ed27d5fa84c2179e69b16d29ddfd946cb122d079de779ec5
  | 8, 4 => 0x94414b3eccb46cfb1814b5677a2659b52cf9cde77d5247aace0525186ebaae9faa261312014b4ad3
  | 8, 5 => 0xaeaba121fa041fab3ed1946c6b3814b52c512014b1c48122d5b3ecb050d8b36ceb59fab42d37ea51
  | 8, 6 => 0x7aad69ded3b19f5a2448b484eb2dfab002179e11b46c07ead3aeac7b2677122d0a26c679ec813848
  | 8, 7 => 0x492cbb25e7b4aca122c5b32cfb35e7b1a1bb2251b52bab3aba05213121e7aead47eac5b0021b12ce
  | 8, 8 => 0xb16d0052c6964d8b1814b5a89b26c97aad07f414362c0362cf05010966c812048946d6a241415ad0
  | 8, 9 => 0x52217e814b1048a26cb7a814b2c48b3abaaeacb052c77eac7051ea7aad6b1ac779ec0052c7886c9
  | 8, 10 => 0x7eac8b36bab4848b56c8b1ec8b4448b42c608611b42c6b46d5b36d2b4814b12d6159e7ae9e7b12c5
  | 8, 11 => 0xb2814b3048a24149ced3b02cd84c56052c8aead115a89052d086c14aeaca86ec4b42cc15a6979ecb
  | 8, 12 => 0x7e9e7b2e21b26ba9cde77eac77e9fab36d5b227715ac6052c6361e7362d4b1ec5b41e7aead5b5448
  | 8, 13 => 0xb2ac8492ba846ce9dc14aea5113848944487eac97e9ea12259b4048b3448b10109dc14492d6b2ace
  | 8, 14 => 0x9ce1cb59fd052cbb4ed315a5113a1b042bab4814b4ed1138149a6d0a26d1121ea7aad1b304887273
  | 8, 15 => 0xb2ed0aea59aead3a2448b26cb122cb7aac6b3ad17f414052c6362ccb52cab1ad484c14b4ad4b1ac9
  | 8, 16 => 0x41fa121ea052ccb56d2122cb052d5b25e7aeac6b504e362ccb4856ae9eab2e5912010b545605259
  | 8, 17 => 0xb25e79ce59362d39dec0122d21204eb461c7e9e7122d605289b3ecbb3ed6b59e7052ba12221122d5
  | 8, 18 => 0x5273051fab1aca7aad408414b26cfb59e7b02d005014b16ce7d6d5b42d2052c4b4289159fa052cd
  | 8, 19 => 0x9dc2105277966d2b5448b55e779ec9b3dfab5273b4ad005124ae84879cd8b15ea052d57d651b42ba
  | 8, 20 => 0x9467712014052cdb1aceb5856b36cd7e848b3a21b3ac696677491fa9dec87eacf7e856159e712124
  | 8, 21 => 0xb3414b404eb1ed0966bab32d5b4056b461105056b1a51052ca12251b42c036014b284812124b2a51
  | 8, 22 => 0x12014b02cbb22c7b1c48a26d0b19fd7ea1386eca966c4ae8149ce119ccd8886cb7ead5b2e1c9cec0
  | 8, 23 => 0x964d89ce1bb2c48
  | 9, 0 => 0x158d815856158561205636056360d8360481585615856158481205636056360d8360d8
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 7 => checkCutEntry dom_26 roots_26 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 62 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 62 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_608 : ∀ i, 608 ≤ i → i < 610 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 608 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 610 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608))))))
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
private theorem z7_784 : ∀ i, 784 ≤ i → i < 789 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 784 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 789 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 206 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 206 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (12299048609156724492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130563__k11_aux

theorem PEqualNP.Outside.V_meta_130563__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299048609156724492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299048609156724492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130563__k11_aux.upper, PEqualNP.Outside.V_meta_130563__k11_aux.lower⟩
