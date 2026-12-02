import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129331__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x2828282828282828282828282828282828282828282828282828282828282828
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f0fffff0f00000f0f0fffff0f00000f0f0fffff0f00000f0f0fffff0f00000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7070282870702828707028287070282870702828707028287070282870702828
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x7f7f7f7f282828287f7f7f7f282828287f7f7f7f282828287f7f7f7f28282828
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0fffff0f0a0a0f0f0fffff0f0a0a0f0f0fffff0f0a0a0f0f0fffff0f0a0a0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x70707f7f7070282870707f7f7070282870707f7f7070282870707f7f70702828
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x30707f7f30706c2830707f7f30706c2830707f7f30706c2830707f7f30706c28
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (7, 3), (4, 5), (7, 5)]
def r1sG : List Nat := [1, 1, 2, 7, 4, 7]
def r2sG : List Nat := [3, 5, 3, 3, 5, 5]
def mpG : Nat := 0x3f
def pool6G : List Nat := [7726763803395]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7c809219
  | 3, 0 => 0xd4bda944b9c4280c1283130f0b54efe3
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0550fccaaa088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0xcd1e74da86d13
  | 4, 0, 0 => 0x19a3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38507b2ba28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3200d37fc8d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(0, 32), (4, 20), (4, 36), (16, 20), (48, 32), (48, 52)]
def r1sG : List Nat := [0, 4, 4, 16, 48, 48]
def r2sG : List Nat := [32, 20, 36, 20, 32, 52]
def mpG : Nat := 0x3f
def pool6G : List Nat := [52983523975200]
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

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (7, 3), (19, 3), (4, 5), (4, 20), (7, 5), (6, 22), (16, 20), (17, 21), (18, 22), (23, 21), (23, 22)]
def r1sG : List Nat := [1, 1, 2, 7, 19, 4, 4, 7, 6, 16, 17, 18, 23, 23]
def r2sG : List Nat := [3, 5, 3, 3, 3, 5, 20, 5, 22, 20, 21, 22, 21, 22]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [25387937760003]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 16
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf8dbffcd
  | 4, 0 => 0xfadbc351aec6463c960c0cc293ec3f5e880b752d7d35afa379658418785844d07638776c70738e5f66d54a035885da2750e2f0cb41ed9eeb17eb013413337068
  | 5, 0 => 0xe75ece4ec57cd5f7c2772336be8db99ab9049c2fa7c90e059b50d43d9907ccfb8a1670c087f6a35c6874ab80155da4021475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00fcc000c0ff0000c800c8aa00aaff00a0f000f0880088
  | 0, 1 => 0x330033a800a8a000a0cc00cc5500550f000f770077ee00ee
  | 0, 2 => 0xfa00fa220022dd00dd
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x2c98d428603428c0a42840b42847142860b410583428dea42856f42858e4285a042b16a428469428500429cc34284834
  | 5, 0, 0 => 0x50b06d50142302142860d4a70b06a50b0605014237a142c1bd4a160d4a02b06a40142c5a164160d4a16186a50b06b5
  | 6, 0, 0 => 0x285834
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7f3188f843198d26fe98c7a3098
  | 0, 1 => 0x198f098c22399c2d90e173d9fd9f
  | 0, 2 => 0x35fb100fbfc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe900fd0291d52fffe2ff8801d
  | 0, 1 => 0x5b894bf528a91dad0001dff8bdbf
  | 0, 2 => 0x3fff528ab5d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 4 => 8
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9968e05d195d98ab98739f576e506364f46ccc4319304d213e0678d11c09a29
  | 5, 0 => 0xfe4b2921d0b7ba92bf0ce86eb98739f589d416e16de027f764332150521f5dd5435130c2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8020018400508002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8e4688
  | 5, 0 => 0x4924924
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 32), (1, 3), (1, 5), (1, 33), (2, 3), (2, 34), (7, 3), (4, 5), (4, 36), (7, 5), (6, 38), (39, 35), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 2, 7, 4, 4, 7, 6, 39, 39, 39]
def r2sG : List Nat := [32, 3, 5, 33, 3, 34, 3, 5, 36, 5, 38, 35, 37, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049113624608]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 5
  | 4 => 17
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc1aa890b201346462524e8d1ff28d651e126c67
  | 4, 0 => 0xe7213d63cb872bd7ba955a85a9ff00689a5fc0bb82284fa77ec5af2f79a08b4f745da6626e51d85a6d592d155db2bb092ffd691d2bf21732197afe8b192ff34915850e3b
  | 5, 0 => 0xc4a547d2ba6e77cea71197399b5b93198ac538fc661cc8035a501a913bfcf2ea195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8000000a8a0000000a0ff000000a0f0000000f0e0000000e0ff0000000088000000885f0000005f
  | 0, 1 => 0xfc000000fcdd000000ddee000000ee7700000077cc000000ccaa000000aa2200000022c0000000c0
  | 0, 2 => 0x33000000330f0000000f5500000055ff00000088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x9073298265204c430988203
  | 4, 0, 0 => 0x112334008c13128c14128324111d1411031412cc148114142916a413d0a4111ca4111a1410d6a41114c4111674111494
  | 4, 0, 1 => 0x12a724
  | 5, 0, 0 => 0x222d0a513c8b52804454d00222e28222d5151116a9a80445050446ad4a222d415
  | 6, 0, 0 => 0x1116a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe903a40e903fc0f903800e9005bf
  | 0, 1 => 0xffc3ff1f9f85bff9c3a4e003be40
  | 0, 2 => 0x63c03f16c7a40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6b59284feb7784da13d29214ad7b
  | 0, 1 => 0xffdad73fbfb7adb1c9ade4a32400
  | 0, 2 => 0x4e3487b9487d7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 3 => 1
  | 4 => 5
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x824683ff
  | 4, 0 => 0x76e5fe7b6ec2c0b3630cbc932201440b1f669be7
  | 5, 0 => 0x76e5fe7b708f56695e2627a43e9727f5385d57c42b6625b42b3eec7d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x184000002100001004020040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x4689
  | 5, 0 => 0x124924
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 4, 5)] (by decide +kernel) (by decide +kernel) low_52

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 32), (1, 3), (1, 5), (1, 33), (2, 3), (2, 34), (7, 3), (19, 3), (4, 5), (4, 20), (4, 36), (7, 5), (6, 22), (6, 38), (16, 20), (17, 21), (18, 22), (23, 21), (23, 22), (48, 32), (49, 33), (50, 34), (39, 35), (51, 35), (39, 37), (39, 38), (48, 52), (49, 53), (50, 54), (55, 53), (55, 54)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 2, 7, 19, 4, 4, 4, 7, 6, 6, 16, 17, 18, 23, 23, 48, 49, 50, 39, 51, 39, 39, 48, 49, 50, 55, 55]
def r2sG : List Nat := [32, 3, 5, 33, 3, 34, 3, 3, 5, 20, 36, 5, 22, 38, 20, 21, 22, 21, 22, 32, 33, 34, 35, 35, 37, 38, 52, 53, 54, 53, 54]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710287581216]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 6
  | 4 => 198
  | 5 => 1258
  | 6 => 1813
  | 7 => 420
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe331adc5f3c51fb4e50a74707fd24a704feedbe041f2260
  | 4, 0 => 0x4868bcf1462c205c452a844743658974417117c83f8b53723f2ef72c34d49d9b34ba69f6349a70c4345022fc335befcf3312ac91330c83ab31c17e6030aea61e2fd020032fa0e3282c112a162b8549902b20b1762ac3f6a12ab9fb092a640aab29df5b43294b6eba28e5490a26f88cd426b16a3d269025d524bff04922fc02e221492e2820ff51d920163c641f52324e1f42c03f1dfcc44d1c2f99601c1565bb1bfd273f1bfb08631aaf6c291820bffa1778c2e61707bf7815736139149c6d6f14177181103763570fc0d1140f8628e10ea811fd0d5e5ac80bf284b70b60d0200adab20808e55bf7089a6f5b04356543041bde780401aad303a3ab46019661dc
  | 4, 1 => 0x9d2108349cb64de59c5aa6979bf927629b82435a9aa752399a82016799b20dce989c723c973699a59681f978962dc1e193ed420e933d735592fda5c992c7526c921bd45b8fc7e94d8e0b2ce78c16a1b88b67a5b28afd8a0c88d98ab1881066cc83342cf881b76d00818bef6380df09c3803111b1800b54c07f0ed4377d4b27627c7196997a6739087a01a4ea79c4773e77dc671077af741375fb69fe75b6ce77729ddbf471965fe6708f60006eccec9a6ce7c1d16ccd8e2c6cb8db3b6b40683f68523c3a676c1747633482eb60a284c16088df265d9361785c3e08b359e8e57e5818aff257d0e41b53aa4cfb52e90b22527b6dd54ded104c4aa4eec548ea0140
  | 4, 2 => 0xfa33cbdbf82c89e7f6e453e2f4264efbf389e41df2ee0f3af2647b03f1ae5f7bef5d7d41ebc3ae19e97c2b0ee8caaccfe8945972e69609eee66585a6e5099deee394e3a5e2e7683bdfd52ccadecd69bed717a941d62a7d75d4e0e2a3d490bc78d4810d20d03636add01c0308d005b265cf89b08bcedd9d6cced07c73c9646bc2c65c6706c516aeb2c4e4f9a4c493b8d8c40743d1c36016b8c2ebae72c2370e45c15c4e8ec14c18a3c12aee5ac0bb228dbf6f6161bdd32058bb64a436ba6267c4b90189f1b732536eb571ed26b301b1e4aeb6db71ae9ca7ccad5a6493ad2a55bcac967f38aaf1d749a571be52a3c28476a3a859cf9e1063349dd7668f9d22c662
  | 4, 3 => 0xff535b84fe76e5e2fc8a2a59fb562f18fb495dfafb3ec558
  | 5, 0 => 0xaa039e60a94271c0a6270f409df6ac509da95570996e0c409762f5209354a3409327fcd090ef81908d1681b08986b3b0893a6cd08923b680866b0aa08542e38084c7d05083b22a80824d485081750b507680ba607237de7071ffc0f06fde1c306ee47fb06ee2e2806e4ba2f06dda05c06c36cb706b672e20681cf7e05fb24fa05bc15c404e73c5f04d2662804d259d104c421a604a9ee01048691a8046c5e030421ab01041bde780401aad30326d6170321a01802c293f3026efe71026a78540254cacc01b04e8701961ae2015553550138625c011ade510108bf3d00ad0110009ec8e5008bb38a00882454006138e70052a2b0004705420040e941000f248d
  | 5, 1 => 0x1786da48174d7022171b5f13171954b316f51a1e1669ad5115dda0e115affb98157361391571dced15468432152135a214cf0815144597ff140ff3ad1403c47b13f5c00813c6813212f6454a12de3ba312dc11a512d9182d12a557b21299e2951248a1c912273d1f11bc2cc21192ca6e1171bccd115230271114ffa910a6583f10a09763108c249a1080e8570fd34cb70fccee690f73f0fa0f66d43a0f109d2b0f0101940f00feb50e6307e20e5a813f0e221bd10dffee180d9b1d0b0d8efb120d84167b0d57d88e0d244a520d23df610cf0b7a70c6feb6f0c5e14870c56b2640bdfea3c0bc6b37d0bab5e2f0b3ad4310b2876cf0b11232c0b0cdb330add4990
  | 5, 2 => 0x26e9f0152686ca30268323d32613243525bc273a25929703258f54ec24cc923224ba548024a4e4a623e7fb31237800f2236d2b7b23530f7d2347d68922a1330e2295cb942284e5fd225ce07f2245a569221307db21e5076f2057c39b2014605820109f011feb96651fdadc111ec6ef151ec683eb1e6ccdf91dd3fc501dcc26681dbbf0c41dba9b561daea6641da82efe1d8db7931d614d471d3e997c1d3d739d1ca884c81c98ff521c860e171c04e5181bbc42fa1ba20f551b23f4e71b06c81d1ae664e91a7c18a21a04c81a19fad20b19c3b4e6196970ad19499c4c1942e1201928ad7b18c5d89318a923bf186aa237181021c817e6c56f17b9423b17b775dc
  | 5, 3 => 0x354a465c34a07f38345678dd343e37dc341a6e97335c93503354dbb93346cfa7331e8e2632be86df327dd37f321fae7e32198f6d3208797732057ad931fb353531578808314de9f0313d5463312c96e131031ed630eb0f8b30d0dbe630a6cc3e309c512c308c98993055a8c5302a1ac3300ba26a2ff16ec52fd020032fc3a3322fa2b4612f23384b2f18bbbe2f11bcdd2ef789382ef44d0d2ed4d8c02e8207c42e233ffc2d962b1d2d8a15bb2d4132aa2d13c5bb2c8252af2c3fa27e2c256ed92be22ec32bd209512b8549902af435c42a8a024d2a6fcea82a56ebf02a378ef929d86989298fa9a22956188b287488292853ddb52827e865277d24ab27644842
  | 5, 4 => 0x4391b2dd43777f384377313f432c5df34325ae1242a558df41fd359741f790de41e51cd141d33f6d41af9dfb41723ce7415f17624144e3bd4133d8eb40fd0fed40383cca403038213f94d7f63f0705323e84b85d3e7e46103e0868693df72b913dec30d83ddd79673dacba6b3d95a2503d9286c63d1266323cf05fff3c8b91093bf149d43befad393b901e973b75eaf23b2fcdde3abdc5ee3a9f64253a37705f3a336f9d3a221dc93a193bf839d7309e3978970a396acff9394a9663392692f638feece338d67bd638cdfb8a389e5a6737edd54f37894d7f37612b7b36e1084d368c4411368a82fd367f95c03672ef7b36111df2360faf8335d74756358ceb60
  | 5, 5 => 0x4f510d674f3d31ea4f08244a4e77fc464e74afe74e5a7c424e4676b64e32f9ff4e0421504d1ec8fb4d0844754d0544344cc7cc004cad985b4c7322344c1f8cb24c05590d4bc4e9354bb272ed4b9ab7244b8b1e674ab141a14a4f57264a3f134a4a3523814a1c345f49fba04349e16c9e49a5470d492a7789490b180948f3ae4948edb4fe48da7bed487f81bf4866529347dc89504770848547679c7a474d68d54723a7ed47069f7f46f02f5246de043c467edd9c467c7551466b75ab45f3773945e172d845b1cbd44576c7e64571901e453be72045383de74513045b44f8d0b644dfa11644944dc34410320343f00b5f43d5427143afa17a43ab60f3439d24ca
  | 5, 6 => 0x593bbc02591c753b591a3f455902419658d7f84a58ad4676589312d158223efb57f56fc557f36aab57e5262957caf28457b23f95571d68af5715dfe95703350a56fd138b56a94a91569a44e856686631564e328c56468327563f69545627c112562535af5623d9565611d01b55a2ed885588b9e354ba41f5540c8dac53bfcd6853b5db5e53a599c353a23c02539ccb6a53900a9d53339a1352bf865a52abf21d52a95fec527b6dd5526cd121524ec62f520a8fe851d0c76951c22d1651b693c451a9d4c451a82c8651a3df3e5189ab99515ea6bd513de37051223d805112a27350ce8dce509342de500b25f7500091dd4fe65e384fb9bd0e4f747daf4f57658f
  | 5, 7 => 0x650e4fd264e1a7ac64da39f764d4832864bca869645698a06382c365633482eb63284a2a63279f416326d0ad630b6fa662d0341c623b1e2361bbddf96187a2e4614a12e6611390d260ca2ae56093ce11605b7384600821375f8d97e35f577c4b5f1c49f85f0a42c05ef2b8975ed63ab95ec40c6f5e74346e5e62c7ad5e33b63e5e160f935dc76fbb5d79e4bf5d770f735d75ba055d67ecb85cd8853e5ca4d2245c915ca55c46fa255b72d79c5b621da35b47e9fe5b42c1705b2bbfba5b288dcb5b1ee5765ad173855a8a3fc75a88e36e5a76da335a60807f5a3737515a295dfb5a0202de59f1861e59bafa3659a76da8598581535971e48f594a2cd6594133bd
  | 5, 8 => 0x71a294b170c0ace370b0ebd3708f6000708367e4704232766ff4f2c66fe8ecd76f7c487c6f0d19b76efe17196ee27ff96eb1bb716e7227696e44f96a6dfbd4186d771a716d1ea76c6d071b3f6c9f3c956c9de03c6c8bd7016c6a073f6c3757a86bc0f0e36bb1ad3e6b9923ae6b96c5696b71c7656b40683f6b01c7c76aec2ec06abd27386a6891156a3a7d626a1bd2576a050b2369ee931669e4825169ca4eac69938838697e0d49697359ea6971315568ce289c68be1fc56841b30f6803b27f67b7ea5667a42c80677079be675646196747c50d671b125366c6d5ff663b23ac65df449b65b738d065b00734657b57ff6561245a652dabd76528837765150158
  | 5, 9 => 0x7f100d7d7f057f407e5967d57e1a0f6e7e0ed9d07d8508f47d16502f7d0596207cf590897cea4d477c565c307bdb2b407bb272367b8856b87b5f453f7b36a4c27b2ef8b27b26855a7b1038477ad571217ad4e76d7aab95057a7b8ef27a66547f7a5674b579c6130779a2f9767985768c797442f7793a32817930f733791b168878d59a6778d4e6a1788593277878df9278739396786ee3fa7818f39c77f336ab77f1521877d3ce3d779444347765419e7719ac727718ce3e7710a1d076e513ce76b9559e767510b776424d0075f2dbf57524c54f749d433874450ec6743abcb47420890f73fd82957388f7ca7316c58972edac5b72544b867241fbf471dacd2d
  | 5, 10 => 0x8fcf2b098f75c3bd8f3519458f2600b98ece84858e6b58fe8e61eadf8e28f00a8d403c638d1a61358d16b31c8d0922c78c9849cc8c6cc9208bed4c728bbfe3808b6d812e8a9a8ff58a80cce189e8cb0b89e8591789877d3688ce526c882fc48286c5545886993ca9869199e8867f09048643757885b10d5e85975b88852bc2578529dbf584ec128484bf0bee840a6bc1839099c1838d1df7836a89588368d5b1831acc52830b024d8300f27982e0ccc1824f59b5823c07a58234329182050bed81df9c77819f1dbd818ef798815c6c61815898528110d8c080f0f24280c16c9c80681d98805d09a1804cd8838032a4de800495ff7fe98a727fd110d57fb6dd30
  | 5, 11 => 0x9f20f6599f05a6289ea554d09e95505a9e7a0ce89e4e7ee69d747cf69d6a815e9d2c73d59d16700e9cc5f79e9cb6c02a9c9c8c859c670d2c9c6012a29bfbf50f9b9db4099b2c01af9b0073ad9aa3e0839a6dd7459a2a00bd99b1201e9996ec79998e5d3e9960ebd2994438459929030198ae397798a09edd9897cc699831e62596b72ece96b0c4f2969eea319630e41696252ab49610e11295df010395d8df7e95a3a7e3957f8626956c00ba9548cb559529532694a860a0948f783a94545f2593f6c7dc939105fc9316f05392f3dd4692df6d3892c7526c92bafdec924743db920d6c8d91b815ef918e090b914ac5599140d817911a7265905fec5e8ffde360
  | 5, 12 => 0xa8c1f9a8a84f6733a835338ea7fa1338a7eaaae4a7c9ad8ba7c354a4a79dce6fa791423da73810dca6b0bdeca67f31a7a664fe02a6631d17a61bb243a5d60559a5bbd1b4a585cd0ca585a24ea58271a3a571be52a55e92fda53c47f8a516ee7ea514d512a4faa16da4bac5b7a49c77f1a421f4f5a41c9461a3f6b881a3f33d8ba3ef9251a3c4de4ba388d7c0a3787e31a35e4a8ca3466bcaa32c5993a32c3825a2e6d006a2e026cda2dcd3a3a2c29ffea265e779a24bb3d4a23a9d78a20b28e4a15f35eca1511202a136de5da1024582a09df413a0914dcea0476444a03056c6a002be219fb5aab99fa05b339f9576009f910bc79f76d8229f657dc59f52609c
  | 5, 13 => 0xb70576b1b6e097d8b6aa09d2b691febab6289ef7b59ceca4b5392225b5210038b4b2822eb4434df2b43c02efb3997bafb360cafbb3441679b3233afdb3172ff0b27be9eeb25f335fb244ffbab243046bb217baefb1f3ff59b1e686c5b1e0bd6db1dd06a2b1c689c8b1a6f068b1a60895b191064eb17a7a93b0ee4bb2b0edd6c1b0e96bdcb0d4180db044235caf8b617eaefdff69aee2823faeb7043cae576db2ae2c37a4adfb0500adf8c333adbb831dad7bb355ad440c65ad17661dacce96eaacc3b732aca3004eac88cca9ac5f1d50ac44e9abac32b90bac121e6eaba35a0cab6555c0ab484a69ab3b0e34aacee4d3aa20dbccaa0d13c0a9eaac66a95fab85
  | 5, 14 => 0xc04d951ac041420bc02275dbbffedbd9bf15f90fbefbc56abef8b847be92cbe8be741a1ebe5629d6bdeb4af5bdd11750bd8dac23bd805adfbd803060bd66273abd65fcbbbd2dd8e4bd1222d4bca92b0dbc6b7730bc35d89abc088aa0bbffa934bbf66b98bbe034ddbbdc37f3bbb02553bb95f1aebb952b3dbb74a853bb4e6013bb1e313bbb1ce9bdbb167ed7ba9caac2ba82771dba6dc42cba6d3ba4ba28db1eba1ef030ba186b45ba10bc37b9f68892b9df154ab9d85172b9a8a566b9a6e9f4b9a63f0bb9796cbdb975c3e2b9400808b8f55130b8d72198b8c5babab8bcedf3b82fc326b7e521c9b7caee24b7a9bdb9b7a38088b76fd27cb74a590bb73ab1dd
  | 5, 15 => 0xd0708f78cfb8d24bcf6c55f1cf40d854cf3d8770cf2069dfcf0432f1ced7dda0cebde1b9cea0b584ce93f2b4ce71d675ce1d876ecde5faa2cdb9bca8cdaa9335cd70a2c8ccc7767acca924d6cb557000cae88938cab95c7eca9f28d9ca8fa4d6c9dd57eac9853a74c954b290c910ade0c8bf06a0c8577943c7b68ddbc7b0cf5cc779602fc777d0a4c74e1ef3c709c64bc6f42f42c6c33077c639d33dc6076e4dc5499db4c53d5868c4f6a3e2c4efd1d8c4aba3c8c447bc4ec3f5ba3bc39eb9d5c36bb768c360cf82c35e8851c3438ebac32698d5c302d38fc2bf76e1c2a10049c2362168c1ff8a96c1eefccac1d4c925c1abbbe0c1a3c4ecc0e04336c05dc7a7
  | 5, 16 => 0xdeb3c423de591b07de304d7dddef400cddd7d913dda7561ddd2089b7dce3566edc98abf1dc5ea0eedbc015d8db25aaaedacb00a6da8e6b62da62c9ceda5ae199da477a46da248a6dd9e55506d9cb8aa9d98d02a0d980bab7d972cefbd94c2062d91c8ea3d8c8de3dd8c61f6dd8baa76fd84ed00bd81a326bd8148457d805be64d7fa50b2d798feaed7614910d735e76dd71675c4d68e73a2d6294643d575cc50d573f049d56da026d5588b88d54e8ff0d4cc7108d4c4819fd4bef529d44b1e36d403a8bed3da3bb0d3cdd285d3af7a3fd3882107d3758e58d3508e71d25ecc90d2563ed9d2326ee8d1a52524d15410ebd12c8092d1124cedd075a8dad0741eb6
  | 5, 17 => 0xe8a30b0be84db3e6e7ff1bdfe7badd2de7a0a988e7752d6ee7738a6de72358f9e7170286e67d2137e6515b2de641363de618a58ce6124d32e5fd1eb1e59b5ebbe572d52ee54e2911e545ef8ce4fc0d15e4f706aee4eb8296e4e9c5f7e483ee90e4198a1ee4103926e3e506afe3d546d1e3d16919e3a2ca21e3842358e3417d60e33fe655e2aefb3ae281809ae26d9853e25886d9e257dc0ce2257c80e1ee9244e1eaa95ae1e0dd30e128d050e1192fbfe112107ee0f25c46e0eac320e0c9c666e0b28ebae017d921e0136ac4dfd0bd4cdfceb976dfc562b3dfafee10dfab2f0edf9b4162df910fb9df6e1d11df696190df5f25cedf5eca97df071815decd69be
  | 5, 18 => 0xf6aef690f67fa9e0f66dce40f628008df62535f4f60fd7b7f5f5a412f57d7b3bf548cccdf53be049f5182cd3f50aff41f4e43a9bf4264efbf3fbe180f34749b6f326a743f2b137e2f2994b8df23e9c9bf22468f6f216ea51f1d20ff3f1aacd9ff112c9e5f0c028cef0a5f529f05f6472effcd11befecd5e1ef5d7d41ef221ceeee7dfc9dee663827ee5220adee39518cee2fa54bede2537eedb09d3aeda6f534ed61ea30ed1d89fbec69064fec061cbdec05b3a0ebff72a1eba97453eb9344a2eb5730a8eb4d806cead5f125ea621db9ea544c11ea298125ea0f8f88e9e8cd6be9977d0be97d1660e93c916fe9372c4be9349c6ae911e5e0e8f2ead3e8d8f94c
  | 5, 19 => 0xfff27a07ffcae78aff76a0dcff6f297cff5bdf36fecdef50fe1ab06efdec9130fd68251afd25db7ffd11593cfcfba05dfc7944ecfc5f1147fc15b452fbac675efb948203fb9374dcfb499938fb11e98cfb0f4d84fb0cc0c4fb076315fafb103afaf7b5e7fab820f0fa71dd55fa6025b1fa53d516fa4b6829fa3ffe96fa1c41b3f9ba17b0f98bec06f93c8b38f8a6c03af8969645f8474e5df835d995f82c89e7f79a80bff72b7683
  | 6, 0 => 0x719d3fa07083a5c06f4f0f9067aa3ab066ea6de05e4ac1705db9c1405c00f7b058d58cb056b8441055869790536c5c3052a136b051c921e04e42c7d04c421a604bbf4cb04a9ee01049f74ca0490ac2a046f621c0469dff1045ef2c30446e7ab044088fc0429b46c040f80c703fb4bae03f5825603d23f4403c71d9703c11eb9038c114b0372afad0321427903110b9702f39b3e02ee0b1602d38adc02cefd8702c293f302bc616302b4c9e20246cc45023ef8540211824901f891ed01f7fd8201ebfa6701e5f44701ce0a4801c994f501ba6d8401956e5501922b2c018699b00176ab71011056b800f8ff6a00dc438b009ec8e5008495400030d2df00141c50
  | 6, 1 => 0xf93b32e0f79fe830f797f890f73058b0f60a4d10efcb8350ee284900ece4eb90ea632f00e952c270e84ff120e4a8b000e027e0b0df801630de625890dd5e3160dc7bc530dbfd07f0d5e10590d5466d80d293bc60d248d6d0d1e5d9a0cda87120ccb26cc0c8ccfdc0c47b4d90c29030f0bf610530bcc30420bb99e230b6b61cb0b4295140a5e13fe0a3f8cee0a3a35b20a14032d09e8288809bd739109900225097ce5e00962b23b090ef8190903490408d31a2c08cb67c808748adf08384a230811f40a07ddc40f07cd543607c5a52807abed9a07ab71830796f425078d3a63078317c5075d8e57075a59680758e6f5073e02a9073b418c0730a62c07226e01
  | 6, 2 => 0x1a5e0dc719c12acf194d91c2192ed0c8192327d0191c9542190a58f118448dc7183f2d67183a9025183175cc1824f9c21809986a17f44e2717b9423b16eecb7616eb2a4b1696a5e5167c72401673ef91165585ca160c623415fb0a3115f3cbc215c096f515bdcfe51565b84d152cb9951517936a1508980c150307e414f4359e14beaf3c14a4c4931497127d148327fd14405d7b1403c47b13de89a113c0a561139b967e135d2ee51341d42312e6967e12a62bfe12a4bac912a3f50312739ed01247691e1222974c11fca53f116759c01153a2c610f1d9f410db81c610d7a64f10c6bec910c292c3109eab7a106642800fd06be30fc6f6630fc12d0b0fbf396f
  | 6, 3 => 0x24b058e8242d345e240f473323ea71c923e5580c23de2f3423c6cd722341457b231add8a2306d6c222b25769229ac82a228159f92275b3f722082c8c2206c73721e568b121ae85be2182bb76215430a321439958212a774921223d39210b0bca20af5c9b2092b5ff206c09722059e730200db0151fddea591fdcb9211f804df41f743d871f6c35a41f2c7b9a1e2da31e1e2a91cb1e286fb21e2578691df0a5e71dbbf0c41da1bd1f1d9062c21d8241421d01d7181ced526d1cd552d01cb70ccf1cb2f15d1cb1a2c91c8b7ecd1c6486281c4a52831c26db8e1c0f10bd1bf4dd181bd2705f1bcb32001bc2d9a21b9f9a8a1b9699041b87f9fe1b23f4e71a8987ad
  | 6, 4 => 0x2c8252af2c7743f12c264a372c238c7f2ba428fd2b5c3f0e2b0037c52ac522a32a983f5f2a8a024d2a6fcea82a4d94e22a4887162a2949402a1df22e2a1916b32a1403522a1389df29ff020229c783a228f4ed1728eaea4228e2155b28dd224628dca08c28c2eea128c26ce728923e7628916db328780ad1284bd6bb284bc0c928178a2a2815916328025d7a27e2fefc27d9735e279a3df7278a90822730c647272c670627123361269d1cb7268825122682e912267dc72e261b0e9525f3866f25ee39a125e9173325bc273a25baa75525b93abb259f0716258dbf2a257f86ff2571b4e22565535a255c8b7625528f132516320124eed28524dba2e924c88efc
  | 6, 5 => 0x33c73623336407223323789c330e4dfc32fe1b6f32c4596932b0bca532af622e32a998d6326ee3fe3251e7213222fe1631c5221731bcb7433190c3c33186520a317f2745314b31b43130fe0f311f5f2c3103416d30c663f930b8edaa30b4804b306542c9305b473130116bc2300d6fca300ba26a2ff16ec52fda65712fc947632fb61c7e2f95c6212f18bbbe2f0ff4d52f0cf0302ee013912ed8a2292ed4d8c02ec6f96f2ec2257b2ebe6e842ea298eb2e9fac112e8b63e42e8865462e648bbb2e5ec2632e448ebe2e311c4b2dc853b52d7a4ba42d6b83d12d60e5852d6017ff2d27f8b92d1e4a812d184fca2d0655272cf679262cf21a6e2ccf76852c972662
  | 6, 6 => 0x3e6352d03e29c0d63e25e0c33dc32dd33db1ba0c3d8c3a473d8291d43d7cca673d5c8bbc3d1266323cfceff83cad7aaa3c8677a73c2338303bdf5a403bd9b31c3b973c6f3b4cdd083af898583aa73b443aa3c6ac3a6bdd0f3a5add393a336f9d39e11e8239d8079f39b45b9239a72bb9396537eb38fba47c38d1ffdc38868f96384ab83b383190ad381706aa37cf828337ce378937a72a3737a0582d374c65fc36fd3f8036c6ced13657f3fc36029cd73601b0f935fa54da35f4f3f535e2efff35d71f2a35c3a9ab35b3f618355dd7c3355c5546354221a13528735e34d841ea34d4eecf34ca3b5b3464adce345c4235345678dd341bc405340c37ec33f61f2e
  | 6, 7 => 0x47d12aa447b1d04447ac06ec47ab04f5479e5ac54791d34747842720473b92dd4713af88470025db46de753746d497d946c295dd46b92040469707db467fe24d467990ec46753d42466b75ab4645af24461ad52045edf6e045e172d845b7e77b4538756a451f143f45026c2c44f0889744be95a44464b83a4440e88143de883b43da1ee543910b5e436c72034358089142c8d9154286f8034277d23b422a66cf4210332a420c8e5b418bb47f416e73b741255ccd40e9d58e40cbe54640610665404e347e4031d2353ff6164f3ff5ebd03fd6a0dd3fcbd3423f73862f3f4cd5743f3cf5873f3c73cd3f219b903f0dc3283ecccb883eb297e33e9987e83e6c2708
  | 6, 8 => 0x51d0c76951b693c4517b736e515a5ae55159c67a51295fcb510f05c3510aa6c85109a15c50db4b9650520e855024e414500091dd4ff6684f4fe65e384f577b814f57658f4f45e3c44f3d31ea4f0a3c464eed4b4d4ed6cc1a4ebda82e4ded9b404dd713ec4dc40d7e4dbdef234da762f84d7fd07b4d304ba04d2f26af4d2f17ee4d24126d4c991b384c81c5f84c5637f64bfca6b74bf6dd5f4be931384be4a1a54bbc28874bb8147b4ba88bc34b9682884b71b1c64b16cba04adac4704acab8c04aa5547e4a913f5c4a81fee04a2aab9449b3c09f49aa985d4994d53349841e57495766454927c4ed489ecaf1486d09e1482dc50a482a413c48249ca047f4e787
  | 6, 9 => 0x59daa691592f010d592b6588591131e358efbd2258dd5fc058cd2d3358c8f2a958c60c1d58902213588a3a1058769d4c58676d6258649411582254ed581759e557f54b3b5777055f575b5a7b574126d65738c26d572e21c057226b9356feecf056f8bd1d56ea332556ddd8f056953db95692bc1a56565079564ff720564d542c5645176856438df5563f6954562535af561b999b5619704556091729560165f655f00b9955e07d8655ca255855c649e1552c9ec955190205549fd07d5492894d548256c0547855a85468231b5463f8dd54386adb53f0475553c3ad7253a23c025394467c53565f1952e9da2652e8e6a952b428ee52ae7411522e8dbb51d3d41f
  | 6, 10 => 0x648e369a6476d770647402f564366dde642ac01e63e7c34c63e3993c6364e48963284a2a631501c16283f106623b1e23621f940b6212cff661fa80f061e2ae8161bc0a15616ac4b0612482d960dcb3c860b7cda6608e3e1c6070dcb16056a90c601ba6245fc233085f869b765f1b7c6d5ef32aa95eefee6b5ece64215e5c63d95e4444f25e35d1485e2a114d5e2515675e0bda2d5dfe2e065dfe06c15df771545df51d215dae20ab5d7f18815d763bfb5d7133a25d59ca5b5d56fffd5d203dc35cee8f9a5cbf78c15c8b04be5c02be105be846495bc49f855ba8b3355ba630ee5b991b255ad8c8525aafa2345aa854365a99d60d5a8e20915a8a3fc75a12fd78
  | 6, 11 => 0x6e5cedb36df9e6556df9bbd66de57bea6de4b9b46dc949496dbb2dbc6d80e2086d7604856d66ae636d263ee76d062dbc6cf22bba6ce9b0126cccc8086c9f3c956c8104156c7bd8066c7b6cdc6c2fe09c6c29b0c96c21b6ea6c0d387b6bf89b716b75fff96b70d9b56b42a0846b2551fe6b1636386af7d4b26af25c8e6ae22a016a6058746a509f886a3f452b6a30989d6a25118669b9ce096950ad0e692e3a6f691bd7f0690ee15568d90d0d683101936819da5568111a2b67f57a5467d8fdf367d2429067afbafc675f816767046a8266f7ca1166ebaf6266dd966c66d5817766af391a66641d3d660fde39660c3f4265b738d06540d69a653bc33964aa030f
  | 6, 12 => 0x79da57ca795c5a73793a32817886a0197885932778503a52784d2369783eeb3e780ea7c578015b4077f4742077f336ab77e7279b77e6f05c77ccbcb777b8e4fe778d56fc7744929376d0aff27651888a760da77475b8886c75a7913c7519313375117f5b74b4580b74a70f7c74a41833748a31ad747983dd746f45b17461500274519b5d743bb321743abcb47420890f7404909d73d106e373938c3d7367fe3b73477ff4733c27ce73397fa77335e43e725a2763721e3a54719ce422719707dd7143b1fb7108277770561bff704f0840704398d36ff958516f8b38c96f6b35966f6a38ad6f524f406f372aa86ef600eb6eeda5946eb5a9a06e8a1b9e6e7e90fd
  | 6, 13 => 0x817ab7b0811fdb76811e803b81117c418109c4aa80f28cbb80d2a22680caa66e809f186c809c91f8805645aa7fdc93b07fd4976f7fcd1dba7fc70bc17fc2600b7fbdfa657fba63ca7f99610a7f95ded67f8242127f8193347f7038d77f680e6d7f5605327f00f0017eef005c7eede0cc7ee6bc5c7e5bb52f7e41818a7e23ee737e0a91b67e0461e37ded2cdc7dea2e3e7ddf03b47d87a4fc7d8508f47d7d41ef7d579d527d11aa5c7cfc66f87cc6a5ce7cac72297c9afdaa7c7c21697c597e387c4c31b37c4215b07c36f0b57c355e2e7c33dd857c19a9e07c0675237b26855a7aee09db7ab24d3d7a9c5efd7a79f4eb79f48b6f79ebcb4579e8b27b79db82a5
  | 6, 14 => 0x89d80328899ceb2b895a997389535bcc894dec8d892f8c13889b986c888e55748883a0eb8843c1e187ed0e1687e8588e87ce24e987847fcc877ac5768739dd16871fb8ea8708f32f86fc4d1886db7be786a7f616869199e886748fcd8600ed058544b8f78516146c8503161a84e4b9e1849bee0f8495f13e846ff4d184507ccc842c0453842609f783f8eb6e83e69d4c83deb7c983cd188583bb0f4a83ad9cfd83a3e19d836e00e4834bc6748328a41b8314845582ff2f4d82f5e3bb82d6f45782c85e2082b6a4b182acd6a7827baf06826b6df982556829822dddfb8229b95a82137956820f85b581f4476381f4248181f17b8d81d3b81481c6e48781c5ed8b
  | 6, 15 => 0x938906d49326790f931c13af92fa8c9092c7ed4c92c6e9dc92adb9a79293b0c69259700c9246275392429e089230f6c491d583bf91ca21e691c167c291a4f450917d255f9130b64c912c1a309122667690d03caf90b0b41c9085261a9070db0e9025f7a98fcf40fb8f9a05c28f6486ec8f2725d88f1cbef18f19c98e8ecc6dd48e7062e78e6e7b068e612e818e46c39d8e100f488dfb50e08df5dba38de521128de1263d8de11d3b8dc6f2988d7e17158d324eec8d181b478cd92be78cb01c8e8c39a14e8c332f018c0f43a28c05bd958bdb21368bcf563f8bc0ed918bbd515a8ba119c98b9fcdad8adc6c1a8aae05938aa548f08a9a8ff58a8e30f28a4079fa
  | 6, 16 => 0x9b98809d9b89f8e79b55c7a89b44f40b9b2825a99b250e7e9b0a54bb9aefce899aa30c9b9a8c1ba89a86c48b9a58beaf9a3ee2869a2fca159a212a5e99f59c5c99d475a399ba41fe9979d2269935f85d9931d90f98dc7bc098bfcea698898c9b9882ea0e984f21ee9825b70897ec6c1497e7985d979aac6a9745630396fbfc7396d4a0ae96abab5c968f64de9685af1d963c66f196346ab0961b3b84961ae8a3960b5ad9960395d295fb9a1a95f94a5a95f560c895e2155395d00c1895a71ac19595c064957b8cbf956c00ba9560c34294eb21ea94d890de94d0ee4594bb887094b3092094643524940885de93fb6a3193bb08d693b0425593a8602a93a195a1
  | 6, 17 => 0xa41d4f22a4031b7da3e41fb8a3dcaa03a397f8a9a392222da357d679a33da2d4a3062f1aa30065c2a2ea9ca4a2daa118a2d4d7c0a2b82811a2997d23a27cd09ca253a5c9a23af477a22757b3a21828dda2103d09a1f60964a1f06101a1d03d5aa1b38003a1a4d362a1892c92a16ac44fa151b45ba11b9356a0efa772a0e88304a08b28c3a0489e61a031ac34a03056c6a028835aa00937389ffd8ab59fcaea4a9fb9a56a9f7716079f5d15779f58c82f9f3e948a9ef2cc619e482bcf9e31fe6a9e1cfa8f9dfdb56e9dcd526a9dc00ee89db31ec59d7ec5a59d5337a39cf1d4129ccb9ce09cca4eb19c7e287c9c2ce5379c2345a09bd98b619bb89c909bb2b442
  | 6, 18 => 0xad0c653cad087de7ad02d6c3acffbdbdace8a31eacd804f3acd132e9acb72d1eacaef924ac7656afac4e24f9ac291d5fabe89f2fab7e81dfab4af52bab2bf864ab283e01ab1cd5a9aafae2d4aa8134f0aa445c05aa20f1beaa0d13c0a9f3e7d9a9d91602a9c24977a9657b02a93f29f6a927c08da901ab3ba8d3ce67a8d2894da88d2e80a8865c76a872fadba82b803ca811fb75a7ec2042a7de46eca7d86644a7b7b271a7aabd32a75e4485a753a14ba710d560a6bd2373a69a8b65a697d5a8a65db6a1a65b137ca5f98592a5f706b1a5d61b4ba5bbe7a6a5a1cebaa588dc10a57b393da5274d25a514d512a4b0d69aa488c34ba46fe289a45b2421a440f97e
  | 6, 19 => 0xb65be748b65ae833b62b8fd3b6181962b5b89b70b59c31dab583895db56cd347b5597706b5591571b53dabd2b49569eeb4923894b43c02efb42d25abb3f0be14b3cd4378b39edd8db3835d26b364f025b360cafbb352387ab34dee3bb3456234b32ea91ab3242d1cb31c87aeb2e889e7b2dd6c68b2cb6435b2c338c3b2815ddab280734bb214e279b2128783b20b8191b1d02e97b1b601d2b187784db16fa7a7b1347853b11e842eb0e96bdcb0dbb99eb0dac45db0cc2e26b0a01c0db09e40a0b09cb72db0261a32aff00714af87fcdfaefefbd7aefed45baec879c3aeb55deeadfb0500adbe503aad76e28cad67c1d6ad593a4cad2832f5ad1d5fc0ad174729
  | 6, 20 => 0xbfb12a3dbf9c4780bf8fb61ebf5ac6b4bf51e56abf50a44fbf40930fbf23361abef810dabeed01c1bed964fdbe91de38be77aa93be7595d4be665036be5107c9be329ee7be2624c9be05da07bdfe1b23bdbfbcf3bd9dd5c8bd5cc3abbd3b319cbd0959f0bcd03ddabcb53994bca92b0dbc9807b8bc8e7e03bc78e1afbc35ee8cbc2927cdbb070ef7bafc4b06baecdb52bad3905dba6390bfba50e894ba305635b9e77690b9853ea7b975d9d4b9428d41b9406d7fb8f55130b8e8aaebb8b6b0b8b89e5ffbb870104ab84d02c6b82e0b3cb8214ecdb816f6d0b813d797b8027d3ab7ef6653b7a37c07b7624c2fb72842dbb7261a46b70cdde6b6c94e04b6a7278b
  | 6, 21 => 0xc8a9b2dcc84ec59fc83077e3c81b3d70c7af0354c788bfcbc776e2f4c773e526c7555c86c74b54f2c7342820c6dd3ed3c6c419fcc6b58819c66661b3c655c270c63a4ff2c612e03ac60e7f08c6076e4dc59b6982c588b72ec550e95cc544e93cc51b144fc50e6bb0c4c58ac1c499fcbfc47036c6c45edc69c45a3905c444a8c4c420e1c5c3d4d2d2c3a4deb1c362aa04c357ecd2c3290eb3c30edb0ec2f55535c2c9c733c2bf32c0c2b0e3c1c28a2df8c26a4363c24c28e7c233ca6fc2209ae5c21996cac1ef797fc1d545dac1d4a358c1b26b86c1ad7842c180d194c13de0bbc124c026c12401c0c0f518b5c0a2954cc02275dbc0109901bff2d5e4bfd688c9
  | 6, 22 => 0xd22f2aa9d220f27ed20e9f9fd206bed9d1ec1174d1cd20ffd166e238d14d93a3d12c9684d11262dfd0ea6b57d0bfeb3ed06324d8d04ccf5cd00d5001cf94846bcf3d8770cf0ace5fcefbc978cee40b0acec9d765cec6a6bacebbab15ce954822ce8dde7dcddc5315cd9e7363cd80acdfcd02bd30cce8898bccc78c6cccc51296cc715bb3cc372836cc35ce70cc297c0fcc1bfc3acc0e50c6cbe5aa91cbdc43b6cbd81b37cbc1b967cb901f25cb7efe93cb5fefc1cb45bc1ccb148661cb012f7dcae44c50cabcec30ca9f3638ca6bc8b7ca31faebca141635ca0b0550c9dd57eac97375c8c95997aec95430a7c93d3fa9c939dac0c9342cacc9089eaac8d540de
  | 6, 23 => 0xd98d02a0d989214ad988e1f4d972cefbd94aa799d8ea0dc3d8de21a1d8b524c4d8b3c86bd8afb585d8ae0192d8a1bf30d8939db0d88fcaf0d84f4cc0d818a8f8d7daf9e6d7d9d4add79db3fcd79d4208d79d2005d796471ad731419ad72b9a76d7206d2bd71166d1d7063986d6f233fad6b6569cd6874e3bd66bc8f1d63baff3d63588d8d5f1b1f2d5e14284d5ba99f5d5aadc43d5a7f562d58c727cd4f1b179d4be74cbd488a8d1d464df12d4498f8fd44682d9d444f47dd4199aaed40b6283d3f85e69d3f447e4d3cdd285d3b39ee0d35d9e00d348b7b2d32ee17dd2dec4e6d2b5907fd2a8bc3ed2a75d87d2a0fb75d28d29e2d28a6d13d2764d4dd26cbaa7
  | 6, 24 => 0xe3e08020e3da13a5e3d44b0fe3be3b3be3629071e35890d4e3419352e33fe655e2bcef96e2a5791be25d4991e2094816e1d1137ee1bfc302e19ab79ce193064ee16f3585e164cdb0e1649b01e0bdc49fe090e36de076afc8e06fe6dde0545386e016c93be0012ed3dfe6ef12df6cfee0df1a8d94deffae4adef5c108de8fe0ffde717738de6bade0de66f858de5e01b9de421236de2b20fdddd7d913ddb87ce0ddb2cc51dda7d2cfdd6dad8ddd472ef5dd0dfdfcdcd63befdc9f196bdc509096dbe219bbdbc358c1db9a4eeedb9230abdb887296db6b439edb5cbef0db2301e6db095d11daf23964daea3dacdacf4a26dabeafaada5ae199d9c0745fd993241f
  | 6, 25 => 0xebc0cb4aebb9ff30ebabc705eba3f5dfeb98503deb8c2726eb850e98eb82eb5beb71f381eb6e3707eb6ca39feb69c1b4eb540362eb4f8e0feb1f6a4feadbe24aeacb58ffeab08377ea964fd2ea90724cea7f558aea6e4ecaea623ca5ea2da5c6e9e6352ee9d9f28ee975e829e925970ce90730c8e900daf5e8e0eaa0e8b55c9ee880c5bfe86760c5e8395527e823941ae7f9d399e7f1136fe79e3ee7e734e8ede72f800ce703f20ae6f92136e6e02536e6ddebf2e64cb55ae59e32b0e59b5ebbe5986958e58abd31e5812b16e572aa0ae56d23d1e543de4be537b481e4f5824ce479f0aae479ac47e465ade3e45be532e41f254ee40a2998e3ee7eb4e3ee61cd
  | 6, 26 => 0xf326a743f30d8ff6f2cbd76ff26aef20f25160e2f231540cf20c0352f20acc41f1fb461bf1c3e60ff1aba172f1a5d0b0f1a47b42f164fa41f141aa86f12d6722f113337df1130d67f1107970f10f4f7cf0f44c6df0950fbef08310eef07e8623f0718f88f05a8a6ef0558296f01ad06af0009cc5efecd5e1efb90d7aefb49827ef8b011fef214c6deefb59eaeec746bdee1b48b2edfc4d35edd5ed5aedc12cdfedc0be9ceda3dad9ed8b6db7ed80406ced554424ed45f4b8ed2bc113ed1a66b6ed1a23ceece08e9decce13b1ecb5009beca20b46ec60fd59ec5c8e22ec5a3dc1ec4a394bec425a7dec2ef5d9ec2c17a9ec26b915ec0cc5e1ec0367d7ebcb9cdd
  | 6, 27 => 0xfdb77105fd985471fd717b65fd4754b9fd3bc33dfd218f98fc99c90ffc991828fc6bed2dfc5e6debfbfb31fcfbe1d87efbc0e648fbafedf1fba6b2a3fafc5b89fae04ad7facc4f0efac8e29cfac60ed2fa8ad56cfa81412dfa62bf82fa4e51f5fa488bddfa481a98fa140641f9f9d29cf9f7487af9aae456f955b0d1f93b1d44f8b3c900f88edcd3f83c91cdf81d4cacf77ee9b5f773c46df75bdc30f74f6123f7492addf6fcf951f6f0b6aef6d1e09bf6baf216f6b086e5f6b07824f5feb33af5c7a7f0f5aefc29f5783d95f4e79377f4e43a9bf4b734dcf476a071f465a6ddf43f7dedf43c1d24f416b040f3b5a580f397ec04f377e17bf3375a94f3341342
  | 6, 28 => 0xfff9e8abfff5b289ffdb7ee4ff9dbde6ff9baf93ff9b6fb6ff5af186ff2f6384ff0f69cffead95f5fea8c4cbfea334a3fe8e9126fe8900fefe73e239fe609d53fe54db47fe1d0b97fdf90c4dfdf0402efdd74ff1
  | 7, 0 => 0x20430dda1fe4139a1f19360c1e286fb21cd880781c4a31131c3177671bd8c2d119d0e52b19b1e6cb19986204198658c9186f05ca183709d6180b7bd41760dd5a16d8e31016ad550e1617511115704800153da8bc1505006114a6b234146a710a141b4aa413d1ffbe13c367f913c0a56113a671bc11d6054511927a61110cd5c31085cab810710c501065ccb21056e1ad0fa80a5c0e7be9980e50dca60b0410e40a5e13fe09fa3b3c08922b2d079c5f810778d18a06f55670066ea6de04e4426f04c1c6d7049f74ca02f294c302524f20024a52df02118249020b9a4601f7fd8201e5f4470176ab710138461700f0143800d1709f00804d26007a1d5300340466
  | 7, 1 => 0x47bdbdb2479e5ac5477f15a4470025db46d497d9459eca2344b1e24244a985df446534ef43b39c2b439cd63642e8a93f4241a02e41d08224416dcc4a410799a840c6c339400fa5843f689c733f5ab9a13d7cca673d22f5d73c7becc63c701abe3aa3c6ac39f23b4437fe1d8c37e28eb7355327d833531ba132aa6b3d31c0a473300f6a4c2f7892332f0d06222e5c7c902dcbb22c2d73b74a2c3804e72c2660292b4844bd2b02e9f02afc17e62aa13bac2a54025c2a4c06a42a2078a22a0579872932dee32911a7e1286f4102284bd6bb269ef6b426930a922659db2825cd91e924b9db402485f879236d2b7b23415b6d21ce839f2182bb76216887d120fda0a3
  | 7, 2 => 0x6ed249926ebff4bb6e9c74856e2182756e01e2966de3f2776ddf7d246dc599e96d263ee76cf22bba6ce40a3a6beba3996b70d9b56b56a6106b454bb368111a2b66643a2465e65ebd65b74ec263e4f0f5635fadec63069edd62b8a4db602887c15ea08a5d5e74fc5b5d7bdf545c49ea615c02be105ad9765e59a155e65996289b5970e6a6584fd6aa582448a857f475df56da9a8256baafed568436f956811df3566a035456438df5551d2ee9551d18f7550dcfe654e58f1d5496adee53a251f453206d3252830b715245951b52442b2e51b0349f5159c67a4f7878a04f577b814f3d47dc4dd5ab314c28cb2a4b2664564a4e011949ec9e6449a9e390483fbe5d
  | 7, 3 => 0x91e8c0fb917273a590cdd5ea904b9e868f1cbef18f028b4c8e9ebe7f8dfb50e08d8b89ce8bf2a1508b4123388a3b609889982971895fdb3b87e8588e87d74cd187ac81338739dd16873043c086b568b9869f6fdc8672ae14863cd907856379f18555411e8544b8f784c6a3698399aa59838c081b831484558289d7c0826b6df982112b2681d0acf6811e803b8118f01380b3046080acfaac8092c7077fbd10297fb17ead7f3410367e36a1b87dc654b37cd87af27c89c1b17aa7035f79ebcb4579d197a0783eeb3e7824b79977cdffa475a9ceb27594339674e14ff774c71c5273a322927342a81b72908bda727d77ed7171fa217036e84f6fbbb0286f8fdf3e
  | 7, 4 => 0xbca28e85bc67f6b4bac38cb1ba931e1dba81b0f9ba43f2f9b9c2216cb7ee5f6eb7d210b6b757434cb3c0ed24b2872732b2815ddab19cac3db14e5d99b12f08fdb118545bb0da472bb0d47dd3b017b92faff00714afec2b2dafd47cfcaf70b01eaf45221caecf7acfad08d041acffbdbdace6fe9cab52ddb6ab525bfcab07f9e6a9a22276a912d827a890ca05a82ef62ba7f5426fa6bd2373a6a2efcea57c9232a542467ea52812d9a3f876e6a3e41fb8a3c9ec13a2103d09a1388df3a0dd3c66a031ac349eda41989e84cc2d9e3895129ab4e8d79a0bd27b990c6155970ccded9661eed3963660d19519b07394777ece944bf0cc93bb1ec89367956492096e9e
  | 7, 5 => 0xeaa6bd03ea8085d1ea6b35c4e96d8581e91abde0e847c2ffe7e4b306e7d6134fe7aa854de703f20ae5da9ff9e55b1352e2e69821e2a34922e0ba0062e096023fdfe6ef12df4f67d6de659d0dde3a0f0bdd1e0fa6dba120f8dacab1a6daa6184bd9d115ebd8b524c4d891550bd85638f6d7a7b4ebd70f8264d70844bdd6f81230d44682d9d40b6283d3f12eded3806238d2764d4dd1cd36f1d1cd20ffcfe2c6eccb6151a6ca278bb4ca21c25cca141635c978fa51c94d6c4fc8f59dbdc8b8b8ddc87aabadc7af0354c53e9485c5095a34c4a0223fc24c3ed9c220b0d7c1bbf05bc1975700c14286f8bf95a6f1be98f3a0be4f6e8cbdae4142bd1cf6b4bd073831
  | 7, 6 => 0xff3c613efee96144fea998f5fea4568cfe51a01efc6a46dffc6186b5fbafedf1fadd1be6fab4a6aefa86fca3fa846335fa7716b0fa5cabccf8c743faf6b07824f64c3086f56c9b62f4129f92f3a1be04f3763002f2afbcc5f208b3b4f0bb180bf08f8a09eff69d78ede69525ece08e9decb5009bebabc705eb919360eb83014deb33ae96eb20c6baeb082094eadbf83c
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d16e21827567d0cec256811df339ccfebc2932dee327b801ee2659db28236d2b7b2352f7d611927a610322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff008800888f008f008f008fff000000ff0077f000a000f000a088008800880088ff00a000ff00a0f000f000f000f08800df00880088
  | 0, 1 => 0xff00ff00f800a8ff00ff00000000f800a800f800a8800080008000800f005f000f005fff000000ff00008f00df0088008800005f0000005f
  | 0, 2 => 0x770077ff00f000ff00f000000000ff00ffcc00cc00cc00cc5a005a005a005a0f000f000f000fff00ff00a000a00000ff000000ff
  | 0, 3 => 0xff00ff00ff00a0ff00f000ff00a077007700770077ff00ff00800080ff00ff00ff0000aa00aa00aa00aa3c003c003c003cf000c000f000c0
  | 0, 4 => 0xf001f000f001fff00ff00a800a8cd00cd00cd00cdc300c300c300c3ab00ab00ab00abf000f000f000e098009800980098a500a500a500a5
  | 0, 5 => 0xa800a800a800a8ff00ff00f000a000005f00000000f0008000f00080000000005f005fff00ff00fc00a8ff005500ff00558800dd008800dd
  | 0, 6 => 0x770077002200220000000000005ff800f800f800f887008700870087ff008000ff0080ff00c000ff00c0f000f000f000a0ff00e000ff00e0
  | 0, 7 => 0xff000000ff00558800880099009955005500550055ff005000ff0050ff00ff00f000f0f000f000a000a0ff00ff00ff0088000000000000ff
  | 0, 8 => 0x88008800dd00dd77007700000000000000000f005fff00aa00ff00aa00000f0000000ff000e000f000e00f005f00000000ff00ff00ff00f0
  | 0, 9 => 0x77006600770066ff00ff00ff00a8ff000000fa0000770077006600660f000f000f005fff00ff00aa00a00f000f005f005fff00ff00550055
  | 0, 10 => 0xff00ff00c00080ff00f000aa00a088008800aa00aa0000000057005788008800df00dff800a000f800a0990099009900990000000055005f
  | 0, 11 => 0xff00ff00f800f8c800c800c800c800000f0000005fff000000ff005f66006600660066ff000000ff002288009900880099000000000f000f
  | 0, 12 => 0xff00ff00ee00eecf00cf00cf00cf0c000c000c000cff00ff00aa0088ee00ee00ee00ee33003300330033a000a000a000a007000700070007
  | 0, 13 => 0xff00ff00ff0080ff00ff00aa00aafa00fa00fa00fa5000500050005037003700370037d000d000d000d0ff00ea00ff00ea8c008c008c008c
  | 0, 14 => 0xaf00af00af00afff00ee00ff00ee00000000000077fc00fc00a800a8f000f000800080ff000000fc0000bb00bb00bb00bb22002200220022
  | 0, 15 => 0xef00ef00ef00efff00ff00cc0088cc008800cc008833003300330022ff00ff00fa00fa05000500050005ff00ff00220022f500f500f500f5
  | 1, 0 => 0xc000c000c000c003000300030003ff000000f8000023002300230023d800d800d800d8ff00ff00ea00eaaa00a000aa00a000005500000055
  | 1, 1 => 0xcc00dd00cc00ddff00ff00cc00ccff002200ff0022cc00cc00dd00dd33003300220022cc00cc00880088aa00a800aa00a833003300770077
  | 1, 2 => 0x330033003200320a000a000a000aaa008800aa0088ff00ff00ff00aa00000000000055300030003000300f000f000f000a00001100000011
  | 1, 3 => 0xf000f500f000f5330022003300225500540055005432003200320032dd00dd00dd00ddff000000ff0003fc00fc00fc00fc3f003f003f003f
  | 1, 4 => 0x54005400540054cc00c800cc00c8ff00f000ff0080dc00dc00dc00dcff00af00ff00afcc00cc00cc008800000000550055ff00ff00ec00ec
  | 1, 5 => 0x8d008d008d008dff00ff00080008cc00cc00cc00c8ff007700ff00000f000a000f000ae000e000e000e055005500500050aa00aa00880088
  | 1, 6 => 0xff008800ff0088fc00fc00ec00ecfa00fa00aa00aadd008800dd0088330077003300775f005f00000000fa00ea00fa00eaf800f800a800a8
  | 1, 7 => 0xaa00aa00a000a0cc00dc00cc00dc77002200770022fc00a800fc00a8cc00cc008c008c5f0000005f00000f000c000f000cff00ff00f00080
  | 1, 8 => 0xff00ff00ff00ccc0008000c00080ff000000ff0005ff003000ff0030000000007f007fff00ec00ff00ec00000000330033ff00ff00500050
  | 1, 9 => 0xaa00ab00aa00abfa00c800fa00c8cc00cc00c800c80f000e000f000ecc00cc00dc00dc00005000000050f000f100f000f100000000110011
  | 1, 10 => 0xfc00ec00fc00eccc00cc00cc00ddaa00aa00ab00abaa00aa00af00af11001100110011ff00ff00af00aff0005000f00050ff00a800ff00a8
  | 1, 11 => 0xf000f000f000f5dd00dd00880088cc008c00cc008c000000002200225500440055004444004400440044f300f300f300f3aa00aa00aa00a0
  | 1, 12 => 0xf400f400f400f4f000f000f000c0f000f000e000e0dd00dc00dd00dcff00ff00ff00eeaa00aa00a800a85f005f005f005fff00cc00ff00cc
  | 1, 13 => 0x3f0000003f00007f0000007f000000005500770000ff000000fcdd00dd00dc00dcea00ea00ea00eaff000000ff000fff00fa00ff00fa
  | 1, 14 => 0xff00f000ff00c0cc00cd00cc00cd08000800080008ec00ec00ec00ecff00ff00000055ba00ba00ba00baaa00af00aa00af00000000330077
  | 1, 15 => 0x730073007300730000000050005033003200330032f000f00050005072007200720072ff00ff00ff0055fa00fa00ea00ea77007700770000
  | 2, 0 => 0xf200f200f200f20000ff000000fa1000100010001057005700570057ff00ff00fc00fcff00ff00c000c05500550044004455005000550050
  | 2, 1 => 0xff00fc00ff00fccc00c000cc00c0aa00aa00aa00a80f000f000a000acc00cc00cd00cd0000770000000055005500540054ae00ae00ae00ae
  | 2, 2 => 0xff000000ff003333003300330077ff00aa00f000a0700070007000700f000f000c000cff00ff00e000e0ff00f000cc00c0aa00aa00aa0088
  | 2, 3 => 0x7700000077ff00cc00ff00c0ff00ff000c000cff00ff00c800c8ff00cc00f000c0fe00fe00fe00feff00ff00330033ff00aa00ff00a0
  | 2, 4 => 0xff00ff00ff00faff00c800ff00c8ff00ff000f000fff00ff00ff00fc33003300300030fc00fc00f800f8ff003300ff003300003300000033
  | 2, 5 => 0xaa00aa00bb00bbaa00bb00aa00bbff000c00ff000cf000f300f000f3b000b000b000b0ff000f00ff000f00000000050005ff00ff00f000c0
  | 2, 6 => 0xff00ff0000000fff00ff00ff00c0000000003f003fff004400ff0044ff00ff00300030cc00cc00c000c00e000e000e000eff00cc00ff0088
  | 2, 7 => 0xff00cf00ff00cf00000000030003fa00fa00f800f8ff000a00ff000afa00f800fa00f8f0003000f0003000000500000005ff00ff000a000a
  | 2, 8 => 0xf00003000000030ff00ff00440044ff00cc00aa0088ff00f800ff00f800000000300030f000f000c000c0ff00ff00ff000f
  | 2, 9 => 0xff00ff00cf00cfff00ff00fe00fe33003000330030ff00ff00030003ff00fe00ff00feff00ff00ff0033ff000300ff0003ff00ff00050005
  | 2, 10 => 0xaa000a00aa000af000f000f300f3cc00cc00cc00c000000000000033cc00cc000c000cf000f000300030fc00f800fc00f88a008a008a008a
  | 2, 11 => 0xcc000c00cc000ccc00cc00cf00cfff00ff0000003301000100010001ff00aa00cc0088cc00cf00cc00cff000f000f500f5ff000500ff0005
  | 2, 12 => 0xf003f000f003ffa00fa00c800c80f000f003f003faa00aa000a000a00000300000003ce00ce00ce00ceff00ff00cc00c0ff00aa00ff0088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x140905982808093008001060701018c0a0401980802003
  | 4, 0, 0 => 0x70280221407050401040f87802034070283a0b40e028080340d82834194088283003403828060b4010040617407058060b405050261540705026104088280612408804061040782808034070281a0c4
  | 4, 0, 1 => 0x80c102d40882858034050043a2b41502802034070a402284070280627413028061241300406104070284a20407828020340d828281340702848234010100615407028440340f828020340505040154
  | 4, 0, 2 => 0x100406154070283434417028060b407008061240d85862034070cc08034070c8080340f828620340d8c00203403828080c4070043a08407028482f40d82828204088040608403804060841702806124
  | 4, 0, 3 => 0x7008580340f828021d401004062b407028400341d878740340f858020341c82862034088283a124088043a10407008060b401004063840700830034038280237405004063640d828621d4070d406084
  | 4, 0, 4 => 0x10d406154070786203407028840340500c16154010043a1540501006414070083a1240880806124038080612420028620340d8fc020340f80808034070780203407028023e407028483d40d8f002034
  | 4, 0, 5 => 0x5010064640d8086a0340080c1015405010064541d828741d4220140203405090341540700c240840d808021d4070903410407028081d4070581a0340500c242b40080c202b407010064340f80802034
  | 4, 0, 6 => 0x500406454038288403425028061240d804060841d82806494070786a03401004063640d828481a407078021d41d878020340880c2410408878020340f808620341c8080203403878020342402802474
  | 4, 0, 7 => 0x270280203405010061741d828620340f808021d4088286203407058081d4070081a034038286203407134740340705862034038580803407028024c407028841d40d828064b40f828061240702828204
  | 4, 0, 8 => 0x70088403417058080340f8040608405004a215407028a212407004a21040100c24154050103a46405004065040d8284403417028020340f8086a034070080c03407028024f407028621d403828081d4
  | 4, 0, 9 => 0x7008081d40d828025142b828080341d8e80610408808080340d958020340700862034038080803405004aa1740500406544088282820405004a60340d8080612417028081d407008a40341702862034
  | 4, 0, 10 => 0x7028bc2041700808034070100608407028060b401004062d417028021d407004065d42e0280203405004b615407028b612407004b6104070780612417058020342d004061740702802594050e806584
  | 4, 0, 11 => 0x3828c20640700406084070683210407028481a403828024742700802034050103a154070080660405004062b40b010061542f828740340f8080612407008282040d828025b40d878020340510806154
  | 4, 0, 12 => 0x7028064b407028406240500c164140d8786203405068321541700802034
  | 5, 0, 0 => 0x88043403082838141a3584941c010d1ac20a0e05004d4035071a4140101a838880a340494001b050c406867038280203503828340309283814661e9954760a1d068c4a070518c0612532028281a09281c026301841414141e84870a2e0500408035
  | 5, 0, 1 => 0x702802141028b82c040a06941c0a008686ea6707028021d507028341d092838021a0e84141c0a3187424a0e0098c3a105051b4286115a800220a01849000110080c2081f0085034085070284a3d09282802140d05d4220a0d00c24a0e05004bc6c5
  | 5, 0, 2 => 0x70047403082838146d1d00d4360a2f06824a2e050c4281a50702884141ea838e4140d0494360a009c4e0a0a00850062b53701c14010ea858021a018e14de0a0086806a0e050bc06125070045e0308283804420a0694dc0a0080c2ea0a00868d6155
  | 5, 0, 3 => 0x2828021a01a83814780a1dd4220e0100406a0a0080c7a175039d8140101a8ecdc0a00875414010d00ceaa0e051d00203503858880101a828021a0e85541401318742aa0e01004080352f828e61a01a81c1c020080d41c0a1d00c24a0e2200802035
  | 5, 0, 4 => 0x702802831ea8382c4400875436020a06824a820702802035071b42861042838021440a0141c0a009fc06a7e051f43412507078021a31283814141206941c0a00868f8a3b0700802035050045e030aa9ec1c0a1d00d41c0a0a080f4a7907028021d5
  | 5, 0, 5 => 0x700862140d28043403230414004a050040680722028021d507004280304287c04010a0f54880a0080c2ea1b0521c3486505004281a2a281d0a010d00d41c0a0086908a0e19850341250705808141ea838ec0a0087541c0a008a006a0a008683a385
  | 5, 0, 6 => 0x47005141a08287c14010d00d41c0a4606824a0e46828021d507005181a08286c14010d22d466010a0682aa5705010281a51d8e8281a0828389a0145069422020205034a0e05051121250d828021a44283814310a0f5436560085034a0a0d00c8c125
  | 5, 0, 7 => 0x4a238140101a86c021a0190d464010a06870a0a1d050345850d828020349a81c14010d249414010a2242aa0e05204061250007c140101a0283462090e14360a0a06922a0e0b1106a03507028020348286c2c013180d51c0a4506824a0e050051e1a5
  | 5, 0, 8 => 0xd82802630ea838040a018494361600a6c34a0a00a04061550726802140d283814180a22541c990d26020a0e0500ce0125070040670082844da14308414360a1885006a6e07028024750d828021a35a83814010d25d41c0a0a1dd2ca0e0510828955
  | 5, 0, 9 => 0x7028c2030928383c140d049414990d2602aa4e05004282f50500406700aa8381401018ad45c160085034a1b050045e03507028022f49283814420d18941c0a008f538a4405010061550882828030928440214018414360a008683aa0e0b0b034035
  | 5, 0, 10 => 0x7004281a2ea83834680904141c0a4fa3c34a5c05004281a50d829441a092838140123a8541c0a009c516aa007028020350702932240d2838149f0d1894880a008748ca0205004061550d828023a01a838ac0a0080d41c0a008f53ca0e05004289d5
  | 5, 0, 11 => 0x5068d0120aa8280261018e141c0a18868c4a1b0b0047a6250702802a41ea83814183080d41c0a18a8834a0200850342d50d8cc02140d287c04010d1895281b0500c24a07050043406507028281a0928382c040d1894220a0a184f4a0e5182806125
  | 5, 0, 12 => 0x519834650aa8381401539894000e0100c2481b0b1b42861507028063d09283802031e8414dc0e2680406a1f051b4286150700834030929282c0a0080d4360a00a3034a0e050114c1a51c828026301a81d4a010a06941c660d19420a940702862035
  | 5, 0, 13 => 0xd8280203382838141430aad41c0a0089434a0e052a80612507005540308283814040a1c541401018f42aa0e0500406a950100434030aa838f0143604141c040a06810a0a0085150a150f828021401a83814140d02d51c6e0500c24a8e3700406105
  | 5, 0, 14 => 0x3828341d0928b814040a0f540e010d07420a00070280251456028021a01a82834030905d4021a018402ea0e0500c24a151700808140d283802030828541c0a0200c24a0e051b40803507029363d092838029b1e841400020080c2a81b0526434985
  | 5, 0, 15 => 0x7029620101a828020401855414014d8f42aa0e052c0020350d87802140d282802aa0185541401018f470a0e05050c260507028021a57a82884140d05555c0a0d00c24a1107028061250d82802ad0d284414350080d4220e0080c20a0a3c050d8155
  | 5, 1, 0 => 0xd8283468092828029b1e8e141c0a0200c3aa0705004287750d858283d0928456e0a0080d414013080c56a0e052d802035038296a0101a83814015a06943e020a06824a0e05069661250527c281a0aa82828b21e84941c0a3e98424a0e0500446625
  | 5, 1, 1 => 0x7028283d55a83814660d2e540e0a4506824a0700a2834105071b4bc61082828021a5985541c0a1618406a0e390043403507028ee03092828027d3085541c013b80c20a0e01010283d50b010281a0aa83814040182d5700a0085034a0e22028060b5
  | 5, 1, 2 => 0xd808021a01a8380261018214146d2f1842aa94038280203525038140101a82802770185541c0a5e00406a1b051983465507028086301a83814bb0d04941c0a0a29c24a0e0a2e87a1250700428a708282802140d0ad41c020080c10a940705802035
  | 5, 1, 3 => 0x7028349c092838021a4e04143e0e0500406a9407028021d5070082803092838147d1e84941c0a00af834a0a008514e1550006c040101a0280214179515283b0500406a0e0f02802035050683a46092804341d230414de330085034a0e2202802bd5
  | 5, 1, 4 => 0x7004281a042838145e309e94760a1d06806a1b05005540350d858021a0ea828028a0d30541c0a5f80c24a0e00afc0610507028349e092808da14308554360a3c050d8ac007028020350500428bf50a83814010d0a141c0a0226c34a7e0505034125
  | 5, 1, 5 => 0x5004281a61a838140101a2d436110500406a0e610080203505004349c0aa80802140185541c0a0a08c24a0e0085046105000ec143a01a06c140101a85414013e8f42aa0e05264d43d517028081a31286c6499438694360a00a6c7aa0e1480406805
  | 5, 1, 6 => 0x8804c2030828441401018ad414010a08c2aa0e05050eeab50db1002140d28380414309e940e0a3080c24a0a0a0681641503804c20308289814350080d41c0a0e9c024a0e00874e01051702802141ea828021a4f0554361e1885034a2e01004281a5
  | 5, 1, 7 => 0x70283498432838021a3804141c0202068c4aa0088280203507028c21d09283802610e841414010e9c02aa0e62804281a5052650e1a1c286c2c1a3104941c0a0a06896a1b0b0d43403507029481a09283802a40d041414010a1842ea110518406125
  | 5, 1, 8 => 0xd828da5e30a838140101b214ce0e0500c24a6707004061056382802a20d2838c6030904141c0a0d18956a0a00a903415507078021a01a86c14013b80d41c0a0231806a07050503412503804281a08283814041e9894361600a2834a0e05068e0125
  | 5, 1, 9 => 0x702808034029b80e0101841414010d1c02aa0e0500406ca50702992140d2b1d280a0080d41401308742aa0007028025b41c858021a01a8001c1e0080d01c0a43868c0a0e051f4ee1250d858021444a84414140d04941c0a0080c16a110085034105
  | 5, 1, 10 => 0x726c341208286c046d0a18541c160a06816a3b37028061251d9b802030829bc14010a06941c0a0a0bc24a1b0b0050203507004282f0828386a610184141c6d3098820a0a3180c241550098c06100aa8381401658694360a008514ea6e0382806125
  | 5, 1, 11 => 0x7028022840283814cd0d049402140d10c70a0e00b343410505004281a3aa838148a3084941c014518420a0a00868e03852f828e6140d29b81c0a008dd4dc0e0507424a6e070043a10507028281a66281c14031e84941c0a0d030c0a070080c7a105
  | 5, 1, 12 => 0x3702802032c2838ec0a01849414010a0bc2aa0a1a98406155051b4c2620aa8283403090e143e020500406a0e0b110061250282802140d286c14010d27141c0a58850c2a1105060281a50d808021401a83804350080d4720a008683aa0a008507a175
  | 5, 1, 13 => 0x7028301417a86c14010a08d41c0a008519ea1f05004c20350f87802140d29b8140101b0541c0a00978eea07220280612503828cc1a0928389a01668694360a00afc06a0a4d8682415500a6c34100aa838141d1e84941c0a67050c2a0e008747a105
  | 5, 1, 14 => 0x7028846301a839a00a0080d41c440507424a0e05184c47a50d828021d382828281a23049414010e8f42aa0e05005180353b02802030aa8280214178e141c025b80406a2e05004346251d828741401a85888010185540e850085034a1b0b004c2035
  | 5, 1, 15 => 0x700406d308283814011ea1141c0a4f86806a1b05004c21d50702844140d2b481c0a0080d4720a00a2834a0007028840340f82802140d286c14015206941c0a00b4406a0e1e9882410507028cc2f0928381401019b15580a008683aa0e0510834035
  | 5, 2, 0 => 0xd828c60309286cdc160080d4143d310482aa011e988201550505034ab0aa83814011206940e0a3b80c24a3b051cc3403505010283d0aa86c14010d1c141c0a00b5006a0e052287a12507005143d08280808140d05541c0a01b4c24a44050043a155
  | 5, 2, 1 => 0x3828081a01a8382c2c0a0694360a00b6006a0e0f0042803507029aec60d28001c160200d04c0a0a06824a2600850341050f808021a01a83814016b0694140101b4c2aa480500406a150702802146aa838140138a7941c160206806a1b3382802035
  | 5, 2, 2 => 0xd829361a0928001c0a1880d0540a0085034a1b05004282f50d8286a6101a86c146d3098940007050100686d0a1842015507029320401a83814140d09d41401438682ea8e37028020c507028621a01a8003e020080d036160080c7aa0e051dc3a125
  | 5, 2, 3 => 0xd828021d1ea838140101a9d45c0a0a06824a0007028081d40d858029b1ea828021a0605d41c0a02051b4a1b07008020350d82802cd0d286c140145185402140d0205aa0e05010341d5073643492082828021a3105d4366e050043aa0a3e86824155
  | 5, 2, 4 => 0x5050c27a0aa9f814043e86941c0a00a6d4ea0e0500536db5070291477092838142443869422010a06810a0e051783412507004bc1a08286c14011880d41c023080c24a0a6c8692415547038140401a83828613d0414720a0098406a1f0882802035
  | 5, 2, 5 => 0xd85862140d283814dd0d049414012f0682aa0e19810281a537070140101a83864040a06943e0a1885034a3905004281a5072650e2f082808026101855436300085034a0e26804bc1a50500406176e2838146d0a04d4220a0080c24a11051b402035
  | 5, 2, 6 => 0xd8c802141ea83814870d219414040d1882aa0e05005bc1a507028841401a9b81c0a009a141c0a0088c06a0e0527c0680507028027d3628b814140d02d41c0a211f434a1b050f4c412500038141a0ca03804140d0494283d090402aa0e05011141a5
  | 5, 2, 7 => 0x1c82802031ea838da147084141c0a6b81006a0e05094c27a503868061208280802140d05541c4d008507aa0a0097834385070293e7d0d2839c00a2100d41499438bc2aa1b05005143d51c9b8140101a86c140101b4d4360a6f85034a5f3702802035
  | 5, 2, 8 => 0x57028281a09283814bc4386941c160205006a0e05050349150e110140101a83804180a06941c0a00a0c06a0a00850343651d828748a0d28382c043e869414140d0482ea010a068201750f808da1430ab8c360a0080d41c0a0a38824a0e00851c4105
  | 5, 2, 9 => 0x7078023a01a838600a0080d41c0a1885006a07050102803507110140134283814313e8694146d0a3842aa0e051dcc496507028da14102838140101a4d41c0a0a0f416a1f010042803507008281a05a83814017206941c1a0e84820a020085034385
  | 5, 2, 10 => 0x17028081a01a86c14012f069436167305034a1b01004c203507028fe030928381414709e94360a0a184f4a0e05010281d500038141409a028341d090554001105004068010d074201550702802e501a86c2c994386941c0a008947aa1b0536434925
  | 5, 2, 11 => 0xd858021a38283814e70a1b141c0a0091c06a3b0f0e8281a503828020336286c1499438bd43462090402aa0e05288341250f85802140d28005c0a0200d01c0a3698538a0e05005683d54a0280214542839141a0904141c0a0d21024a0e0f005141a5
  | 5, 2, 12 => 0x7008081a01a82802141e8ad4dc070500418a0e050043a6c501004281a15a8001c0a0a08101ce80501006a0e26804346250d858340309283814773080d41c0a4786824a6e07028080350702802034f283814140d0814363200868c4a940702806125
  | 5, 2, 13 => 0xd858021417a83814d70080d4363c0085034a1b0500428e25070580203402838141a01aad41c0a3081806a0a00a3c3415500038040401a06c146d0a38541c0a00a3034a1b74804281a507050ee960828381404018f54dc0e1980406a403702802035
  | 5, 2, 14 => 0x72650e3d082838c2030904141c6d3080c20a0e05010e262503838140401a83814044d8f540e0a0a18424a0700850c210505050ee960aa83814773425943e0e0100406a0e05005480350d828341d09281c140101a014766e050e806a0e05068c40b5
  | 5, 2, 15 => 0x70290e234329b81c0a1a83140026050040680e1482806125070080203092838046d0080d41c441980406a0e191100203507028028a3628ec1c0a0200d41c0a0087500a26050505e12513004282f08286c2c350a06941c010a0f410a0722028020c5
  | 5, 3, 0 => 0xd8fc02140d29b81414540494dc010a2a020a07050680c1250f80808140d283814040d2cd422e00500406a0e0f004281a5052650e3d0aa838880a008a1422160500406a1b05004347c50518406120aa804c203080554146d3080c2aa0e0503408035
  | 5, 3, 1 => 0x370383c0101a8b814010d00d45c0a021f434a0e0526c0612507005360308283814a41e8495280a008517ea0e00a907a1050d829141a0928a41401018554380a0d00c24a1c008680610507029d40309283802ea01841436320a06824a390b004281a5
  | 5, 3, 2 => 0x70047a7008290014310a06941c350a18420a0e05184067a5000b8140101a03814990d0654360a188507aa0e5182802035070283468092838021a3404145c0a0205006a6e0700c2410507134281a09283802140d3b141c3c0500406a0e05005d61a5
  | 5, 3, 3 => 0x5004346215a84414141e849422010a0f420a0e018f424105071101435062838021a01bb9414014d80c2aa11010503412505005483d0aa82802140d3b5414017500c2aa07050507a12503804283d0828381431450694720a0d00c24a0e050f4e0125
  | 5, 3, 4 => 0x7028087d1ea83814250d04941c011286820a0a018f4241550080c7a100aa8394a010d00d41c02021f434a1b05050ee965071c932870d282808140d105414013e869e0a1b0085034ef5050047a700aa83814660d195414350a1842aa0a00868d0155
  | 5, 3, 5 => 0x702884140d283802f4018415e60e0500406a0e05005e470507028081a4f2838140101af541c3f0500406a0a0a0681615507028fa1a55a8001c020080d01c0a438bd0ca7e05010281a50726c7a1208283804040a00d41c0a00bc406a16008507a385
  | 5, 3, 6 => 0x8829320101a83814037084941c0101b8420a0e05005ec1a50d82932871eaa5014010a3614880a018482aa0a4d8f4241550702834067aa805363d0805541c0a00a91b4a1b051840612507004346204286c146d3080d41c0a7a00c24a0a0089434155
  | 5, 3, 7 => 0x702802830d2839a0020080d4140101b842aa0e053e4020350382828770928ec14730a069414017a00c2aa0e0f0c4281a50d858025e0d2828021a01be141c0a4f85034a1b7b804281a50500434030ba87c04013080d414013180c2ea0e0508cc4125
  | 5, 3, 8 => 0xd82802a41ea86c14315106941c0a02068e0a1105004740350f80802140d281c14870d0494360a00ba806a0700a1c3410547028020350a9b814145f8494dc010a2fc20a0e0503402035071dc061208281c14011d00d40011050043a81b6200434625
  | 5, 3, 9 => 0x17038140401a83814010d3ed4366e0500c24a0a0a068242b500850341015a83808140d10d4360a18868c4afa0d828020350382808140d28ec14011d00d4900e0500c24a48070040610507029b2660d286c14014d80d51c110500406a1f05004283d5
  | 5, 3, 10 => 0x3804340c08286c02141e90d45c0a0085006a0e05004ee035071c8021417a86c14011e9c141477018482aa1b050d4286150702936da0928b814013e86941c014db6820a0705068c412503804346208283814011d0754360a00868d0a940d82862035
  | 5, 3, 11 => 0x7028088701a828029b6d05541c0a008514ea0a0206806155070290e2f09283802871784141c330d00c24a6e07028620350d828063d09283814a60d04941c0a2f18424a0e00978c210507110144201a844141a3104940e0a0d03024a1100868c4105
  | 5, 3, 12 => 0x7050341204282802871785541c0a1a8e806a33008680615507028080331286c14011286941c0a00a0cd8a0a00a983415505004bc610aa858021a310e141c0a1798824a0e008bcc41050002808030aa0e414010a18541c440527c06a0e05010282f5
  | 5, 3, 13 => 0x5010281a22a838880a1880d4360a00bd006a0e0b008020354ca1c34100aa81c880a0200d41401179882aa0e05004349c507028021a23a83814010d3f541c0a0200c18a0e3b02808035070d50e1a0828382c440200d4360a4d8f424a0e05005f8035
  | 5, 3, 14 => 0x3850341208283834700904144c0e0500406a1101028020350711014040ea838145e1e84941c012f0f420a26052640203507028021411a81c040a0080d41c350d03020a0a1aa1c341550d828020370a838147701a59402140d0202aa0e7000802035
  | 5, 3, 15 => 0xd920140101a83804141e8494761e0085034a110a068241050702802a40d2838140101925414012f0f42aa1f05004346250702802031ba86c2c01510694221e0085034a3905004283d50d828ee0309287c04310a069414350d0302aa0e01028021d5
  | 5, 4, 0 => 0x1004283d0aa858281a090e141c0a3180c24a0e0a0bc2410507028481a4328b81c0a0080d43403090402aa1b00868c44350d828029b6d2b1c14014506941c0a438f50ca0e05005bc3d505068e0120aa8043470080555281b0b00406a0e2205102125
  | 5, 4, 1 => 0x8505e100aa838141a7f84943e1b0500406a0e26804340354a06c14010ea80802140d0d941c0a0090806a1b050050e2f507008143501a83814011ea2d436330086806a1b19004340350702802037f283814013e9dd488010a2042aa1b05004bc615
  | 5, 4, 2 => 0x7029ae870d29e41c0a0080d41c024c80406a1b008503408507029361a0928381478521b141c014d86820a0a02050061551d828281a24a838140101c0140ea50086806a0e05005c83d50d828022f312828087d0d05541414178482aa6e0882802035
  | 5, 4, 3 => 0x3804010ea03814042f06940e0a00850d8a0e050051e03505005361a0aa83804043080d41c0a0d00c16a0e0b0040803505004c6031c280022020080d0940a0a06824a1b050d50e1a507028282030a8000e020080d01c0a2f1dc24a6e07028021d5
  | 5, 4, 4 => 0xf828281a092838e4010a0f541c0a008c406a0a00850344550d8286a1a06283814033604940e0a0080d42a0e0080cd810507028021d5ea828281a5904951c6e050043aa0e22004064350dba0021440a81c14010200d40e0a0099834a0007028060b4
  | 5, 4, 5 => 0x711014010ea8e4140151069414010a069e0a0e42804340351d828020350a828029b0d0e141c8d0500406a0e052650ea7507028029b80ab481c0a01849422070500406a1b05004bc3d547038040101a86c14140d12d422440500406a39050050e1a5
  | 5, 4, 6 => 0x1c828021a0628441c0a0087541c0a009985ea0a008683af8507028021a5ea8382c310a06941c020d18824a941c8280203505004341d0ba82802033605541c0a3080cc0a0e050043aa151d844140101a8e414010d18941c0a008103aa1b05068e0125
  | 5, 4, 7 => 0x7028020382a838ec0a2100d41c0a0205150a0e050520812507004290408283814df0a06945c440501006a0e05004060850705034ba0928001c021a80d01c4d1d05034b0337028020350d80802141eac08dc0a0080d41c7200851c4a0e050f4c4125
  | 5, 4, 8 => 0x1d82874141ea83814350200d49c0a0085034ac7370280203507028021484a86c1414178494760a1885034ab8050043403507028061240283814015229d40e0a009dc06a11050c4281a50100434620aa83815080184941c0a8386924a0e0085035065
  | 5, 4, 9 => 0x7028340632a828023d310e141401450682ea1b0500544615070282877862828020340055414010d00c56a0e269b4286150702802770ea86c78010a0f541c0a0086832a0e05006161a50500429040aab8c1c0a0080d41c0a4ca1c46a0a00868070a5
  | 5, 4, 10 => 0x1702802140d286e1e018706941cc20500406a1c05050341250e004281a082838880a01aad4de330086806a0e2f068241050d828021486a83814713804941c01389c020a0e05264d41a507110040401a86c14014d8694000a0080c568440500406465
  | 5, 4, 11 => 0x707802141ea838021a0182141c0a0a00c16a0e051b44a6150d8280203362828bc1a090554025e0d0402aa390505034125071c8021a312838147d0d02d437110085034a0a009c4e01550702828613d28001c0a120691280a0085220a0a36850c2385
  | 5, 4, 12 => 0x702802eb1ea81c14010d45141c0a3306a26a0a008503450589038140101aa501c0a0200d41c0a0085026a0a0086806c351301c140101a86c14220a06941c870d21820a0e05011441a53703814680928001c010182101c0a00a28eea0e0085034ee5
  | 5, 4, 13 => 0x5004c2030ba8290e1a4305541c0a0d22c24a0e00869161050dc5c02140d283814044786941ca50085034a0e051a07a1250d808021a312838141a44049404140d0482aa2608828020350d82802a21ea86c14010d45941c010d22020a0e8a82802035
  | 5, 4, 14 => 0x1d180500406a2e220280203507028021d1ba9b81c020080d4360a1886806a1b0b0054c1a50d8280214822838149f0a1854360a00b5834a404a02802035
  | 6, 0, 0 => 0xdc6414010d18981c0a36804346260d82802630a00d8360a3c004283d6070286a013180d8000e051b428e151902802140d055814010a0f4c41560702802140d2498360a00868c49260f80802140d1858001b051b4286150001c141a018494000700868061050882932010a06981c0a0a069c2126
  | 6, 0, 1 => 0x738014010d24981c0a00850c28062006c14010d00d8dc0e05004286c60546802140d055814017a0503415607004281a0816181c0a0a068248660002802140d05d4363b050043462607004281a430418000e0500428e2507028021a3122d81c0a00868c4126070283403093d581c0a1a80434036
  | 6, 0, 2 => 0x3d83814010d1898000e008683a1050702932010a0bd8dc0e0500406a1637038140138989a3a0e05004281a605004281a7085581c0a7c804281a605264021a0185581c0a0a069b412607004281a6d0418dc0e22028020363703814014d8f5a380e05004281a607028287d0d04981d1b05004281a6
  | 6, 0, 3 => 0x5004281a4305591c0e008680610608828023a0a0698360a00ba8281a60702802141e9b191c0a0085034a160702802140d3bd81d1e05004281a64701c14010a06981ce8220280203607050ee1a0904181c0a0a06824c1607028029b3506981c010a06820c164703814010d1c18000e050683a125
  | 6, 0, 4 => 0x5004287d0d0559f41b05004281a61d828023a0a0698900e05050341260dc3c2c010a0698900e0085034106038381401018f58360a00a6c281a60702802140d47d91c1105004281a60702802d10a0f581c4405004063d607028da010a2fd81cb705004c603633a381c0a0080d91c0e0506806126
  | 6, 0, 5 => 0x711014420a06981c0a00850ee1a61d8381401018f581d2100850352063d83814010a2fd81c0a008603462605050ee1a0905581c0a3b868d012607029b21a3104981cd900868c410600028021a0e8555281b050c4281a61703814040a0698366e050503412605004281a6d05581c0a0a1dc24966
  | 6, 0, 6 => 0x5364021a3105581c0a0d188249663383814014506981c4405004e262607028021a0198181c44050040803603838880a0080d81c4405005363d607028021a3148d8000e0d188241053703814310a0698360a0a0687a1260711014010a1b191c0e05004282f60702a44010a06981c140d048ca106
  | 6, 0, 7 => 0x70290e1a310498dc0705005141a6070050e1a310418360e0b050341260002808140d0554000e052283412500038028a0d04141c0a4c80434986073dc14010a06981c440527c281a60702802140d0198220a36804286160702808144386980e0a00868061769203814010a0698001b050507a125
  | 6, 0, 8 => 0x731014010d1898766e05005141a60705888040a06998e1b050050e1a60702802fc0a0698000a0d188241550702808140d189800010d188201554a03814010d00d8360a008510e3d60003814015106941ce005004bc1a6050503412328558760e22028020361d83814014d8f581c1605004bc1a6
  | 6, 0, 9 => 0x705804010a06981c0a008507adb60d8ec14140d0498001b0b004340356386c14010d1898000e050051e1a5050050e1a3105581c0a36850341260d82802141e98981d2605004281a60711014010d2cda4a0e05004283d60711014013e98581c7605010281a607028281a09481800940702802035
  | 6, 0, 10 => 0x7134da010a0698f60e05050341263d83802140d0418360a0085034e160d82932010d00d81c0a0a1dc349664703814010d261a500e05004281a60702932010d249a4e1b05004281a60738004010a06981c44050c4281a62003814010a0f58360a8d004281a60d82802f40a06981c0a008507aa76
  | 6, 0, 11 => 0x1303814010a0698f60e26804281a60d82802140d1618360a00850348663703814994386981c0a00850352960880814010a06984c0a4c804281a603828281a0184981c0a008507a4360d83814013180d80e010a0680610607028021a3404981c0a83804281a60003814143ba59414010a06a40156
  | 6, 0, 12 => 0x702a58010a06981c0a3c050347a6051b402140d0e181c0a0a0683a12607004281a0e8418000705004286150702834610184981c010d184061060d82828770d04981c0a00852561a60702830140d04981c0a00868d86260d82802140d30581d2a050507a1260006c14010d0754360a0085034da6
  | 6, 0, 13 => 0x711014013e8f581c0a368044a1a60009814010a0bd4000e052650e3d54a06c2c010a06981c0a00850347a60d92014010a0698360e05005361a6000381461018494000e009840610500038146d3080d4368e05004340360702802660d19591c0e05004349260702802140d125814010a06824386
  | 6, 0, 14 => 0xd828281a0919581c4405004349e607028c6140d04981c1443868241060702802149706985c0e05004281a6074b414140d0498000e148280203505004281a0e85581c0a00998283d63f11014010a069814010d184061560500430140d05581c0a0a06824b960d829b2010d18981c140d0492c106
  | 6, 0, 15 => 0x6c64010a06941c140d188241060702802a40d0f58dc0705004281a60505034124b05581c0a00908281a6001b814010a2a14dc0e050043470607028f0010a1b18001b05068c41250005034120805541c0a4c804bc1a60702802140d3f981c0a008525e1a6071101499438698000a0098406155
  | 6, 1, 0 => 0x3814014d80d40e0a009cc281a6000381401520f54dc1105004281a6050510e1a09055802144386820156339b81c0a0080d8dc0e050680612607028021a312018dc0e00868061060006c1401450694001c05004340350f86c14010a0698760e052650e1a60003814017500d4760e050057e036
  | 6, 1, 1 => 0x9283814010d1898000e050d42861507028281a094c581c0a00a3c348063c83814010a06981c024c804281a60003814010d1a141c0a4f804281a6001b81c0a018494006e070040610507028288a0d04981d3005005141a607004288a0d04181c0a00850350066386c14140d0498360a00a1c34626
  | 6, 1, 2 => 0x4a03814010a00d8001101004281a50d83814011e98991c0e05004bc1a60001c14010a0f5472b705004281a64a03814013e86981c0a0d00c7a1260702829320d04981c010d00c7a1060700429320d041814140d18824156000e414010d00d402140d188201560702932010a0f58000e050047a705
  | 6, 1, 3 => 0x3814140d02d41d3405004281a60711014010d1c183616008503403607028028f0a06981c0202050346169983814010d1898001105004283d50705802040a0698000e0500c7a1250003802031e8414140131850343862003814010d1898dc0e05004282f60702802140d4058dc0e050050e036
  | 6, 1, 4 => 0x7029361a1e84981c014d8687a1060702932010a38981c0a008c4281a607028281a3604981c0a00868c443607028021a491c181c010a068d81060500434031e85581c4400850344360738014010d0318dc0e050059a1a60d9ec14010a0698dc0e05004066260391014010a0698dc0e0500514616
  | 6, 1, 5 => 0x1d81c14010a0699a40e05050341260003814011286941c0a008e8283d61d83814010d1c18360e051b42861607028e21a310498000a0080c7a1554703804010a0698dc0e05004060c607004e21a3104180e0e05068061260891014010a06980e0a1a8043403603838021a0184181c440506806126
  | 6, 1, 6 => 0x702a34013180d8760e05068061261d838021a0184181c0a368054c1a60702802140d4d581c0a0085034176074a8141a3104981c0a36804bc616070cc14010d00d81c32050043403600038880a018494760a0085034a1600038149b1e8494000e00a6c7a1050723414010a06981c0a00a907a6c6
  | 6, 1, 7 => 0x811b814010a0698000e05005e803505004e21a3105581c4405004282f60711014014380d8360a00850341d6070286a010d0758880a008680615605005361a1e8558360a00868c203681838149943869a040e052650e1a605004281a3605581c0a8d00434036070596e010d00d8761105004281a6
  | 6, 1, 8 => 0x711014010198981c0a009983462607008da010a18591c0e0500428e260702828610184981c010a184061061711014040a06981c0a008503408600038140101b8541c0a1a8045e0369b03814010a06980044050040615500028029b1e8554001b05004c203503adc14010d00da066e05004281a6
  | 6, 1, 9 => 0x7028021a01b0581cb705004341d6639b814010a06981d0f05004288960d82828870d04981c4405004060c6071d8880a0080d81c0a0a068248069b83814010a06981c0a0a420341260702802140d41581c7605108281a607028021a019618360a0a068249661d83814010a0bd81c0a0086806866
  | 6, 1, 10 => 0x5004281a4005580007050050e1a5074c014010a0698360a0a068c41260702932014386981ce80500428816001b814010a2fd4000e051dc061251c86c14010a069a4a0e00850341067183814010a069814010a18406156370381401450f58dc0e05004288161d83814016686981c0a3b86806126
  | 6, 1, 11 => 0x711014040a0f58000e05010340350001c14010d1895281b05004286160711004040a0698001b370280203507028da012f0f581c0a4c804346260702802a40a0f58000a00850342b50d82802144506981c0a0d01806126001201c0a0080d4800e05050341260d9b814010d00d8360e050507a126
  | 6, 1, 12 => 0x730814010a0698720a00850340360004414010d1894000705004340c5000001c0a0200d01c440505034ab60702802e60a06981c0a4c804340c60d828021a018f58360a00852641a607028290e0d049a700e05004281a6370381414018498dc0e0085006106070283403091958000e0500536da5
  | 6, 1, 13 => 0xd82802140d1b1814010a0688615605004290e0d055a060e05004282f6070a414141e8498360e0b00434036073a014010a18581c0a0a00c7a1260700428031e84181c0a0085035396000381401438bd4000e19804340350700814010a0f58001b05004063d5000381401530694000e05004bc615
  | 6, 1, 14 => 0x4703814010d031814010a00c7a1560006c14014d8f56320e0500434926471b814010a18581c0a9d804281a60003802140d02141c0a00868072060d82802710d1898000e4ca1c341050d81c14010d00d81c0a00ce8281a60d828029b0d0f58000e050045e62507028023a0d18981c0a8380434706
  | 6, 1, 15 => 0x4a03814040a06981c4405050061260702936141e8498363b050043403607028cc140d04981c014d8507a10607004cc140d0418000e050d50e1a51482802141e85581c0a008680612695028281a0905581c0a36804340360702802630184981c0a00894281a607028da013180d81c44051f434126
  | 6, 2, 0 => 0x7028021a312799281b05004283d607028021430a8580e0e05004286160738014660d0498f60e0500434036073a014012f0698000a4ca1c3415507028021a312718360e05004341d6074f014140d04981d1505004281a60702a346d0a18581c3c05004283d63703814012f069a240e05004281a6
  | 6, 2, 1 => 0x3703804010a06981c0a00850353e607028029b0d04981c0a36805361a622028021401855814014d8507a15605004cc140d0558000e050d4340c50d82802143080d9280e05005141a6070286a013080d81c0a36804c26260702a7a010a06984c0a4c804282f62025014010a0698880a009f434156
  | 6, 2, 2 => 0x38141a3804941ce805004283d600038021a3804141c0a009a8281a6071a414010a06981c0a00860340360006c14310a06941d210500434926074fc14140d04985c0a00810281a60743c14018706981d1805004281a61711014010a06984c0e05004282f607029ce010a0f58000e05004bc3d5
  | 6, 2, 3 => 0x4414140d0494001100850341050003834030904141c0a0a06824f56070286a010a06981cb705004c20360702802140d5098360e05068c41260711014012f06981c0a00d04283d60dc9414010a06981d1105004281a60001c14140d0496800e05004281a60001c02140d04141c0a4c85034126
  | 6, 2, 4 => 0x70290e1a0184981c010a0685e106070050e1a018418361600850341260d858da010a0698760e05004bc1a63c83814010d1c18000a00868e01550711014040d1898380e05004340360003888010a20551c6e05004283d60d83864010a06981c0a0d00c249660003804010a0f541c0a0a1dc06126
  | 6, 2, 5 => 0x3814043e8694000e05004c6035000381414178494000e008505e1050702874140d0498be0e05004340360711004010a06981c011d0503410607028da3a0a0698000a0d00c241550702808140d00d800010d00c201550d9b814010a00d8dc0e050d4020368e03814012f06981c0a0a0685e126
  | 6, 2, 6 => 0x702802141ea498000e05010280350702834033104981c010d00cc41060750c14010d00d81c0a4c860281a60745c14010a06981c0a00810283d60383814010a0f581c0a3a004281a6471b814010a2a18720e05004340360702828e11e84981c0205004346260005802140d0e141c0200810281a6
  | 6, 2, 7 => 0x705814015306998e1b05004340360702834030604981c010d00c181061d83804010a069814010a0685e156050050e1a018558220e05004283d63d838143a0a06981c0a008f4c41260d8280214018f581c0a1a804063d60702802140d2ad81c0a368047a6260526402140d0e18220e01004281a6
  | 6, 2, 8 => 0x751014010a06981c990a21c341060702802140d1818000e05005361a50702932660d04981c8d050043470607028029b350f5814010d00cc41560006c1499438695040e05004281a60711014010a2a181c0a0a0f5b4126370396e0a0080d81c010a0f5b41060002802141785541c0a009fc281a6
  | 6, 2, 9 => 0x2403814141e8498004a05004281a52403802141e8418dc0e05004289560d828029b0a0f58360a00998281a60711014350080d81cb705004063d60d82802140d51d81c0a00850354663703814010a1dd814010d00c1815607028da143084980e0a0085034176071b4021430841a8a0e05004281a6
  | 6, 2, 10 => 0x51b4021430855a801b05050341260526428870d05581c0a00850ee3d60702802140d44d81c0a00868066c637038148a0d0498dc0e00a28341063d838146d0a1859281b05004346261d83814010a38981c0a009f43412605004283d6d05581c0a36804fa1a64a06c1401510699f41b05004283d6
  | 6, 2, 11 => 0x7028da5e0d04981ce80500434626071b4025e0d04181c0a6c804349260749814012f0699286e070280203607028022c0d00d81c0a0a069021260007c14010a06951c0e05198341260702802140d2418000e05004066c50d83814013080d8dc0e05005441a60d85802630a069a900e05004281a6
  | 6, 2, 12 => 0x702802fc0a0f5814010a069021560003804010d1896060e05004283d607028281a3804981d4905004281a607004281a38041a040e05004283d60006c02140d10d41c44050042877607028029b0d1b181c0a00d04346260006c14010d1c151c6e050050e1a64a23814010a0698360a0085034936
  | 6, 2, 13 => 0x7028021a01a0181c010a0f42410607028da141e8498000e0500429045071b402141e8418880a02050341560383814014386987725050503412607050340309041a941b05004281a6051b4025e0d05581c020505034126471b814010d1898000e050047a6250006c141a0184941c0a00850c27a6
  | 6, 2, 14 => 0x7028021a312858040a00850341560d828023a0a06981c0a00810346260383814010d18981c5605004281a600038140101a0141c1622004288160743c14994386981c0a0a068c212605004281a3805598e0e05004283d60702802140d0ad81c4405005441a60d82802140d0bd8360a00a1c34036
  | 6, 2, 15 => 0x71101401478698220e05004346260383814010d03181c0a02050fa1a69282802140d1619400e05004281a60d828021a01989814140d00c24156070293201438bd802140d00c2015607028021a31249a4a0e050043403600038146d0a1856060e0500428e264a038880a0080d8001b05004282f5
  | 6, 3, 0 => 0x711014010a2fd8360a008507ada60728c14140d04981c0a4c8045e6261d9b814010a18581ce005004c60360d828021a018318dc1105004286160752c14010a06981c1605004c60362003814010d00d81c0a00978347a60d8381401018f5814010a0f424156051b402141e85581c0a0d18824866
  | 6, 3, 1 => 0x702802140d535814010a068c238600038145e0d0494000e00978341050705888010a1858360a368042861603828021a0184980e0a36804340360702830140d185a980e05004281a60d8293214438698000e05004e270507028021a0190d81c0a008f4d86264a06c14140d04981c1695004281a6
  | 6, 3, 2 => 0x7028da010d0758941605004281a60d9b814014506981ce805050341260702802770d18981ce005005361a6074a8141a018499280e050c4281a60705814014d8698001c05004281a50702802141e9e98364805004283d607028da010a38581c0a36804346b60d83814014d8f581d2a0085034436
  | 6, 3, 3 => 0x471b802140d041a060e050050e1a60003804140d04941c0a0a068250c600028025e0d0554224405004286163383814010a0f581c0a0a0687a12607028281a4c04981c0a318507a12607004281a4c0418003905004281a507004c6141e84181c0aa0850341260700682140d04181c0a008683a126
  | 6, 3, 4 => 0x5004c6141e8558ce0e0500428a860702802140d2a5a060e050043462607028281a5404981c010a069501068103814010d1898000e0521c348650d828da012f06981c0a00998340367402802140d05581c2905004286c6471b814140d0498000e050507a12507028da143b84981c0a00850066c6
  | 6, 3, 5 => 0x702808140d04980e0e0505034126038286a010a06980e0e008503410607028da040a0698000e05004348850000802140d05558e0e050050e1a60d82802140d1c18766e05004283d60702802141ec0181c0a55050341260700554140d0418801b0b004281a60743c14010a0bd814010a06930156
  | 6, 3, 6 => 0xd85802140d10d8220e00850341060d8580214870698360a0a06806126070286a1a0184981c010d1882410607028da1a3104981c350086806106071b4021a3104181c0a0a069241260003814010d22d41ce0050050e3d607004281a4904181c0a0a06824a1607004281a082858dc0e05004280c6
  | 6, 3, 7 => 0x71d814010a0f581c16050047a6260702a34010a06981401550503415605004281a1e8e181c165b804281a60705888010a0f58360a008507a1260d828da010a0f581c0a008507b0166383814010d189a320e05050341260883814140d049a9c0e05004281a6070cc14010a069a320e0085034106
  | 6, 3, 8 => 0x19014010a0694000a008507a3852f81c14010d00d81c0a009f4348060702932010d00d8140102050341560702932013180d81c0a4c8505e126a783814010a06981c99008505e10607028021479069a3a0e050503412607028028a0d049a4e0e05004281a60738014011e98981c0a36805141a6
  | 6, 3, 9 => 0x70286a010a0bd8000e05004346b507028283d36049814010d1882415607004283d36041814350086806156051b4021a3105581c0a00850068060702a0e010d18980eb705004281a605004281a490558720705004340360001c14010d00d41c0a58804281a6074d014010a0f58000705004c6035
  | 6, 3, 10 => 0x702808140d02d81c4405004280c60003814013187541c4405050340b607380146d0a1858000008828020340526402141785581c16051b4286160702802140d219814010a068c22b6072dc141a018498001105004340353d83814014506981c0a5b004281a6070299c010a06981c0a00850ee7a6
  | 6, 3, 11 => 0x7028021a311e98360e052650e1a64703814013180d8000e050045e0355b828021a0185581c0a008e83403607028281aa804981c0a0a0692a1261d83814180a069814010a0f4d81560702932014d86981c0a0a1dc341260700428770d04181d21050503412607028032b0d1898000e05004341d5
  | 6, 3, 12 => 0x2503814010a069814010a1dc3415607028281a0304981c0a009dc3468607028285e0d049a420a008503415607004285e0d04181c0a5e004281a60702808630a06981c0a00d48281a60003814011d00d41c0a00850ee9660700802140d0218001b05004bc1a50702aa2013e8699280e0b004281a6
  | 6, 3, 13 => 0x702829530d0498360a00850349860d82802630a0f58360a00d04281a68183814140d04981c0a0a068246568183802140d04181c010a068c20868103814140d04981c010a068ca1068103802140d0418ce0e050043462607028c61a3104981c0131868c410605004281a4a85581c0a6c85034866
  | 6, 3, 14 => 0x5004c61a3105581c6d0a068241060f83814010a06981c0a4c8050e3d60003866010a06941c0a009840612607028da013080da4a0e050507a12605004285e0d055836164c804281a60006c04010a0695283b05004281a60707814010a0698000e05068c41254703814014d8698007e05004fa1a5
  | 6, 3, 15 => 0x3c83814010d1898360a00aa8281a600028021a0191941c16050507a12607028281a5f84981c0a0a21c3486607004281a5f8418360a0085034a8607028021436369814010a068ca1561d9b814010d18998e0e05050341260702802660d21981c7605004289560d82802140d5519800e05004281a6
  | 6, 4, 0 => 0x51b4281a090558da010a06820156000381401460694360a008503492607028f0140d0498003b050e8281a5071e002140d0418360a0085034a160d83802140d10d8360705004281a60003814010a22541c0a4c8047a6260d83814010d1c181ce8050054c1a6070a402140d20181ce0050507a126
  | 6, 4, 1 => 0x3703804010a18581c7605004346260702802140d22d8008e05005141a50dc6414010a0698361105004281a60730804010a06981c0a4c8042904607028021a01c5181c1622004346260d828021a310498360e05068061262403814010a1b18360a1a804340360d828da010d189802140d04820156
  | 6, 4, 2 => 0x8828281a30849822010a068c21060882802140d0ad8147800850341560d8280214aa86981c0a4c9b4286163703814010a1c58360a4c804282f60711014040d00d91c0e050050e3d60003814014080d5c00a008507a15600028021a310e14766e0500428bf60b02802141e8558368e0b004281a6
  | 6, 4, 3 => 0x7004281a3d04181c8d050043462600044146d0a18541c0205004340364703814011e98981c44050054c1a6070286a010a18581c0a0a06aae1260d83814010a0bd81c0a33068246560702932013e8698360a008507a6c60702aac010a0698000e2202808035370381401018498dc0e051b402036
  | 6, 4, 4 => 0x7028cc141e84981d2a05004283d607029b2140d04981c0a020518c1a60736402140d04181c0a0080c7a12607028da01018f58000e01028020353d9b81c0a0080d80ee005004340363238014010a0699401105004281a60385814010d00d8000e0526434985000381401019c141c0a0a068247a6
  | 6, 4, 5 => 0x72dc14010a18581c1605004341d60003814013080d4000e0f004281a50743c14010a0f591c0e051b42861605004281a3d05581d5805004281a60711004010a18581c0a00850340b60702802140d3218ce0e05050341263383802140d04181c630a068241060d82802143b869800110500428035
  | 6, 4, 6 => 0x702802140d2e58360a00850bc1a6070286a012f069814d9008503415607028281a0925981c010a0692c10607028da010a1b1a481b05004281a64703814013e86981c440500428716070c814994386981c0a02050348060702802140d32981c0a00850352360738014010d07598e9405004281a6
  | 6, 4, 7 => 0x1d9b814140d0498766e00850341060702828870d049836160085034816074b414010a0698360a0098c346260518c281a09055802630a068201560711014010184981c0a00a6c7a1260702a34994386981c44051b40203607028da014d8f58380e05004281a63703814010187581c0a008e828036
  | 6, 4, 8 => 0x250360a0080d414010a0692c1560738014870d0498720e05004281a60702932141e84981c99008507a10692838141a3104981c0a009a8283d62f83814010a06983632008510e1a600038141a340495281b05004340360006c1401510694370305004281a60d82802140d1958370205004281a6
  | 6, 4, 9 => 0x7028281a0604981c76050503412607004281a0604181c1605068c41260705814350d00d83e0205004281a60705888140d04981c0a1a804283d63703814013180d8360a36850341260702802250d1e981c0aac804281a60702932870d21981c0a0a068c41260750c14010a06981cc405004281a6
  | 6, 4, 10 => 0x73801401450698dc0a0085034c160702803410d00d81c1605005141a67002802870d05581499008507a1560003814660d19541c0a009cc340364a03814010a1858000a0a06824385073a014010d00d81c0a00850468660d82802140d2fd8801b05004283d63702802140d16181ce005068c4126
  | 6, 4, 11 => 0x7028028c0a06991c6e05004340364703814141e8498000e05004063d54703802141e841814010a068181563b02802140d0558dc0e05004c26260500428870d0e182c0a00868c41560003804010d00d42c4400850341560d85802140d18581c4405004061d60d828f0010a06983e0a0085034616
  | 6, 4, 12 => 0x711014013180d8000e051e0286c50702802140d1b1814010a068c43860702884630a06980e0a4c804340360734014010a0698008e3702802035000001c020080d01ce005004288963703814014d86981ce005006641a6072dc14010a0f581c0a009dc0612670028021a3105581c160500428896
  | 6, 4, 13 => 0x743c14014386981c0a00868069260d82802140d1e99a40e05004281a60711014040a00d81c02051b4286160003814015500d41c0a0086806a160705814014080d81c0a00810340360003814420a06941c0a00b44281a60383814013180d8c80e05004281a607028033a0d18981c4405010fa1a6
  | 6, 4, 14 => 0x1c14010d07568a0e05004283d61d83814013180d81c0a00851a81a600028021a0185d41c0a4cd04281a607028cc1a3104981c0a008b0281a6074a814010d18981c0a4c804341d600038140101a854220e050043403607028281a698498000e050040803507004281a698418000e05005363d5
  | 6, 4, 15 => 0x711014014d86981c0a36804349c64701c14010d00da320a0085034c160d99c14010a06981c4405004c2626071c932010a0698360a31850341260743c14010d1898366e0b004281a60702932011780d8001107028020350700814010a00d8000e0527c281a50d829b2010a06981c0a8d004282f6
  | 6, 5, 0 => 0xd83814012f0698360a00850349660003814013e98541c0a4ca1c3412607028021a01c7d81c0a008505e8660726402870d04181c0a4c9b50e1a60d82802140d3618000e0b010281a592838281a09041814010a069a61562402802140d28581c0a0080c7a6c60dba02c010a0699280e05004283d6
  | 6, 5, 1 => 0xd82802145106981c0a4c868c41260702802770d00d81c9900868c41060003814310a0694001b0b004283d54703814010d07581c0a1a8050e1a60738014013080d8dc0e050047a6260702932040a0698760e05005361a60705814013080d8001f01004281a50003814010d2cd4361600850343d6
  | 6, 5, 2 => 0x2006c14010d18981c0a0085034db60001c1401450695281b050042803600038146d2f1854360e01004281a60702932014506981c0a00d68281a6070286a010d1898fc0e05004fa1a607028281a340498000e05004ee0359c03814140d04981c0a00a6c7a6c60526402870d0558360a4c804283d6
  | 6, 5, 3 => 0x72dc14014386981c0a4c806641a60f84414010a06991c0e0521c3412605264021a31055a660e05004281a64703802870d04181c0a008680c03670028281a090558360a00850340c6070286a010d0318dc0e05050c21263703802143084181c0a0085034a7637038146d0a18582c0a0a06824156
  | 6, 5, 4 => 0x47038021a3104181c0a0a1847a1260700428611e84181c0aa8804281a60d82802310a06981c0a3305034656073a014013e86981c020a068c21260d8ec2c010a069a060e05004340368103814010d00d91c0e05010281a60003814010a29d4dc0e05004fa1a60702932010a22581ce8051b428616
  | 6, 5, 5 => 0x7028023a450698000a008683a46507028023d312498368e05004283d637039c00a0080d81c0a0a1c4341260700428710d04180e0a008503412603828da010a0698000e011b428615370382c0a0080d81cb705004346260711014011e98981c0a00868e012647038141a3104981c0a3680434706
  | 6, 5, 6 => 0x500428611e8558007e05004281a5070581401018f58000e05004349c50003804010a00d404010a068c21561d83814011e98998e0e05004340360003814013e8f541c660a068241060882802140d0498220a36804281a60700434030904181c0a3686806126072dc14010d03181c6d0086806106
  | 6, 5, 7 => 0x51b4021a01855a6c1b05004281a60702802141186981c0a4f85034806000381499438694000e050057e03507110141430849814010a1c4341560003814010d27941c44051b4286160743c14140d04981d5b05004281a607028021a0ec5181ce005004063d607110140101a0191c6e0500428036
  | 6, 5, 8 => 0x4a03814015106981c0a0085006a160738014420a06981c0a00810280361d838146d0a18581c0a00998281a60702802140d51d8000e050042823505198281a090558220e051b4286169502802140d0558360a0085034d360702802043e86981c0a008505e12607028da010a0bd814010d00c24156
  | 6, 5, 9 => 0x3814010e9c141ce005005363d60883814010a00d81ce005004cc1a60702932013080d81c0a6b810281a607028da01668698760e05004fa1a64a03814010d1898880a00850c21560705814014d8f5a1e0a00850341563703814141e8498dc0e008507a106074f014010a069814010a06806176
  | 6, 5, 10 => 0x3814015206941d0f05060281a63703814010d22181c0a1a85034126070d402140d04181c0a00868067a63d8381401668698001105004c20350d8293201438698372505050341267186c14010a069a800e05050341260702834030e84981c010d00c3a10607264281a090418000705004c2035
  | 6, 5, 11 => 0x3383814013180d81c0a31868061262f81c14010a06981c0131868061060702a34012f0698000e05004347050d82932010d189814010d00c3a15605264281a09055932010a068201560003814013087541c0a00850349363703814010d22d81d3f05004281a62006c14140d0498001b0b00434625
  | 6, 5, 12 => 0x702802e50a06991c0e0a06824106000381463018494000e0098c061050d82802e60a06991c0e05004c2036050d402140d05581c1e008e8281a60702802141eaa598e1b0b004281a60702834623804981c3005004281a6070043462380418720705004281a60001c14010a0694ce0e0500434036
  | 6, 5, 13 => 0x1b80e0a0080d41c0a0a06824ab6070293201870698368e050050e1a63703814010a38581c0a00850355c63703814990080d8366e0500428616a506c14010d1898dc070500434036072dc14140d04981c0a00850ee0360004414010a06941c44050507a1260019c1c0a0080d4000e0506806125
  | 6, 5, 14 => 0x7028da010a20581c0a00d78281a60d80802140d18581c0a3f850341260702a34010a0f581c0a330510e1a61d9b814010d00d8760e050507a126070283461310498760e008507a10607004346131041814010d188e0156ae83814010a06980e0a009cc3403605004c61a0185581c3205004283d6
  | 6, 5, 15 => 0x38149b0d049472b705004340360d8280214388698000e00a6c341050702802a40d1b181c0a4c804063d6000ecdc0a0080d4000e05004282f50003814353080d56e0a00850341563703814010d0758000e051b4c26250da3814010d1898880a008507a1560d8280214308f58000a0098c06155
  | 6, 6, 0 => 0x702802141e96181c0a008507a866071d814010d00d8000e050059a1a50d828cc140d049814010d184c4156071d814013180d8000e05005146153703814143b84981c1622004340360d828021a018498002e05010281a50d828da010d00d8006e07028021d53703814010a3698000705004063d5
  | 6, 6, 1 => 0x711014990080d81c0a4c805363d60702828771e84981c0a4c804cc1a607028281a0944d81c0a008507ac1600028029b0d0554000e050043a3d54a03814140d04981c0a00850349c60391014010d00d8000e3b02802035470381401870698000a0086806385000382c440080d4dc0e0500474036
  | 6, 6, 2 => 0x6c2c140d04941ce0052650e1a607028021a0185d81c16052650e1a637038141a310498dc0e00868c4106073a014040a069876070500434036470381401018f581c0a00868c54d607028da010a18581c0a0a1dc346160001c880a0080d4dc0e05010281a60702802140d27981c440500428e16
  | 6, 6, 3 => 0xa006c14010a06981c16008503480607004343d3104181c0a0d260c41260d828021a018758000e01010281a50d82932140d0498000e22028021d53d83814010a18581c440500428da60702808140d0f58806e05004281a60383814010d0758366e05004283d60734014010a0bd81c4405004341d6
  | 6, 6, 4 => 0x4703814014d8f591c0e05004cc1a600038023d310414000e0505034ab50702802140d4518360a1a804281a607028da14309e981c0205004c203607028283d091958760e05004341d607029ae010a06983616008510e1a607028295f0d0498000e05010283d507028343d3104981c4405050ee126
  | 6, 6, 5 => 0xd82802630d00d8360e0b004283d605004343d310559800e05004283d6471b81401450698000e05005143d500038140101b4d43616008503462607028025e0d04981c0a36804bc1a60f83804010a0698dc0e05005181a60702802a40a0698766e050e8281a647038880a0080d8000e050f4c4125
  | 6, 6, 6 => 0x1d83814040a06981c0a0d1892412607004346249041a4a0e05068061261c86c14010d00d8368e050503412600038da14308414001b05004c603500028023d310554f60e05004bc1a607110141a310498fc4405004fa1a60d828021a311c181d6005004281a60705034610904181c6d0a068c2106
  | 6, 6, 7 => 0x70282861092598ce0e050042803607028281a018498772505004281a60702802141ec81a320e05068c41260385814010a06981ce005004347068c838021a3104181c0a3185006126070c814010d18981c0a3c0507a12607004c6140184181c78008507a106070c888010a06981c160500434706
  | 6, 6, 8 => 0x7058141a0184981c0a008507a1260702a34010d18981c0a36804283d6b083814010a06981c0a00a2834a161d838141a310498002605004281a5070a414140d0498760e00868c41060700802140d04980ee005004281a600038147d0d04941c0a4c80428a7607008da010a06981c4405005141a6
  | 6, 6, 9 => 0x3d83814010a0f581c169505034126050043462490558000a36850c21550702802870d219822e005004281a63701c14010a00d81ce0050680612622028021a3105581c0a00bc8346260d8ec14010a0f58360a00868c26260885814010a069814140d18424156008503461080558146d0a068c2156
  | 6, 6, 10 => 0x700536140d04181c0a00868c45860702802140d58d81c0ab10503412607028021a312198520a00850341560702802870d3058766e050042803600028027d0d05541c0a00a3034a16073a414010a06981c0a750503412607005d4140d0418001b05005361a505004c6140185581478008507a156
  | 6, 6, 11 => 0xb814010a06941c1622004fa1a60728c14010a06981ce005004282f637038281a0904181c0a0a0f4247a670028021a01855a060e05504281a63703814010a07581c1605004282f6070f014010a0698dc0e05004c2036370383c010a06982c0a00868061560003814d90d24941c0a4d85034126
  | 6, 6, 12 => 0x702932010a08d81c140d0f4241060500536140d05581c760500428036000381414309e941c0a00860283d605004281a018e18140175050341560705888010a00da060e39004281a63f03814010a06981c7605004fa1a607028ee1a3104981c0a0a06ac812607028281a309e981d2105068c4126
  | 6, 6, 13 => 0x702802140d59581c0a0a0f42496607028cc1a0184981d2a050043403690828021a3105581c16050d4281a600038283d0904141c0a00d48346260702a44014506981c7670028020360d9b814010d18981c0a43868246560391014010a00d81c0a73804281a60003814012f0694000e01004c2035
  | 6, 6, 14 => 0x711014010a07581c0a00851e21a60383814013080d91c0e052650e1a60711014013080d8000e052650e2f50702828871e8498360a008687a6260700428871e84181d0f050043403605050343d09055802140d0f4201560d82802140d44181c0a0d188246560702802730a0698000e0501034625
  | 6, 6, 15 => 0x702932010d1c18360e0b004346261d83814013080d81c32050503412607028283d3104981c010a0f4c41060738014010d2618220e05004c2036070fc14010a06981c0a36804287760006c14011e98941c0ab3004281a600028283d090554000e01004281a500004283d0805541c0a00850350c6
  | 6, 7, 0 => 0x22028281a090558360a0a068c21260d828da140d18598e1b05004283d60500428871e85581c0a8d0503412607029e8140d04981d1a008503410607005e8140d0418dc0e05004063d60382932010a069a060e05006641a61d838281a090419e60e05004281a60702802870d48181c0a0085035546
  | 6, 7, 1 => 0x1c010a069c210607029321a0184981c990086806106a783814140d04981c0a0085035676
  | 7, 0, 0 => 0x702802140d0f4d8e000702932010a0bd81c0a4c804281a17b802320e05004281a6000441c0a0085034c0007028021a310498001b05004281a01b0001c0a1a8043403600038146d00868c4c000702802140d2498760e05004c6140d383814010a068246570003814010a06942c000702802040a069800070702802140d3038640a008510e1a7
  | 7, 0, 1 => 0x40c1c0a0085034c000702802140d1958dc0e0b02802140d3802040e05004281a600038140131868c4c0e051b402140d1e9c000e05004285e0d30001c0a00850349560003814010a1dc34c000748414010a0698760e0500429320d3839c00a0085034617000396e0a0086806c0e0b02802140d185c000e05004283d3632381c0a4c804281a7
  | 7, 0, 2 => 0x702802144386824e0e051b4021443869c000e7002802141eb0001c1605004283d60003814010a0697ec0e05004281a09259c00c70702802140d3039c00a00850343d70711014010a06900e0007004281a0904181c1605004281a1eb8001c0a368503412600038da010a06820c0e7405814010a069c000007028021a3129b81ce005004281a7
  | 7, 0, 3 => 0x3814d90085034c670702802630a069c1cb705004281a01b8001c0a00850347a61d839c00a0085034e000882802140d1858760e0b02802140d3900760e05004281a70702932010a068c2e0e05004281a31049c1c0a1a804281a01b838146d00850346270006c1c0a0086806c0005004281a090558000a36804281a0ab0001c0a3c004281a6
  | 7, 0, 4 => 0x3814010a068c4c0e3b02802630a069c000e7002802870d30001c0a4c804283d60702932010a0687ae001d9b814010a0698000e0500428870d3000140131850341560738014010a0692ae000702802140d2598000007028281a0929b81c0a4c804281a70019c1c0a0085034c0007028c6140d0498000e0098c281a0832381c0a0085034617
  | 7, 0, 5 => 0xd83814010a06806e004703814010a0f58760e0526402140d3b1c1ce005004281a74703814010a0687ae8e0702803410a069c000005004281a1c2838880a4c804281a700039c00a00868c4c000702802140d0318000e3b02802140d30001c160500434626000382c440085034c000d82802140d0498001b051b402140d31b81c0a008e8281a7
  | 7, 0, 6 => 0x5814010a0682ac0e70028021443869c1c160500428870d39b81c0a008503461700038149900868c4c000738014140d0498000e0b028281a09340c1c0a4c804281a700038149900a1c34c009283814140d04981d2a05004281a093800360a0098c281a60003814010a069a6c8e0711014010a069c1c0205004281a30ba381c0a0085034a87
  | 7, 0, 7 => 0x63a381c0a0085034e0007028cc140d0498000e9502802140d30001c0a008680612600038146d0086806c000702802143886981c767002802140d38011c0e05004346260003814010a1847ac000700802140d185a068e0702802140d3839c00a00850346270705814010a068c4e0047038140143869800e005004281a0ab000dc0e0500428616
  | 7, 0, 8 => 0x73a0880a0085034e002006c14010a0698dc0e05004281a50b8381499008510e1a737038880a0085034e00070286a010a0698000e0500434030eb0001c0a4c850341260003932010a06820c003703814010a0f58dc0e05004281a1eb8ec1c0a00850346170883814010a068c2e000711014010a1858000e8782802140d3038880a0085034617
  | 7, 0, 9 => 0x4703814010a21c34e1b0702802140d049c360e051b402140d38ec1c0a00850343d7000396e0a0085034c000711014010a0f58008e07028281a093000000e0500434035002381c010a06820c000003814013180d41c0a4c804281a3138001c0a00868c47060711014010a0687ae674703814010a069c000e05004c61a01b00014990085034156
  | 7, 0, 10 => 0x3814010d0f4c4c1b0702802630a069c001b0526402140d3000001b0b004281a50743dc00a0085034e003703814010d18981d0f0b02802140d3801280e05004281a60702802140d00c24e0e051b402140d00dc760e2202802140d3a381c0a0085034627000001c0a00a6c34a0e2202802040a069c003b0702802141eb0001c0a00868c2626
  | 7, 0, 11 => 0xec1c0a00868c4c00070a414010a0698000007028027d0d28001c0a0085034036004641c0a00868c4c000702802630a00d8000e051e002141eb40c760e05004281a70003814010d18924c0000038146d0a1854001b4702802140d30001c4405004346260003814140d18424c0007004281a308418000e051b4281a30b000000e050047a625
  | 7, 0, 12 => 0x1c010a0f420a0007028281a1e8498000e00850343d0831b81c0a008510e1a70003a420a00868c4c0e8782932010a069c006e07028281a093000dc0e00850341060003814014d85034c673703814010a069c000e05005d4140d30ec1c0a0085034bf70702a346d0085034e000738014010d00d8000a0085034610ab0001c160500434036
  | 7, 0, 13 => 0x11014010a0682ac000d82802140d1858000e0546802140d30001c0a00bd0281a60711014010a21c34e001d83814140d0498003b07004281a0830001c3205004281a60003814010a0f4c4c0e0546802630a069c000005004283d0aa8001c4405050341260003814010a21c7ac0005004281a1e8558dc0e05004281a313800000e050507a125
  | 7, 0, 14 => 0x3814010a06982c000003814010d07541c1605004281a01b838146d00850341270003814010a069b4c3b0702802140d189c000e05004287d0d30001c0a0085034586071d8880a0085034e000702802140d21981c0a0085034624938ec1c0a008510e1a70711014010a068c4e000001c14010d00d4000e05004281a70b0001c0a4c80434036
  | 7, 0, 15 => 0x6c1c160085034c00000381401450696040e0500428870d3800001b05004283d5000001c0a0d18824a0000038021a310414001b05004281a1eb0001c0a0a06824656000001c0a0205034a0007029b2010d1898001b3702802140d3000900e05004281a6002381c0a0086806c7b07028da010a069c000e05050ee1a093039c00a0085034037
  | 7, 1, 0 => 0x1c0a0098406a000702802140d0758000e05004346101b0001c0a00860281a60001c14010a06806c0e0526402140d00dc007b0702802140d3000363b05004281a60003814010a06824c0007028da010a0698000e05004281a9030381401318503412707028da013185034e1b0702932010a069c00000500434620aa8001c0a00a1c34626
  | 7, 1, 1 => 0xdc0e0500406a0007028021445069800c70d82802140d300014010a21c34156001b81c0a0086806c0007028281a310498000e008503462083000001b05004346250000014140d0482aa0000004281a080554000e05004c6140d30001c0a0a21c341260003802144386820c0007028281a0925991c0e05004281a01b800000e0a06824105
  | 7, 1, 2 => 0x1c1c0a0086806c000711014010d00d8000e05005361a1eb039c00a00850341270003814010a068d8c0e70028da010a069c360e05004281a30b8382c0a008503412707058146d0085034e0e7002802140d481c1c0a8d26402140d3800000e05004063d59283814010a06824e0007028021a018f58000e0500429320d300014010a068c4156
  | 7, 1, 3 => 0xd83814010a0687ae009283814010a06991c0e05004281a60b838140133050341274a038880a0085034e000d8280214438698000e05004281a403039c00a00860281a70003814010a18406c000006c14140d0494003b07028021a01b000000e2202802035000001c0a00a6c7aa943703814010a069c000e05004e21a31303814990085034867
  | 7, 1, 4 => 0x711014010a06806e00000381499438694000e1482802141eb0001d2a05050341260003814010a00c7ac0e0526402140d049c1c0a4c9b402140d38001c0a00850344360003814010a43834c003703814010a00d8dc0e05004281a01b800800e05004281a60006c1c0a008507ac0e7002802630a069c001b05004281a3130382c0a0098c281a7
  | 7, 1, 5 => 0x220a0085034a0000038141a0184940000070043403082800360e0500434626000000e0a0085034a000702932010a0698000007028021a38283814990098c281a71d83814010a06806e000711014010a00d8000e0500536141eb0001c0a00998281a64703814010a06824e8e07028da010a069c000e22028027d0d301c1c0a0085034037
  | 7, 1, 6 => 0x38146d00850c2c000702932144386981c0a008503461093838146d00850346170003814010a0f5b4c0007028021a0183181c1605004281a21b8382c0a008521c1a70003814010d00cc4c000003814010a0bd4000e0500474140d3000000a0086806155200382c0a0085034e8e0702802630a069c000e05004281a17b0001c0a00a1c34036
  | 7, 1, 7 => 0x38040a0085034c7b3703814010a069c00000d828021a01a8001c0a0085034706073a0146d0085034e1b07028021443869c000e2202808140d31b81c0a008503412737038146d0085034e0007028da012f0698000e05004281a40b000360e0505034126001b81c0a00a2834c3b0702802140d161c00480702802141eb038880a00850fa1a7
  | 7, 1, 8 => 0x1d838146d0085034e8e0738014010a069d1c0e0b02802140d3838880a008503412707110146d0085034e0005004281a018558000e05004281a30b0001c0a008507a12600038146d008507ac0007028281a018498000e008503403083039c00a4c804281a70702802140d0f424e1b0702802140d189c1c0a36804281a1eb8382c0a4c804281a7
  | 7, 1, 9 => 0x711014013185034e00471b814010a069800000702802141ea800000e01004281a50702802143b86824e000702802140d0f58dc0e05004288a0d38001c0a0085034986000381401318507ac000702803410a0698000e7402802140d3000000e05004bc1a53d8ec1c0a0085034e6e0702802630a069c00940d82802140d30ec1c0a0085034127
  | 7, 1, 10 => 0x3814015505034c0e0b02802140d205c000e05004281a543038146d00850bc1a7
  | 8, 0, 0 => 0x3814010a06941c0a0098c281a60702802140d04981c0a36804281a60702802140d00d8360e05004281a60003814010d00d4001b05004281a50702802140d1898000a0085034155070280214438698000e05050341250003802140d0414000e05004346251d83814010a06981c4405004281a6
  | 8, 0, 1 => 0x3814010a0f541c0a00850343d63703814010a06981c0a00850346164703814010a06981c0a4c804281a60738014010a06981c1605004281a6
  | 9, 0, 0 => 0xe05004281a5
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc1181ffff23ffe5ffbdfe3460840c78c1181ffff23031a31fa063c608c0
  | 0, 1 => 0xfffc1181ffe000031e30460634608403973ef7ff2ff0203fff04600000373f
  | 0, 2 => 0x3ee7fffffff00003fffff3e738f011216f1c72e702fffff042003403f7f
  | 0, 3 => 0xffff9181ffff2300e1cfb9ffffe0840ffff8101af5a233885083d863463840
  | 0, 4 => 0x39738f7ffff82303bf7bc78ef5ef84fdfbd919f8d18e1031e307e0776f4871
  | 0, 5 => 0xc78c1181fff821000000000634608400003ef7ffffc2303e5ffbd8e3c63ff1
  | 0, 6 => 0x3871001c0000dcff1e31fe07f7fc87fffff9181ffffe3031a304207ffff8c0
  | 0, 7 => 0xf97fef638f193f04a14bb98fcbff780fffc7e818d182103fffe46000003f7f
  | 0, 8 => 0xc78effe270e00000000fbdfffffc8ce0000007f8d18e100e5c00007fffffc0
  | 0, 9 => 0x3873e07dffff2303e5f40401c39b03e3973ef7ffffa2300e5cfbdffff97731
  | 0, 10 => 0xfffc1081fffa23031e344670001f73fc78fffff8f1823033e727e08001773f
  | 0, 11 => 0xfffc7f818f18e3000001b9ffcbff7bf3063607df2ff023b1e307e08001c0bf
  | 0, 12 => 0xffff71fdffffe3fc85080587ffe88c0f7ef71fc30631c3f1a304201c39c03f
  | 0, 13 => 0xffff9181fffa233b5eb5fe70000370038738e7f8d18fd03ffffc6773e708f0
  | 0, 14 => 0xffff91ffffffe3f80001b9ff3e608c0c68c1081f2fc02037ef67e78810800e
  | 0, 15 => 0xfffff1fffffc23039f384600c18c00efffd7f9c50a500c7ffc4007776f7f71
  | 1, 0 => 0xc68c70803063003fe5f00400c18c00fc78c7f81fffae33b5eb446000003731
  | 1, 1 => 0xe7ce7fe3fffce3c3e5fe04773e77ff11831001dcf9823035eb44600c19f73f
  | 1, 2 => 0x18310e1c2242023b5eb44607fffc8ce00006e6200001c00e5ce04700000701
  | 1, 3 => 0xc68c7ee230630038a14bb980810870eefdeffe3f2ff023f9f39ff81cb9c7bf
  | 1, 4 => 0x20426e61cf9ce303fffe46073e73ff0ffff91ffcf9c2300000bb98ffff38f0
  | 1, 5 => 0xefde91e3ffe002039f39c607cbfc0803973811d8d18e100a141b806bd608c0
  | 1, 6 => 0xffff9181cf9ce3c35eb446777ef48c01831ee7e72e000035eb5c6763c608c0
  | 1, 7 => 0xd7ac1081cf9cffc0e1ce00773e708c0e7ce11e072e70200e5ce0587ffe0840
  | 1, 8 => 0xfffff1e18d182103e5fe058fcbfc7800003ef7fffffe3c00006387fff83700
  | 1, 9 => 0xd7ad119faf5ae3039f31c601cb9c0bee7ce7fe00000dc031a31fa080004701
  | 1, 10 => 0xe7ce71e1cf9cffc75eb6467ebd7c8ff08108e03ffff23ff0031b807fffc8c0
  | 1, 11 => 0xc68c7ee3dfb823039f384780000800e2852e0604084c0c37af7fa7ebd688c0
  | 1, 12 => 0xe6ce7ee18d18e1031a31c2077ef7ff0fffff1fdaf582300e5cfbdffffff8f0
  | 1, 13 => 0xe7e0000dcfc000bb9f83403f70efde7fe1af5ae33be5fe05fffffffce
  | 1, 14 => 0xfffff181cf9ce3c4040004073e738f0fff06e63af5a3f3b5eb447f8000f73f
  | 1, 15 => 0x1831ee1e0000dc0060c63876340370010216e1dffffdec75eb5c671c39c000
  | 2, 0 => 0xd6ad7e9c0d00fd3800003801c39f73ffffe7fe1fff8e100a14981814297700
  | 2, 1 => 0xffffffe1cf9ce3035eb44601cb8808ee7cef1e200000000a149b987bf788fe
  | 2, 2 => 0xf97f8f1e3063dcfffff04200000370039720161fff8e103fff9c606bd688c0
  | 2, 3 => 0x6e7fffffe303ffc80587ffe38c0fffc7081efdefffbffc6387ffffc8c0
  | 2, 4 => 0xffffff9dffffe303ffce05ffffffff018300e01cf98ff03e5fe3c78000070f
  | 2, 5 => 0xd7ad9f9faf5a3f3fe5fe05863463f4fc68c1e81f2ff02fc000a018fffe3840
  | 2, 6 => 0xfff0007fffffe300000e3dffcbff0b0fff00e01cf98e100c58c05f7fffc8c0
  | 2, 7 => 0xfffff1fe0003003f5eb1fe07cbfc08ed7ad7f8180181c000000018fff8808e
  | 2, 8 => 0x7e00001c03ffc98187ffe88c0ffffff8000001c031a31c207fffc0bf
  | 2, 9 => 0xfffff1fffffefff860c63807ff8c00ffffffffdffff1e3fe5fe047fff94031
  | 2, 10 => 0xd12d011d8d1bfd3f9f39c600000070fe7c201618d001c039f39fe06bd688ce
  | 2, 11 => 0xe14e0161cf9fe3ffffc038784084001fffe1181cf9ce3ff1a3bfb8fcbfc0b1
  | 2, 12 => 0x39738f7faf58e300e5ce3dfebd0808e0000001fefdee3fbfff9c607fffc8c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff049f603e003efe03ed827d07db04018001a5f41f6c13f83ff8202f824fb
  | 0, 1 => 0xffffffffffe090a7ee3edeb0000000005f049f7f01f480017c127d82f824fb
  | 0, 2 => 0xfb609fc1ffc10003edeb52e530f2adaaedb403e003efffd569683f82dff
  | 0, 3 => 0xfffffe5bfc1ffc13f9fff96fff82429ffffec52a74a27796f167fb7e07f200
  | 0, 4 => 0x1f009f7ffeab7fe9769879d21d300953b513bffc1ffc102602369292a8925
  | 0, 5 => 0x538513adfffffcb417c1214fc07d200000aa5a5fffffffff17fb1082e824f3
  | 0, 6 => 0xfe755a5a0000034bfe3ffeb00380029f80fa401f81fc803f83ff827f07fb04
  | 0, 7 => 0xf80fa40003010b4ab16bb10fe07f600fffffe5bfc0ab413ffffb7d800009d6
  | 0, 8 => 0x18aa5a5fce090a400000697dd7dbde01f001f7fc1fec1017c1214ffffff2d
  | 0, 9 => 0xfe6ff659ffffffffe03e9007f3fbd2d01f001f7ffeab4b407ea97dfffd7629
  | 0, 10 => 0xfffa6853fc0ab41006144eb00055200018aa5a5f41f6c102642369800552d2
  | 0, 11 => 0xffffffff4b14c34807c007dfc07d2d2f66f7259f01f6c100640269800000d2
  | 0, 12 => 0xffff7bff4bf4c3ec07000797ffaa4fbf7ef73fcb46b3c35481448200380029
  | 0, 13 => 0xffffec53ffeab7fffebffef560576005a759e5b5815d803febfdef00e000f2
  | 0, 14 => 0x53f513ffffdfeff800004827fe2adf6fe004801f01f48016ed67efa912890c
  | 0, 15 => 0xf7ff73fffff4d3ee86288692d1acf0dfffffffe00a00087ffd5696ff2fff25
  | 1, 0 => 0xa40a600000600027e03e900291a890dad8aeda5fffef7fd481448202282421
  | 1, 1 => 0xa5da69e7fff4d3efe8bed8652e572f25a351a1b4b8083c94e144eb2d1fdf0d
  | 1, 2 => 0x5a359e1a0340036946140697fffffff00000000b40b3c1007c007d80080401
  | 1, 3 => 0xfe5ffe4ab44b2c32b12bb102d12cf0caddaede7f01f4803ff3fffb2dfacfff
  | 1, 4 => 0xac4aec414b14c34bf83fb0056e576f2fbffb7ff4b94c3c8002a9007fffbdff
  | 1, 5 => 0x1d001e7ffe093ee97298797f3ff62901a001b5ec1ee412b16bb10a9d000da
  | 1, 6 => 0xf98fa5a5ff9ef7dbfe956ef54c552d25e75de5b5be090a7febfdef7fc2add6
  | 1, 7 => 0x53a512194b94d3cbe8bed867dc7dbd6a5c041e55015480007000797ffff629
  | 1, 8 => 0xffffedf740144003e03e9007d07df04000fb7adff9fefd800165827ffd7629
  | 1, 9 => 0x53b513bffb1fcb4a972987900f000faa5cae5e408009003f87ff8280004200
  | 1, 10 => 0xffcff7ed4b94c3c94e944ef29d289de08108c03ffeab7fff03fb007dc7dbd6
  | 1, 11 => 0xfe0ffe095ba093ce872887900028904ac4ae4414894c083f8fff86a9d2890c
  | 1, 12 => 0xfe4ffe49fc1fd803f83de8256e576f2fffffffea74a277ab7ebb7dfee7f2f2
  | 1, 13 => 0x3f01bfe0fe0b7fc002ad8203f82dffaddaede7ef5ee77be03e9697fd7ffde
  | 1, 14 => 0xfe0fec014bb4c3cc06000697be7b9f6fff04852b74b3f794fd44ff8002cb04
  | 1, 15 => 0xfe3ffe1a0015480168967867f057600fe2ffe19ffffd8a7febdeef7f3ff629
  | 2, 0 => 0xfe2ffe180fe0b7fc2002300563d7629fffffffffff4d0a6b169a10d6057600
  | 2, 1 => 0xffcfffed4814c0014e944ef00f800fba5ca61e40ce090a6b16bb10a9f289fe
  | 2, 2 => 0xf80fb608b46b3c37eebed867f07ff0401f001f7fffef4b7f829a0029d280da
  | 2, 3 => 0x6705a5bfb9fc883ffc127dfffd34fbfdcfe441ffdffffbffd7796fdd7db0c
  | 2, 4 => 0xfffffffffb1fcb4bffc127dffffffff5a359e1bff9fffdbe8fef8681180d0d
  | 2, 5 => 0x53a597bca76a377fe73e9797f1fff0d5a059e09f3ff4bec00000007ffff629
  | 2, 6 => 0xfff049f7ffffd8a400165eb7e27f220fff5de5b4b94c080078007d7ee7f2f2
  | 2, 7 => 0xfdffe5f600000003febffef7cd7d2daff8fffadf41f7c100140010fff824fb
  | 2, 8 => 0x1a404003413ffe9a14fee2a0f2ff8fffac000b2c13f829a007ffff6fb
  | 2, 9 => 0xfffa69f7fffffffd68167827ff82429ffeffffdfffffcb7e0fe904fff82429
  | 2, 10 => 0x51a501b5fc1ffc12972981000000904a5c041e5fc0bbc13fe3ffeb00d000da
  | 2, 11 => 0xa1ca21e54b94c3cbffc169680080001fbaa21b54bf4c3eff83ff827c2fd221
  | 2, 12 => 0x3f01bffff54d36807d65ffa9d000da003000134bd4c3ebffe9a14fdd7d2da
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 360 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 360 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 360 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 360 then wireAt i else 0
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
  | 4 => 117
  | 5 => 1455
  | 6 => 2314
  | 7 => 385
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8a63033a887a051586c55458869199e885b179b37e78d0287d9a00c97c8b4f407bf51d9a797442f774a8bcf472b7818f6e3a3ccb6d1ea76c6c6a073f69ee931665979d306512306660069a2c5dcf9cd85c3d7aa95b86bc4b5afc9e8056c8ef74546ad80c52abf21d4723a7ed466884564237a4164139a77a3fd6a0dd3f1bcccb3e9147e93ac7af903a5aa8b338ed83b2312c96e12a77380d2a5510d1298dbfb42421ca5122e1cf3d1f8c56441f3235281b4eb9df1ad844231735e05a16256a9514e0bd251419a59e1310879911e6f09d109a0ce51080e8570ea33e7d0da872860d1760110c7bc81a0b472a850a8a722006d62aba047977d103872a4e0108bf3d
  | 4, 1 => 0xfd1c041cfa6d160ff7475245f71e9abcf4725bd6f373c568f361a0edf274e7ceeef3c26fedff70ebea8eb857e9da182ae7e8c028e67d2137e0a493d6deb3c423da8e6b62d9cf83dad9b2e309d98e242bd8509109d792e591d5bb37dcd45088d8d11bf09acff2e2c1cf5e13f3ce6ffa64cc1ad72fca4aa1a3c1abbbe0b74a590bb01125dbadfb0500acb3e000ac4680d0ab493db1a8010672a5036be1a35e88b2a065c2629f840e639ea554d0976fd2dd95a3a7e39408d88292e372248f143e488df0f9428dc1419a8d1a61358baddd468a6684e0
  | 5, 0 => 0xbe311cf0bb19ced0b8b8ede0b3cc4830af539ad0abc08540abaa2b90a505fdb0a4be34209f8ddaf09e191e009869dd4096c878e09170954090c516f08c844a6086cc2e0086431bf085c11c9084e64e00825970d080aa0e007db2a1507daad5607b6684807728c47071c92af0718c0b2071764590709f3db07088e2507055b1e05f5125705dc4b3205c2178d05488b2605472ecd04a667a5049f5ed8049c952403ce6b8903c308c103a516ea0388112e02ee189302ccc4c30299392c02838d600246cc4501c488b4019b6a8601956e55013e9ef50116580200dc438b00c41b5f00a512ed00849540007e9981005b8dd900386f0b003671ad0030bced0026b59c
  | 5, 1 => 0x15b63c8c15b1e6f21595c7f3158c81851578066d156765591557a94815412438152c6d3c152a235214eca90814c92a3114adfb3d148479d11468a5b2144a90d11431a549142afb87141ae66213e1290e13ac5519138cc3f912c0260e12739ed0123f16f6123494b8120e592911c2fd7811927a61117896c9112beac810f1d9f410abfe99109eab7a1084a09e10580fd0101f67f00fc36e7b0fa6c54d0f971ee90f81f41d0f7765150f7590e70f674ab50f60a4d10f565a2c0efcb8350ee284900edcce680ed408500e6816bb0e265a2a0e1a09cc0de1266c0dd5e3160d8561130d1cf7520d1c40670d0eeb570cd679e50cb1871d0cad2b430c8ccfdc0c3c7ebf
  | 5, 2 => 0x204f6466203092f920099c371fa75c6c1f83da8d1f6466551f2c7b9a1f006f2e1ec9d8381e2e7ce01e2da31e1e0af84d1da1bd1f1d9062c21d8610341d8351281d81dfcf1d7c0a5a1d12d5c81ccb14b41ca9c1c91c9180041c508e2e1c26db8e1c09ac3c1bfce4601bd5ada81ba367c01b79e1751b661aea1acecfa51ab612c51ab18cc71aabc36f1a9e4a001a61e4fd1a53729c1a39ff6a1a12333219ff7d2219dcfce019cfc02019ce4e4519c62962197c09bb193b39c118fff75418e51b431893d6e1187c5e111856fe0a1836846817edf79517c791a1179fdb001770448f174c7d3417411bbd170fc9e016f5d75516ed058416d7c3ea16cd1ff716587185
  | 5, 3 => 0x2a0321d429ee0b3a29a4c2702982b5fd28f4ed1728d9591628916db3284bc0c928214cd92815916327f29daf27da4106279a2805278a908227846ccb27700aa22767329f27430d1c2742167327325a62272c6706271e36862712336126d503bf26b7725d263ec34d263091e226240c7f260579fa25ee39a125ea69f325b720bb2574ae8d255c8b7625528f132542beec2514141225116833250f42df24dba2e92491251024624f282459a1812412e8ae23d7fa4623cf3cdb23cdc78c23c6cd7223b50936237020cd2343de86231202df2306d6c222ef809922a5ecc12292199c226a1a45222d7caf2206c737220571c921f8d436214f8053210b0bca209c71b1
  | 5, 4 => 0x33b8d00933aa9573339e9c643366952833640722332a316d331b080532d2a7e432c47d9132b2d37b3210d0753203f8c131cf614b31c273b031ac13da314afcf83147eac03135c6dd3102725831001e0830f008ec30dbebe330cea4c930c7ef1d30aa6833306eaaec303b7520301d3ca630116bc230046dee2ff90a432ff740722fdc1d5b2fd968e92ee96ff52ee62edb2eda32a72eba14ea2e822bca2e80cf712e71f93d2e6ec6362e6424262e597cc72e30eb002e19e1e62ccdbc532cabe9a72c7d70e02c4652192c40bd8c2c40b3102c3804e72c0fced92bbab1f62baaf4f12b9a21522b8cece62b242ae62ae341942ac522a32a8b425a2a708b3c2a3a1f31
  | 5, 5 => 0x3f9d29453f6e5bc03f61b2323f3415803f1efee63e5cd7173e5821fa3e5066413e412f023e29c0d63e25e0c33e013b013ddeee853d8c3a473d3211dc3cfe757e3ca8ab603c8d8ee23c8677a73c35c8183bb323993b971a1e3b5d6ec13b4cdd083b31443e3b2f438b3b148cd93af50d9a3a9b13ac3a927d093a8fdbde3a5add393a47260f39f7869439878f0439828b6c391ab2a938dc452e389f2b8a389b2aff385511393843a148383bc18337d6e06d379b0df1374a0905374149cf370830ba3704956c36d1f769368dfa69366a84f13658bbd6363205f6360acc0235bd13b135abb954359ee12a359da919356a32e534f1a2b134d4eecf345c4235341bc405
  | 5, 6 => 0x4af4a6884aeedd304ae440b04ad0ed0d4a23c92449b8e86c49841e57495ddace492282ff48be231b485b2519483a3e3b48261ac04821ff0047c04a504797a3dd47740098473b92dd46ed45a546ebd59346dccfcb46cd65cc46b57c06468a69ae4634c347459a373b456d3d13454952384541b352452ed569451f143f44d383ad44c56d7144a6bce644a5a2f1448589424464b83a4456728d43c34ee94382f125437def2542d8dd8b4291f958428b253a41eac3fc4190a223418bb47f416e73b74128ae59411689de40f8980340e9d58e40e8a1a640df8a5940ce6e0140cc3c1640cbe54640acc4454078433e406106653ff6164f3ff5ebd03fd6a0dd3fb85bd2
  | 5, 7 => 0x5762755b571bb7a856a6f8c456811df356792d5156438df556238002560b4e3655eeb5b155e07d8655b6f7f45594620c5530cd7c54ce1cf154a8f7c5548b13ab5421be46537b75dc5355eb2952e9da265281a003526dcd195262ff8e525fc89e522e8dbb51c3caed517b736e516f094b5159d4945117ad24510ec69a50f9b00050c182185078a16550756c974fc0cf8a4fa0937a4ebda82e4e8356524e6e1b224e6810cc4e6135eb4e4921e54d9e722c4d7a4c3b4d2f17ee4d2c34134d12006e4cf045614cf024af4cd2c2bc4c99d2834c7d7f2a4c78adf74c5972744c3eaa804c371a974bf3feb04be4a1a54ba711a74ba34cca4b9afef04b55bd074b354ec6
  | 5, 8 => 0x614df6b360c4513a60aff7406048cc3c5ff76d845ff6cc1d5ff63f215feded925fdf27855f7e55e65eecb1885edaddb95e3fcbe85e35d1485e13d5805e103a325df6068d5dd3f0095db79ffb5d674bae5d3b17c75d28b2145cf81ce95cf5db145cefa2775cabb3b35c8a9e7f5c58276e5c2ffc9c5c17f8565c02be105bc526255b991b255b3f74575b2650425b25076f5ab73fe05aa00dc05a7b25175a5608eb5a52b3df5a4f39bb5a464cda5a30b10b5a269b8d5a0f84215a0eba1e598c6b39597fceb15970125c5915bf0659052c2058fc4dff58e562285881b8745878d24c586a3e80583f5b11583389945809d13757c5fab7577a4fb25777055f576c9431
  | 5, 9 => 0x6ce71e196cc725c26cb3fa386c7176086c5eae346c0d387b6bf7d7036be0e16e6bbfc4026b1d5c006af3a47e6ae7457c6ab1e2ec6a8264456a7d04fb6a71dce46a479fdb6a3aa0556a30989d69c62e726996ca006968d015693ec5d86919de0968111a2b67f57a5467b819fc679db6b16773ae56675f8167671d4b446710f869667a19546645f157663e23e5661f34346615beb3658dadf2657c980c65353023652578e7651df9a26501ff4a64cda88564a5a4b1648bec4a64229557641cc645640fc43563e4f0f563da5386636c452d63388abd62fa092062e2baf562da059262b7dd6b627df7f1625eabf3619b80a461803a10617a3a83617184f461685531
  | 5, 10 => 0x79f08fee79ebcb4579dcb41b79d197a079bcdff6796b42e7795cc1db78e3229c78e3057f78780807782c20fe7809f9c277f4416977f4128b77b6f6d077a1770d7742a8a57729fe2676b1174276ab2e2f76a4cd2375d6e68a754e188e753ce9e9752777f374e7c10274b4580b73ffb00173cef93f735d69c8735bd5f0731f8e92729b3cdd72884c06722732da71f3e29471d6b342716c1472713146c6712f611e7122a41a70fe9cf270c716b27096b82e7017b66f6fc644816f5db6f96f031d546ecc378f6ec4a2536e9c74856e57eada6e5540ab6e01da196df65fbb6de1a0736dc144f16d6cc1456d5ce6cc6d570b066d4501cb6d413f356d3f36ca6cf22bba
  | 5, 11 => 0x8a1e361e89a67a11899fd8688956500889535bcc888cc99c887c988188030b5587e1ed4987da4f1787d66f0487b93fb287a06dde8739dd1686fc4d1886f95e6d86eaa68d86a26ca386033e9a85be787685768c3184fd6b4984e4b9e1849a76f5849776f2842609f78422b912841be748840da278837f56e78367708a8314845582d6f45782c85e20829ae07482707e5b81ea3c9681e542a581a269b480ed697c809229a98010d0e67fcef3077f88f4957eef005c7ec62b447eb6df7e7e6fb9847e4c54767e36a1b87e09304c7de298697d87a4fc7d620f6f7d5c629b7cc583ff7c957d277c89b1837c66e88e7bd12edd7b43812f7a98a25b7a0dd0b679f960ff
  | 5, 12 => 0x93c524d9937d1ace93679564935cbeb4931c13af930f9c2b92ffc169927b5cec9273c67d92579362921ad7a59200a40091f38aec91cb7cd29173d566917273a591320e3390ec211e90d4cb0e90d1d33890d03caf90b79f93904b9e86904a6a9e9047605d903036f98fede2758fec8d078fe3afbb8fdc96218f7660e88f1df77a8f1cbef18f028b4c8ee9e59c8ed4fbe98ecc6dd48ecc50a08e374c328e0ebc658db19c618d8b89ce8d49c8ab8d40b77d8d2535158d0c9a338cd0b5bc8cae0a538c9d5d2d8c6d65f08c4630da8bfcb5068b9791108b45f4018b442f208b2a65268b1f01f88b0b87278adc6c1a8adc0f108aa1f5d58a7c73878a3d3da08a214883
  | 5, 13 => 0x9f2061e89e8743b49e7b1cb59e31fe6a9e2f779c9df9d85c9dd9a8f69dba32a79db73b419db03e059d7fe4e59d5697379d0010739cf874c99cf1d4129ce8accf9cc3ef7e9c141aeb9c0a5b3a9bd98b619bb89c909b55c7a89b2fdae79adcb7519ab503549ab44b9b9a677ab69a2fca159a1df02c99e5ffff99bcc08399a1a5cd9993f0cc9985921c9979bd2798ee2f6298e1ac4398dc65ce98c8bccc989405d29825b708981c91719816c37d980aca3297ed138197626478974a8510973af86d973a131596f3c9769685af1d9674b61996748b9a962e0d6b95ec32a695c31d5595952fe6951e2a4e94d890de94af731c94a4808d9448b9d3941d6d47940885de
  | 5, 14 => 0xac2b221eabe11718ab469c1faa47bd8aaa1b0b5eaa1064b0aa0c9d34a9f2639aa9d28a77a9b8da7ba9b7d1e3a9a22276a9886485a953a7aea944f686a9063127a9018209a8e74e64a8c8a161a8b18771a8a7dc5da899c7efa87787fea8644863a8093907a7eddc4ca7ce5bb0a762b70fa6f25fada65db6a1a60a70afa6017e9ea5e2e6eba57c9232a542467ea53d7b5ba52812d9a4dfd5b5a4aa0ad5a4a87c5aa488c34ba47dd865a46cc67ea4251f98a406972ca397a23ba38b1075a3042003a2cc9c61a2a1757aa2879a76a263416fa2590b5ea21fc0fda17b2764a16eb25ea143ae8ea119c65ba10e0590a0dd3c66a0a43850a076e7ada031ac349ff5a5a9
  | 5, 15 => 0xb5f0fb7bb5e6c22eb5d83e84b5d4a247b59d7904b593b345b5872e0fb5579fc3b527cfacb4f5239bb4bfed46b4b47112b49569eeb43689f7b3cd4378b38fb37ab36ddbcbb31c87aeb2f47775b2e5034db2cd7329b2cb6435b2c71957b299e0b0b2872732b2815ddab23bce8ab233a55db21f0679b1f9df82b1f07145b1da0d15b1cc5320b1b57cb4b18bd4f0b187784db16bf7a0b0d084d7b0ca1e29b0a7ef73b08d59e8b061f4ceb0261a32afeede4cafee0469afd2318caef77216aecfcd55aeb55deeae808008ae5d1749ae5773a7ae42e3a4addcae58ad8eb27ead817cadad3bbddeacffbdbdaca2af31ac50ee35ac4e24f9ac45aaf4ac3d80daac2e51c0
  | 5, 16 => 0xc2bf32c0c281578ac25da5e5c2462269c227f3c6c12493eec0e3f7f3c0a6a198c09cd7cec0912a16c06c6a80c05334d7c0455ddcbfd60f93bfb70f65bf843923bf703f52bf140ec4beea6b0dbeab8388bea700d2be996d9cbe6df38abe5b92aabe59e679be5680a6be517e63be3bf631be05da07bdde2131bdbfbcf3bdb95293bd4b3551bd46b1c8bcb8d3febc8148d7bc02c213bbef25bcbbbd7a6cbb99d1c1bb73e4bbbafc4b32bad3905dba81c836ba7ee656ba10c961ba0c1aefba05d4aeb9bf6313b8e8aaebb8bf3906b8abb842b8a7c166b8536521b84d02c6b7b6f7bab7b66fbbb7a37c07b757434cb73f4de8b6afebd1b6765021b645b952b5ffd0b2
  | 5, 17 => 0xccc51296ccb1b2d5cca7e344cc7cd871cc78ec61cc715bb3cc558654cc2db919cbed4ba0cbeb7a7bcbe98a3dcbcc1c89cbcbb506cb7e50c5cb79fa0ecb4ee9bacb32f7d5cb30c45ecadf3827cab821bbca47ce62c9e564bec9cd882ac927e1f4c8de762bc84c02f2c8445b93c83201fec7af0354c788bfcbc7555c86c738333dc71b5e61c6d3e637c69ceb4cc6910d46c6843553c672ca39c612e03ac59b6982c592c735c5835cffc5615cc3c53f4560c51b144fc4fb41abc4b91d6ac4697b8bc444b17ec42d23a5c42bbf96c42865c2c41c9f2ec419d1f6c3fb8393c3db8696c3d4d2d2c39fa786c39742d4c3764af0c35e5d16c34de283c320cd18c2d0c810
  | 5, 18 => 0xd7549377d743bd95d6ddd652d6c6da1ad6c3a2add6a07c95d68a58e0d6506591d63588d8d5e8e337d5e02c13d51c914fd51b8a1fd504799fd5044900d4faf237d4e7164ad4b5fd17d465047ad44682d9d4199aaed40b6283d40a61e4d40644c6d3f12eded3c0b8aed3b52853d3b39ee0d36662a4d362b168d340812fd32622a6d3170cbad3072858d2b72081d2764d4dd213d8a7d1ff282bd1cd20ffd18b5db3d1649fa7d13b6116d0ea6b57d0a7d33fd080232dd03b7fc0d01ccadfd01c007dcfcab2a2cf3c57f5ceff8b2cceeabd8dceae209cceabc93ace954822ce15bf41cde29e61cdd69838cd867912cd7b6d2ecd694bbccd21186acd0c2d57ccf1f9b2
  | 5, 19 => 0xe154832be0e4f9c8e0985b15e085f5a2e063eb81e0612402e04c00f2e0363d5edfc74044dfa4165ddf7869afdf76dc14df2062d2df1a8d94df14c43cdec7b3e5de5449d4de1c2a45de1adeafde1956e9ddb87ce0dd472ef5dd089a76dd06e41cdcfe6a17dccca1f0dcc93057dcc92739dcc2c6c3dc9f196bdc92d2d5dc45b1a1dba5e233db9230abdb6359abdb2301e6dacf4a26dab72713dab1c0e7daa4a9c1d9f00b22d993241fd962c637d946fdead91c54bbd918a43ad90e9cb4d9092c10d8e18b5bd8de21a1d8c8e182d8b524c4d8b3c86bd8a1bf30d87cfc15d877f050d85638f6d81b6dd1d818a8f8d80fb934d7e9ca7bd7df793dd7c2b6bbd7889b89
  | 5, 20 => 0xeaf91441eaf705d5eadcd230ea858955ea6b35c4ea623ca5ea2f2f39ea2da5c6ea0f4d80ea099484ea04ff2ce9e6352ee9d58ce4e99ab379e97d4966e9429381e91e897be913c32ae84ff85ae83c277ce7f1136fe79e3ee7e74edc79e73f7aabe6bc515fe6b09eb4e6a9030ae69fe62be68bc8bce67ad21fe66be305e63d1832e60869ede5bae97be5b627e3e5aa411ee59c9ec8e5812b16e572aa0ae5658b3fe561df82e5618372e54b0d9ee4d04130e4ad1e47e4397daae40c7ddae40a2998e401531ee3f24a35e375e746e35890d4e32b6c27e32749bbe318f10be30bf04fe2f3023ee2790eb5e2403770e21630dae1b76c4be176d347e16fa8fce15ed98e
  | 5, 21 => 0xf63f3f30f6129f42f6082b6af6039bc5f5feb33af5ec5bb9f5c073ebf5b5ef63f5634796f47b33def4703d66f44269b6f41c262df4171c39f3ff0570f3aba2acf34d1df1f33ddc4bf337b671f2f879e5f2b854d2f294aae9f2894d3ef2582b2bf254f7faf22f94fbf22ecfe4f22a6170f1b9e314f19b1b2af141aa86f122ceaef0f8d30df0ce5474f0718f88f015dcd4efd1f53befaf8be6ef839a6cef6442abef294609eec746bdeeb8823ceeb10d4bee956347ee77f196ee1e4ff4ee1aab53edf2be0eed044ee7ec7ee5abec5a3dc1ec567c1fec4a75c7ec26b915ec2358e1ebfb653febeaa084eba14979eb9eeddbeb8c123beb61d8f9eb611d30eb2843f4
  | 5, 22 => 0xfff7504cffdf19baffc95ef9ffb81954ff5cbfffff4e0745feff6cf3fe6c6ea0fe608761fe29215dfe23c07ffe1d85b9fdf483a3fdbfdd71fd7dd1b9fd76d5c7fd6b814ffd13898ffcf704affcdf1599fc7fd025fc6186b5fc047829fbfb31fcfbc0e648fbb2b72dfbafedf1fb4aa211fa81412dfa69cdfbfa571f74f96b326bf9689343f9569313f93b1d44f904c215f8e2aba7f8970279f87ec5daf8417eeef7af311ef7774fe2f75bdc30f7472486f6e4279af6b07824f65428a5
  | 6, 0 => 0x7658a98073894f40728131f071d139b0719914f06e1f1a706dd16ef068f01cb068ec322067421f706647c4d065caa57065a08fc0639c076061c78fe05e46c5f05c2aad8056e0ddd0547c13e052c7e41051a409904f7d9f50451adc7043958de04356f8b042a54d80421002003f2196303aeef7703ace9f2038d2775038b78920379f70f0322b61c02feb67a02faf5b502edbe8102e5302b02e2a5cd02d9c95502c4d18f02b7d74902aa0c8c02868c5602849bf1028215af0267e20a026299ec025a554802524f20024a52df024021a302103725020b9a4601d0fbc6014cd4d70138de8101035ad000fd529700c943e90099ec3e00804d26007a1d53003c1023
  | 6, 1 => 0xef8dc560ef334090ed4e76f0eaca0b00e89c5a80e7a930c0e6e92b60e50dca60e3f67e20e3447020e0d4c800e0315ab0de13c5e0dbbaf710d9f17bc0d8586aa0d1a1d7c0d04092e0ceb1d0f0ce9d5890cbb60dc0c988c310c59e01b0c531c0f0c4bebe70c22dc7b0c107b9b0c0ecf6a0c087ab00c0667540bdba9190b6fd4b10b6d44740b1153dc0b0410e40afb9ab90afb958d0ada0bf50ac680e60ab5c2050aaf61a90a89d50e0a79a3b80a5f70130a3b91c109fa3b3c09d6d6580993e68309819c360923acb808e20f0808b134230893e0840834875a082d8bcb07f3401707ccfd6307c3c96307babd9f07b0d1530790ff9c078eb52a0778d18a0774c636
  | 6, 2 => 0x14a6b23414928863149093151488cf28147cded8146a5a871464d7531456cb2d14422eba14233d2f13d1ffbe13bddbfe13a727fa13a671bc139d012013665c52135aae57134adb4e13478ea8131c91971311a6fa12f7772312e3b30e12de0bea12d1e0df12c3d84512c0260e129b6c74129ab981129422fa128b312f128b17b51289c15e1221a5af12150c1a11e967e211e3722f11d05d1d11b06c8411a9267b11927a61112ba981112b33e11114d17910e61e5710aca41e109c79651093e5501085cab81081acad10710c501056e1ad1040c136101e6653100861690ffb0b5a0fbf841b0fb2b18e0fb0b7560fa80a5c0f8070a30f7a2e670f79bc6b0f663cfe
  | 6, 3 => 0x1ccb16c31c80c3171c719a5f1c507f9e1c4a31131c09ac3c1c06c4fa1be382bb1ba8a5fd1b7927b61b735e5e1b6ab4221b58d5fa1af3d06e1ae3feaa1ae17c581a79fb871a6cb3971a5d71ed1a5c81601a26f0d81a20c6051a083ce519d0cf3919a2349119669dba191b49bd190cb4d518fb72f818dd5ed6186f05ca1869743c1857a142184f4097183ddef7183709d6183639331815f6ca180b7bd417fcb75317f654e017ea053417dee741178007181760dd5a1701ef7216db599e1635af2f161eb1e0161751111609027315f2d63e15f1be4115f03fb415bb4e96158e7f7715704800153da8bc153820cb15325773151d80a2150df7d614d0475214c26b9d
  | 6, 4 => 0x24054e8223ff544923d2b7f323c3c73923be23492381a42c236d2b7b2363dc6f2360eef42352f7d6232ec2e2232401ed22eca31d22d6976a22afdb2822526ec02226e0be2219ed6b21ce839f21922d4c2175a19f216b3176216887d121546d8521446e7320e98ec220d976f920b8d2fe20a8a071204943d020430dda202c1dbb2007f8ec1fe6b5b11fb4111c1fb2d5b11f94281c1f78f0c61f68c05f1f5e2bc31f3d119a1f0894881eee072f1ee83dd71ec5ce291eab9a841e99ac8a1e7db42c1e755f8e1e719cb11e37fce31e1730151e0dac9b1de3db901dd0f9471d83bc4a1d7f9b931d6589f91d3aaf421cfc4fc41cf6de961cf4bd0f1cf26d4f1cdd3626
  | 6, 5 => 0x2afc17e62af25ba42ae7f32a2ad5789d2aa13bac2a64b44a2a5ffced2a4c06a42a2078a229fa9a9229d0300429ca5d7229c4b64e29b01c5229aa82a9299b7ee52995caff2994f043296f80132958e5ce293ddf2b2932dee32918429c2903c84428f42f88289bc23e286f4102283f0ffc28174bb7280eff9627f4cbf127c316dc27b801ee278a0ff9275fe89d27480d1027356428271c0dcb26f831bc269ee0c22697b065267dca732668b15c2659db282600daf025e4cdf925de3ba025dd97ca25cd91e925c4d8fc25be35cc25b7860d259976df25779fac2551af39253475ce250c73f124f8a68624dfcbe024da81442485f879246101f72441599a2422b307
  | 6, 6 => 0x3222ace3321fc0c231e70e6931c166cb31b7271b31a73326319541473179e0ab3142d1e931400558313e8e2f30ee27fb30d2d2b930c95f7630c3cfe930a7eb2f30a103d830a0eeab3091e62c308a5c5c3082f97a3077d63630595bfc304fb5b52ff7381d2ff01c9c2fe8f6d32f8be73b2f7892332f0197892ef120302ecf6e292ec9477d2eb53a842ea3e0272e8679302e4a58162e3c89342df2fc7d2d9a67e82d86e4872d8034432d76b1fa2d50989c2d4c67652d46ea762d45653c2d2b31972d2776ff2d0dfcc72cbe81932c85b1192c8258a42c7c9cd62c7156e82c30f7972c0932c52b773d792b66a2db2b5bf8922b4844bd2b43082f2b3cff572b02e9f0
  | 6, 7 => 0x399e8c80396af5ab3923ecd938dcc86a38adfd3238ab704c387e545b38758c22383e76c73829019337f33d3e37e28eb737b848e437b403e4379f8a16379323e637861774373da6e4373b4be5373232573712c81f36f77c7236df430836db100f36c8ac1b36bc5c1c3640c8603629c272362910ed35e4755035d8c40735d155d235ce07a03596082735761ae2356e47c0356a32e5355327d83530c744352746e63525a16a34c7543734b93686349cc1f0347e1a98346e054634216b303420cbf63415e35133bd52de33947e483385ed6e336fd26c336b10d433280ec832f8521732ed6f5e32d7b03e32a7617632798afa3269d17832620738325e87b6325074d6
  | 6, 8 => 0x3ee8828b3ee03dd33edd2d4a3edb76553ed527903ed13aa53eb4265e3eaf552b3eadbbfe3e6ed2d73e3d11b73e3823683e3400fc3e2d32783dc764fd3dc354213d8e9e233d8d96303d6474d73d5804fd3d45e7bf3d38835d3d22f5d73d0dcf9a3cfd63073cfaa5c03cf994a23cde2efa3cbf984d3c7c076b3c7becc63c6dcde03c65f63c3c593fc33c4f2ad53c31eb7a3c24ab443c09048b3bdaf3293bbf7f773ba7a6ff3b707c193b6ddb433b684dd13b661e5d3b3ad8373b1cc0ab3b07328f3aff7c4b3ad997a03ad370763abf21833a8d079f3a537ce23a08a31839fa50f839f8035d39f79c8639f23b4439e84c7839e241bd39cf7d0b39ccfebc39a8d4a5
  | 6, 9 => 0x44bd18f344a985df44a48c88449daf36448f884c448b570744849bb6446534ef44608fe24452930544375dae4422bd2643fa3b2943c1a66343bfdb5243b39c2b43a5387d43a144aa431d83034317a1fb4307075d42f0cf2f42cd513442b7d83342aea5704294631b4287af7d42796b1f4273d359421e066741e0a93841d80bf841d0822441c0932841a72548418c2a68414b5eae4148397a410799a840ec9f6240d45cfa40b6f85f40ad62d64099792240724280406e0ea34062441f405b37bd402e03a24024898f4017fba6400b34783fec254b3fded4783f6ecc053f5ae55d3f4634eb3f388e703f36bb893f2c01463f2af5043f1c104f3f0767eb3ef5a9fa
  | 6, 10 => 0x4cda2d654ccf06594cc417924cbff9c04c7553514c72ba304c6993d84c2d47ee4b8931344b8237e74b7d66b44b7967d74b74c6624b739e7f4b34b85b4b046ba44afefb4c4ae228234adeac7c4ac2b8084aa7bd6e4a938cd349ec9e6449e47ad249cdb59c49a9e39049991c8f498b725249525edc49264d2749186f3d48f7da3448cda31c485a2736484d69e9482834e2481fcb6d4801efa347cf14f847c0091547a67adb47979c9f47839132477f15a447685976471d7c3446713f034665aea84648b6604633aecb45f286e445f1fe6245edcf43459eca234599d24e45613a25454d86b44546c632451c04c144fb852e44ee119c44e82dfe44e3961644c45efc
  | 6, 11 => 0x55277538551d18f754d17ba054bd771654b49f255496adee547163f55469821c54685ffd5445d5f35426dc2953a251f453605b7c535d364852ed418a52d6de0e52b83929529df5e05283939152830b715244153c51fd2d9651f63a5951d9c0a151ca9d7851a7f7de519c30a3518a336f513cfa1f51295db3511b706f511544f25104d029510302ff50ff06d150f0732350b6276f5081adb4506b0407504983f1500a973d4fa054fb4f87eb1f4f81e8c74f7971a54f7878a04f74c6f94f3d47dc4f3ae8a24f08f1d64ef387e64ef2d06d4ecb40f34ebb82534e9be9574e6135eb4e0dbc164dff5d574dd5ab314dd508c04dac393d4da67fce4d7224184d1c2f5d
  | 6, 12 => 0x5a6a74535a66700e5a3b399e5a184e0b5a0c243459d5803459bf59a759b10f2f59a155e65996289b59852fc0598100db597d5644597b0d7f596685de596171bd595391c25940cbb9593c85445935d89e592c19015928ac5658f3720558d0eeea58838d085878d24c586c49c8584f76b15831a0ef5806309d58031bdf58016ae757b8a32957adc6a057967ad1579650525769955f575f278c57501069571bd677570672f656da9a8256d68f2e56d215c156baafed56a4f5cc568436f956811df3562d80d856120ec85610faba560c8b8a55f7db2355e3307255d4ec4355c6454555bb010855a6082c559afae6558f964755816ed15558d2bb55557d3b552838bf
  | 6, 13 => 0x6207ec086206cb2961e360a161dfe47861aedb276182b0ae61116b9b610874d860a143f9608be7df6078db0660769a71605c66cc605957b4602887c1601bc7b65fe86d305fa94c655fa87c915fa278a85f8130e85f77e6695f4f10655f4c157f5f3ac7d85f12804e5f088e455efb10585ee0d3b95edbf75f5ed6a2bf5ea031945e9ec8ac5e60e78a5e1788a25e11a3855dd006335dbdb6de5da6b2e95d9bb3655d9831195d796c975d5db0445d36dd0e5d0008a45cf08ee25cdfb58e5cd8a8c65ca889a15c6d2bfa5c4907235c3e13b85c134cd35c051cbc5bf093045ba866b65b8e33115aedabc05aed57d65aeb2a485ad129585a82c2c75a7e8f6a5a70b92d
  | 6, 14 => 0x686675b8685ead3f6816cdee67f6660767eee85b67e92cd567db46af67d0cec267aa494b67833736678028b067302e5567224d49670a1a2366efac1a66db71296694e0be6682394a66795c2866643a24665eb0ee66443336663d22966633f6ab66314702662cac4b6626aa26660d30a965b9d90b65b74ec265aa275b6554c3f1655387396546e45064ee17b564d5594364cf7c7064bbb32464a1ee75648bec4a64518c85643343a3640d5a7663ef90bb63a47331638cc47f63850627637edac9637e0c0a6370e90063602099634ab0e4633a00a66317582163069edd62e99f1f62df0c4362cb243d62bc774f628f1b65626de0956260123b625a48e3622f81c6
  | 6, 15 => 0x6f7eb70a6f149ea96edab9be6ed249926ebff4bb6e9c74856e913a6e6e846e916e5e0d6d6e59f2806e515aa26e3686ba6e2182756e01e2966de3f2776ddf7d246d9dff646d98b7286d6cc1456d38c37e6cfda3286ce36f836cbb671d6cb3a3c46cb204806ca4c9906c71e2096c6329846c379b826beba3996bbfe13e6bbc48866bb0314e6b900a4d6b688df26b56a6106b454bb36b4302746b38a7066b28dedb6b28cecf6b07bbb56aebf4b46acc3b5c6acbee926abf61a46ab37c8e6a93e0096a8eab5e6a592c6b6a3ab64769e3424769b1cd5169935443699035ef698cbdf669428e05693b3d8368c866b2689c62f8689b1a4d6883b896686e7dcd68691f81
  | 6, 16 => 0x76b32d59768e4207768698b676667bbe763754e57631757b75ed9ceb75dccb8d75a9ceb2753af60b75312fac74e14ff77491a27e74750f09744373fa742b5d2273f3ac3e73daa09f73a32292738aae6573850aec7337481f7332d73f73151e0e72dbea2872d7a69572d0caf772c8d0dd72c42bd072908bda728e10427289154e72890b7a726ed7d57260bd947259347572460e0172358e08721dff1972173819720e8a7271be67f071a76569718ce337718904377182b07d71727038711da4617112412d70f3f64470f01f9870a6376b707063c67055466d704ddb79704b57ba704ac9f67036e84f700bdeea6ff960496fe503016fbbb0286fa1acd96f8fdf3e
  | 6, 17 => 0x7d76d1867d0acbc57d037fe97d011d587cd89d097cd87af27cb261947ca69fac7c9b17cc7c89c1b17c6505f17c5eeb5c7c5c37947c57efb77c31c6cf7c26e22e7c209fc67c0bdf027bcecad77bb315987baa4fd47b8fa49a7b67b55c7b5e6baa7b0cbde97b0498437ad112b57abff9647ab15fc67aa86fcc7a847ae57a00701c79f9b19779ed0b5279d7151279d197a079c4b7ca79c3ddef79bcdff6797f7b04797c8e8f795ca8d879479c0b793b3421791f18da78fd47dd78e6e9d878e42bde78d913d778d1490b78bc811878b39ca4789968ff7890086978402b4b7824b799780bd4e177a5932a7787ee5d7732cdbb77276c6176d66db276c1ada476b3a45a
  | 6, 18 => 0x840c3d0f83e6eee783e44d8c83d77f9683ca19e7838e6bfb835d7669834713e6831070d082e791ee82a68ba282927fc48289d7c0826cac61824f385682092a6e8202ddc981f9508681d0acf681ac4a3181a60c0881a2d5b5818189ba817c5df3817402fc81622a4e81596099813d4923812a14508118f01380f1761f80ed3c3280d0ba9e80cff0f680b7963880acfaac808ee2d0807eb3f87fee1fdd7fc4d3b57fbd10297fb17ead7f8b47dd7f7bab317f60c37d7effe5e97ed0f99f7e90d4d47e7cd80e7e7381b17e6d27037e6c312f7e3954d47e36a1b87e229dcc7df95a5e7df05e117de484837dc654b37dc32fa37db867707dac29637da826697d85b8cd
  | 6, 19 => 0x899939578998297189883cf18977d4188963fdcf89334fc0892f9395892a72878926014089199d9588fd2e2288f127dc88e8debb88e0a702888e0fcd887421cf88523ee1885206a287f9c48987f5aaef87bf03ee87ab35d087a67bc5879d8a7b878a28218784056b876d137d876a4c27875761c8873c77f5871085f686f9889486ef5b9c86c7693786a5269b869f6fdc86912e1f867ca2528661dfde8654147b864d2bb986447591864426f9863cd907861e251485c865f985a4927c8586dd6a856fbffa854f6d11853e63e685208b25850fd915850518fa84fef1f684e8e27584e6003384c2d98484b257af846e4d5d8453c72684276a23841f6de2841657e1
  | 6, 20 => 0x925a8be2922f1a2c922bfcb0921f99c39216c31f92096e9e92029aa091c540df91b2bb24919f84cf917273a5915d44789158376a9157091c91225c20904e32cb904b9e869046e24990358bef90177f6f900a9b2f90044f628fede2758fed9ede8fdcac138fd40b788fc35c1d8fa2b8c98f8803a08f79c49e8f4f58648f136fe58f028b4c8ee8fe808ebc592e8ead6ab58ea7a15d8e9ebe7f8e8440bd8e71dd088e41026e8e36e8ae8e1534ce8dbc46ae8db0d2218d8b89ce8d8500ee8d6a55b48d27fdf38cef5f288cbf682a8cb15bcb8ca7b0b78c5f2bff8c2c90108c136e5c8bf2a1508bd1c7a28b9791108b0b9d198ab9d66d8aa7c4438a9a18e28a3b6098
  | 6, 21 => 0x9999b508996aad239964d93b995825ae99429d07992c90e2992906e1990c615598ca0cb698afd91198a98f79989ee4e497f73cbf97f6f82797dc3134975fa1be9712c3bf970843d396d9d78796b27d6696a0ca2d967bcd379678d7019661eed3963660d195e1e5d295df16b5959c931f9553dd509553c75a954c8cce952e211b952a056b9528097e9500d32594cf060b94bf93e894aff73d94a22e9694a0be849499093e9491b8bc94855461946a64f7945ca843944b55b4941ee1eb93b0ee0093a784ab938a8ce9938761fc938503d9937d86cf93679564933de6cb9339a36f9322260492fc5fa892e1194e92e058eb92a7c53292952360925ba5d7925ae5bb
  | 6, 22 => 0xa3c9ec13a3a39ea2a3a2d0b4a367dc5aa2c5d619a258f19fa1eeac36a1e4af07a1d8a463a1d6a737a1b11c38a13b8999a102bb4ea0f3c04ea0dd3c66a09c5871a0973221a068c9fca022b60a9ff26b249f8d5ca69f797d319f2b12ff9ef576069eee28b59eda41989ec423c69e9cb19a9e994dbb9e84cc2d9e5b66339e473c2f9e3895129e2d8a569de48b7b9de4530d9ca746bb9c851e639c764aa59c3591ce9c1d69ed9bf11e219bd322d59bcc267e9bc66e799bb4d83c9bb0f5319b8a4ee29b84fa7f9b70914b9b62e95b9b55f66f9b122af09afbd0309adf2fac9ab4e8d79a7758d99a4420cd9a40ccc19a323bf59a2d96e89a0bbc8999f3937199a8e7a1
  | 6, 23 => 0xab07f9e6aaf06b9aaacd86cbaa84bb06aa7818eaaa729218aa3587e2aa0168e2a9fff9b7a9dcee0fa9bc9208a9b7d1e3a9a815d2a9a22276a96ded2ca95a5fd1a94abf2fa912d827a8f34a0ea8db3933a8cd4cbfa8c82c7aa8c598eda8b855a8a890ca05a86f2bc3a86c28d1a858606ba836089ba82ef62ba81d6156a8114c97a80d4836a7f5426fa7ce71a2a7bc178fa7b6c8dca790898da78e46f7a7704c53a741542aa724fb4da724c88da6cc5421a6a2efcea69a4b19a689632da66cd256a644f84ba5f7186aa5e2e6eba5df51eda5bd910ea57c9232a5529726a542467ea4fac524a4b6ada2a4ac6f83a496bbefa4943c8aa4066c4aa3f876e6a3d546d7
  | 6, 24 => 0xb1d77e48b178269cb14e5d99b14dad36b118545bb110cd9bb0ed73aeb0da472bb0d47dd3b0c206e9b0ba74b7b096edd5b06cc65cb036174db031a606b0177261b014c865b0102358b00a894bafda9846afc61b8aafc4ac7cafbb250eafbb20acafba9224af9d0848af7c8c01af6a0ba6af632fa1af5dab68af47cffdaf4377c3af02dfa4aefb2d1aaef0b1b2aece167baebb7b91ae9c90d0ae793a2bae26139fae23c967ae2366cfadf36482ade83529addfc9e0adbf038cadabb50eadab2812acd7d067acd213b2ac668bd5ac3a71beac1b7ddbac080036abf60a47abee60bfabbfa781ab9bb8c1ab88d8faab52ddb6ab525bfcab4e769fab229a3dab154db8
  | 6, 25 => 0xbb3a4e59bae2498dba987244ba9306c2ba750d60ba700d75ba4ac349ba43f2f9ba0a02c8b9ebfdb1b9c85841b9c7af9bb95e2719b93c8a41b932178cb8f4878eb8e470deb8c41bd0b8b12a81b87082fcb860bf69b85fb9fdb831edecb7fe2bf0b7fc88ccb7d210b6b7c64a27b757434cb6f53a3bb6a022bfb655d6a8b62e8b79b6176c05b59fecddb57d81ceb579b022b56e4836b5529fa2b5235ed0b51c3b62b4db6847b4d44326b4ce5c24b490506bb480edc0b47cc99db433a2b9b4196f14b3fcfd5fb3f30cd6b3eb2decb3c0ed24b3b3557db37ea86eb379efe3b36f9c8bb3590112b35159b3b2f08628b2ea1914b2d2b1f8b2b6e83bb2872732b24a5b15
  | 6, 26 => 0xc1dd144ec1c3eb7dc1a05e39c1975700c16b656ac14adb26c14286f8c11fe3b5c11252b9c10f4358c0eb23b1c0cddd6ac0bc9d5bc098f366c0912a16c07f6a4bc07e482cc05025cebfc19d01bf98b147bf731e77bf6b3dd6bf358e79bf325c8ebef1a836beef13aebee62fb7bee0e5c1bedddd35bec75a7ebeb3b7a9beb385e3beab8388be98f3a0be8b537dbe79552abe4f6e8cbe4b8545be36d424bdf68c99bded3fdfbdcc9f60bd1cf6b4bcc24789bcbbc260bcb645d6bcb23095bcb044d5bca837e5bca6b1b8bc67f6b4bc5f6c20bc5958d3bc411a1bbc2b5e53bc1a977dbc12dcecbc0a299cbbf840b2bbced012bbc75647bbc0772cbba247ecbb63feb2
  | 6, 27 => 0xc90f2ba4c8f59dbdc8e6da34c8be71d0c8699e0dc84d8b4cc7ff1462c798904bc771409ec75caf4fc719f47bc7034005c7011277c6fe0feac6e3dc45c6d2449bc6cc7b43c6c9f784c6c902f8c6917947c68e76bcc67ea0e2c5eb6863c5dbdfc4c5c844b6c5c4934fc5933e73c56bdfc1c5595988c53e9485c5095a34c507b4c8c4f4be94c4ef268fc4b37747c4a0223fc4897f23c4808260c4655ee0c3ee897bc3e7cfd6c3acbcdac3a59d27c36e3448c3622543c35e5d16c35e1d13c35ad4c1c31b7085c2ec775dc2ebaf5ac2e7fdf0c2dcb4abc2dc60e4c2d2d611c2aa6df2c29ca9f3c2991117c281578ac27b511cc2663a82c2436907c224e873c1ead472
  | 6, 28 => 0xcfed6748cfe2b0facfd13db3cfaac634cfa32553cfa1ef83cf806002cf7bb6f5cf640531cf5f9bd6cf4fe8d5cf49d18ccf3d8b50cf3b20e2cec87eabcea3e96cce821298cdf50f7ccde21b2ecdceeffbcdcb7877cd80b47fcd7ff2cdcd584618cd3761bacd242b7bcce8681bccada780cc7d14fdcc78cbb3cc3cf18ecc286e7ccc274cf7cc262de7cc17f295cbf24d8ecbeb7a7bcbe29745cbddff2ecbdd550fcbdc7b1fcba260b5cb95e87dcb6da7facb6d95a4cb1aa7e8cb18328fcb16f860caeeea85cad0e089cac47baccac213c4ca724c08ca2edb65ca278bb4ca21c25cca1328bec9b1bd17c9a42ffbc999aa00c98e72efc96698fec94157b6c927dccf
  | 6, 29 => 0xd6ba8232d6a9c838d6a57379d68a8424d68187d7d658cf6bd64be80ad5e42c3ed5a63e89d596d63ad592d5bdd58f3808d5602175d54c997ed524c984d5242f81d4dd58c8d4bc7406d48167f6d477fa28d463244dd46186a7d44aadc3d44aab6dd448c851d437073ad42ac0d8d3f12eded3ebeed9d3d01655d384820ad3806238d36f6b70d3461684d331015ed32be2dfd32b7522d2d6bba7d2a76b59d275f440d263e949d25c12d4d25a1b65d24f5fe6d24a663ed1ecb60cd1cd36f1d1570a06d14fb27fd14d6e1ed11b23bdd10d0da8d1031aafd0eaf6edd0e144e2d0d5cbf4d0b5e15fd09dab2bd08bdd48d0890f6dd0660497d04ffe1dd049a12acff31c5c
  | 6, 30 => 0xdbfaeb30dbfa20bddbdb365fdbb92cc9dba120f8db9018d5db7d91c0db7670e9db753754db6b7f7adb692d75db6390fadb4eb082db38a8c2db035482dafec198dac4321fda8a4d34da6f8831da62f344da224ee1d9f00b22d9d115ebd99d9163d99385edd98f109ad97621dfd95ed546d9590bb7d9389a88d9252b6cd923f0cdd908778ad8f9f269d8f91811d891550bd887ca38d8756ed8d86d1c1ad85951fcd856dec6d85638f6d83f1e57d815588dd8108609d803c9bdd7e64418d7e0be15d7d63174d7d39b30d7d31f0fd7c6197dd7978fddd79668c4d78e7509d78be3cbd70844bdd706e864d6f81230d6f4df29d6e5f719d6cab4bfd6c58860d6bbeb17
  | 6, 31 => 0xe480dc81e469504ae4657718e4325b7fe411c035e4113c14e3c76726e3ad3381e3a3bce3e36dfef2e34a09c5e3275fade3236463e2ec55e1e2e69821e2ddcbc9e2be87ace292d218e27ddca7e271450be271411ae1fda2c4e1efed59e17ca09de1626cf8e156680fe111a7a5e0e79b51e0ba0062e0b4aa5ae08990f0e085f5a2e00c7c53dfddf8c1dfcfc096dfb58cf1df984150df66185adf52b608df4f67d6df2f7053df29244dded523a7decb1dfdde724b62de401f50dde6ab5cddd6b635dda2cb66dd9898acdd93fb61dd7ab17cdd617b6edd4747c9dd1e0fa6dce001e8dcbb78d1dcb92df4dcab91a3dca8194adc9cc4dedc79b24ddc33cf5adc0b9cd9
  | 6, 32 => 0xebdabbe4ebcb2c98eba15f6beb9f3a77eb919360eb72fefdeb6c2432eb3e33b2eb3adb53eac4b253eaa6bd03eaa4c7beea9d81b5ea6b35c4ea541b25e9ef7fcee9ead6afe9d907e1e9c44732e96d8581e95bb484e91e897be8be53a2e891a042e8917446e88acfd9e8880e68e869ec45e865353ee861f50ae8567fece7e98819e7e4b306e7d2d91de7a0fbeae793b512e77d7a10e7479531e7425405e728a23ce6d90888e6c747f5e6c16ab6e6969534e689b7f7e67da5bde679e1e4e652ab42e6443368e635aca4e6183e68e5f86468e5f15ee0e5e6d50be5da9ff9e5c57deee5c3d872e5b3cee2e5b34bb0e55b1352e4eefc06e4dbb9e0e4d440d0e4a7b7a5
  | 6, 33 => 0xf22072bdf2122ebff1ec6c7df1d8a2d8f1cdb88af1bb801df1906fa4f150752ef14c8b2cf14a9113f13388a1f104f168f0ed9ce9f0ea2075f0e9b9acf0afd4c1f0a76495f07fa42ef0542cedf04cfc7cf0447a19f04223b2f03c8367f032c8d7f02bdd9af00df44feff69d78efd6fd99efbc2a5defab30acef7b6452ef735e98ef35ce9aef1368c2eef8977feeee9d49eecefbf4eeb242d6ee94fa1cee396b36ee25ecbeee25516fee05fbecedfb16b3ede69525edd59c4aedb8bde4eda6f93aed86e39ded691ff7ed00422decfff029ecd54ad9ecc88389ecc2e24cecb00bb1ecad9808ec9ee339ec93ffb2ec8fddf3ec3005a6ec0c8570ec09aa0dec0684d9
  | 6, 34 => 0xf94475e3f93d9f0af8d4b08ff8d46126f8c743faf8a026abf89ef29ef86d4c00f829f572f8265a24f80ebf75f7c18625f7ba2963f7815b18f7570b67f72e65a5f6b66afaf69c3755f685dc36f67d8a52f66fc329f65b8d9bf64159f6f63d012bf6188efdf60bfc70f5ecb87df5eaf40ef581cd1ef558e162f551a598f52f6079f52dbf54f50fea1df50fb0b9f5036bf7f4fec6eaf4f4feb5f4ee13def4c72bf4f4c6081ff4c59815f4c285dcf4c136ecf460b242f45c8e1cf451d333f4236d3ef4129f92f3a5d57ef3a0bd13f37d6d1af3773ab0f35c14a9f332952df319df9df30e4d12f2fc981ff2ce1ae3f2c36668f2828d34f26f1bb9f251c29ff24f0352
  | 6, 35 => 0xff59d8fdff40bde1ff3ea369ff3c613eff368ec1ff341994fee3a529feb6532dfea998f5fe8c5468fe8be800fe6c08f7fe60c666fdf4b575fdeeec1dfde7b07cfdd953a2fdc3ecf8fdb93c9ffdb56cfefda5bf89fda36857fda2ed5afd2d2114fd1ffd5ffcd7319afcd1ef96fcc4ba1dfcb98c0bfcb27e83fc84b646fc6186b5fc5b15d9fc5995e8fc0c5c98fbb0ef91fbaad590fb839eeefb36659efb354d6cfb295814fafeebdafab4a6aefa924dd3fa850c14fa846335fa806707fa7716b0fa647429fa5cabccfa526923fa48c8bffa3ca624fa273a67fa22727ffa120262f9fa93e5f9f269cbf9ef4a81f9e33ab1f9e00b0ff9d45b10f9c57decf96e662c
  | 6, 36 => 0xffec8cf6ffe88e4effd5bb6affce7561ffbd6cdaffaec873ffa55a36ff936efeff9177f1ff813c11
  | 7, 0 => 0x2f28a1762e91394b2bff91442b5888332a6e16e5288ab1cb27e3a8ba27b801ee27486ede26f831bc25dd97ca246f6b23246780ac2352f7d62249aae022166f9821a2a1cf1dfa6d7e1d3ac5341c29bcc41c0f70781bda94ab1b3fc82619f1da7f194ad16e17a9b9cb176dd38516bdbeac15f3423f15ef63bb14872d8c1415403f12c9bc9612c3ee3b12bc9db91249c6e810aca41e105f56e30ffabc5e0fe011240effc4170ed4e76f0e0d4c800cea776a0c9f2b6c0ba228d00b063f8a0a5f36790893e0840728131f0713c31a06a9707f065a08fc064e77b905592266046f0bf603f219630322b61c02c8ced0029d40ce02801eab0231b28e00c30f67003c1023
  | 7, 1 => 0x5d6f512d5d65a0475d0008a45acf0d6c5a4d75225a3bd4ed5a080500588af1ec582cb4a057e3e8db56d895a955bbd1f454cfd6d55496da9853d161ef5382c91852dbc0075246f92351d9c0a150978ebe4e90445f4e181c254ba99e664a47c5f84973cb5a47cf14f8463ad9dc462234f1460f4bda4560d26644608fe243f7124542c499aa42b854e842761fdd4219104541ebf2ed3f1df3553ed527903e5066413e3416ee3d7dfc4c3d08c2323ceab78b3c61b9213baaec023abf37753aa4f89139ccfebc3954236837f33d3e37b848e436a95e293639c19a362910ed34df97ca34b409c8347e308a3368b7d33312632532abd2bd32a7617631d366d82f542f78
  | 7, 2 => 0x80055dc77e049ea67df95a5e7dac210e7cb261947c1bec2b7be4219c7b2b9aeb7afb57727a847ae57a374195792c266a791a63dc78d1490b77779b6074a06d26744373fa732590317306982a72c2b7ec72883256725ca45471ec330e71c7696b71368d1d704b57ba704adfe86f8996196f719c506f149ea96edab9be6eca933f6e5d89626d05db7a6cbd7d796ca2f0206c5436476c3712706c329d1d6c14b6a06adaf0ae6acc3b5c6abf7796697a2523692e10a768c866b267d0cec2671b86ab6718dd22663d229665d3afb56553873963f25c0d63cc237f63bdeb6463a6a73262ed09bc62457c0660769a7160490beb5fd736de5f214d135f12804e5e165a3e
  | 7, 3 => 0xa9a9d320a96ded2ca72ff670a633deb9a5e2e6eba3ca28f5a39305d2a2beff40a1eeac36a1a05f13a13b89999eb9b91a9dbf802e9c7df8559c14f6c19bbef4ca9b17ebb99ae7da409adf2fac99ecf51499324fa5992e50c8970843d395d4b45e9599bee09553c75a942627f4941ee1eb93a6e75392c0bb259224df6791f62c1391225c2090aa027290494c0c8ffb421a8fd40b788f79c49e8f4bdbac8d4a33348d251d198cef5f288c643e1c8c5f2bff8be3d87c8a68fb87890ad4c188d2dd7286d8d5ca861e251485a24718853a8cff84f7d11f84d010b884690da0826c9fde82092a6e81a621fa8186991e8175d60680df900d8086db77802b286e801eba69
  | 7, 4 => 0xd2bf3f61d1cdf8fbd0d27c0ed0c2cf46cf4fe8d5cda308ceca8d85faca81c85bca0cd8a8c91c9e4dc8eec21bc8be71d0c874e255c7b087dac6d401cbc5933e73c5109df3c4d7841fc3e65e6cc391b47ec2f34238c2e7fdf0c229f7fac2251f88c1ead472c1d0a0cdc16b656abfb70f65bf98b147bf731e77bf4c1bcdbef1a836be254cb7bde63789bc5f6c20bc45387bba2e0454ba154586b98f10b8b944f33eb932178cb8d9af2eb86a317bb843944fb73d0fa7b62530afb52035ecb437223bb33e5d05b2fba125b1452999b014fb2cb0102358afbb20acaeadde77ae40d0d0adf37a74add0b0a7ac3a71beab79de2daaad0c3caa8d91b7aa84bb06aa817e3a
  | 7, 5 => 0xff793b59ff53ef57ff286155ff1c5b1cfe67ac77fd51f139fc39995ffb295814f912e86cf8e75a6af8ca36a9f7570b67f4fec6eaf39b4fb2f365db08f341857af3078017f1717a6df150752eef735e98ef660529ee9876b2ee25ecbeedb8bde4ed450fd2ed2c5104ec090fb3ebfc2520e9a5e9c5e8b9eea6e6c747f5e618545ae540dfade2ec55e1e25e28a0e1f6ec58e1cf7d16e1a3ef14e114841cdf48f99fdf0d205bdf0bf20dde1e2226dda2cb66dc6253a6dbfaeb30db712f9fda886272d90bc9ecd8f9f269d8a77292d887ca38d84aa7b3d71382f9d6daea31d6949a0bd632c631d437aebfd3e3ceb0d37d4eead36b5dc9d3461684d33cc59fd32be2df
  | 7, 6 => 0xff936efe
  | 8, 0 => 0xf150752eba2e045482092a6e55bbd1f444608fe23ed527901249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1a22010000080008800000101c4000002040203a40822018030408100c01aa0408060480048403004a0822018034480100c0000040804009120040300628102018034408010c008009010600081000a300000000000200008100808102001c600801000a300200244018000080100801002001c600d1020403006a90020180520c1100c09aa4008060400200402036a8102018002012100c0000000000034830440300
  | 1 => 0x822010000108104800004001c4000000040102000800710100010018800000101440000100022020000c05100000d1010800000008020600000000020012201100000c90388080084080404001000a202002086090000104204800004008040400410c12020000405101000020388080000000000000280e2000010a421000000000000c00090104000020480200000200310100000324408000100c4040000002103
  | 2 => 0x403100000400088000060880400003440a2000001001100000d1008800002001c40000344802000000003081001083048080042080404812004030000000020818005102880000648044000014402202000242010100104024800000000c20600200062000000c071000005100880000088144000000002102000922410000081200808006088040400400852000000c051010001101880800200144000031440200
  | 3 => 0x9224101000d102080000020044000000008103002004290100012100800006080c400003240a2000001c0510100091100800000010020000324022020000040081000120108080084182400000480420000008401000001220080000000042014420480300422004298000085210808000501c40400324062000001002100000c10088000068900404003040820000000050818000603880800400144000034408202
  | 4 => 0x21002900000500288000002808404004200d202000220510100008018800004000440400324402000000a02100000040388000028004404000100a2000008003101000d1100808006481440400028062020001c031010000420080800821024040002408200000a0011000000020040c0008014400000100220200000050810000a01880000208804040020440202001a2031000009010080800608144000032406202
  | 5 => 0xc0110100090104800008201a40544304803000018a03100001081008000004810404000000a100000000308000000010408006080840000034042020000004080000c500880000050044000031408200001022010000010028808000880c400000200a2000000c01100001040248080040014404002000e2020012020100000000204080064880404000100a202000080710100100124808000401c4000020006202
  | 6 => 0x800310000041008800000001a2040000048100000820310100000204408000018a20000000c910000000420800008103880000001022000000085102000004208100081028800000001c2000000085100000002088100085028808004281c40400000c11000008201101000000104000000082200000000e102000000288000100124800002881440400028022020001c01101000500288080000080200003140a200
  | 7 => 0x26881000d102880800000922040024406202001080110000000304408004880c400002140e2000012201101000850288000042014404002100e2020000024081000c5028808004280c40000210062020012003101000c501880800428044000024006200001080110100000024408000011a2040031402202000820710000041028800004288040400000c51020008203100000c12008000020814404001040e202
  | 8 => 0x20406200001200110100081028808004081c4040021406202001222010100084100800004080c40400204022000010a01101000c1028808000000a2040020402202001a201101000c101880800000122000030402202001080710000085100800004201440000240022000018a20101000d101880800000922000021006200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x601c02040082c0e0a0280c1200008140205008040208038040c05008100203000080200
  | 4, 1 => 0x400402010b80008010083c1611038002c150a04c2408088040e060803c1c05000041a0d
  | 4, 2 => 0x83032010080430070b02402010281802010681002070300402150081c0e070080c0e07
  | 4, 3 => 0x30280436010e044020601000100b0086c0201028503406
  | 5, 0 => 0x148ac5401008a402291409c4c01078040225008541e010082848231107c42200f878021d
  | 5, 1 => 0xb0046a011a0046632008c40201008c01e011787c5a01078b8022d008040201008b00201
  | 5, 2 => 0x50bc5c422080480011f83c7c011e8f0603b078040201008e872010f8045a26070e06e36
  | 5, 3 => 0x83c144d17930964a008e092441a8046848008540247230046835151144c091b9107e43
  | 5, 4 => 0x2c9401e0a00804a0291c16002572b10472552315002012794c2a5228940564f0501c9c2d
  | 5, 5 => 0x14854024f16914020107970023805004b22910004b629008049a011a01802012d03c020f
  | 5, 6 => 0x278f01e010083c5a0f058046a010510cba3c311841e011b8a440011c8045a601797cbc5d
  | 5, 7 => 0x330a8a001008043e010080488260083cca6231990c228180a4766300804485c2b0040201
  | 5, 8 => 0x359a81e0100804020100804523e1b854d22c3419c86011402852401a0f4080f008d4880a
  | 5, 9 => 0x18174761f008e4025817134024a1483c6601359283e0f008281e0c0097c2a6c208d00235
  | 5, 10 => 0x1488c8a6a391645a01009c46a4d1b804885e1083c522d380c0026f008d0dc6d1c004b20a
  | 5, 11 => 0x1c9100279310d0f034050281e773b0f01e232b18c7030149c81e0f1201802341a9d4e873
  | 5, 12 => 0x1d0048275008a0663600804827d0f0a4020f3e094025e181ec7628078d8f4010083c140f
  | 5, 13 => 0x22940fe7e008d0d42d008046e4f19994025e0783c0a2d2c8042a1f00804704f230d04e3e
  | 5, 14 => 0x8041e80259c44e4d318a40201298048662008b0e00100814f45d378041e0f079586e01
  | 5, 15 => 0x930024100a14020f428c09e0f008dc02710a940407500a10027b00804820f41a090269
  | 5, 16 => 0x138e8028b1f8b86a0a00804b28a00a241e15078283e7d440540287149f85c0114a18140f
  | 5, 17 => 0x2804f463008045a26448a4d28d30004829047814c68d3d0051c5014a343e5627a30a04b
  | 5, 18 => 0x43804bc2000804a6931a0dc02363d8740c01130a4ca01008b1129216804b2910796c5201
  | 5, 19 => 0x3880512741d9f41e242500450951a12802340088c02884a12c700110904023f17804020f
  | 5, 20 => 0x22a641e0132a607e303d8fc487e1f8052e011a0052c010283c02960f9209401008f40246
  | 5, 21 => 0x78ac741d2597d12014e03cdc582da6c0e353a9e86c9a119281e29070041e8d07804cc41
  | 5, 22 => 0x78041e011697d002700a505e011188c0293120740201079146a3500904400114000029d
  | 5, 23 => 0x2e8049e51009e4b0010502802a03293c1e7b4fa289e6a4280402150f83cba7b1da78400f
  | 5, 24 => 0x2192ce0011b0a5442f1a28482294d169420a00804c201140e42a01008e85a01008046605
  | 5, 25 => 0xa4496352798c024d160fc603b22004942f3d004e2a407a8c3a30148ec14712e88c028d
  | 5, 26 => 0x5480550a7008046a7a05004941d008a4024f0214c7801008043e010083d4ca500914ca01
  | 5, 27 => 0x51a0bc010780512010509c023a00804141f160d8140f078043e071f9ed0215050a482aa
  | 5, 28 => 0x1492c5034140e4023417959265f05004942d178042a0122ab002010baacf428148dc5a6f
  | 5, 29 => 0x2e9345e5807a3482250083c523800814a424180ec2a58008a43e013792874ad008d4021f
  | 5, 30 => 0x2c8981401101f80201009e0022e428e056af1e0a45659151115c41258e03e76008042a01
  | 5, 31 => 0x428040201008d1640a1a1791a011683c1e0f14a21620107829601f2c9406801078282a27
  | 5, 32 => 0x8540216009616a1544974e229078dc020a3283c026c182d0140107acc501d008040239
  | 5, 33 => 0xae0dc0a4a2dcce1800a1c4a0f078045234350bc0259078050a382f0a00e2e5b0040201
  | 5, 34 => 0x209789aa500a581e011483d72012f0a40201009404e43100e8824a278d01e5d279e90a01
  | 5, 35 => 0x8b85a1d0083c947100ae02823120904c8a008dd78bb5d004c67e0083c3e39350b47401
  | 5, 36 => 0x8046c0f0a81c46b2148d002010f8842a6300a6868015e804020f078045e5d0fa0d48a3
  | 5, 37 => 0x97460961d8fc1e011e1a4024642ae002850a8b87801428c068012c854ce3f5f0984834
  | 5, 38 => 0x2c03c022d3f0a402015b804b0015f83c9a27008f00c7b0080402392c9610a7b0083c8029
  | 5, 39 => 0xf804b057078a47e011700402260087c025d030800201008fc92010080402580eb05800a
  | 5, 40 => 0x2f028ba292697d12415082802011c2e0601e118ed30b35c0e88c014283c022b350041e01
  | 5, 41 => 0xb1186012c890ce3f22004942100804bc075c17852c21c00402015d804022f0093c7e4f
  | 5, 42 => 0x854b2011a0180e4f03918488525004da58008041e016287c82011d1407401308982a63
  | 5, 43 => 0x13004020100804f4a10f8a4a00f0093c023a2683c02074531888011a17802590087c1e01
  | 5, 44 => 0x148043e0f0083c721f2f8ac526507804688200828024c079198001009f0c639218a51a01
  | 5, 45 => 0x1785a20009c8024113004687d008d00c01
  | 6, 0 => 0x608d052344396414015c130daca64a1d90224395ce6c8133040234148858eb7009d47829
  | 6, 1 => 0x7a1c5233078f0523c108041e341e32d0a46148d41e6d2b804a43c14805823400b28020f
  | 6, 2 => 0x1e00582b3170d402485c03d9ccd1a2dc1eb72b8281ecc1483d6e2800920ea0f148b18235
  | 6, 3 => 0x789852d22b8a56e0f5b0a1a229681b402b81610d26621a0281e5d07b3c906d1a160a046
  | 6, 4 => 0x5b804680f5bb4570282b8059830079b468b26a0d01ed33683c687560804bc014383c9ac8
  | 6, 5 => 0x6c984786d6c11490264483d70226bb54ae0f0f8996c2714b58782b130a868d51317452ae
  | 6, 6 => 0x148a84c8707805b42913084027a0083c5a6d149b4ba342f03c1e29369cd824a1bb64520f
  | 6, 7 => 0x230041e0f008d078016e30494db1483c40da008d16e29650bd70010097802a7078f5822b
  | 6, 8 => 0x1495cb05e6510468016f03d824a180ecae01160d1ba4a6c07d0e290080474d86c15c7829
  | 6, 9 => 0x80452595c0050e341e0a4022c5bb5c68876d0059e3c598d192633d37c680100ae01e4f
  | 6, 10 => 0x688a582011e34570011495802d36c80466b767aecd44f438a4024a14b300248009b40244
  | 6, 11 => 0x648a56cc15bad84eb86a9d4443c158d054c12b95c700f2415c02b7138d1ae0f3690cc4d1
  | 6, 12 => 0x24321b434608049a430098802842303dc2e0698d1a82c608a4523c2b0f16e485b8a0020f
  | 6, 13 => 0x6e004528700b20eada2f8a468012403dc4cf1380468ca68829a00160ad99e2624088a087
  | 6, 14 => 0x8f1703c36804021f1a2e01e481d38c3c29139b594873ab3002011e0a4785f428d10e5d
  | 6, 15 => 0x368ac5a6d008044c6d1494052c95c35d806d6c83d706d279601ec13690452cc148058201
  | 6, 16 => 0x67805aa501a3604c6d00a1c521f222dc0259108041e3a5bab45244133510e5d6c9a45275
  | 6, 17 => 0x112e03e621a304022d0095d0eb81d0996ec100b94ac292f161707b208a5c8581a03d7001
  | 6, 18 => 0x69abc88d15b164e601078a4b0c120889a6016b92126220080402695c081b0b807899ae43
  | 6, 19 => 0x2c95c40ca1498d16011a37042c12b919a6011a004723c5bb298201368f0dab81a0b8eada
  | 6, 20 => 0x8041e011e03cda0f0530402b80e9d582ca7300452386883db00f00b44889e1303c68c1
  | 6, 21 => 0x1583d6e2a009d402017200470452b141ae0107888682c36b9cea6d2bb4002262603c8c87
  | 6, 22 => 0x22804a0b734804028716ae052b65983daad00780402293a8a486295b8a490b636adc1ec1
  | 6, 23 => 0x8040201008050e4d1ab6802d45b3041e9b740a566d8009e9b23c1e0850a01008056e29
  | 6, 24 => 0x5b8d0020f1488890ea74b044cc1369110e3c130ace601153310e0f00ae0da736b8a4ae01
  | 6, 25 => 0x1a2981e01209344e3c240046ed1368f0022e1e1b41e34009b5700114a1c1e26123901e01
  | 6, 26 => 0x5c1d448c125b51da3300a1c52c95b8d19438149d468ca5c0041e87641b44c260083dd8eb
  | 6, 27 => 0x678d078b36c0040201350b4028734a1598855c0a41e2e5c0f44cc11e1b452016483c9034
  | 6, 28 => 0x36adc523c00ad8ea4820b44e6c114acc1ec16807c9e75240b8aed1242e03e486b914a00f
  | 6, 29 => 0x689ccea0f00bb982290080402875b30402d0078f0da011018c680f121a8020114b4002b3
  | 6, 30 => 0x318f078750090c4c0f3100402c15b88c80201f805a8342b2e18229369b4da591480452ef
  | 6, 31 => 0x1a0a5705736b04523c118d198011e15c1e01132d89073180ec44340080490b86aadc9001
  | 6, 32 => 0x180ec52513703c020113120f67500b3002346b8f1702922b04942911b0402495b9cde0c1
  | 6, 33 => 0x1a004b4c16a97802015bb44ae8707b056e3400804020f008f1b20f43bc41e0139804da2f
  | 6, 34 => 0x64898e66d3abc8ae01008fc1e5c1f8a45229450d00243310a44c6d13344d47b078d00201
  | 6, 35 => 0x1c8d0d2220080468b80092052d12f8b5e6010783d664a5b93402011480468016083d6e0f
  | 6, 36 => 0x698041e87078f0704d6b80468c1130041e7530adc78b75b92078b7598d1703425099c8b6
  | 6, 37 => 0x1321c60261db4c780100b28904f008d078341a2e0ea291195c02f560bd0682400805a201
  | 6, 38 => 0x2b8a4900f68a1c1e737983da2c15c0f0903c280041ee4333dc02c16ba1dec0f1315ce6d3
  | 6, 39 => 0x148f1922614be4ae6d1c03df0261e120f6c16512002c15bb280226340a594b71e0d12a29
  | 6, 40 => 0x5bb447845281b5a6fb050e44c01369d57063240d0dad52f2e1f40f078050ed014b047848
  | 6, 41 => 0x5c0a5a6d96c83c68346098c78570082852b836ae002d81a07c140f6a2e0da8d008d00257
  | 6, 42 => 0x6883c68480083cca7368b4474b300bf1a234130c0da014395c02b724305826d1bb0402d4
  | 6, 43 => 0x5c0d0f035078a402da43b21f4d100b08681f398a4020f5339002876d225827414920528d
  | 6, 44 => 0x6b805a2b760805fa3a0083ca0010783d822d3d121820114898900f078f0f201328045201
  | 6, 45 => 0x6bb3e00370795d82016facc7e3400805700f7f83c6848009b468fe6083c6a0f078056e01
  | 6, 46 => 0x1a0f1a0b807b54144a599d402015bacd1a0f2b80452d717adc1e871e0d04c6d130059e6a
  | 6, 47 => 0x2b8d100570083d826d2b8d05229688f0526d130f1a801143043ab76cc09923880b4c02b7
  | 6, 48 => 0x32b640220350f0020f6c88c470422b3c0273818f106484083ce63414804ca01698801e01
  | 6, 49 => 0x2b2e01e481e03c02c10083c400139ae0603b0095daa01008a4023460804023400a1c78c8
  | 6, 50 => 0x79b60a011a324ae893d8d06855688290ec8079b4023c2097c1e0f07b041e341480582d3
  | 6, 51 => 0x14ae01eb807b4610d7652e20eb71a005823f2412068011a0900259008060cb815804903c
  | 6, 52 => 0x1e3616ed336be9a24b2eb256eb74cae0682648a490e876b804680100995a03443b218223
  | 6, 53 => 0x26804aed72b978784f0083c4c2907b050e4d1abe8f629608d07eb71483d924868b4c9429
  | 6, 54 => 0x252e06a015b0044c013ab5da601608f002c10783c4cc139a98903f008d17029688985287
  | 6, 55 => 0xb296e29251c40229149d5a0261321d90c12517da63c0795c9a0160804da581c9b570c1
  | 6, 56 => 0x1310c02345c0d078291a2e1820f438a402fa00adc025f008d18201148b83a0f6a03c9001
  | 6, 57 => 0x80450481215d830a180a4903b0080612290f95c4c3c5b8051acc1a15c02c15c2618201
  | 6, 58 => 0x6421e18d11a234f4b872004c6b36aa81a80185b2852b82f8041ec136adc020f5c00452d8
  | 6, 59 => 0x7881b4b7598a47824079d4ae75008d01e011a098525f240d474c12b928dac10083c52b7
  | 6, 60 => 0x8d166732418db087008f190b80795c0234328f1986300905940f008041e01008045201
  | 6, 61 => 0x5b89c026d07ae0024807b5d700f240d1943c2f8dc027500adc1eb807804026d1203c90d8
  | 6, 62 => 0x64c350ec86b87c020f2e80496292b804d2753ab31a02943b20022f008f170c11c805ae01
  | 6, 63 => 0x10b4c023c078d152a836c3d82d0078d16c391323468b700be85c87644384c1d240058257
  | 6, 64 => 0x599d620b7078f0ae1d133043e011f898da3900804742100adcea1f1e00468b84515c52f3
  | 6, 65 => 0x79b5a00a60804ea0121304ea6d0eb05b2013d0a590015bae068588900402c95c4448201
  | 6, 66 => 0x4283d7c3c14ad90e0168898520f398dcaec10f00488c13a80504d1078e41e0136b296c1f
  | 6, 67 => 0x258041e4f1b9d56e29008d002011a2dc3a282b95c02871a00566c83d3e87857529b43e3c
  | 6, 68 => 0x3b354ba011e1417034008a5aa85438d0022f662dcf4296b95c1eb7149b5b201148a4a00f
  | 6, 69 => 0x9b56e016a83e285e6095c6eb81c004683443b201eb31a0ac540f258041e01898046801
  | 6, 70 => 0x6b92da2295b8dd71172b80490260083ca00117b4c1e208b0d22a3c00acd70016603c02b8
  | 6, 71 => 0x9d402015c2dd8ac11e21c90016d3049473178a5a2632b8059ed71108a30dc1a1b45248
  | 6, 72 => 0x72015b92c4c7559a1c02d1
  | 7, 0 => 0x2b8a4522936b245226368a468c91e3305229148a478c91e0d0ae291a0d170d5699d46829
  | 7, 1 => 0x6d0a452291a0a4523400ae16e016c8a45226148f1a026148a46829148d1b0261a3905226
  | 7, 2 => 0x660059e266c8d06834682dc52cf14b65a0d7149d452b81a0d052876d34002d0148f06887
  | 7, 3 => 0x111b56e343a89998e411088ea34130d19e2914b4478756c0a4523c1a1b50e6d6d3646834
  | 7, 4 => 0xb6802291a00402d814b05a83c149b4526d078d1b06d1a0d1986d148d10ecc1a0a4dae4
  | 7, 5 => 0x660056e291a0a4520107adc52346c0d068b75bb44023443b6868d7008a5a8d8720a57022
  | 7, 6 => 0x14b4468295c0d1ae0f148d0e6b85bb45ae3439ae01e291a0d1a6c11a35052d5148984ccf
  | 7, 7 => 0x78a46829148981e29608d068fa398a468e4110d090b8243e852345b92052d12435d6e34
  | 7, 8 => 0x7d0d10ec8148a5823460b51aec9148046834148d068fa2b8d052736a33c900f5c120aed5
  | 7, 9 => 0x1a0998229241200229398041e290095d926d1a34cda0100b04525743b20ae2914b05a629
  | 7, 10 => 0x148d052295c3545234009d468757d2dc02c12b8d052481a3049026698a4523443a1c52c8
  | 7, 11 => 0x642e1aa296080468575c35402341e2dc520f0083c523c6483c4c576cb6452011a09982d0
  | 7, 12 => 0x87
  | 8, 0 => 0x29148d068341a0a45229
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 3 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 4 => checkCutEntry dom_53 roots_53 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 198 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 192 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 198 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192))))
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
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1258 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 1248 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1258 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 (range_split z5_352 z5_368))) (range_split (range_split z5_384 z5_400) (range_split z5_416 (range_split z5_432 z5_448)))) (range_split (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528))) (range_split (range_split z5_544 z5_560) (range_split z5_576 (range_split z5_592 z5_608)))))) (range_split (range_split (range_split (range_split (range_split z5_624 z5_640) (range_split z5_656 (range_split z5_672 z5_688))) (range_split (range_split z5_704 z5_720) (range_split z5_736 (range_split z5_752 z5_768)))) (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))) (range_split (range_split z5_864 z5_880) (range_split z5_896 (range_split z5_912 z5_928))))) (range_split (range_split (range_split (range_split z5_944 z5_960) (range_split z5_976 (range_split z5_992 z5_1008))) (range_split (range_split z5_1024 z5_1040) (range_split z5_1056 (range_split z5_1072 z5_1088)))) (range_split (range_split (range_split z5_1104 z5_1120) (range_split z5_1136 (range_split z5_1152 z5_1168))) (range_split (range_split z5_1184 z5_1200) (range_split z5_1216 (range_split z5_1232 z5_1248)))))))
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
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1813 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1808 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1813 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)))))) (range_split (range_split (range_split (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008))) (range_split (range_split z6_1024 (range_split z6_1040 z6_1056)) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 z6_1120)))) (range_split (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split (range_split z6_1296 z6_1312) (range_split z6_1328 z6_1344))))) (range_split (range_split (range_split (range_split z6_1360 (range_split z6_1376 z6_1392)) (range_split (range_split z6_1408 z6_1424) (range_split z6_1440 z6_1456))) (range_split (range_split z6_1472 (range_split z6_1488 z6_1504)) (range_split (range_split z6_1520 z6_1536) (range_split z6_1552 z6_1568)))) (range_split (range_split (range_split z6_1584 (range_split z6_1600 z6_1616)) (range_split (range_split z6_1632 z6_1648) (range_split z6_1664 z6_1680))) (range_split (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)) (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 z6_1808)))))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 420 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 420 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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

def target (x : Fin 6 → Bool) : Bool := (3490429895462382632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 2]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129331__k11_aux

theorem PEqualNP.Outside.V_meta_129331__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3490429895462382632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3490429895462382632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129331__k11_aux.upper, PEqualNP.Outside.V_meta_129331__k11_aux.lower⟩
