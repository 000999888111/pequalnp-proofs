import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129563__k11_aux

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

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x88008800aa22aa2288008800aa22aa2288008800aa22aa2288008800aa22aa22
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5a5a0000fafafafa5a5a0000fafafafa5a5a0000fafafafa5a5a0000fafafafa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc000c000f030f030c000c000f030f030c000c000f030f030c000c000f030f030
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xaaaa000022222222aaaa000022222222aaaa000022222222aaaa000022222222
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0000030303030f0f0000030303030f0f0000030303030f0f0000030303030
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc800c800fa32fa32c800c800fa32fa32c800c800fa32fa32c800c800fa32fa32
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5a5a0000323232325a5a0000323232325a5a0000323232325a5a000032323232
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaaa8800aa22aa22aaaa8800aa22aa22aaaa8800aa22aa22aaaa8800aa22aa22
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0f0c000f030f030f0f0c000f030f030f0f0c000f030f030f0f0c000f030f030
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xda5ac800fa32fa32da5ac800fa32fa32da5ac800fa32fa32da5ac800fa32fa32
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (33, 1), (3, 11), (8, 9), (41, 9), (10, 11), (35, 43), (41, 43), (42, 43)]
def r1sG : List Nat := [0, 3, 33, 3, 8, 41, 10, 35, 41, 42]
def r2sG : List Nat := [1, 1, 1, 11, 9, 9, 11, 43, 43, 43]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [38633818095873]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe9370b29ae
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe03f8f23ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (33, 1), (36, 4), (37, 5), (16, 17), (16, 20), (53, 21), (33, 49), (36, 52), (48, 49), (48, 52), (53, 49), (53, 52)]
def r1sG : List Nat := [0, 0, 33, 36, 37, 16, 16, 53, 33, 36, 48, 48, 53, 53]
def r2sG : List Nat := [1, 4, 1, 4, 5, 17, 20, 21, 49, 52, 49, 52, 49, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 23
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcb04d2df66b4e06f4e309c2ca5bdc34c3d1acaebba982f2a23d97ba9f0353f59736108a856b764a77ec0a57701ec6ec67ffccd0600260f0531db19e4b506e334895ef8440f5afb83fdbe7602f79f19622d1617b1ac0971412f353a9
  | 5, 0 => 0xfcb04d2dc718bdfca9f456bea7355e989f0353f58ae29d8277ec0a576f7e33ba531db19e4b506e3343ca2f9142547b2634e74be6327f83aa218c661015d5e500
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000110011001100110c000c000c000f3003300000000cc000000cc00cf0003000300030880088008800880000000330033
  | 0, 1 => 0xcc00cc00c000c30003000000000cc008800cc008a2000000220000c800c800c800ca0002000200020cc00cc00cc00033000000000000
  | 0, 2 => 0xcc00c000cc00c32003200000000c8000000c8000000033003300330000cc0000000330020003300200000cc000000cf3000000300000
  | 0, 3 => 0x33003300220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x21c464388c0424841420831410620424041479dc1421c4143882042204642344c421d6a44a041421cc5420c414188204
  | 4, 0, 1 => 0x2204143d8414408204254414208d14208344208334
  | 5, 0, 0 => 0x11020a10e81054871382a43882a5010e23210eb10540410628921c415010e20a00e20813043882a438831521c410290e20954973882a43882c5
  | 6, 0, 0 => 0x21c414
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
  | 0, 0 => 0xf380e6b359ff9cf38f298c650063
  | 0, 1 => 0xfe73298f7d3080ce73090fff3c80
  | 0, 2 => 0xfbe339cc20037f0c73cf00c7fc80
  | 0, 3 => 0x3f9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff82a4a5497f00fffeada56d40ff
  | 0, 1 => 0xff6aa00ffd55a0fffc090ff83f00
  | 0, 2 => 0xffebf00ff800ff0003ff0007ffc0
  | 0, 3 => 0x3fb5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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

def isoMv_46 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_51 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_46

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (3, 1), (33, 1), (6, 4), (36, 4), (7, 5), (37, 5), (16, 17), (16, 20), (19, 17), (19, 51), (22, 20), (23, 21), (53, 21), (22, 54), (33, 49), (35, 51), (36, 52), (38, 54), (48, 49), (48, 52), (53, 49), (50, 51), (50, 54), (55, 51), (53, 52), (55, 54)]
def r1sG : List Nat := [0, 0, 3, 33, 6, 36, 7, 37, 16, 16, 19, 19, 22, 23, 53, 22, 33, 35, 36, 38, 48, 48, 53, 50, 50, 55, 53, 55]
def r2sG : List Nat := [1, 4, 1, 1, 4, 4, 5, 5, 17, 20, 17, 51, 20, 21, 21, 54, 49, 51, 52, 54, 49, 52, 49, 51, 54, 51, 52, 54]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 37
  | 5 => 170
  | 6 => 141
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe692d79edb91f24dc4f338cdbed158d6bddb3accb9a6e96ba9f65f2192c7526c8cb2f09285505a427fb951076f9e9b026859783565a158a1608e1d295c8a10205bf22f7f57b1e0825776d4a84f2bea2b4d337d414c36a00e4a973ae647d247bf46d56a8c431e1dca3dbe220b3cfc3dd328c3687821431ec520413bc01e463aae102589350cf69af00b3c9eea0aeb91f9097593bf
  | 5, 0 => 0x4d1a4d744d0c50454af737b149d012ed49a574a3485a6c9545e172d84477a2814231847d41ba7c21418c2a683f43c2233e4624383d2c7c083d13bd3a3b9fd7c73afd143e3ac1e69c356a32e533dede7b33619ad732fef10a32ce64ca3254d2472f18bbbe2ce3c5992c90ca4b2b722a3e29f2a074276dd78126cc88702697b065256e08412568f764252b1fda2510ec35250e8fe22400a811234cf00522b2b23f22b257692241dd3b211e20f11fb5d19e1f83c3fa1b5b05d1172694ed1635af2f15bdd65d1468a5b213033570122295160f60ac3d0f31ae2c0f28ac020e261d460d7bcbfb0d23d1190a1e30b406881207019aa88b015eb3840106015800adba72
  | 5, 1 => 0xa9b7d1e3a8fd861ea89db87da824ae4fa52d3158a398ed3ea393dc61a38af00fa22b8d0ea1ebab4b9f40199c9a73a68099ad48b497dd834c975ac8989742b34896190a039562724195606b0895483e9c9547ac3a94cf060b92dda93092467a118ff3803a8c29244f8ad806f789db29c48868d2b683a2437d836265637d8508f47a97f40f77c88388757978fe7402dfe56d6cc1456c0331a26bec380f6b6c3f126ae7457c6a3f098c6a25388a69e9a328693ad1dd6890f4706882f741686a3873675c9b0264a1b12e63a4b498605f5fc4601e2a465fc60bfa5ee665c65c0bd5be59c70d3d56536a1454e621bd52971733519c4cdd518c533e4eae918e4e092d78
  | 5, 2 => 0xfbc0e648f92000a8f75bdc30f4e43a9bf2c9b04ff2b34698efbd29d5eec746bded7c2d9cea660f73ea623ca5e7aab971e68b12e3e44173fce09e49cadf9a2d33d97be6a9d2be4b17d25632a8cfe84ad8ceef6877cdf206d4cc341275cc1ea279c92a959fc68abc7bc55144efc1a046dbc136c48cc09eb9d5bf0a835dbde4b516bda2340abc3edf61bbc0772cbb49fb73b9a6e96bb6e4f15bb59fecddb547ce91b0d41b38aeb8e09c
  | 6, 0 => 0x5246f9234eae918e4e181c254dd5ab314dbffdd94d1a4d744d0c50454ae1062c432ea8ea40c6c3393f1df3553f020b743ec99ed23e5066413c7becc63c61b9213c111c863c031f573974e070379e153f36a95e2930d5817d301d59302de82edb2dc06de42ce3c5992c7c9cd62bfc71b42a54025c26f831bc25905e7a240a878021b5d50c2008f5051e286fb21cab59be1bda94ab1bb2b71f183709d6180b7bd417d82db1162b4daa15d352c815704800156d984513d1ffbe13c0a56113a671bc133ae37c12cdb26312c3ee3b12bc9db9128b312f10aca41e0ffabc5e0f2d5638095d3c21066ea6de05c2aad804e9a55003de4571024a52df00d5415c00d1709f
  | 6, 1 => 0xd32be2dfd071de20ceef6877cc341275be4f6e8cbde63789bc5f6c20bc45387bbb8aaf28bb2ae187b9c2216cb8aa0c38b1ad07cdac3a71bea7a0db4aa52812d9a393dc61a323282fa22b8d0e990c6155941ee1eb928aab73927f06f491225c208d251d198a68fb878a2394ca8603f16f834775be828f11f67e36a1b87cb261947c76cc327be4219c7b10204b79ebcb4579d197a0792c266a78d1490b783eeb3e74c71c5272c2b7ec713278f0700c1cb16fbbb0286f149ea96e98fec86cf22bba6c5436476b56a6106adaf0ae68c866b2642975e761f5ebf260769a71602887c15f214d135f12804e5ec92ec75c4907235a4bce8c5a3bd4ed59a155e657adc6a0
  | 6, 2 => 0xfcf3387dfbafedf1f8c743faecf79b0dec090fb3eaa6bd03e9a5e9c5e6addc3ee6951d70e540dfade07f2fded5a4ab50d58bec82
  | 7, 0 => 0xede69525cb373542c1598de7ba2e04549661eed3963660d167d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d61249c6e80893e0840322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000000000330033f000ff00f000ffaa00fa00aa00faff00ff00000000f0000f00f0000fcc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xff00aa00aa00aaaa0000000000000000ff00ff0000550055005500550000ff00ff00ffff00ff00cc00ccff000000a00000ff000000330033
  | 0, 2 => 0xff00cc00ccff000000cc00ccf0000000f000f0aa000000aa00aafa00fa00fa00faa000ff00a000ffff000000000000fe00fe00cc00cc
  | 0, 3 => 0xff000000ff0000f000f0000f000fff00ff00ee00eeaa00aa00880088ff00a000000000fa000000000000cc00ff00cc00ccff0000000000ff
  | 0, 4 => 0xfa00fa00c800c800000000ff00fff000ff00f000f0aa00ff00aa00aaa500a500a500a50f000f000f000fff00a000a000a0a000a000a000a0
  | 0, 5 => 0xff003300fff000f000c000c0ff00ff00aa00aafa00f000fa00f0f0000000f00000aa000000aa0000ff000000ff000f0000ff000000cc
  | 0, 6 => 0xff00a000ff00a0ff00f000ff00f0fa00fa00000000dd00dd00cc00ccff00aa00ff00aa110011003300330000ff000f00ff0000f0000000f0
  | 0, 7 => 0xff000000ff00fff000f000fa00faff00ff00fc00fc0000ff000000ffff00ff00ff00ccff000000cc00000000ff00000000fa000000fa0000
  | 0, 8 => 0xff000000ff0033cd00cd00cd00cdff000000f00000ff00f000000000fa00fa00f000f0f000f00000000000000000fa00faff000000fa0000
  | 0, 9 => 0x5f0000005fff00ff00aa0000ff00ff000000ffee00cc00cc00ccfc00fc00cc00cc00005500000055ff00ff00050005f000fa00f000fa
  | 0, 10 => 0xff00cc00cc00ccf000f000ff00ff00000000f000f0ff00ff00f000f0aa00aa00000000000000000000fffa000000aa000000000000ff0000
  | 0, 11 => 0xff00ee00cc00ccff000500ff0005ff000000aa0000ff000000ee0000000000005500550000ff000000aaf0000000000000ff00ff00ff0000
  | 0, 12 => 0x50005000500050500ff000500ffff00ff00a000a0ff000000ff00aa0000fa000000faff00fa0000000005000500ff00ff00003300330033
  | 0, 13 => 0xaa00aa00ff00fffa00fa00aa00aa0f0000000f00000000aa000000aaaa00ff00aa00ffff00f000f000f050005000500050ff00f000ff0000
  | 0, 14 => 0xff00fa00ff00faff00ff00fa00fa55005500000000550000005500000f000f00000000ff00ff00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x221cc804301c08040e005974221c0174065838041044380406540944064c092422403804143c38e40e0400d4141c60b414243804101c00640614084406080804
  | 4, 0, 1 => 0x141c00b406940a44067c0a34144462241484380414449a043e7808040e005864141c0174061c0174142038043a4439c4146c380406203804206838040e6400b4
  | 4, 0, 2 => 0x14683804229c38042c1c02642a04a264221c6064
  | 5, 0, 0 => 0x3e4da8140a0cf8768014533221c02833e1c0325061c08062a0c28100c1400a221c620a061c02f5144438018a288875c01452d221c028358ac0805064d58154a0d487020145030e01428a221c0205
  | 5, 0, 1 => 0x7e1c08c4ca1c0807299451f2201128a221c03c53ef80804cae038100995e8a221c02830e0460b5020113c4caec1ba0e0141810089ca8370040225062438100a28887560145036e1c02836cac08c5
  | 5, 0, 2 => 0x3e1c0944ca0c8cb0e01418702aa52c93e1c08057e4438100a0e40100f1418f0e0472838e1c0065067c3c600a0e287020145443e1c029f87080805067c80700aec5110e014f8702020a83801c0805
  | 5, 0, 3 => 0x6fc38100a4438100995ab80e040283a21c08057e1c080a0a281c50e01418702027a834a0403c59c4438100afca8100995b2b0201328a1e4438059a1c08072a281910e314503741c6283221e6005
  | 5, 0, 4 => 0x443800c87419f0e716a11840402837e1c0945b01c08016a0eb87002d4fd60202aa8a9a7c3805a828fc200a7c8870019419f0e6402830e6403951444380a6a4438101494fb50e04028702005a65
  | 5, 0, 5 => 0xb02888700a0cf87029141870291ca916a1c08053e1c0d3b6a7c9c2034d419f961c62830e0405a5067c3b418a0cd870201451f6a1c028a221ec805064dc0140a281bf0e0145110e01328a741c0265
  | 5, 0, 6 => 0x77438118a2819f188941910e00328a061c63c506e83800cb50fc2023141cb0e01e283224c0a05075cf8718a281dc0e014381002dca910e040395140cf9340a281c70e0141c50e0462b70e040265
  | 5, 0, 7 => 0x61c08024a288930e01451f0e005a831e1c0aa53ed438118a0df87023141870201ca910e04626506e038100ad4d07020141910231128a221c0065147c38c4ca0d08702014503661d529f961c0265
  | 5, 0, 8 => 0xa91610100a7c3810185419f0e03028a0e01e265140c38072a28f8701414503701c0283be7c3805a90808078b5cf870099400a0e005a03ae1c03c5b04438118a0eb910e3141de0e0402c50e040265
  | 5, 0, 9 => 0x64c0a078a28187002d41910e0302833e9c3805ae443804cb903810099454d0e01e29f20d43805061cc8078a0c381018d5f870201328a221c00b5061c08016ad438100f1711f0e0402833e1c6065
  | 5, 0, 10 => 0xf8118893283341c0805060462278a0cf81419d4187020332d8ae4438051594f8700a7c9814099418700f0328a7e1c0265
  | 6, 0, 0 => 0x6443810081852d067c3806061438100f181870201e6c6067c381d601819f221c08c6061c08078e581ea221c0806140cf870081819f0e046696067d607020181e83e1c08063e1e1010099b2833e1c0806067c98702a9819f0e0405b6
  | 6, 0, 1 => 0xc887023141910e0400c6067c381019d9683221c0806067e28702018503667c38063e1c08044998f930e040266002819f0e3145033e1c00c6140cf875c0181b63e1c08c6000cfcb0e014187020113c6067c981008981930e0403c6
  | 6, 0, 2 => 0x6fcf8702018f910e040266000eb9f0e0141910e0403c63e1c0804d55819f261c0d36762819f0e0181910eac0806140cf8700f180038a1c0805063cf8702019e8a067c380606d99870201819f020116d606cc887020185033e1d5806
  | 6, 0, 3 => 0x3e1c0804d41801f6a1c0805b07c887020196833e1c08c6075cf910e0180037e1c08050044381009967033e1c08060028f8700995b1f0e0402660710f8702018f936a1c0806002818700f140543f08080506d8f81008981b60e0403c6
  | 6, 0, 4 => 0xa80cfc202018187020103c606ccf8702a9819f0e0463c60644381014d96833e1c0aa6067c08045c5b8033e1c080601608870201419f0eac08c6000eb910e01419f0e077806140cf87014d819f0e040526a80cf870231819fdc1c0806
  | 6, 0, 5 => 0x6443d902018003661c0aa50644381009980033e046225000c38118f1569f0e040266067c38101cd819f020062265a0c38100f18fd60e040266140cf87009980033e1c00653e1c0804099819f0e0407269a0cf87020180033e4c0a05
  | 6, 0, 6 => 0xc38100e545033e1c0066000dc0702017a033e1c08063e1c0807899819f0e040396064dc070201819f701c0806b00c88702018f8756040266a80e28702018187560403c6b02819f0e018187560402a6007c3811899419f6a1c0806
  | 6, 0, 7 => 0x61c0807899819f0e04050600fc381009940030e0400b5b00cf8702319f9f0e040266067c080a689818702029bc606449870201819f0e0400b6067c3810129800014443804140cf930e01819f0e0462660028f910e0140070201e265
  | 6, 0, 8 => 0x1bf0e040266000db87020141f53e1c08063e1e101014da6830e0403c606dcf870201ac1f0e04026600281910e01400a06e83805b00c38100f181910e0400b6140cf910e0185033ee83806
  | 7, 0, 0 => 0x67c38100818003221c0805002819f0e01419f221c0806067c3810089819f261c0806b00cf870201819f0e040266067c381014d801f0e040265000cf81008940030e0403c5067c38100f1819f0eac0806a80cf87020181b33e1c0806
  | 8, 0, 0 => 0x33e1c0805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4cf0f00000303e4ff0ffe4f6cfcfff40a8e43f00fb8abc54e436ccc
  | 0, 1 => 0xff36ccce40400000fbfa81bc933300fbfffffffcfcff06000ff04303
  | 0, 2 => 0xfbcfcff0fc54e40f050e406c44e4ffcfce4f60ffff04000fcffcfc
  | 0, 3 => 0xff0ff00e4c4fa7ffffcfce436cccff04080e404000b8fbcfcff04057
  | 0, 4 => 0xe4ffcfc000bf57e4ff0f8e4f6cecff063c31b30f0fff060c0e4060c0
  | 0, 5 => 0xf03ffe4cf0f0fff6cece4cfcf0e40f000e406c00ff0ff0700f00fc
  | 0, 6 => 0xff0ffc0ffcfff0e4f40a8bbebc74ff3ffcc034032300f0fff00c00f0
  | 0, 7 => 0xff0ff57e4cfcf4ffffcfc00f00ffffffffcff0fc0000f00a8e40fc00
  | 0, 8 => 0xff0ff03bbabf57ff0f000ffc40a0e4ff0f8e4c40a0000bc54ff0fc00
  | 0, 9 => 0xf003ffff6ca8fff40fffcafc54fcefcf400c0033fff43abe4ff0fc
  | 0, 10 => 0xffafc54e4cfff7000b050ffff0f8e4340880000057e406c00000bf00
  | 0, 11 => 0xffbfcdcff0ff03ff06c00ff0fc00000931300f00ece404000fffffa8
  | 0, 12 => 0x1b003031bf03fffff60e8ff0ff4400f00fcfff40a81b0bf5700503ab
  | 0, 13 => 0xe43ffdfe4f6cec1b00f0000300cce4f6cffffcf0f000c9030ffcffa0
  | 0, 14 => 0xffffffcffffcfc1bc00201b093001b30008fffffec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd2cf2f200077ffd2cf2ff2d36dfffff8800d2cf20db8a88002d36dcd
  | 0, 1 => 0xfffedcd2d308000007700d2c923200077fffff8800fffe800fffffff
  | 0, 2 => 0xfff8800d2cf2f22d36dcdfffffff00060fffff8800fff8800
  | 0, 3 => 0xfffff00d2c850dfffedcd2d30800fff8800fff8800b8a8800fff88ff
  | 0, 4 => 0xfff880000077ffd2cf2f22d36dcd00060c02d30d0dfffe8c000060c0
  | 0, 5 => 0x77ffd2c8000fffedcdffffff2d2cf2002d36d00fffff0d0000000
  | 0, 6 => 0xfffffc0ffffff2fff8800fae8800fffffcd42477ff00005ff00000f2
  | 0, 7 => 0xfffffffd2cf7ffffffaf200000fffffff00fff88000000000fffff00
  | 0, 8 => 0xfffffffb8a8800ffffa00fff8800ffffaf2d2c800000077fffffff00
  | 0, 9 => 0x3ffffed00fff88ffbdb8800fae88000000032fff8800d2cf2ff
  | 0, 10 => 0xfff8800d2cf7ff00072f2ffffaf22d3080000000fffffed000007700
  | 0, 11 => 0xfff8800fffff00fffed00fffed00000123200000cdd2c8000fffff00
  | 0, 12 => 0xfffffe8c0fffffcd00000fffff880000077ff00077ff
  | 0, 13 => 0x2d37ffffffedcd2d30d0000000cd2d36dffffffaf2d2c9232fffff00
  | 0, 14 => 0xffffffffffffffd2c8000d2c92002d30800fffffcd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 118 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 118 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 118 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 118 then wireAt i else 0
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
  | 4 => 3
  | 5 => 83
  | 6 => 114
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb8aa0c38675c9b020f28ac02
  | 5, 0 => 0xc1598de7bdbfbcf3ba5e2504b8c9e0eab8bbe3bbb8aa0c38aad6ca2da9fff9b7a7a0db4aa71e96f8a5e2e6eba05d01379f7c22c79e77b4e09893590f92f7dcd58d65688286dd841981ca48a1810f748f80bddeb97885932777e43d6676e760337420890f675f816763dc6a3f610071f15ec92ec75eb06ff95a1e036e52e9da26522e8dbb519311dc4d2f17ee4aa7bd6e479467c040cbe5463a9efbed37e3a5eb30d2d2b92fc3c6682b66a2db2901af2a28f3b1fb2871ee6927b801ee26c9108425dff1a2236d2b7b2352f7d61e87e6341c04c67b18adfa9517b9423b1613da6810f1d9f410d7a64f0f436fd70ddb20840c8ccfdc0bf73085039f63a401956e55
  | 5, 1 => 0xff3a598cfbafedf1fa4b7406f2f91e47f1e137b4efc52616eab1ea9ee6addc3ee59b5ebbe548b92bdb9230abd8a1bf30d848e86bd1474dedccdc6ad3cb373542cad0e089c5bf4cbdc2bf32c0
  | 6, 0 => 0x69b4de3968111a2b663d22966553873964ee17b563a4733163069edd62457c065acf0d6c5996289b57227ddb568a494f566a035455bbd1f453083dc5511544f24f577b814e872d3a4bae297f47cf14f8479e5ac5477f15a4446534ef43b39c2b416dcc4a3d08c2323afeb71c39f23b4436e6c8b8362910ed32abd2bd3262073831a333aa3135faf82f7892332d0dfcc72b02e9f02afc17e62aa13bac25dd97ca25cd91e92485f8792182bb76216887d11b58d5fa1b3fc82616a4c38516175111153da8bc14a6b2341249c6e81085cab810710c500fe011240e9757710e50dca60a5e13fe03f21963039f63a40354b9ec02faf5b50211824901e5f44700804d26
  | 6, 1 => 0xfe4e40c0f6b07824e703f20ae4ecff9ee25e28a0e114841cd3806238d04a70bac94cc53dc635aae5c5095a34c1d0a0cdc16b656abf413fccb8d0b775ab07f9e6aa84bb06a912d827a82ef62ba6a2efcea5e2e6eba3e41fb8a3c9ec139adf2fac996aad23970843d39661eed39553c75a936795648f028b4c8dfb50e08a3b6098863cd90784d010b88289d7c081ca48a181ac4a31811e803b8118f013802b286e7fb17ead7df95a5e7cd87af276699349744373fa73a32292732590316ec086196ddf7d246b454bb3
  | 7, 0 => 0xf150752ed8f9f269bf98b147a5e2e6eba3f876e644608fe22932dee32659db2811927a61
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a200002004000003080000411000100c400411008018a62100340412008418a4005103880082071001040a2004888040000320400040710001402200091904008521080122071000000000064082400000000080c071000280e20068014400901048000c05100324c82000001c20000000005900710032002200
  | 1 => 0x60080000c11000008020000310400004088000085100001082000000840000648800000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1040
  | 5, 0 => 0x8c40234c34f08a38d04220008920c2ca2822481c61440c2
  | 5, 1 => 0x31a60d05235948130d6035ca00c3085953cf51348c492442
  | 5, 2 => 0x808118330c49b08c6913d2044342
  | 6, 0 => 0xcc8a63259120c27608c34a20a181f30a78c28c0c20dd70a
  | 6, 1 => 0x4a2082320a020e72928030927524a274a0820e098a48c282
  | 6, 2 => 0xe031d8223027420e074230308c29c9cc8a08928e20e0082
  | 6, 3 => 0x48c7128208524832a00d2083a4c
  | 7, 0 => 0xc30c30c30c30c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 170 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 170 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 141 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 141 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (33, 1), (3, 11), (8, 9), (41, 9), (10, 11), (16, 17), (19, 17), (19, 27), (19, 51), (24, 25), (26, 27), (33, 49), (35, 43), (35, 51), (41, 43), (41, 57), (42, 43), (48, 49), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 3, 33, 3, 8, 41, 10, 16, 19, 19, 19, 24, 26, 33, 35, 35, 41, 41, 42, 48, 50, 56, 58]
def r2sG : List Nat := [1, 1, 1, 11, 9, 9, 11, 17, 17, 27, 51, 25, 27, 49, 43, 51, 43, 57, 43, 49, 51, 57, 59]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [20973298450689]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcf7e460eb23cce005bafac8c
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050505050505c0c0c0c0c0c0c0ca0a0a0a00000000f0f0f0f00000000f0f00000f0f0000f000f000f000f00a0a0a0a0a0a0a0a303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11add5ac6ac6885
  | 6, 0, 0 => 0x46b15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831a3535d281f0127fe024f03f019c61c01f3972b28b5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1575923ff2007fe400f57f019d69e3fffffaa29b7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd55e79949113e5430f0260ba0bb58c45
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (3, 1), (33, 1), (3, 11), (6, 4), (36, 4), (7, 5), (37, 5), (6, 14), (7, 15), (8, 9), (8, 12), (41, 9), (10, 11), (10, 14), (44, 12), (45, 13), (16, 17), (16, 20), (19, 17), (19, 27), (19, 51), (22, 20), (23, 21), (53, 21), (22, 30), (22, 54), (23, 31), (24, 25), (24, 28), (26, 27), (26, 30), (61, 29), (33, 49), (35, 43), (35, 51), (36, 52), (38, 46), (38, 54), (39, 47), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (44, 60), (45, 47), (48, 49), (48, 52), (53, 49), (50, 51), (50, 54), (55, 51), (53, 52), (55, 54), (55, 63), (56, 57), (56, 60), (61, 57), (58, 59), (58, 62), (61, 60), (61, 63)]
def r1sG : List Nat := [0, 0, 3, 33, 3, 6, 36, 7, 37, 6, 7, 8, 8, 41, 10, 10, 44, 45, 16, 16, 19, 19, 19, 22, 23, 53, 22, 22, 23, 24, 24, 26, 26, 61, 33, 35, 35, 36, 38, 38, 39, 41, 41, 42, 42, 44, 44, 45, 48, 48, 53, 50, 50, 55, 53, 55, 55, 56, 56, 61, 58, 58, 61, 61]
def r2sG : List Nat := [1, 4, 1, 1, 11, 4, 4, 5, 5, 14, 15, 9, 12, 9, 11, 14, 12, 13, 17, 20, 17, 27, 51, 20, 21, 21, 30, 54, 31, 25, 28, 27, 30, 29, 49, 43, 51, 52, 46, 54, 47, 43, 57, 43, 46, 46, 60, 47, 49, 52, 49, 51, 54, 51, 52, 54, 63, 57, 60, 57, 59, 62, 60, 63]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 43
  | 6 => 565
  | 7 => 993
  | 8 => 279
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4372a75ebbc17cbdff8adc2de61ae49dcfafcf7d7383359c3870f0dbeeb7663be040037b7bad9f3b3f7471aafa1b28aa954f45da798be06a362514fa08a055b9ba41152933409548f4176b68efd9c9d8c2550a98a5c60e5809847747eb96e1c7ce0e63c7b5365da783315da77c0c6b5640326285dac36bd4f8cd8b24e76c39f4c1e59004280360a3fa0edef2baa2ea927818dc725778fa21f676610177e716d09a7a42608d7fdac04674300
  | 6, 0 => 0x16b7e406160be5361603466915e6266715934ec91557aae5152ba1c914fbe73513f60b6613b98fff13117ea011d0d96d119856801161e45f10a530650fb71aff0f86f3620f6cc9900f4b7f560e8ccaab0e5e03720e117a380dce5bee0dc5b2b60d89dd800d7363490d2b77a80d20fe830d0dc8ec0cf0b81f0c578e490c1bdfc30bfd00f40bf71cb30b51386f0ab1918c0a532bb409d9ee1708d7f62e08811ef4084942fe077a49670751eef8073c0d49072b87450702bdb006cc847a0635b8e305a3816004f7b35304cb16cb03e84179039f441e0314456602cb356c0276619a02537e1f01e34f96017bfb4c014ae29b006ac78d006244bc005988590036c0e1
  | 6, 1 => 0x2e2ecac82d91cead2d0454122ca7cc942ba9181b2aa5d5152a9652ee2a6414de29fe7a8129d1e9aa28c277d028ae58f327ce617927cd26902779d6c2277272fa26fccbbe26c1d593264cfe782604eab2260468cb25d1887c25a724eb255c6f8e253ed5b12414641e2374b284232d1b4922ced8f7228932ab21b5e52121b584e7218a9f21217b5016208b7a771f5aed031f232a691eb2532d1e76de711de8e6291de864821dd3c1c51d5b79221d4da8f91d4bb1b41d4a39ee1d2b956b1ce511831ce15ce41c885e621c6c07d01c0f641d1bc8766a1b6e9d7c1b177a501b1033f01a755d051a2c019b17fb085917f24f6d17eb03f11746e368172686b11725f123
  | 6, 2 => 0x4452cdc343d6b92f43616789435428c14297d6804227812d41db5204417a81cf40ff086f40d19f574077b54f4038d5dc3fbf8a8c3f082ffe3e74c7453e4d25a23df477883d6089e83d45543c3ceb39363c94345f3c29442b3bbb587e3b94070e3b62ddcf3ad916173ac2154539fb5db839f739523981e442396aa3ac394fcac6390ee78538d5ce7438c64d7a388a91db385f4f11384c197a3795ded73776c2743723f06236b69aa536369b91353436f534ed6245349f034333d1d7f933bf6f8232dec13332c1d99e3291cfdf3284005e325beb0132124cbd3209c3cc30df228d30770714304608593020fa06300c1d322f3679eb2f2d73c02e5295f42e4241a5
  | 6, 3 => 0x5a3605d15a11148a59fee10f59ea9fcb59df37c559c60ea1596d1b5658cde3d3584d05f357c70ba957b0af525738c896565b554155e3a3fc55d7f5b655853e2454b154c554761e8b540db02352378dbf520a99a851d92433514f012250ac6bf350a1d65050a17daa5099632f4ee43a9c4dc98a5c4dc9058e4d6b5b034d4960534c856c514c73adc54c25a70a4b75e4614b6882954b06fa194acaefcf4a930f0f49b8e40249aa5f5a499406904931c4c84926b5104899c9b048893a7a47ef3a5347aa693847741cc4473215de4711a02a46e541f646ce4337469f2ef4466e3039464921e6460cb9b245f62df1457a83134516ee5f447e59e444668fc84459c9ea
  | 6, 4 => 0x7701c61f76b7c557751615e57429a63f74297a2b73be70f371b6a982706c8ae7705464f46ff0f0146fd531076f382f466f1509bd6f0d190b6ea6c4f46e92794f6e00eb676ce8a1bf6c3abd266ba26c6a6a4463e56a0153b269e4659d6929058e69251ab768b5a35a68aa3264686fcfa0680d09eb67a812d0676bffb366f9338a6653a89c66427f57662a0a42661b136a661467a165ff6a2e65bc40d065a76f75659203d6653d59ad6493b3bf647844aa63f8b1cb628b6774620c3fce61d3c4c66173164061464e05602bb2d35fc62c505f8ec7065e9751bc5e2a011d5e0050ce5d8ac5d65d3a1a4e5ce356765c89fc1b5b6308595b61d19a5b28a86a5a7af5a3
  | 6, 5 => 0x90af228890a687138f8bdc5a8f4176b68ed17bd68eb171598e8f081c8defa5208d29edff8cac943f8bf41a728ba553578b519b448b047cde8af19cfc8aeb8fb8895ef586891f5939891e122788e557b988931dff886ab7fd87755c368643348c85ad2adf856b869a854f651885483074853d319d8505e92a84d9857283bca44b834b82fd82d2e450828624ff8280472c823ed4a4823172d882079cb081ddbffe81ba68ab8168ae0180a318bb7ffa985c7fefa5537fda4eaa7e7c2e097e73597b7e4751ad7dcaccc77d8dfd717d49d8647bcc9cb17bb44a5d7b4b54ee7b3832d67b2f800b7a9b283c7a57672a78d9cae278a44247779a8f9a7747f7dd771b4f4f
  | 6, 6 => 0xb7144663b60a7f86b5cc4715b4874e45b430eb2eb3b8f06fb3323392b2342421b0a69a8eb06d427ab01c8cbfafdeb335afc5c62faf81c9c5aee68b62ae4ef2e8ae360c66ade53914adacf494acdc5721acc93509ac8da16cac59af4caa5b5a16a9420312a93ff472a8b3a965a726a197a6b9e057a683fe8fa4b2004da4a14780a303ad69a24bd05aa1bdb771a1266c3e9ef473049eb63d339e9183589e69a7589e4115379e2dbe589d7ba7379c7d7edd9c1a15d69bd552bf9bc64f1f9ae4ef8c9a7fd07c9a1c7cb998d9029e988244fb9806ef0497c16bca97a7848895c5217f952614c694b1cd8f947b8c7a941c571b92e079f6916e84099157a7eb91440b27
  | 6, 7 => 0xe427bbe0e1d241a2e1ce3c1de1bc90d2e0877e5bdfa947b9debbf901ddef91dadcc9e4eedc240b61dbba9da2da720627da4ef925d8e251aed8dde722d8be031fd7ed9eaad77bb035d72dad65d5ace93ed51552b6d4879668d3225edfd1af4a74d1821633d0ca1818d0654d0acde98e80cdd66c68cdb5173bcda92b94cd8f28a8cd31eaefcd0a2ee1cc539fb9cb62548bcb4742dccb2caaccca706426ca62abcec91e7a09c90f3aa9c847f867c7755d16c5765eeec562e7c2c55415dbc52ff14bc3a85e1ec39d5637c1b47ffbc1335eb1c0c50a43bf666da2bf5e68cabdd2414abdbc3719bcce8ffebb1e776bbae3eb25ba40ec3dba004b1db8d08cf3b811bddb
  | 6, 8 => 0xff3db98afedd779bfe9cb331fe644602fe451b2dfe26c8bbfd3b5006fc48bce7fc249368fbdf0c36fba16ea4f9d7acc9f9ae16d1f97d1816f954b9fef94c4774f8a4c5c6f86e0c57f7560a7bf6c8de6af6c3e5a5f5851674f406d2f5f3eb99b1f3e9249bf358ccf3f28f4d92f213c8c1f0d5787cef8bcdfbef7e1c63ef294550ee5f9231edd9238cec4582deebe74499ebb11d6beb4bd181eaf9db71eaac80c6ea509545ea147a5ae986d3dae8e0fa4de87b3f71e851c4d2e80808dae7ec6d60e7461857e70ee7d7e51c8c33e4ae2957e4aa8d96
  | 7, 0 => 0x945f34c0933d49e09313f1d08e3b35808cb9ce1089658ad0895d5190883b66b086df8bb08582cce08485be908359101082a1dbb07cb813407c6446507983db60750f592074e33b2074a9e19071ebcc606dc1cba0694c235065b88aa062c153d05ab6a7705a694300584bedf0583d111054784d90533fba604fa6d9d04e90f2c04715e160462e1350458ae07043d33b904378c040405c08203f5a31803eaa8bf03e863b503e8417903bf2a5503bac9c50395147d0361e5ad02f2e5b202e8500f02c7e1c602c4fbd3026f38e5025e557e02463e47021f224601dd076b015f401001387c5e012ab45b00fc658000bcc88900a8eff1009978f50010041b000f7f4d
  | 7, 1 => 0x136036f6135b2fff1357233a133bd65512f5bc5712ecadbe12dd98a112d14cd9122fef111227f09d11ff621f11ac3450112ed0b1110fc78210b47c75108dfb00108daa1e1082e40b0fef386f0f4449ac0f27162b0f05699e0ef2837c0eeac9300ed4fd100e61175a0e5684bd0e1717010d8893c70d6a41550d52fdb80d1a20270d16ec7b0cf8593e0cb671530c9338bf0c578e490c31198a0c2d1daa0bf1fbec0bbc79f50ba8a9e60b77d3700b70e1e80b66943c0b2284d00b0ddcf50af1588d0ae4e73e0accf95f0a9e90590a83948a0a668a080a533d690a51d1c70a4e56090a4a18090a2632930a200d4a0a1c88f409baeccb099aa7e7097f4255097df190
  | 7, 2 => 0x1f0fd3db1edbc3051ed593121eabde4b1e2098c81e0807f01e05f2111df8bf6f1de8e6291d9769031d2407091d0c61251c9476741c6ef0421c6686f61c54452b1c36942c1c0377111b5236211b086a1c1af585161ac426e21aba23451a812e9f1a4bbb151a1046591a0397ba19bd3c5d198257a3195e48381929eff61924cda419132ffb18f4e10a185ae160185a6271181b6ec817e0543f17dadb2a17d58bc31783d36c17729a95170706f516ed244d16b0e23816a7a1ad16936a431682538b165a2db31635ced61620269715ebf2fa15c5698315bf0bfb1586e4e015613a26155737d014e6f9fa149a4ea1146907d91407416d13d3a4da13b98fff138bc72e
  | 7, 3 => 0x2b18b8892b070f5f2af1d2852abf74ef2aafe6892a8f35402a62b2842a5af2ea2a4e745f29e3585e29c95011297cc0d4293c0fd5289b69732885da4d283bdc1f282ec36b2807443f27f773d827827f7c27360ac12725cb4026dbc0be26c8057926b85e482604eab225fd7cc625fb5ca0257d279f2571cc68256c50fc255eaa5025492096253544ac24f4abb424df9f9524bc32c9245dbecd23efb98523aa13392331768c22f43aa0227fb629223769d3222383cc21ea349621c06e8b21883b57217ea905213604d52129344020dc7ec920da045020d9601d20d83d9920cb0c8a20b45b682076b11e206d00e3204765261fc2cfc71f8c9a121f8166861f601c51
  | 7, 4 => 0x376f6246371fff31371be02136c90eb036b623fe35a4da9635a12634359ae37e35907712355a85df350939373503eae53502d30834ea9d853487b4ef34824e4b344e166f3446887b3409b91133f9e51d33f8b6f933e033d933bf6f8233b3dc6c339a4d6d3326806b325ebc0c32251c2f31f3ad76316e3c87311656bb30fab30230f8fd8130b430ce307c57413037a380302c87ea302a0ae3301c9a442fcef3112fa0d4092f75dc922f4cd03b2f3679eb2f244e602f03ee1d2ecf95bd2ea6e4492e80ed852e2ecac82e1f778a2e19b6e22ddbe4da2dba570b2d91cead2d81375d2d7eac952d3b57e62c2b3afa2c0d41422ba9181b2b73b5672b6d142c2b411ce6
  | 7, 5 => 0x4477af8f44656a0c443c3cc74433319843e3fd0e43e12dec43cf6b8543b8b70e43546aa642fd434042ed00d242b870d042a5c7fd423d3c4e4224a1e6421efd3341e6977c41953c0c40fbfef940e06b1a40d19f57409f8ab4403aa2ec3f6527fd3f4ff09c3ee60e733e313e683e2a98cc3e1624123e0dd0ab3da22b0c3d5db2783d3209773d1f58a03ceaa2313cdb8ba63c771e663c1c51473bfbc27a3bd23dc43bc75aa43b58f2743b49e5a83b27d3a13b22fa393b1929153b02a7df3aa0418d3a57310839f42c15395c8367394fcac63918d83838f9f1d038f9c63438acdaf93899b8e13893beba387cf53238615262384c197a3805db103795ded7378eaa33
  | 7, 6 => 0x535b431e5359b3fb52dfc4235271f78f52083abf51db4f1a51ccfdab5142489f50fcb6f250fc017750f4e59f508168075011dd494f968dac4f09552f4e42b01a4df9f4364deb64974cfebf194cefaf374cde4bde4cc68be54cc3be474c2e2dab4c24813e4c0001974bafb81c4b6020f54b5a26174b0721694aee95694aa656694a993d914a97a0934a058ddf4a04c69849b921ee4926b5104904ab3748acad094899c9b0489636af4887d501488041ea4852601f4851f9d2483280b84819470e4804f0f947ef23c546f8474e46cfadf846ba482546a5aa934696f8e6465ec40946427c0b4623f11045f92e7345f3d85945a4de7d459ded53451526ee44b81819
  | 7, 7 => 0x5f1e84675ef22cfa5eb20b5c5dfefb045dc250ec5da2a9675d97f1e35d943cd95d90f5bc5d37922c5d0c7e285cd935075c90af7e5c4617e25be7e2d45bcb68945bb9c0fe5baee2335b96d7675b4d15e35b26af105b212d615aca5d735ab8a9c85a5f46385a5206195a1effc55a0fd82c59d2e09259cb464e596d1b565916f36a58fc5c9c58e8301f58d6963f58d6117158c2ef595896b7bc5874c9ef5852a2d8580aba2258039e4a57d590a857d412c657c7823d576511a957378c385732b2ed56f73cc156590b955626438a561dc4fa55eaa365553ccb0f5539a68b54e086b354b21510548cc5b5542a9fec53d44d6b53cd31935396465d53857156535d66b7
  | 7, 8 => 0x6ad5748f6ac5e7666aa680f36a7bb2e16a75398c6a6c21046a6356dd6a5e2e496a0ced6c69c1909169be6e3d69548d246951e5e6693e0e7b68e5b1bd68e057d5689eda7668377a74681a141867fcab5667f8c41b67c3a34567a812d06739e71166f50778668f7aaf667764ed66731261664606fd6625159d661766a565ff6a2e657dcd856539ae46651e206d64a6aa8e64a5af076404482963ccff8763b72ebb63a97e4063965c28632d205c632c349262d6318562b5130262b4f35b6245d479623ca5aa62387e78623567bb61cd4cf861c762736178d6cc60d6c19560956ca760703dd7605ea918602bb2d3600403e25fe54eea5f83829a5f6459b65f4ae1ab
  | 7, 9 => 0x7d2f62d37c9f7e7c7c8d51b07bdfce387b8055d47b594b057b11ecbf7a5716df7a453b297a451b037a2c70097a1a3cad79fd2fbd79f15f8f79bb6d63795921fc790df74a78ecff3a789e7b0c7864cd8a7862d68977f91bf477cfa30e779a8f9a776cef3576af784d768b955474f44fdf7480d24774730a65746d4f6b7450cb7a74391d8f742c69d2742722e473b91d9c73b59d937357c99472f65dc371ebea7c71cee00e71541dde71347e7f710533a27098f8c1704a659070176ec06ffe82386fe1c87b6fa458616f21cbf56f1509bd6e9fdaee6e0cd92a6dd70a656d72199c6d2479296cf613a06c8765fc6c873f416bee9c076bb38dc86b77266a6afb3f02
  | 7, 10 => 0x8e29d7d78dc869d08db64b228ccad26d8c488a708c3afb688c127d8a8bc200e88b55b5f88b047cde8addff2e8ad418d18a8076138a22a43e8a0a542789dea0d6884d314687b698fb87a82a1f87592602874a584a8746a1cb868b04e4865860d186453eb98626c9b88574e552854f6518853d319d84b77d6d846faa3f84366cf78413e22983b23af8838cae8a82b183cc828b485b82771924823c15fd81dbb5a881975c238167be3480b63ae38071031e806943d17fefa5537fda735e7fd637837fcb0c4b7f8349fe7f68323b7f2e03877f29300d7ecb7cd67ec9c7b37eb814087e9f37be7e9642097e7ba7e07e71d2907e5eb0787debcb257de5e2f37d6e9ad6
  | 7, 11 => 0xa219d787a18ed7a9a0cb8f37a0b1fca3a06a0ba9a04acc1e9fbed9729e8fb9389e2dbe589dfc23f69dd97e959daa7bcd9d4e037f9d3df8079ce1f1779c8088b19c6d66999c26f80f9c029e899bc290909bb392f69b6f9ad19b27740c9a43ff8699c5b73f999e2244990e95b299016ebb98a206619812780897e2ad7a97b2375996ed6b4b96ae3f2d96816d65967c8c2e96730e9295d3ba7d957a19a993d56e6b93d1e25693a2254a92fb6e899296efa992646ea39237841891ecb7d99115af4390553c578fe691558fa4fb548f577a9f8f46575b8ed8dd848ed3aa658ecc8e8d8ec7b0ec8eb6e2ca8e8f081c8e7fa0178e6a85208e5910f58e3d634f8e2e01ec
  | 7, 12 => 0xb89bc33ab8329afdb7fafb32b7a8f6efb6fea666b6e0674bb6df6e11b5ca4c10b574c2ceb558942eb5449823b4bbb986b4081b57b3cca69bb3686ebfb3520c41b334a6f3b3162dc0b2ecebc2b29c2d66b1ea3e9eb1514e89b14516fdb0ff93c3b0a5c68ab06d427aaffbd78daf8ad50eaf81c9c5af6a54ceaf470c66aee9412baedbeef0ae40f7faae05ce63adf95653adcd7a96adbb5be8ad7136f2ad5b22f9ad40cc1bad0806d3acd6670dabf9e0bdabf49090abc391d5aa82d705aa246dc5a9c34916a90f5829a8ca0453a8255610a7352dc1a726a197a7153f15a5fc6fe3a5eabc38a4a14780a42ac53aa3b74bbea39c9fa5a307e057a303ad69a241a4fd
  | 7, 13 => 0xd57f7a4cd558a97bd553e3d4d51552b6d509cd6ed4ee2432d4c51439d4a7688bd466f399d3f4576dd3eac63ed3b61efcd2d4b27bd21ac315d17225bbd160c262d11c0b79d0cfa936d06121becfd785f5cf688014cf0a6f0ecef74cf6cdb98681cdb5173bcd7fbe86ccbf29a0cc4309eccb7d4e04cafc3a61c9fb10a3c8da031cc88b993fc87a937dc802f5cdc7db9be1c77e063ac722c4afc673f56fc66f5291c57fd30dc54df820c406c3f6c3c143e6c3a85e1ec22b236ac0210169bff50da0bfea1328bfd0573fbfb0bb14bf851e63bec5fc52bdef28d6bcfe4169bcf80b4bbc885194bb742655ba949ddbba606b29ba49ebecb9dd9279b9720104b8a29804
  | 7, 14 => 0xf1dfc445f0ba83bfefa703a7ef8bcdfbeede5f57ee60f2f9edf00c4cebb11d6beb9304d6eb80d15beafe163ceaed3c19eaa78c21ea929339e9a37503e8bab8e2e812d2c2e75621b1e7311744e6d3c175e67125ffe6711f6ae6334511e4c24696e4844c2be458c67ce398d376e2d0f16ee2cbffe1e2a82170e1989ce6e16729fce0f74a87e05ce993e00d90b2dfb96348df0fbfd0de8ede08de41b497de15f73cde03c3c1ddef91daddebd2b7dd5f5873dcdb7e30dcd62ec9dcc9e4eedc8e32f7dc240b61db6fd9b3db3dab48daf3b57dda803c01da03323cd9fde2d5d9084f52d8b63777d89c90c3d857c640d852b343d82ac424d7ed9eaad7781e3dd5fede1c
  | 7, 15 => 0xffb3ea6bff3a2dc7ff2fc474fedbadb8fe3de3e7fde8b58ffdaefc54fd2ce99afb9c1d90fb88fb78fb6d2ecffb31eed1fb2abd33fb10699bfaea6e76facfb439faac740bfa9321d7fa6aefcff9c5a654f7d411bdf6f4507cf6c8de6af6b5bc52f6ad0987f53d07daf4a423e9f41c0488f3ee0630f3b02e20f27f4f9bf21939acf1fe0360
  | 8, 0 => 0x1f601c511f28e87e1dbf2e791dbda0291d291e511d0c61251c3bd1d81c1a73291b9b06e31ae554351a51558f18b98c20186b8f5c180f157b179ba568178028051723715416ed244d16c885cc15303b88147ef837147be17a1439cce4141f8fdd140ddc3213b478a2131d3b5412d88d1712b53745126ac74e122bc8a911f546a611c9fc5910dfc44d108cbea20f52f7e70f1faec60de1f81f0dbed9ef0d2c2e290cda57470cd4669f0cc838990bedd9ed0b5d6d290af1fed60ae68dfb0a5133e10a4a18090a0dfbfc09efeca509d69a7109ab8b68093db6800907828d075d3abb06d33f7405a02dba03cabac202c7e1c601dd076b01737d8800f26ece00ccee94
  | 8, 1 => 0x4f1c75a54dbe06b74d2885244cfebf194cd3f7294c50a0f34b550f714a258bc54937a4af49370ffd481a343c47c09368479295b94716cec64541e84844aae86244333198438a01154307780a42de074341a234a640fd5c89409f8ab4409e34a43f521ef63eca17bc3ce83b323c8ae61d3c79d3023bcc4b8e3a4a87f93a2919be3a1aa6c2387f886f3795ded736fa74a836b623fe36aa15773578c84e34bd92e333ac494931c32ec330c2219f30452eee2f75dc922f21b87a2ee5f83b2c9d909e2c8995d12b7a0cc62ad2a9b42aa950482a5066c52900b4f72781934226c74c06268e2ccc25029ba324f1d90e249d63ef23937e8521f40ce021a9023c216845b4
  | 8, 2 => 0x84013fe7836a9b7e8319913682fc96368128f3f38077f7197dc3c7c37b7c8fb07ac297f5764d3db57596bf2d759045d873e927a173a4843a71801e44700149d46f7a8d556f1f7e7a6d7b8cdc6d42739e6cd46e566bf5ec266bee9c076be3cd786afb3f026a75398c6a0e5a8069999003690b818467360e8c6722ad0067108e52655be55d64ede01564d6e24c644d15206438425e6430b85d63d8096f62ec404961b0ce8d608a602b603fd0126013f4556001d5a75e4e7aea5a910ab559bf3e13596d1b56595bb8d458bcfd2355fdc57d55da718053fb90b353d943355325690852c0d00a51bfab7251a2f1b55123e01950d632f750429db54fc5f4ae4f4e6d21
  | 8, 3 => 0xdae1e332d90e7f38d71460e3d6363344d304bc80ca93785dc9d81675c66c1ee5c3753fb4c3101f35bfb0bb14bd4946fdbc41653bb9653685b8db3bf4b4659c05b401a675b1f1f8aeaf8e44b8af7aafbbad7136f2ad70b361acd99b96a90f5829a8fc3611a6ea9da8a68498dba4c92733a3ac4ce7a05927dda039bc459deb9d439dd97e959cf9c3bc9cee05e09bce994c9b0132a19a594c8199661cd89914f27f97e410729790a9e095b97c50958aec459492ddb2935864a69353153f92e1305c91ffdd07917f8e9790943691905c70fb8ed4acb68e6a85208dbf9f568d8425078c27a7848a713de38875e2ba87abe57287a8462486ac8c48859d96c684613cd4
  | 8, 4 => 0xfffdfc59ffb3f673fdf4a2a0fb6d2ecff80adb2cf6a010b9f5b49804f3c7c4c5eeb98278ece124ddebe13684eb7c0bb4ea929339e7311744e6c3db03e337d007e2182b15e1f09bdde183f5d5e17cf3aaddef91daddba2f26dd44ebef
  | 9, 0 => 0xee12c54dbc1d1430ba47a138b749d50ab3136853b03b1c5f9437159c8ff96af68f8b65ae5d017f514e31041e46d957713ef2c9303e51fe3b358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafafafafafafafaa0a0ffffa0a0ffff3333333333333333ffff0000ffff0000ff00ff00ff00ff00ccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0f
  | 0, 1 => 0xa0a0ffff00000000f0f0fafaf0f0fafaaaaaffffaaaaffff00000000fffffffff0f0fffff0f0fffff0f0fffff0f0f0f0aaaafafaaaaafafaffffffff00000000
  | 0, 2 => 0xffff000000000000ff00ff00ff33ff33f0f0f0f0f0f0f0f0ccccccccffffffff0505050505050505a0a0ffffa0a0a0a0f0f00f0ff0f00f0faaaaaaaaaaaaaaaa
  | 0, 3 => 0xf0f0fafaf0f0f0f0aaaaffffaaaaaaaaffff00000000ffff5555555555555555c8c8c8c8c8c8c8c8a5a5a5a5a5a5a5a5ffff0000aaaa0000a0a0fafaa0a0fafa
  | 0, 4 => 0xffff0000ffff0f0ff0f0f0f00f0f0f0f0000ffff0000ffffffff0000000033330000ffffffff0000fafafafa000000005555050555550505ff05ff05ff05ff05
  | 0, 5 => 0xcdcdcdcdcdcdcdcdfafa0000fafa0000ffff000033333333ffff0505ffff0505aaaa5555aaaa5555ffffffff050505050000ffffffffccccffffa5a5ffffa5a5
  | 0, 6 => 0xffff00005555a0a0a0a0a0a0a0a0ff11ff11ff11ff11ffff0000ffffffffff00ff33ff00ff33aaaaaaaa000000000000000055555555a0a0a0a0ffffffff
  | 0, 7 => 0xeeeeeeee00000000fafa000000000000ccccc8c8c8c8c8c8fafafafaaaaaaaaafffffffff0f0f0f0f0f0f0f000000000ccccccccc8c8c8c80000ffff00000000
  | 0, 8 => 0xffff0000aaaaccccffffcccccccc0000ffffffffffffffff0000ffff0303050505050f0f0f0f0000f0f00000f0f0aaaa8888aaaaaaaaffffffffaaaaaaaa
  | 0, 9 => 0xffffaaaaffff00000000fafafafacccccdcdcccccdcdffffaaaaffffaaaaaaaa0000aaaaaaaa0000aaaa00000000ffff0000ffff5555000000000000ffff
  | 0, 10 => 0x505ffffffffffffffff000005050000fffff0f000000000ffffaaaaffff0000aaaa0000aaaa0000ffff0000ffff3333aaaaaaaafafafafa3232323232323232
  | 0, 11 => 0xfffffffffcfcccccfffffefe00000000f0f00000f0f0000000000f0f00000f0ffffffffffafafafaffff0000f0f000000f0f0f0f05050505ffff0505ffff0000
  | 0, 12 => 0xaaaa0000aaaa0000ffff0000f0f0ccccc8c8ccccc8c800000000ffff0000ffff0000fffffafaffff0505ffffffff05050505fffffffffffffafaffff0000
  | 0, 13 => 0xffffffffeeeeeeeeaaaaaaaa88888888ff03ff03ff03ff03f0f0f0f0fafafafa00000000f0f0f0f0ffff0000cccc0000ffffffffccccccccff03ff03ff00ff00
  | 0, 14 => 0xf0f00000f0f0f0f0aaaaaaaaffffffff00000000aaaaaaaa0505ffff0505ffff0000000033333333fefefefe00000000000000000f0fffffa0a0a0a0f0f0f0f0
  | 0, 15 => 0xaaaa000000000000ffff0000fffff0f0ffffa0a0ffffa0a0fafa0000aaaa0000ff00ff00ff03ff03fefe0000fefe0000fafa0000f0f00000fffff0f0ffffffff
  | 1, 0 => 0xfffffafa000000000000fafa0000fafafafa0000ffffffffffffffffffff0000ffff0000ffffaaaaffffa0a000000000ffffa0a0a0a0a0a0ffffaaaaaaaaaaaa
  | 1, 1 => 0x55555555f5f5f5f5f0f0f0f0ffffffffccccccccccccfffffffff0f0fffff0f0ff11ff33ff11ff330000000000003333ffff050505050505ffffa0a0ffffffff
  | 1, 2 => 0xaaaaa0a0aaaaa0a0ffffaaaaffffffffffffffffffffccccffff0000a0a00000ffffffff0000f0f0ffff0000fafa0000ffffcccc000000000000ffff0f0fffff
  | 1, 3 => 0xff00ff33ff33ff33ffff0000fcfc0000ff00ff00ff00ff330000ffffcccccccc0f0f05050f0f05050000333300000000c8c8c8c8ccccccccff00ff05ff00ff05
  | 1, 4 => 0xfffff0f0f0f0f0f0f0f0000000000000ffff0000aaaaaaaaff00ff00ff05ff05ff00ff11ff00ff1101010101ffffffffff11ff11ff33ff3300005f5f00005f5f
  | 1, 5 => 0x555500005555fafa0000fafafafaffff0000ffffeeeefafafafafafa000000000000fefefefeffff0505000000000000ffff0000ccccfefefefecccccccc
  | 1, 6 => 0xfefe000000000000f0f0f0f0a0a0a0a0fffffffff0f00000ffff0101ffff0101fefe0000cccc0000ffff0000ccccccccffff0000ffff05050000ffff3333ffff
  | 1, 7 => 0xffffccccffffffffffffaaaa0000000000000000fcfcfcfcffff0000fffffcfcfefefefeaaaaaaaaff05ff05ff00ff0000000505ffffffffcdcdcdcdcccccccc
  | 1, 8 => 0xffffffff0000ffffffffa0a0ffffaaaafffffafaf0f0f0f000000000fffff0f0ff01ff01ff01ff01fafaf0f0fafaf0f0aaaafafaaaaaaaaaaaaa0000ffffffff
  | 1, 9 => 0xfffffafacccccccccdcdcdcd0000ffff0000fafafafa0000ffff0000ffffccccccccccccffffffff0101010100005f5f000000000505ffff00000000
  | 1, 10 => 0xfafa0000000000000000ffffcccc0000fafa0000f0f0ffffffff00000505000000000f0f0f0fffff0000ffff5f5ff0f0f3f3f0f0f0f0ffff0505ffff5555
  | 1, 11 => 0xff13ff13ff13ff13fafafafac8c8c8c8ff32ff32ff32ff320000ffff0000eeeeffff00000f0f0f0f0000fefe0000fefe33333232333332320000ffffaaaaaaaa
  | 1, 12 => 0xffffffff55550000fffffcfcf0f0f0f0fffffffffcfcfcfc01010101010101010000ffff0000a0a03333333332323232ff00ff33ff00ff000000fafafafafafa
  | 1, 13 => 0xa0a0a0a0a0a0a0aeeeeeeeecccccccccccceeeecccceeeefafafafaf0f0f0f0eeeeeeeeeeeeeeeeffff0f0fffff0000f0f0f0f0f5f5f5f50f0f0c0c0f0f0c0c
  | 1, 14 => 0xfefefefef0f0f0f0ffffeeeeffffeeeeffffececffffececddddccccddddcccc5555000055550000f0f00000ffffffffffffccccffffccccfffffffffffff0f0
  | 1, 15 => 0xfcfccccc00000000ccccffffccccfffffffffffffafaf0f00f0f0f0f00000000fcfcfcfcfcfcfcfcffffcccceeeecccc00003333ffffffff1111111111111111
  | 2, 0 => 0xf0f00000f0f00000303030303030303ccccffff000000000000ffff5555fffffcfcfcfc00000000ababababababababffffccccfcfcccccecececececececec
  | 2, 1 => 0xf0f0f0f0f0f00000ffffffffffffa0a0fcfcccccfcfcccccf5f5f5f5f0f0f0f0fefefefefefefefeffffffffffffaaaafefefefeeeeeeeeefffffafafffffafa
  | 2, 2 => 0xeeeecccceeeecccc0000333333333333fffff0f0ffff0000fffffafaaaaaaaaae0e0e0e0e0e0e0e000000f0f00000000ffff0000eeee00000505050555555555
  | 2, 3 => 0xfffffcfcfffffcfcfcfc0000fcfc0000ffff5555ffff0000fcfcfcfcffffffff55555555505050505555555544444444aaaaaaaaaaaa00000000333300003333
  | 2, 4 => 0xfcfc0000fcfcffffffffececececffffeeee00000000ffffeeeeffffcccceeeeeeeefffffffffafafafaffffffff0000000005050505fffffffffafa0000
  | 2, 5 => 0xffffffff50505050fffffcfcfcfcfcfcaaaaaaaaa0a0a0a0aaaa0000ffff0000aaaa8888aaaa88880f0f0a0a0f0f0a0afffffafaffffaaaafffffcfccccccccc
  | 2, 6 => 0xccccccccddddddddf0f0f0f0fffff0f0ccccccccffffcccccfcfcfcfccccccccf0f0ffff000000001111111133333333eeee0000eeee00005555555500000000
  | 2, 7 => 0x88888888aaaaaaaa00000000eeeeeeeefcfcfcfcccccccccdcdcdcdcdcdcdcdcfffffefefffffefeffff5050ffff50500000000000005555fefefcfcfefefcfc
  | 2, 8 => 0xa8a8a8a8a8a8a8a80000000003030303f0f0f0f0c0c0c0c00e0e0e0e0e0e0e0efcfccccccccccccceeeeeeeee0e0e0e0ecececec00000000aaaaaaaaaaaaffff
  | 2, 9 => 0x111100001111ffffffffeeee0000ffffffff11111111ffffccccf0f0c0c05454545454545454ffffeeeeffff0000fefeccccfefecccc0f0f0f0f0f0f0000
  | 2, 10 => 0x5555555555550000ffffeeeeeeeeeeeefffffffffffffafaf5f5f0f0f5f5f0f0ffffffffa0a0a0a0ccccccccfcfcfcfcaaaaaaaabbbbbbbb03030303ffffffff
  | 2, 11 => 0xffffffff00003333aaaabbbbaaaabbbbffff1111ffff1111f0f0a0a0f0f0a0a00303030300000000fffffafafafafafa03033333030333330000eeee0000eeee
  | 2, 12 => 0xeeeeeeeeeeee0000fafac8c8fafac8c80505050500000000fffffffffffffcfcfffffffffefefefe00000505000005051313131313131313ffffffff0f0f0000
  | 2, 13 => 0x5050505050505050fafaaaaafafaaaaacccc0000ffff0000000000005f5f5f5f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c22020e2874061501071410040186c34a1901854040150400c0e020c285c2c150a041410030101826a03038080c0c50400c0e0209280c22020803141003038081ea03070081a0c50400c160902a820060a0102541003038180aa040180802005
  | 5, 0, 1 => 0x1854041014a82050030106941004018680aa080b80c041a50400c041a12a89c06260104140803130400aa1d01854041050b80c4c0208280c4c0208095448030a80820a030a8400a2350200c44020d2820060b01085410041000834a080187c041e5
  | 5, 0, 2 => 0x20080317869410031700834a0303888040650200c041a06287406150801545a030a85020a0801838040950400c0e1b032820580301069410030a8ac0aa2a0200c041a5
  | 6, 0, 0 => 0xb80c7815010c9810031f054361060401006150481581004018545e1060405c06151e841854040180838006018f02a021909587604018e87210601854041c1c03180615010406e0c604010061b1b04d808350a808200c61a00c2a1c02831808330a808200c60200c2a32028c58080303808600c6
  | 6, 0, 1 => 0x400c2a020f12981003038b836366201240615010c981003038d80a2561500c2a0208095808031e054640560b80c041000121810030a80838476018548c02081158104401854041060200c74020810d8100401808341360400c161002909868030a808820c620064060219001868030a8fc04106
  | 6, 0, 2 => 0x20802a0208031806220a80820456041480602080018320301040000c6040d006150114581004018543850601854041027831868030a808204e60405c06071b0158102701854200561505c0615010418102c01808380060400c2a1c0291581004018549a1060b80c2a020e031898030a808960c6
  | 6, 0, 3 => 0x2f85c0615010418bc0401854041060197404102e0318b60401888043660416806150e0158080301040b20c604160061501041806220a80820576151580615010418100301040003862480c2a020803181034018400a0062a950061501041854040185420056040100607178d9898030a94c0a0c6
  | 6, 0, 4 => 0x40805c15010418d22d018540410604010d01501041810030a808126760400c1c02080e18102c01854200561a05c060208001810030a8400a6660400c2a65080958680301040006460418c0615010418b4031105404106040102c02080018c4030a808206163000c7c1501041808030a808820c6
  | 6, 0, 5 => 0x405c061b080018080303808e00c63785c0615011b98100436854041c60401040021b04d810030d840002560b80c280208001808030a808204e60400c5c150e0158080336008206b61a00c041c000318101701854ca1060401006390800180803010c8003161d80c7402081998d4031105404106
  | 6, 0, 6 => 0x1a00c2a023b1d5810030a8400c0560b80ce41501041806221f054041060400c2a1b081d1880030a808643860b80c44150801581004100545e1060b80c0410001cd806221705436106019c82a0208095810190185436106018882a100289580803110086c1360200c2a1b0813982e030a80820716
  | 6, 0, 7 => 0x40d00615010718061501040700c60181c442e010d9898030114c000c61a00c2a100283180803038086c4e604010f615010418102701808200060400c041c00115806221f054361060200c441517841806723d054041060400cf215080158542c01854041063c00cee0208031808030a808644e6
  | 6, 0, 8 => 0xc2a020808d40607110f804366041f80615010718105a018083800601854041030895908030a8400a4560200c2a02008c58108301854200564100c2a0208031902030a808200c64000c2a023f8318fc030a8400a0c6041f4061508015806223e05404106150100602080018080336008204e6
  | 6, 0, 9 => 0x4385c06150104182e030a808208a604224061501041806150d8404a0c6040b0060208001810030a8400a4560b80c2a02080318106a01808380060200c2a3908031910030a808200c64380c2a020809582e030a808206160400c2a020e219806850a808200c64000c2a0229831810030a80820476
  | 6, 0, 10 => 0x182c041021031810030e0140025643810061508015808030a8091e0c60200d1c02288318105a0185472106041a82c1501041808030a808120c60b80c2a1b080318100317008380060b80c2a8d010418108c0197438056019e82a02080318100445854041060200c2a1002985810040185420506
  | 6, 0, 11 => 0xb80c0e021b03180615010708a0c60400c2a020803d81004018bc380060b80c440208001926030a808203860406406150e01580607010d84a0c60424806150d8418105a01854200564880c2a02080e181017018700a0060188804100009583a17018540410604010066508001810030a8400a906
  | 6, 0, 12 => 0x413006154b8158080339008200060405c06021b04d806220a808207460425806150112d80803110400a00634a080615010418d281018540410634a000615011fd810040181c6c5064a85c061501071800040189804105019b00410128318100317054721060425006150801581003010d826256
  | 6, 0, 13 => 0x4f00c2a0208031810044e854041060200cd81002831810030a8240a2560401006360284d82e030a808209c60400c04104d895810030a8bc202560b80c2a0208269808030aa64200c60400c2a0208049810044c054041060400c5c15080158680301040000c60200c0e360283182e0336008200c6
  | 6, 0, 14 => 0x18b82a020e0318100451854041060200c2a0208289858030a808200c6040114215010418061501040cc0c63500c2a020e031810030a8400aa061d85c063a080158100419854041c6040113e1501041810031f054200561d80c74100289582e030a8400a3860405c0615178418102c0185404536
  | 6, 0, 15 => 0x4381006020800182e030a8700a0c63480c2a020e115810a701a98200560002008030106950e0401854ca106040d006150104194a030a808200c60200c2a650803185404018086c13604011481501041806150e0144a0c60200c04100018581003038b86c056018547e02080e1854031705404106
  | 6, 1, 0 => 0x400c2005000e1808030a80820ab60400c2a02082198100410054041c6042a8061501041806790a808200c60200c44150814185404018545e10601854041003031810340185436106018f0f815010c9808030d840000c60b80c2a02082a5810040b054281060b80d5015010418d2170181c04366
  | 6, 1, 1 => 0x42c4061501041810032e808385c6040d00607010d98061501041600c60400c2a5302abd8fa030a808200c6200100615010058100317054ca1060400d5c150104190817018400a00601854041012939810ad01854041060400c2a1b0821982e0356054041064900c4415010418102c018086c136
  | 6, 1, 2 => 0x18885c150801581003038086c86604010061528815808030a8400a4e60400c0e5d0d94d8000801854042b50400c5c1b08001810b4018540410601acc44150104182e030a850207365900c2a0208031832030a80864316040b0061517841906030a808200c60b80c2a02081398080311054361c6
  | 6, 1, 3 => 0xb80c041c00031810045d0540410601854041048031808030a80820b9601808380012831806221f054200560401006155c041806725b854041060200c0e3a0d8c9810030a8400a7462d81006b6010c996a17018542005601854041022831810030104000a96019c85c150104181004018bc20006
  | 6, 1, 4 => 0x1a00c44150104180615011d84a756018b82a020818582e030a80820c060200d1c020e1ad810040181c043060185420051c031808030e014000c64a00c2a020803197e1701854041065f0d0061501041868030a80820bd60c80c2a020e0318b4030a808200c65e00c2a0208031808035d85404326
  | 6, 1, 5 => 0x18f82a020818581017018542050601854041022a718103401854044160185404091283180803010d8260c60400d845d080158102d018540410604230065d3284190e0317054041060b80c2a023b1d5810030a840a0256018b82a0208031810040181c041a60400c2a02608e1898030a8092e0c6
  | 6, 1, 6 => 0x1680c2a02081cd868030a80820c46040118615010418061501041520c60200c041000139808030a8bc200c601854041050031810920185472106018f82a0208031908030a808202360b80c2a100283180615080148a3863480c2a0208115806220a808208660200c2a76029d58062e0a86c200c6
  | 6, 1, 7 => 0x18887c02080018765a018e8200560400c5c021b04d8001d01854041050401040150d8418d2030a808209c60412406150104198c030a808200c63485c06020e00180607170086c0c662810063a01041810030a808202360181c445d0114d810041005404106018885c0208001810920185420056
  | 6, 1, 8 => 0x2005c060219001810174f85404106040d006020e001810030a80820c8604010062f1b04d810041001c043662000c04320009581003170545e1060418806150104198e030a8400a3860409c0615010718101736854041061a00c2a02288318d2170b0540410634a500615010418106d0a80820256
  | 6, 1, 9 => 0x200c2a022883198e030a80820a960200c2a023b139806cc0a808200c60200c0e220d8d988004018c80a0066585c06150a0418100301040004760401006260104182e030a8082048643a30065d010418c6030a808200c6650100615010418d2031f054041060400c2a02083258000801838040d5
  | 6, 1, 10 => 0x401006d101041810030a8400a8660400c2a0204a19810030a86c2038604010061b0e001810d001854041060200c2a020833d808030a808a23261d8d0063a01041806a81f054041064a80c2a02081158103401854200560185404103a03181004018559c1060400c2a0208335810520185404106
  | 6, 1, 11 => 0x3f00c2a020e03182e03038e8043260400c0e021b0e1810d201854041060400c0e5d298158fa030a8400a0c60181c7402190958108801854041064205c06150d8418681701854041060400d0a1501041808201105404106018b82a0208139868030a808206461380c041000031810a70197420056
  | 6, 1, 12 => 0x15010061501041810170181c363664900c2a0208031810030a80820d560400c0e1b1b0959a80401854041060401006071c8d9808030a840a00c60b80c74020834d80615080148a0c6000200607010194063a010404ad360200c0e3a190158c403110540410601b08ba02080318100401a3804516
  | 6, 1, 13 => 0x150100615010c9810030a80820dc63180c2a0208139810db01854041060400c2a02083698100317054205060401040020e00184e031d00820d36040100615083658c01701854041060400c2a02083618540401854361060400c2a020835d8101719854041062d00c2a1002831868030a80820d66
  | 6, 1, 14 => 0xb80c4415010418080311054721060b80dbc150104180615010408a486018882a02080958101710054041060e80c2a0208121810200a80820256040b006150d84182e030a91804106150100607010d9806220a808203860200c44020e0018102c0185404106018b82a1002831810046e85420506
  | 6, 1, 15 => 0x42c806150104180607110086c25642074061501041868030a86c200c6040100607328d98aabe018540410604011be1501041868030a808200c60200ce415010418080311054200560b80c44150d8418102c0181c04366019e8441501041806220a86c202561685c061501041810041005420056
  | 6, 2, 0 => 0x1854280208115806072e808a60c61a00c0e021b031806220a80820d7601ab82a0208031808033901c043660200c0e221b015810030107000386041482c15010418101d01854041061a00c2a02081158b604018e8043260400c2a02083818540410054041060185404104303182e030388804366
  | 6, 2, 1 => 0x2074061501041810030a808209c6040582a0208095808031d008641364381006150d841858031105404106018540410229cd92234018540410643810061501041808030a86c20616040b0401501041810030a86c204560400cba022984d9081701808380060b80c2a1002921808030a80820616
  | 6, 2, 2 => 0x1a05c061508015868030a8400a646438100607010d98101701854721063485c06150a0418a417018540410604011c21501041810820185420056042040615080158100305008204260400c2a39080958080311054ca1060200c0e021b18598e3401854041060400c2a10028e1810170b05404106
  | 6, 2, 3 => 0x10030a80820e3604010061508389808030386c6c0c60181c5c3a010c982e160a80820736
  | 7, 0, 0 => 0x420200615010404ae04019c80e1501041c1003038e8041012b8202e03010406400746010065d0104018e040181c441508015c100401854041018b8ec10030a808382570439808030a80820e000400c7c15010419ca080b80c2a020839000615010404a0c70420008030104000e080200c2a0208391c003b018e8041012b0002e030a80820386
  | 7, 0, 1 => 0x205c06150104090e000400c2a02082a5868030a9740410063820080374854041071d8202e030a80838e3b0200d1c0208031c10040185404107438d006070a808200c72001006155b00864e0004010061517841810040181c0432003820061501040a63872005c06150104018ee704010061501041c00080185404105030007617018e804106
  | 7, 0, 2 => 0x401006ee0104000ee51d810063a01041c10030abb4041012b8007604018e8200560401006ec0104000e080200c203202801c103401854041012b820067a0abac041070200c04100009418e0875010061501041c108c2a00c2a02083ad4100401854041c70405c06071d00820e040185404104b831d2a04018540410063820a4030a80820737
  | 7, 0, 3 => 0x40d006150104038e081a05c061501041c80084900c2a0208380c2a5d01040a60c7782102e030a80820e340185404101b031c08030104038000638102e0301040000c71d82008030a8700ae692605c061501041c103401854041032380c2a02080004a0c7000200607170086cc400200c2a1002831c10030104000ef12b81006020800018647
  | 7, 0, 4 => 0x414808030a80820e3b0200c441501041c101701808200077b821ea7d01854041070401006157a00838e000400cf81501041808030a80820f306382008030abc8041072d82008030a80820e040c80c2a0208031de2030a80820250638ec08031d3ac041070400c2a14010404ae17018554c0208031c00030a80838250630200803038e820057
  | 7, 0, 5 => 0x43d80615010404aef10b80c2a0208031c1003761e42a020838202e030a850041070005c06150107018c000429c06a6010419e00801854041012ba107604018e8041070400c2a0208108cee04018556c0208031c103401854041c06382008030104000d37040100615010c862e690401006150a041c2e030a80820000639a4108c0197404107
  | 7, 0, 6 => 0x400c0e15010408ae08018540410129cdc10f60b80c2a02083810061508014000c70400c2a023b0404aef00405c061501041d2a083500c2a0208382008030a808385c704010061002801deebf0200c2a0208031cd20801808200012b96c10040185436107040102c1501040e6e081a010061508015cde04018547e020838200615010404a867
  | 7, 0, 7 => 0x401006070a808ece080b80c2a02081cdc9804018082000063bc010040185420057043e808030a80820e080200c0e150d94dc10f12600c2a0229b9a41019018540410704010061501041f2e080200c04107c001c101701854047608381006070a80820617348202e030104000e0401854041060031c100401bdc2a0208380008030a8700a0c6
  | 7, 0, 8 => 0x3782032030a80820e080200c2a7608015dfa080200c2a02083b94109e01854041071a010061501040c8e080200c2a020e3f1d0e040181c2a02083a1008030a808380c7780ec08031d00820e080200c7815010c9c10037d854041c12b8100615011d8187570413068030a80820e5b040100615010c9c00080180820001c3010061575808380c7
  | 7, 0, 9 => 0x416806070a80820e340200c2a020e031c000801854045357b022025a01854041070401006020800090e9548810061501041c0803038543610063810061580008200c7002102e030104000c080b80df61501071cb6080200c0e021b382008030a808201371a0102e030a80820e080200dfe1501041c10030abf804101c380c1615010404a0c7
  | 7, 0, 10 => 0xb80c2a02080c818e030a808204512831c10030ac14041012b80010030a808210461a00c2a770104018e082600c2a0229831c100401854361009ba0008030a808200c70401006150d8404ae040b80c2a1401041c10030a8e8041c12b9a4801701854041070200e06150104018e030a808203212831c100401854050208381006150a00820647
  | 7, 0, 11 => 0x200c0e220104000e1701854041022831c100401c242a020839a4081701808200070200c2a02080c018e0401bec441501041c106a0181c2a02083821961701854041c7000100615010409cc040181c2a0219031c10040b80c2a1b08382210040185404107040100610028020ee2a04010061501041c08030a808210606381006150a008380c7
  | 7, 0, 12 => 0x2d42e030a80820c690b80c2a0208001c08030abb8041006382008038581c043670200e06150104064e088401006150d841c081701854041039bc28101901854041070200dd8150104018e080200c2a021904dc08030a8406405063800062217054041063485c06155300820e08018548c02080e1d7c0401854740208380010190185404106
  | 7, 0, 13 => 0x200c2a0208031a6e080181c5c150d841e1c083e80c2a02083820f03401854041072001006020800018e0801854ba1002895c100303854200512b8200803038086c137041300602080020ee000400c1c0208095800690b80c2a020e300010030a808207467282008030104000e080200e1a1501071c08030a808ec1c063820080386054041c7
  | 7, 0, 14 => 0x3480c2a020809418e080200c2a0208441c104c0200c2a1b0838214e1701854041c70405c06152e8400ae080181c7c1501041c104901854041018b8202e0303854200570400c2a46010404ae00018887c1501041810270200c2a0208397c10040185404107040100615878400ae3b0400c2a02080e1c80081a00c2a020838ec10040180838007
  | 7, 0, 15 => 0x200c2a770104018e690b80c2a0208031c1003038b82a021938200615010704a3870401006c20a8400ae088a010061501041c108c0200c2a650838206804018082000704168061501041a6e080200c0e1517841c11080200c0e021b382008030ac4c041c7420ec2e030a80820e0801854203602895c100401854041089382222030abac04107
  | 7, 1, 0 => 0x424408030a80838e00040d00615010719e20401808200006382008030a80820d670400c4415010404ae080200c280208001c00030a808203806301006720abac041070001006020e00018c084005c061508015c10170185404108b38222a040185420057000d006150801418c080b80c2a101b015d8e030a8082025063810061501040840c7
  | 7, 1, 1 => 0x4010061501040e2e080b80c441501041d0834018540410063810063c11054041077802008030104000e040180820007e031e14080200c2a028cb9bc100401854046e70401006157f04230e3b0405c061501041c10030ac5c041012b800107d01854200562d81006220a80820e3b0401006151c841c10f11a00c2a020838d0061575808200c7
  | 7, 1, 2 => 0x2006c22e80820c17018540410061add08083e80c2a0208381006071105404537040b008030a80820e080200c2a020e46dc000801854041023b02008030a808391a704010061501040cce080200c047608001cd2170185404101938202e030ac5c041070200c2a020803090e030a8082025061adc10f60200c04100038217c040185420057
  | 7, 1, 3 => 0x1a00c2a140104018e000200c2a023b1d58068e0a808202506382008030a80821217040d006150104018e080200c2af401041e40080200c2a020838223e038f054041070401006720a80820e088e810061501071c08038e05404100639a42e030a80820457041e008030a80820e080200c441508015d183401854041006382008030104000737
  | 7, 1, 4 => 0x4010068e01041a6e1701a382a0208031c80080200c2a1b083800100401854205062002032030a8400ae080200c2a1c02895c0803858882a0208382006fb0a808203870401006fb0107000e080200c2b2301041c08030a8400a0c35b82008200a80820137000200615080148ac080200e441501041c00170185404100630000615010408a386
  | 7, 1, 5 => 0x2124030a80820c840400c2a0208115c808c0200c2a021938d00615011d8200c74205c06fb0a80820e3b0409c061501041dca04018540410063820081701854380570200c44150104026e04018882a0208095c10030abac041022b822480401854041070400c2a100289484e083f00c2a0208031c100401854041c35b8223e040180820007
  | 7, 1, 6 => 0x8401006220a80820e696380c2a0208095c11280200c2a020838200607010400025700020b4030a8400ac840200c2a0208031c10030a808202593b810061501040e00c79302008030a80820f0a0413006150114dc0817018882a02083810068e0a8400a0c70400c2a3a0104070e081a00c2a02080c9c11250200c2a020838100602080c8000c7
  | 7, 1, 7 => 0x4010061501040c2e3b04278061501041c76082d00c2a020e38d008030a808200c70200c0e15010409ce080200c2a3f01071c105a01855d6020838202e0303808200070200c2a02084b018e846585c061501041c003b2d00c7402083020080301042560070401006020800254e080200c2a020e461c11290200c2a02083800100401854361c6
  | 7, 1, 8 => 0x200c2b310104018e080200c0e1002801c00c70185404101c3100100401854053079782008030a80838e082601006150e015d2af10b80c2a0208382196030a808202570181c442e0a80820e8746010061501041c112e0b80c2a02083b94106a018540410742020b4030a80820e0401808200077831c100401854212d02b9bcd2170185404107
  | 7, 1, 9 => 0x20086d0a80820c84041a8061501041c1004018551a02083bc008030a808200c71d820061501040cce000400c5c150801589804018882a0208382008039985404107000d006020800018c7e0200c2a0208031c10030a808202518b82008030a808213270421c08030a80820e04018547402081d5c10030385404103a382008030a808208a7
  | 7, 1, 10 => 0x42020062e0a80820e085f010060208001c08030a808ec1006382008030acd4041073482068030a80820e080200e181501041c100401854200557b9a4080301040000c70400c5c157580820e03038887c1501041c10f10200c0e021b38202e030a808203176381006150104090e080200e680208001dec0401854041006382008030a86c200c7
  | 7, 1, 11 => 0x2d82008030a8e420e840405c061508015c113a0200c2a020e381006fb0a808380c70400c7815010404ae080200c440208001c10040185404109cb821e2041985404107001000803010c800c400400c2a020e095cb60801854041012ba1010030a8400a2570401007380a80820e080200c2a10028c5c1004018566e0208381007360a808200c7
  | 7, 1, 12 => 0x429c08030a8400ae080200c041c0004dcd2083500c041000382068030a808206b70401006020e0004ae000400c04100011592a080200c2a020e38202e031e054041070401006159e00838e084600c2a1002895c113b0200c2a02083900101701854041c72d8202e030a80820e080200c0e021b031d08910200c2a020838100602080020e0c7
  | 7, 1, 13 => 0x401006150104134e080185404100e0e1c7608018e8041012b8202e030a80820387040102e030107000e040185404109f831c10030a808380012b820d4030a808207372002008030a8700ae5b04010061508015d2c3401854041006382008030a808213e70405c0615081fc0ae084605c061508015c10039e854041012b820080336008200c7
  | 7, 1, 14 => 0x401006150150020e3b0405c063a01041c08030abf804100638202e030a8083800701854ba020809418e0401854041c060c5c100385854041012b80c0e15010404a0c7043c40615010704ae3b1a00c2a0208031cb63b0200c74020838202e039e85404107043d808030a80a56e080200c2a10029d5c00081a00c2a0208302008031e05420057
  | 7, 1, 15 => 0x401006150104236e080200c2a0208469c100401856820208385c06152e808200c700020b4030104000c080b80e161501041c10030a808201312b8214e4c01854041070b80c0e150104018e087885c061501071c10040185420051c3820080303854a60570200c2a02084ac18e04018561e0208031c1004018556c020e382068034705404107
  | 7, 2, 0 => 0xb80c2a02080d818e0846130061508015c08030a97420050638202e03a1854041070200c0e150801418e0401b082a0208031d08040b80c2a1002b80010a701974041060405c06150104026e080200c2b4201041c0008018540410433020070b3d054041071d82008031d0400ae080200c2a1c02801c0615010406c2506382008030385420507
  | 7, 2, 1 => 0x4010062e0a86c20e0004230065d080158101701854041c06382008030a8400a1374a9a42e030a80820e800b80c2a0208031de204018882a0208382210030a808202570413006150104070e082601006020e001c10920181c2a02083800080311054041c68a81006150104018e00041a8060208001876400200c2a021938200615010704a0c7
  | 7, 2, 2 => 0x200610028004ac084600cbaeb01041c10040181c2a1b0e382008030a808214474b01006150104018ebe0200c2a0208031c0083018540410063010066c0a808200c71d8200615010408ae088405c061501041c00080181cba0229b0100615080d80a0c70200c2a02080317ae080200c2a1002991c0008018b80410003000fa030a808200c6
  | 7, 2, 3 => 0x401006150104290e0884010061508015c100401854041054b8100615010428e0c71d81006150104018e080200d501501041c1004018540410a33821960401808200074202118032e80820e080200e061501071cd2080200c0e021b382008030a8700a0c70200c441501040c2e3b0200c740208071d0804018547e020838100615a2808200c7
  | 7, 2, 4 => 0x2006406150104018e000200dd83a0104181003038b82a1002b8000615010408a0c604010060208001d0e08a5010061501041c100401d242a02083a10100301040002570200c2b170104018e3b0400c2a0208241c00040181c74021930200803010400031704010068e0a80820e04018882a0208031c00080b80c200500342810040185404107
  | 7, 2, 5 => 0x10063a01041a6c080b80c2a020e4c1cd21701854ba020839a42e0303854041070401006150107820e08a6010061501041c68030a8e8041006380c2a0208094840c70401006ac0a80820e0801854041c98095c00950b80c2a020830a808030a808201370401006150107296e840405c060208001c101901855d6020839a4d4030a808200c7
  | 7, 2, 6 => 0x400c442e0a80820e08021b42a0208419c0615010404a0c2439a42e030a808203670401006150e4c00ae080200c2a14081cdc7608018b82a02083800b4030a808200c65a8200615010404ae080200c2a0208139c08030a808200c62396c100401808200074202008030801400e080200c04108c801c76083500c2a0208382006150104070677
  | 7, 2, 7 => 0x1d8202e030a8400ae080200c205302801c006a018540410063000100419854041060401006150107084e400200c2a3a010c9c102c01854041009b8ec10030a8400a2575a8202e030a80820e0801854041012999cd2800b80c2a0208380010040181c363660401006020800070f4d04010061501041c10bf1a00c2a02083820aa4c0185404107
  | 7, 2, 8 => 0x401066150104230e3b04010068e01041c10340181c2a02083d38100401854041070423098030104000e08018887c1501041c100401c2c0410003810060701040000c7200100615010c862e080200c041037001d6a080200c2a1002b821e2030a80820387043c408030107000e695f010061501041c111f4600cba0208393008030a808380c7
  | 7, 2, 9 => 0x40d00615010406ce340185404101c031c08030a80820af063820061501040704a704010061508014cee0001854200512831908f10b80c2a020839a4080311054041070401006020800026e080200c2a020853dc10cb01854041022b8d0061501040187570401006020e001f8e00018b82a0208031810540200c041000382068030a97404107
  | 7, 2, 10 => 0xb80c2aeb0104018e0884010060208001c10030a80820fc12b810070b39054041074200c2a020809418e0884010061532841c0803110b82a02083820061501040700c70401006020e00018e080181c2a0208219c06157580820250638002e030a8400a0c6001a40615010408ac080200c2a0208541c1034018542005063b2c08030a808200c7
  | 7, 2, 11 => 0x401006150154420e340185404100e031c68170185404100638d0061501040186470200c443e0a80820ee504010061501071c1003038b80410003820060e0a808202574600c2a020809418e0004010401501041868030a8082025063820060b0a808203870405c061501041f8e840b80c2a0208031c00080c80c04100030217e040185404107
  | 7, 2, 12 => 0x400c2a020811470e080200c2a023b1d5cd20401854281006382007330a808202570200d50220a80820e0401856a40208031c800401854041c06396c08030a808200c71dbc408031d00820e080200c2a1002bf1c00082480c2a0208302098030a808205c70001006220a80820c840200c2a1002831c06150a0082025063a302e030a808200c7
  | 7, 2, 13 => 0xa98200615010404ae3b0200c740208031c100401854045309b820080385c4c04107040d006153b80820e080b80c2a3a08015c107d0200c2a1002b810061501040700c72d820b4030a80820e040181c2a0229831c10030a8e8200512b821ea0401854041074601006150801418e000200c44150d8418680401854200506385c06150a008200c7
  | 7, 2, 14 => 0x3482008030107000e5b0400c5c1501041c008c0197404100630ec101901854041071d820b4031d00820e0401854041009831c00040181c44021b33c0100401854041c7a98202e030a80820e080200c2a02080c1c10040182c2a1002ba3098030a808200c70200e16150104018e6904148061501041c08030385404760638200803aa054041c7
  | 7, 2, 15 => 0x498200615010404af080200c2a0208031c10040181c2a029839a410040b05404107042440615010404ae843485c061501041d8e080185404101c382008030a8400a4570005c06150104090d5304010061508015c0817018540410063d5410040185404107040d006150104090e080200c2a023b071c10040181c2a1b1939a410030a80820387
  | 7, 3, 0 => 0x200200803010c800e000400c2a02080e18100317054041009b800104c01808a6006378200615010404ae00040d0061508015810042d00c2a1002b820070b17054041070181c5c150104018e00041480615010418100401854200577b8200615080144a3870401006020e0020ef0843810061501041c000401854045106300c2afe010404a0c7
  | 7, 3, 1 => 0x4010061501072aee08ab010061501041cd21701854041039bb1c100401854200570400c2a100e0144ae080b80c2a1002895c10040185404102438202e037d808200070002008160a80820d0e04010061501041c76690200c7402083a10103401854041070002104030a80820c0004204061501041810037d808200012b82068030abac04107
  | 7, 3, 2 => 0x400c2a020f04070e690200c2a0208191c103401854280208381006150104018d67040100615080160ee0801854041012aa5c1004018545e1009b820082003854041070405c0615080700ae001a05c061501041808030a808206b3ab82008030a80821587000d0061501040c8c080200c5c1508015c1004018545e0208382210031705404107
  | 7, 3, 3 => 0x1d81007030a80820e040181c44150d841c1004018540410adb81006023b040000c70405c06150104230e000405c06150d841810f13e80c2a0208382006151f8082025700020067a0a80820c08ad010061501041d6a0401854041006382008030a808215970002006150d8404ac000b80c2a14010418080301040a600063bc468030a808200c7
  | 7, 3, 4 => 0x4202008030a86c20e000405c0607010d9810340200c2a02083810061501070186b7041f406150104018e040181c4415010c9cb6080200c2a0296b8001003038086c2560200e44150104018e6904278061501041c001701854041039b020061501078202575a820b4030a80820e3b0413006150114dc00080182c04102130202e030a8fc04107
  | 7, 3, 5 => 0x3485c0615a280820e0878968061501041c00084f00c2a020830200615010408a0c790020062e0a80820e950400c2a0208095c100401856b81002b82008030a808208670200c2a02083f018e080200c0e3a010c9c00080200c0e3602b25508170185404107000a808030a80820c0801854041c12909c80080c80c2a020e3821e2030a80820457
  | 7, 3, 6 => 0x18547402080c84ae087880c5c1501041c105a018540410063810060b0a808200c70429d00030a80820e080181c2a02080e1c10040181c041c003b2c2e030a808200c70002058030a80820c08020d42aeb01041c115d0200c2a020839f408030a808200c70423008032e8400ae0884230065d01041d2a080b80c2a02083a1010040181c04367
  | 7, 3, 7 => 0x41300602080004ae0401854041022831c106a01854041006380006220a808202563482006150104160e69041f4061501041ea60401854041006382008030ac1404107af82008030a80820e17018547402080c9c100401854055e0838200615010406c3874205c06070a80820e0801854ba1029815c08030acd404100639a468030a808200c7
  | 7, 3, 8 => 0x1006220a8400ac08019e80e1501041c10030a8400a25063810061501041de0c7018540410128e018e080181c2a1b08095c10030ac00041012b80010030a808200660400c5c150104018e080200c0e151c841c104c0b80c0410003820c00401854041070200c2a3a080c80ae000b80c44150104192a040b80c2a02083d8010040180820007
  | 7, 3, 9 => 0x4201006220a80820e080200c2b3401041c1004018548c02083820060b0a8400a25704010061501042c2e0801854041083095d22040185404100638202e030a8400a0c7348200615010408ae001a00c2a02080318b6084900c2a02083d4c109401854041070405c06070a86c20e080b80c2b0001041c0004019c82a020830209804018400a007
  | 7, 3, 10 => 0x405c0615080148af6404010061501041c1004018882a02083d8c100401854041070401006de0a80820e1701854041006191c0803170540410063b1c08030a808200c70b80c2a020809418e004200c2a020811580615010404a0c323810d4030a808200c704010061501042c4e080200c2a0208459c00080185404105830202e030a80821067
  | 7, 3, 11 => 0x1006150d84018c840b80c2a0208121c000801808380012b0010e04018540410634820062e0a80820e080200ecc1501041c1004018540410b2b80008030a808206160205c06150801418e690200c2a0208115c1004018882a1b0839a6a60401854041070200c2a1002830c8e000400c2a0208115854040181c2a020838100615080144a0c7
  | 7, 3, 12 => 0x2102e030a8400ac0401854056908031c10040181c2a650839a410030a80820a970405c06150104090e000400c2a10028e1800080200c38050030001094018540410604010061501042d0ec70400c2a1002895c10030a808202524382008030388804367040b006070a80820e000405c06020e0018100401856ce02083810061501042300c7
  | 7, 3, 13 => 0x20062e0a86c20c081a00c2a02080e1c115a0b80c2a02083afc68030a808200c70b80c0e220a80820e000401006021b04d8c004018882a02083a1010030a808203874202008030107000e000400c5c1501041808030a808200c27382008030a8400a4870181c4415010404ae6963810061501041c00040181c04360631a42e030a80820257
  | 7, 3, 14 => 0x2007491705404107
  | 8, 0, 0 => 0x16c10040185404107000202e030a808207f73482008030a8082025800210100401854200570002118170185404107000214e0401854041072002008030a808200083482008030a808206e80002118030a808202570021010170185404107000202e030abac041070021010030a808202570002008030a808203170413008030a808200c800020061575808202570000010170185420056
  | 8, 0, 1 => 0x2008030a808380070423008030abac041080002008039e854041070002008030a8082038700020080303854045370002118040185420057000202e030a8082053704010060711054041083482008030a808201c84202008030abac0410834820081701854041081d820080303854041080002008031e0540410720021e204018540410800020061501040a625700100100401854041c7
  | 8, 0, 2 => 0x43d808030abac041080002008030a808201374202008030a8082053800020a804018540410700021184c01854041070001006152e808200c704010061575cc40410800020080385854041070001006070a808200c700021e20401854041c700210081701854041072002008030a808200c84202118040185404108043c408030a80820008000ec1004018e8041070002008030a840a6057
  | 8, 0, 3 => 0x101901854041060401006fb03854041080002006157f0082025700000101701808200061d82008030a80820d380002210040185404107043c408030a808200c878021180401854041080002008030a808380c7000001003010400025604010061501040000c8000100615010406c0c70002008030a808206477821010040185404108348209804018540410800000108c0197404106
  | 8, 0, 4 => 0x379001004018540410804010061501040640c800021180401808200070002008030a808393074202008030ac3c0410834900100401854041080401006fb0a8082106800210100401808200070447d1804018540410800020aa04018540410700020080375808200070401006fb8185404108043c408030a80820328000001004018400a00604010061501040640080002006071705404107
  | 8, 0, 5 => 0x4010070b0385404108420ec10040185404108000002e030a808200c685100100401854041080002068030a808200c71d82008030abac041080002008038f05404107000000615010404a0c6000ec10040185420057001a4100401854041c7002d4100401854041072d82008030385404108000ec10170185404107043c52204018540410800020080301040a6007000ec10030a80820257
  | 8, 0, 6 => 0xd008030a808200c704010061501040186b80442008030385404108043c408030a808211883482008030a808203280002008030a80820fc70021008030a808200c71d82008030a80820538040102e03038540410800010061575808200c70401006070a808201381d821180401854041080401006070a808202580000008030a8400a0c63482008030a808200c80002008030a808205c7
  | 8, 0, 7 => 0x2008030a808396b700000d21701854041060002008038685404107000100615011d8200c7000200803b5054041070002008030a8e8200570002008030585404107041300803038540410804010068e0a808200c80002196170185404107000202e030a8e80410700020fa0401854041070001006150a008200c77282008037d854041080002006151d008202570023008030a808200c7
  | 8, 0, 8 => 0x1034018540410600020085a018540410700000080301040000c6000200615010404a3874a821e2040185404108379a4100401854041080401006fb0a808205382002008030aad804108000214e17018540410734820086a018540410820020081901854041084202008030a8e8041080002008030a808204570054c100401854041070423008037d854041080401006151d3ac04108
  | 8, 0, 9 => 0x43c408030a97404108043c40803038540410804010070b0abac0410800020080303854041c70002008030a8400a2570002008030a808210770002008037d80820007000202e030a808201c70002008031705404107001bc100401854041070031c100401854041070002006150104038257000202e030a8082025700020086a01854041070002008030a80838f370002122040185404107
  | 8, 0, 10 => 0xec105a01854041070002008030a8fc041070002008030a808211870401006152e808200c80401006070a808200c84202008030a808201c8000200803470540410742020081701854041080042810040185404107000ec08030a808200c7040102e030abac04108043c408030a808203684202008030a8082025804010061575808202580002008030a840380570002008170185420057
  | 8, 0, 11 => 0x20081701808200073482008030a974041080001006151d008200c73482008030385404108000200803010400025700254100401854041070002118040197404107000200615010404a67704230980401854041080000010040181c043660401006fb0a808214781d82008037d854041084a9a4100401854041080442118040185404108040100615010406c0c80423008030a808201c8
  | 8, 0, 12 => 0x20060b0a8082025742021e20401854041080001006150104018757000202e030a808200c7000209804018082000700000080311054041060401006157580820008000200615010404a0c720021180401854041080001006151d0082032700021e217018540410704010060717054041083482008030a808203682d8ec1004018540410800021e2030a808202570002006152e80820537
  | 8, 0, 13 => 0x102e030a808200c7040d008030a808200c80001006150104018647043d9e2040185404108000100615010404a0c7000202e030a808204574202008030a808200c800020080303854043270002008030a8082106704010061575808200c81d8200817018540410804231e20401854041080002008030a8400a0c700020080303854361070002008030ac00041071d82008030a80820258
  | 8, 0, 14 => 0x1a4081701854041071d90010040185404108421a4100401854041080432c081701854041080002008030a80820487043c408030a808212b800001081701854041060000010030a8082038600000100401808380060031c10030a80820257001a4101701854041070423008030a80820328001a410030a808202570401006150a008200c8001001004018082000700010061501040380c7
  | 8, 0, 15 => 0x200615010406c257000202e0303854041070002008030abf8041070002006070a808202574aa10100401854041081d82008030a808203280002008030a8082073700021ec040185404107003c408030a808200c70002008030a8500410700020680401854041073482008030a80820738040100615010404a388000007604018e80410600020080301040640070001006071105404107
  | 8, 1, 0 => 0x40100615010404a0c8043c4081701854041080401006150104038008043c408030a80820258001a4106a01854041070000010030a8082045600020080311054041074202008030a808203680401006151d0082032842020080303854041080002008030a8406c057001a408030a808200c700000107d01854041060000068030a808200c6000202e030a808203670002008030385420057
  | 8, 1, 1 => 0x4202008030a8082048800021960401854041070000010030a8400a256000001003170540410600000106a0185404106040102e030a808200c80401006150104018648
  | 9, 0, 0 => 0x2008030a8400ac000405c0615010418000801854041012b02008030a808203670401006152e80820e080200c0e1501041cd2080200c2a0208382008030a808203270401006150104018e0878810061501041c00080200c2a020e3100100401854041070413008030a80820e080200c2a0208071c10040b80c2a0208382008030a80820257
  | 9, 0, 1 => 0x200c2a0208031908080200c2a0208382008030abac04107
  | 10, 0, 0 => 0x10040185404106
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
  | 0, 0 => 0xc9e4e7fe1ff327fcc9e4fffe1303ffffce47e626620f394bffff0003fffc0000fe00fe03e003f80031b819d99df0c6b4c9e4871fee8efb2b361b1e1de07cf81f
  | 0, 1 => 0xc9e4fffe02032148c9e4e7fe1f8327fcc9e4fffe1373ffff00000001fdfcdeb7c9e4fffe1f83ffffc9e4fffe1f8327e8c9e4e7fe137327fcfffffffe02032148
  | 0, 2 => 0xffff000202000000fe00fe03e00ff803c9e4e1e21f8307e031b819d9fdfcdeb7361b1801e00cd803c9e4fffe130325c8c9e41e1e1f80f81fc9e4871e1372259c
  | 0, 3 => 0xc9e4e7fe1f8327e8c9e4fffe137325dcffff00020200deb7361b78e1ec8dda6301a001d81df006b4ffff9903f30edd83ffff000213700000c9e4e7fe130327fc
  | 0, 4 => 0xffff0003fffcd817c9e4e1e3e27fd9570000fffc0003ffffffff0002020018030000fffdfdff2148c9e4e7fe02032148361b1801ec8cd803fe1bfe03e00ff803
  | 0, 5 => 0x37bb19d9fdfcdeb7c9e400021ff00000ffff0002620c1803ffff1803fffcd803c9e478e21371da63ffffffffe20ff94b0000fffdfdffe7fcffff9903fffedd83
  | 0, 6 => 0xfffc0003fb6bc9e4810213020580fe03fe23e00ff843ffff0003fffcdeb7fe00fe27e003f94bc9e4871e0202210800000001ec8cda23c9e48103fffedfb7
  | 0, 7 => 0xf9fc9fde02022108c9e400020200000031b801d81df006b4c9e4e7fe137325dcfffffffe1f8327e8c9e4e1e20203014031b819d81df006b40000fffc00032148
  | 0, 8 => 0xfffc000325dc31b8fffd9df3e7fc0000fffdfdffffffffff0003fffc1803361b1801e07cd8170000e1e0000307e0c9e4011a13700494fffffffe137325dc
  | 0, 9 => 0xfffc1173ffff000000001df006b431b819d99df0deb7ffff871ffffe259cc9e40002137004940000871c00022108ffff0003fffcda23000000000000deb7
  | 0, 10 => 0x361bfffdfdffffffffff0003e20c0000ffffe1e202030140ffff871ffffe2108c9e4000213700000ffff0003fffc1803c9e4871e1ff227bcc844e62602032148
  | 0, 11 => 0xffffffff9ff3e7fcfffffffe02032148c9e400021f80000000001e1c0000f81ffffffffe1ff327fcffff00021f800000361b1e1de00cf80bffff1803fffc0000
  | 0, 12 => 0x871c0002259c0000fffc000327e831b801d99df006b400000001fdfc0000ffff0003fffc06b4ffff1803fffcdeb7361b1801fdfcdeb7ffffe7ffffff2148
  | 0, 13 => 0xffffffff9ff3e7fcc9e4871e1372259cfe03fe07e00ff80bc9e4e1e21ff307f4000000001d8006a0ffff00039ff00000ffffffff9ff3e7fcfe03fe07e003f808
  | 0, 14 => 0xc9e400021f8006a0c9e4871ffffeffbf0000000011700494361bfffde00fffff00000000600c1803f9fcfffe0203214800000001e07cdeb7c9e481021f8207a0
  | 0, 15 => 0xc9e4000202000000ffff0003fffc06a0ffff8103fffe0580c9e4000213700000fe00fe03e00ff803f9fc00039ff00000c9e400021f800000ffffe1e3ffffdff7
  | 1, 0 => 0xffffe7fe020321480000e7fc000327fcc9e40003fffcdeb7ffffffffffff2148ffff0003fffc0494ffff810202020100ffff810213020580ffff871e1372259c
  | 1, 1 => 0x361b78e1fd8ddee3c9e4e1e3ffffdff731b819d99df0deb7ffffe1e3ffff07e0fe03fe27e00ff94b0000000000001803ffff1803e20cd803ffff8103fffedfb7
  | 1, 2 => 0xc9e4810213720580ffff871ffffeffbfffffffffffffe7fcffff000213000000fffffffe020327e8ffff00021ff00000ffff19da020000000000fffde07fffff
  | 1, 3 => 0xfe00fe27e00ff94bffff00039ff00000fe00fe03e003f8030000fffd9df3e7fc361b1801e07cd8030000e6240003214801a001d99df0c6b4fe00fe03e003f803
  | 1, 4 => 0xffffe1e21f8307e0c9e4000202000000ffff000213700494fe00fe03e00ff803fe00fe23e003f84306030001fdfcdeb7fe03fe23e00ff84300007efc0001fa7f
  | 1, 5 => 0x78e00001da63c9e400021ff006b4ffff0003fffcc6b4c9e4e7fe1ff32148000000019df0c6b4ffff1802020000000000fffc0003e7fcf9fcffff9ff3e7fc
  | 1, 6 => 0xf9fc000202000000c9e4e1e2130305c0fffffffe1f832148ffff0003fffc1803f9fc00039ff00000ffff00039ff0c6b4ffff0003fffcd8030000fffc600fffff
  | 1, 7 => 0xffff19dbfffcdeb7ffff871e02022108000000019df0c6b4ffff0003fffcc6b4f9fcfffe137325dcfe1bfe03e003f80000001801fdfcdeb737bb19d99df0c6b4
  | 1, 8 => 0xfffffffe0203ffffffff8103fffe0594ffffe7fe1f8327e800000001fdfc06a0fe03fe03e00ff803c9e4e1e21ff307e0c9e4e7fe137325dcc9e40003fffcdeb7
  | 1, 9 => 0x1fdfc06b431b819d9fdfcdeb70000fffc000327fcc9e40003fffc0000ffff19db9ff0c6b4fffffffe620f394b00007efc00012048361bfffc00032148
  | 1, 10 => 0xe7fc0003214800000001fdfcc6b40000e7fc000327e8fffffffe0203f94b00000001e07cd817ffff0003fffcda37c9e4e7e61f8327e8ffff1803fffcda23
  | 1, 11 => 0xfe03fe27e00ff84bc9e4e7fe1ff327fcfe44fe27e203f9480000fffc0003e7fcffff0003e27cd8170000fffc0003e7fcce47e626620f21480000fffc117325dc
  | 1, 12 => 0xffffffffee8f2148fffff9fa1f8307e0ffffffff9ff3e7fc06030000600c18030000fffc000325c8ce47e62602032148fe00fe27e003f9480000e7fc1df327fc
  | 1, 13 => 0x61c0070201cf9fc9fdf9ff2e7bc31b89fdd9df2e7bcc9e4e7fe1f8327e8f9fc9fdf9ff2e7bcffff1e1ffffc2008c9e4e1e3ff8fdfe3361b1819e07cc014
  | 1, 14 => 0xf9fcfffe1f8327e8ffff9fdffffee7bcffff99dbfffec7b437bb19d9fdfcc6b4361b0001ec8c0000c9e40003fffcdeb7ffff19dbfffcc6b4ffffffffffff27e8
  | 1, 15 => 0xf9fc19da0200000031b8fffd9df3fffffffffffe1ff327e8361b1e1c00002008f9fcf9fb9ff3c7f4ffff19db9ff0c6b40000e625fdffffff06036020600d1843
  | 2, 0 => 0x361b0001e07c000006030604600c380b31b8fffc000321480000fffdec8ffffff9fcf9fa02030140cfe7871e737e3d9fffff19db9ff0c6b4f9fc99db9ff2c7b4
  | 2, 1 => 0xc9e4e1e21f830140ffffffffffff25c8f9fc19db9ff0c6b4fffff9e21f8307e0f9fcffff9ff3e7fcffffffffffff25dcf9fcffff9ff3e7fcffffe7ffffff27fc
  | 2, 2 => 0xf9fc19db9ff0c6b40000e624600f394bffffe1e3ffff0140ffffe7fe137325dcc9e481c21f8207a000001e1c00002008ffff00039ff00000361b1801ec8cda23
  | 2, 3 => 0xfffff9fbffffc7f4f9fc00039ff00000ffff78e3fffd0040f9fcf9fbffffdff7361b78e00c810260361b78e18c81c260c9e4871e137221080000e6240003394b
  | 2, 4 => 0xf9f80003c7f4ffffffff9ff3e7fcffff9fde02022108ffff9fdffffee7bcf9fc9fdffffeffbfc9e4e7ffffffffff00000001e00cd803fffffffe1ff32148
  | 2, 5 => 0xfffffffe0e832368fffff9fb9ff3c7f4c9e4871e13022588c9e40003fffc0000c9e4011a13700494361b061de07c201cffffe7ffffff25dcfffff9fb9ff3c7f4
  | 2, 6 => 0x31b819d9fdfcdeb7c9e4e1e3ffff07e031b819d9fdfcc6b437bb1fdd9df0e6bcc9e4fffe0203214806036020600d1843f9fc00039ff00000361b78e000010040
  | 2, 7 => 0x1a0011811700494000000019df0c6b4f9fcf9fb9ff3c7f431b879f99df1c6f4ffffffffffffe7fcffff60e3fffd0260000000000000da23f9fcf9fb9ff3c7f4
  | 2, 8 => 0xc9e4811a1372059400000000600c1803c9e4e1e21f8307e030181e1d8070e01cf9fc19db9ff0c6b4f9fc9fde1f8227a8f9fc99da02020100c9e4871e1372ffbf
  | 2, 9 => 0x602000011843ffffffff9ff32148fffffffe620f394bffff19da1f8006a0301878e18c81c260ffff9fdffffe2108f9fc19db9ff0c6b4361b1e1de07c2008
  | 2, 10 => 0x361b78e1ec8d0040ffff9fdf9ff2e7bcffffffffffff27fcffffe1e3ff8f07e0fffffffe130325c831b819d99df0c6b4c9e4871e737e3d9f06030605fdfcfebf
  | 2, 11 => 0xfffffffe0203394bc9e4e73e13733ddfffff6023fffd1843c9e481021f8205800603060400002008ffffe7fe1ff327fc0603e624600f394b00009fdc0002e7bc
  | 2, 12 => 0xf9fc9fdf9ff22108c9e401da1ff006b4361b180000000000ffffffffffffe7fcffffffff9ff3e7fc000018000000d80306036624600d384bffffffffe27f2148
  | 2, 13 => 0x60e00c810260c9e4871e1ff2259c31b80001fdfc000000000001ecfcda37
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff8100bb4a1303ffff4e474426639f39efffff44b7fffc0000ff00ff4bf423fe10b1b8bbd99c60c6109b2d8f1d44c992621a2d0e1ca074681d
  | 0, 1 => 0x8100bb4800000000e5d2fbeb5f8bffff9b2dbf5eb377ffff00000003f7bfffffe5d2fbeb5f8bffffe5d2fbeb5f8b97e29b2dbf5eb377fffffffffffc08400000
  | 0, 2 => 0xffff44b408400000ff00ff4bf7bfffffe5d2f1e35f8b97e2b1b8bbdbffffffff00000000000000008100bb4a13020580e5d24aab5f88681d9b2d8f1eb3766d9d
  | 0, 3 => 0xe5d2fbeb5f8b97e29b2dbf5eb3766d9dffff44b40843ffff64d270e14c899262b1b8bbd99c60c6108100810213020580ffff44b6bb7400008100bb4a1303ffff
  | 0, 4 => 0xffff44b7fffc681de5d2f1e0a834681d0000bb480003ffffffff44b4084339ef0000bb4bf7bc0000fffffffc0840000064d240a14c880000ff00ff4bf423fe10
  | 0, 5 => 0xb1b8bbd99c60c610ffff44b7fffc0000ffff44b66bdf39efffff44b7fffc00009b2d3456b3759262fffffffc084000000000bb4bf7bcc610ffffc5b7fffe0580
  | 0, 6 => 0xbb48000192628100810213020580ff42ff6bf4abfe72ffff44b7ffffffffff00ff4bf423ffff9b2d8f1c00400000000000014489926281008103f7bfffff
  | 0, 7 => 0xbbbdbfdc08400000ffff44b408400000b1b8bbd99c60c610fffffffebb766d9dffffffff5fcb97e2e5d2f1e008000000b1b8bbd99c60c6100000bb4800000000
  | 0, 8 => 0xbb4800026d9db1b8bbd99c60c6100000bb4bf7bfffffffff44b7fffc280d00000000a034681d0000b140000397e29b2d8f1eb3766d9dfffffffebb766d9d
  | 0, 9 => 0xbb4ab337ffff00000003f7bfffffb1b8bbd99c60c610ffffcfbffffe6d9d9b2d0416b3766d9d00008b0800000000ffff44b7fffd9262000000000003ffff
  | 0, 10 => 0xbb4bf7bfffffffff44b408400000fffff5f408400000ffffcfbffffc00009b2d0416b3740000ffff44b7ffff39ef9b2d8f1ff7ffffff4e474426639f39ef
  | 0, 11 => 0xffffffffdfe8c610fffffffc08400000e5d240a35f88000000000a080000681dffffffffffffffffffff44b75fc800001a2d0e1c00400000ffff44b7fffc0000
  | 0, 12 => 0x8b0800026d9d0000bb48000397e2b1b8bbd99c60c61000000003f7bc0000ffff44b7ffffffffffff44b7ffffffff00000003f7bffffffffffffffffc0000
  | 0, 13 => 0xffffffffbf76ef9d9b2d8f1c90604410ff05ff4ff437fe1de5d2f1e3ffbfffff00000003578b97e2ffff44b59c600000fffffffd9c60c610ff05ff4ff423fe10
  | 0, 14 => 0xe5d240a35f8b97e29b2d8f1ff7ffffff00000002b3366d9d0000bb480003ffff00000002639f39effffffffc0840000000000000a037ffff81008103578b97e2
  | 0, 15 => 0x9b2d041400400000ffff44b7ffff97e2ffffc5b7fffe0580ffff44b6bb740000ff00ff4bf437fe1dffff44b7fffc0000ffff44b75fc80000fffff5f7ffffffff
  | 1, 0 => 0xfffffffc084000000000bb480003ffffffff44b7fffffffffffffffffffc0000ffff44b7fffe6d9dffffc5b408400000ffffc5b61b420580ffffcfbebb766d9d
  | 1, 1 => 0x64d270e35f8b97e2e5d2f1e3ffbfffffb1b8bbd99c63fffffffff5f7ffff97e2ff42ff6bf4abffff00000000000339efffff44b408400000ffffc5b7ffffffff
  | 1, 2 => 0x9b2d8516b3760580ffffcfbffffffffffffffffffffcc610ffff44b61b400000fffffffc084397e2ffff44b7fffc0000fffffffc084000000000bb48a037ffff
  | 1, 3 => 0xff00ff4bf7bfffffffff44b7dfe80000ff00ff4bf423ffff0000bb499420c6101a2d0414a07400000000000000000000b1b8bbd99c60c610ff00ff4bf423fe10
  | 1, 4 => 0xfffff5f75fcb97e2e5d240a008000000ffff44b6bb766d9dff00ff4bf423fe10ff00ff4bf423fe7200000003f7bfffffff42ff6bf7bfffff00003a480001fa7f
  | 1, 5 => 0x304000019262ffff44b7ffffffffffff44b7fffeef9dfffffffffffc000000000003f7bfffffffff44b4084000000000bb480000c610fffffffd9c60c610
  | 1, 6 => 0xffff44b408400000e5d2f1e21b020580ffffffff5fc80000ffff44b7fffc0000ffff44b59c600000ffff44b59c60c610ffff44b7fffc00000000bb4a639fffff
  | 1, 7 => 0xffffffffffffffffffffcfbc0840000000000003d7abd7f2ffff44b7ffffd7f2fffffffebb766d9dff00ff4bf423fe1000000003f7bfffffb1b8bbd99c60c610
  | 1, 8 => 0xfffffffc0843ffffffffc5b7fffe6d9dffffffff5fcb97e200000003f7bf97e2ff00ff4bf423fe10fffff5f7ffff97e29b2dbf5eb3766d9d9b2d0417f7ffffff
  | 1, 9 => 0x3f7bfffffb1b8bbd99c60c6100000bb480003ffffffff44b7fffc0000fffffffd9c60c610fffffffc0840000000003a48000000000000bb4800000000
  | 1, 10 => 0xbb480000000000000003f7bcc6100000bb48000397e2fffffffc0840000000000000a034681dffff44b7fffdfa7fe5d2f1e35f8b97e2ffff44b7fffd9262
  | 1, 11 => 0xff47ff6ff4bffe7ffffffffd9c60c610ff47ff6ff7bfffff0000bb480002ef9dffff44b4a874681d0000bb480003ffff4e474426639f39ef0000bb4ab3366d9d
  | 1, 12 => 0xfffffffd4cc80000ffffffff5fcb97e2ffffffffdfebd7f200000000000000000000bb48000205804e474426639f39efff00ff4bf423fe100000bb4bf7bfffff
  | 1, 13 => 0x1a2d0e1ca074681dbbbdbfdd9c60c610b1b8bbd99c62ef9dffffffff5fcb97e2bbbdbfdfbf76ef9dffff4ebffffc0000e5d2f1e35f8b97e21a2d0e1ca0744010
  | 1, 14 => 0xffffffff5fcb97e2fffffffffffeef9dfffffffffffec790f5fafbf9dce8c61064d240a14c880000e5d240a3ffbffffffffffffffffcc610ffffffffffff97e2
  | 1, 15 => 0xf5fafbf808400000b1b8bbd99c63ffffffffffffffff97e21a2d0e1c00400000f5fafbfbdfebd7f2ffffffffbf74c61000000003f7bfffff4442402040891062
  | 2, 0 => 0x1a2d0414a07400000a0504042014280db1b8bbd8084000000000bb49448bfffff5fafbf8084000009b2d8f1eb3766d9dffffffffdfe8c610b1b8bbdb9f62c790
  | 2, 1 => 0xe5d2f1e35f880000fffffffffffe0580f5fafbfbdfe8c610e5d2f1e35f8b97e2fffffffffffffffffffffffffffe6d9dffffffffbf76ef9dffffffffffffffff
  | 2, 2 => 0xbbbdbfdfbf74c61000000002639f39effffff5f7fffc0000fffffffebb766d9da190b1c31f02878000000a0800000000ffff44b7bf7400000000000144899262
  | 2, 3 => 0xffffffffffffd7f2f5fa40b3dfe80000ffff74f7fffc0000f5fafbfbffffffff64d270e14c89926264d270e10c0082009b2d8f1eb374000000000000000339ef
  | 2, 4 => 0xbb480003d7f2ffffffff9f62c790fffffffc08400000fffffffffffcc610bbbdbfdfffffffffffffffffffffffff0000000000000000fffffffffffc0000
  | 2, 5 => 0xfffffffd4cc99262ffffffffdfebd7f29b2d8f1e134205809b2d0417f7fc00009b2d8f1eb37444101a2d0e1ca074681dfffffffffffe6d9dfffffffd9c60c610
  | 2, 6 => 0xb1b8bbd9dce9d672e5d2f1e3ffbf97e2b1b8bbdbfffcc610bbbdbfdd9c60c610e5d2fbe80800000044424022639f39efbbbd0497bf74000064d270e008000000
  | 2, 7 => 0x91288b1ab3766d9d00000003b736ef9df5fafbf99c60c610f5fafbf9dce9d672ffffffffffffffffffff74f7fffd92620000000000019262ffffffffffffd7f2
  | 2, 8 => 0x91288b1a93624590000000002014280de5d2f1e11c0086001a2d0e1ca074681df5fafbf99c60c610bbbdbfdf1f428780b1b8bbd8084000009b2d8f1eb377ffff
  | 2, 9 => 0x11062ffffffffbf740000fffffffc48c91062ffffffff5fc8860064d270e14c899262fffffffffffc0000fffffffffffcc6101a2d0e1ca0740000
  | 2, 10 => 0x64d270e14c880000ffffffffbf76ef9dffffffffffffffffe5d2f1e35f8b97e2fffffffe1b420580b1b8bbdbdfebd7f29b2d8f1ef3ff7dff0a050407f7bfffff
  | 2, 11 => 0xfffffffc084339ef9b2d8f1eb3777dffffff44b7fffd1062e5d2c1a35f8a05800a05040400000000ffffffffffffffff0a050404201739ef0000bb480002ef9d
  | 2, 12 => 0xbbbdbfdfbf740000fffffffffffcc6100000000000000000ffffffffffffd7f2ffffffffffffffff00000000000000004e474424609d386ffffffffca8740000
  | 2, 13 => 0x64d270e14c899262ffffcfbffffe6d9db1b80093fffc000000000001e4bdfa7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 364 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 364 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 364 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 364 then wireAt i else 0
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
  | 4 => 1
  | 5 => 55
  | 6 => 1039
  | 7 => 2292
  | 8 => 534
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1dade091
  | 5, 0 => 0xf8c1078cf5b5c740e66532dde47e9783e416aa1ce28b8d4fd49f806eceb550aec955abb0c7a571f3c141dca6bf64bc4bb9948feeb72db142ab0c626999b7b9008c4d174d81cf6c797f2935e77da1b28d79d6ba1475b4f62b72fde98d7255848c5b42d98d5921f6f256f506e64ba06cf84af2ba314a76a59d47a472834555e9c23e35cb453cf59fa73b7ebea73716f38236e5f4c736c0e67436bb7f0735939aa532dec1332f85125b2cf1592b2b180631276aeaa4266b2712264306421bc771ce1a077bf215b69a3f11033f050d0022f007a070a505d7e32d02e354b5
  | 6, 0 => 0xa5702b30a533d690a3500eb0a2717aa09d61b6709cf589909ba3b3509a9f76109134cc8090fc5e1089cf63d085df577084e241c0835a9290819ffed07f5ad9a07d0354107c903990793ae6a07729535073fa10a06f342c506dd35b806a037c50621c4ce05738aaa0566de4404ccf95704c7ca180462e1350451af0404208ab203f8295d03d2f48d03b2b5d403a9ed5e037ea24b03491167032e490f0324cdda02e8500f029b3eb60258faf4024df4680211667a01fb2ffe01edf62001eae11801d5f9a901a6953f018d55d201862cdc012ab45b01034b7500faa89900ccee9400c78cfd00bf18a70090f864006e230e004c81e60037f771000f7f4d0009d82a
  | 6, 1 => 0x166dc9ab16597d231648bb581642f6d3163ee16815d9e10515bc7c0e1508fbc91418d89013fe5e0b13f2ead713711f15131418ed1310578a12f77ab7121311d0120c8a1c11f3b8e911d5603011c32cb511adc96311a0f8ce11500227112f9f7c1124bf2710de114410a0cab9103a94551016ca64100fad0a10045ea00ff0ac860fcca3cd0fb606520f6ea3620f66ac310f3aec1d0f343e280f23a2d90efd143c0e9fc0db0e738e6e0e7083fd0e33c7b90e2d86a70e2146200de7a3470dd9a0dd0dade53f0d61dec90d587b960d0b0dfa0cf526210cea3ee90ca7a48d0c75a06b0c5059a50c4514960c31198a0bbb12df0b9b427a0b7ae7dc0aeb99380aa1a23b
  | 6, 2 => 0x2204d48e21f40ce021a14247217ea90521796799216413502113c11820d921aa20c3fe2c2046b79f2039fdd7201efaa41fe5a0601fe205301f601c511ed347951ec054711ebd7f301e8136e51e06cafd1dc708b81dbda0291d71da831d3305c61ca3f5ba1ca2ff881c95f7d51c6ef66f1bc634ce1bb9f6c01b7ed3ed1b4d26fd1b1503341b086a1c1af080381ae554351aace10f1a8610df1a2cbba21a24a5611a10361f19ff513419f9994b19e8c26519e0fc1619d7545b19b5255919b284bd19a7971619a4c687199d01ba195b635f18a687f91863e12b185f8dd21815825b17d7dd8917ba9f9317802805173022d6169ec86616904f3f1690040b167c1b44
  | 6, 3 => 0x3173c3873127429830f7595930e62ab73008d22f2fadced22f9aacba2f89a8812f5223272efbabc92ef458bf2ece18e22ec611c52e1cff142d80ed182d7329192d575f602d13268c2cd5650d2c9ef41c2c6400eb2c5066a92c1d0b3d2bedc5d12b81699d2b701ca22b4fd7bb2affed782ab3b9702a836b2f2a6597972a41149b29fd75722946e210293c0c332923be0428a847bc288899a12884ead128682de2282951ab2809cfe627ad6f2427580c2e26ca9fac26a69610265dad9a25e0e3a2257baf73255ee66324fa12d9245f0e3e244bec2623ec3db323d684c623af042822f43aa022d6809a22b4741e227fb629227c8dde22725c46223769d3220a3b12
  | 6, 4 => 0x3bf368d73bd55c8d3bcc4b8e3ba67adf3b7ee5f73b3e5a343ac119a03a9453573a82c4383a677af53a044dd339bddf0e3969346f393339fa3932ec5538f8067838c2cc77388bbe64387a8ba838498ced38247e9a3814eae73802995b37f8dc1f37f139a437d92e0437aa7844378eaa33371fff3137110ded36fe038736d688973663445d365ea31635e1f1b235ae9fac35955341355e437835504d31352fdca734bfe3a234bd92e334b4ec9a34ab512833d88edc33c1011333be76ab33b796cd33ac9caf33a6ed97339a36b63390e8573378123f337507ce3346ca803333a86832fc7e7c32e11e2332ad2da332a21b2e3292b174320d009a31c3429f31ad60fd
  | 6, 5 => 0x471a98f34716c4dd469e081846870bba45f7fc1c459e34834585e8594514342e44ee39a544e5e7a444bf130e44bc3b87445aac6c444ae460443e78e943fbe58b43b2872843aebfc64366626342e17cba42b60f1b42ad9c65427ce32a42634ab1422ec186421e5f3741fabde641826078416c130a4162e5014117d9a240b46f824098d2c2408e166f4077d6fb4068871d4052a1b34003ad2e3fb9c1a73fac35253f4c37953f373c643f08c7283edbd82c3eda3ce43e7ec6d33e3f8dae3e242ad43e1d34483e16a6283d56106c3d3209773d22d0e43cf33d923cd8ec353ccca8983ca5f2393c70e1003c69c2423c5a5e5c3c307b343c2882643c07c4dd3bf3bb59
  | 6, 6 => 0x54e594f75488f0e554703f9a543ece0854083c6f52a0169d529833e252451186523d8097521c677651cc8ec0518b05af518a1b8951551b20514b524950e013e250bf5ea0509d4e44508cbf0e502e59364fa336164f02fe524ef442cc4ee4194c4ecb32fb4e87d0c74e4bc0a04e3e364d4ddfd0754dbe06b74d7943df4d5a7f0c4d0be7164c5652574c43d1f54c42d4bc4c272b804bf2e7074bda3dc34b5859404b4d31944b42168b4b25f0f04a879cba4a07c99649eef86349e86ade49bb10fb497e06634972eb68495670df493a276548ca676648a662ee47dfc2e847d35ce047d0ab9d47cb200b47af50c647a70187479a215047795aad477512fd472f7da2
  | 6, 7 => 0x632c3492632b41c66307a40662facecc62b513026273c290623ef7ee622511016214991e61a60a21619b4dce6157415d60caaf6d607646c66043078c602fe574600071fd5fede2a75fb907375fa5e51f5f7eed995f4cc50d5f3c4d2a5eb5f1e15e5021c85e177c725e0201c65dd0206d5dc250ec5da858db5ccca9bf5cb4d9595c112dac5bd4f6e35ba9e2845ba6e6ba5b3dd7375b2ad2265ae3e5925ad5f2d75a6650985a3b12535a3632cb59f9306459dca8c7595285b6594fbd57593f47ef58fdd3eb58faf3d758ce9ac658bcfd235873d0ef57ec89925720e470566b2d56564852af563c4d63558acbc45587525f5548907f553ccb0f551d739554ed10b6
  | 6, 8 => 0x7020915d700ee5936ff251476fea8aed6fa458616f9bedf06f4897816f35040d6f12a0976ed892096ebdd3a56e67cf2b6e638fb36e1e97fe6de07b1d6d9d1d886d9b8b716d5d4dc16c8765fc6c8380f66c704b8d6c1e71dc6bd4ec316ab9b7236aa434976a758cf269904ec9698ba6b669651eba694fe006692d3d2a68e5c0e768dc921868b2b93d68aa067968a31a19686695f668270431681b6a53680ce4bf67ae2a0667734ea96701574566f869f1669ad650668e9d03668cd2c6665b7db8664ec597661766a565e2494e658e4a6a649ee772649b1acd648e0883648d80af647399c26430e22a6422664964201dfd640d4af963d9854863934fa963834aa4
  | 6, 9 => 0x7f37a2787f36a5307f054ab37e65bf5d7e5dc07f7d6f2c617d4f8b6d7d199a797ca423e57c8d51b07c2cfebf7c19adc17c17369c7c11c9137b204eb07a6264637a41d41d79c6215579c3405279b68fbf792cb17478a074697837188377ea519077d890fc77188e5176bce4e4769a211c764d3db576306e1975eb6ab375e88fc275b4f62b75a323ea759ba1357588f715758221327507a07774fd753f74dedecd74ca059074ae31857484140c7474f9a274391d8f73c42e257397e238736c3eab72e5cee672bc591a72b0ab2172537a3671c84d3e71732e4971347e7f713109e2712dff7170ebe23170dec19470c6433d70c0867170a26f7a709b2e677098e5e8
  | 6, 10 => 0x8bf1f29d8bc028df8b8de4ab8b7e7e938b7d93228b7197cc8b625d768b6226b28b392fdd8b256ea88b0460eb8abef05a8a8c3d068a855a0b8a4259388a34f76c8a1c45d68a0a542789f4287a8991cd198971a01e89521f45888a3c9688468007882c14f7881f883d87f329e787e66eab8787ace68755af51871bdc8687191cef86865812866922b485b2a1f2859ab80e850ad513850726908485fe988430d453834ed982834c2f4d833bb76a8333049f832e4de482dd114a82dc8ab482ae82a2829024de82424d83820ba57881c6999080e9f4a880c7e95a80ba614480a7c6db80854553802f55f7801ada7a800a27997fbe1be97f9e142e7f85c0f17f39b577
  | 6, 11 => 0x9e1e9eae9d97fcbf9d4e2b9b9d1ecbc39d0143d69cea49f89be693969be60ec89b71761f9b4abee39992ed9b99858bcf995c945098cc4c4998b0a30d9852c3d29743be4a96a643b496a5b6769656ab729602e23c95c6a3b895ab19329523413d94f88d5e94eb4c7194cdee5a94b018d3949940e8944b700293a4b7de937393fc92cfde1a92a37a9f928399029261901291f9a4c091cf34e190e8dc4d90c290ac90b22092906e3c91906cdee0902d5b0c8ff85b3e8fdbcb6e8f78e0ca8f6e4b278eeea8918e6b950c8e6a85208e66309f8e55df168e2e38be8e1fb3d08db0af738d5005f68d06f1338cf84d3f8ce52b278ce1a1a98c95ff338c957a658c6a2edc
  | 6, 12 => 0xb2a0de32b28ae5cab242d147b216ddddb1bee536b0e6776fb08c28c5b088540fb06e2521b04c36d4b0499080b04626d9b03d6d1eb03c5d09b00d48f8aebd64ebae18a156ae04a41dacd99b96accd603eac6edc2aac637b96abf49090abebeae3abc391d5ab94a992ab8765cdab0c6269aa7ed77daa6ee141aa4bc879aa4ba25eaa47f47baa377a4aa9dbbaafa9c1c824a90f5829a8fc3611a8f0b295a8205880a79cb3e6a6069ca6a5f5b896a5dd8462a5c42affa5bac3d3a560bf77a4647bb4a400ad36a38df24ea26c77fea252f6e0a1c6429ca13c4247a0ebcabba03970b09fbed0f49f3f73b09ec9752d9ebedf8a9ea165819e7d92f19e676b3d9e3c3eec
  | 6, 13 => 0xc563eff1c527e8d6c4d21492c4acc54ec42d9269c41bd9efc414a54bc3a58364c3873d1dc2fa08a0c28a9bcec231b1bac1f9021ac1db7a2dc1d886f0c1cd512ec14e4a4ec0d41187c0cd3770c09e976cc021bcacbef5053abeee04c0be9bbedabe345580be314b0fbe0df94ebdfa6ca6bde2bd91bd6bb6a7bd553880bd32357dbd0f9011bc1df4a1bbbc7503bbb26e0dbb969098bb5c098cba949ddbba4fdb03ba1c2a94ba17c9c5ba04a7adb9ddfc11b9bf75a4b9968a82b9653685b9474c6db941c1c6b931e345b9035dcdb88080c1b868c2b2b8467b77b82f1333b711908ab6d3db17b574c2ceb486a9d7b3cca69bb36ec320b3136853b2e594ecb2a179de
  | 6, 14 => 0xe06e8c87e00b91ffdfb32b01df5623e5df2ea682dc388d31dc14d6bbdbf895e9dbc78eb0db7cbe4adb6500a7d90898f2d8d70c68d8a47256d844a4d7d7f5790ed6e8ea8dd652a91bd5c632a2d5acb028d4bcd16bd3ddd85ed3ca8f6fd37e4266d36c6e52d36539aed35e2767d31fe5fed2f6b7ded1085540d0d4ae21d0855540cfac646ccf994254cf64d69ccf25d8b5ceb3d768cea8b3d0ce7b884fce5ac68dce1da019cdd1de6ccd579a6fcb3e53c3cb01fabfca48bc77ca46d7f1c9d24619c9b8048fc9995479c9981b6dc9685e28c9553c10c8d80888c803b5f7c802f5cdc7ca463ec7707083c7697bcec6bb6582c603bde5c5d5c5dec58191fcc565e8c0
  | 6, 15 => 0xfc02424efbd7da24fb9b04d5fb6d2ecffafa525cfaf0e79efaa90a06f90d6114f8a70625f80adb2cf805289ff74f8225f6bed853f6ad0987f560d3baf543aad1f524e5fef517c31cf3cebbe8f3c7c120f2fd6005f2856546f270a1cff25acdc1f23f7728f2323363f206e18ef19cf3caf0ffaaaef0f66ff4f0aed744f021b0deeec98e3aeea00210ee12c54decb1adebec843494ebf99862ebf14246eb9e1ad9eb6741f1eb623304eb243899ead85204ea929339ea63252ae8af16aee84bd64be6a1e54de62ff6d8e5f3166ee5c53e3ee4e004dee483c691e458c67ce3c99959e3a48dade2ced6c9e1ef8d84e1a0a153e1989ce6e17cf3aae164f719e096e3e6
  | 6, 16 => 0xff6a480aff240698feae66dcfea4e05efe5a9ac6fdf4a2a0fded9a48fdbc999afdba7997fdaefc54fd32f4c2fd03f230fcebb45efc8c96b5fc813e75
  | 7, 0 => 0x5dba0bf05c6c8a205b2eac50564b381056404970560aa72055d2908054819710532d2370503845704f1b61a04d4175504d064d1045b3bb6040897420404f8460400d1a603f53a5403f28e3f03e0152903ddb4b703dc30aa03d42f3f03c598cf03afd08103af162503ae9bb703ad58cf03a7a7ad0371beab03494a3402e65fec02e42d5302d7e51b02d338cd028e48480265ec6202210919021a30de01dfe0b301bb2cb601b60d1501b3c5c5019b811a017c7e0e0167dd25015da23b01539bcf012d97e0012d94cb0122554d0118105d0104833000ed4cdb00d64fc30095b9cd0091a9e30084b00c00412c3d00284ad20023a49b00161144001528ba000747d8
  | 7, 1 => 0xa2984140a0f27a80a0eeb570a0dfbfc0a0b71d40a01adfb09e3ba1b09d41c9d09d0162a09ca1cde09c8d28f09a9e36e09a8b18809980d66098a34cd09841de5097b206e097a53e009646595095537f909521c57093db6800931d263092f65e9090422d808f9093008c04d1d08a584ed088ec9d50882600e087d45640849753608147536081369f60812e9d208028ac807f8a01807e60fd707c52b8207b7fb5607a1618d07850d320781522d07780a8f073f35800735b008073325e0070b6e2706d1ce7d06d1977a06d133fa06b6b95906abd1f106a947f10687df060674bcee064bc90706465de50620bd3c0612365d0609d93005f6b71805f51a5005eac085
  | 7, 2 => 0xf8e768b0f86cbb10f66eb650f5e8c8c0f52f7e70f4d50c40f44efe30f232de10f1faec60f08714d0ee047db0edabba70e86711a0e68f5ce0e5a0b6a0e4468b30e41de8b0de050250dde4b6f0daeef0b0d4b6ee40d47c3920d0593ff0cfdf2310cd494d50cbb9b490cb7cb8a0cb2e1170ca8621e0c9328990c8fcf4b0c8a7e230c7d955a0c4d96010c3025590c23ba7d0c1f09b30c11c00d0be15d200bd38b9f0bd00f4f0b9899110b7a8be00b6ed0d30b64c0700b5d6d290b56d81a0b511cd00b49210b0b24a2690afaed940af60df50aecc12a0adb1bc30ad98a7b0acc9fe20ab1ebd10a9cd3050a75aa570a5222730a49c2db0a3a77c00a3643350a2d480b
  | 7, 3 => 0x14df93dc14c1c47914b7c4bd14b70344145be6f1145b12dd144ddb3d1425a526141f8fdd13fda56313ec0a3313ad7a42139e8f961370e8061332ca011311618912ed65f812d6319e12b621211290e8501288b0461255565b1238304e1231c29f1229b7271223cd30122391de11e861ff11c9fc5911b893cf119e2c7b119a20571194d57e1182c6e9117d4039113fcc38113c00b6112ec5f5112b6c9010fbaf6610f31c5810e737ec10d0ce6c10c9a57610c79138109959ad1098793310931f54108cbea210873aff107e292e105c25ef1056c74b104dd56b103915950ffd599a0fd8b3870fcf05c80fb89c5c0fb19ba80fb172a50face0c90fa21c940f9f8c4e
  | 7, 4 => 0x1978798519729319196926bf1968ee0f19570811191c880718f4153718da7e6718ce2c7618b26e2218a1f77718917f941882894118786d7f186b8f5c185e09bd184e84e3183e413118287b191810e18017ec8ed517e2fc4e17e17fa417d900ce17c0c8c917bee38a17be0f8e179a106d17919cb6178afd721769b970176707ad17531f2b174bd3bc1747ce4017340f391714a0de1700fc8b16fc749216fac19316f8c3a616f738fb16ddbd6216d5f15716c4ecbb16a13f011697e19f168319a4167ebc1d1629dc57161b607615ef008615c20c21159b4cde159301331585bdc915822a4d15653d681540caa615395a0c15303b881515e26114fbddd214e168cb
  | 7, 5 => 0x1eb1f0a11ea89fbe1ea7e76f1e9a33da1e85d81f1e82e74f1e73f7591e6e6ef41e2f7dc81dca328c1dbf2e791dbedfe91da3b7e81d9c33971d8fd6fd1d7fe65b1d7550671d64beba1d57bc371d51cc141d1a31a91d134ea11d0231b31cff836e1ce26c131cbc6c011c8242da1c4e86941c4adf0d1c0feb111bf4d3fb1bf318101bdc203c1bb8628c1ba9074c1ba123781b9b06e31b8f4bc21b8240731b67bfdb1b5aa7ce1b23c71b1b0cee2b1b0c122d1af080381ae92d741adb9ef91ad58c451a939d131a8db47d1a76b50e1a57e9971a3f53a11a28899f1a0a201f19f1274919ed676819d6e25419b9c86819b45c24199a573e1986d7981981400219813543
  | 7, 6 => 0x226708832261f5ec2254b62c225227cd223fc74c223af35122272e9b21f5914321e86b0521e3cc0521d64afc21d283612195a69b219152842185dc372180ebb2217a4b8a21742641216845b421677a512161cccc215e08fa214d3e852146bae8213b82992118d8ca210940e42102b3f420fb4f1320f141fd20eec0de20e5768320de48f320d35b4c20b6d82820b14afe209866cb20977a6d2059c65c2051b98a204cfb9c2037cc4f202b40b22016bee32014b8841ff8840e1ff874121fe9ee101fe205301fde5fbe1fd910571fd7cf621fd20b4e1fcef5c61fce16b31fc1b3651facd7a31f904b671f89a9f81f7674491ef020b11edc361d1ec8cee61eb90690
  | 7, 7 => 0x26c65b7f269d048526931444267979d22647cd5e262eb20e2613f6fd2613f5a225d1e1fb25c92d8825c5d19325c57df725b7f02025b75869259aed972597e26925897ae42579079a2563fe1925438452253426f525271dcb2525ce5d25258aa025044d2725029ba324ff7a8f24fe889724fce11724ecb71b24d5ba0324cde72424cddd3724b28a9424a4de902485e17f246a0b8a2465f4e22461748c245634cc244c7235243fc645243a18c0242a74e023e95a4623e18cd823d61f6823aba74023a12dde238996f2237396c423715109234c64d62343ced9233bab092320811e22f2275b22b1a1ff22b12ef022b0f35f22a39c5a2299ff59228611c72284b333
  | 7, 8 => 0x2c3a514c2c35d6762c3300762c13df762c05dd8b2bf922e22bf3edcf2be2ae532bc378c42bb167452b93415e2b8ad2742b811fed2b3e9fc02b32ee6b2b32a9b92b3290202b08aee72afbe5a92ae3339f2adfe0252ada82fe2ad101ba2aca669f2ac24c872aab3c312aa950482a71985b2a6951e22a5f79ad2a41149b2a335b0a2a3349942a20277c29fa197129ebfa5729e09a2c297400f8295ab482294551f029354f5d292cb8d42920d6ee290449ee28e13c0c28e07b2128b9103028b7dffc289e1d8728997e9b28992b9b2870857728668bff285eafc8282e0aca27ff69bf27d6d48b27c003a927bf8f0327872db92726dd47270070a926df479926d06c10
  | 7, 9 => 0x313e0f893107d3ae30f28d1230e763cc30da716d30d3ff1530c2219f30b2612f30ae3005308ead5a308a8d7e304cf6a4303247ff302f8f992ffce9b72ff39f242fedd83d2fd90f922fb4080e2fb342932f9ebac62f80ae712f7c55e72f5c13f82f5034ff2f3d7c162f33f4072f29a4ba2f2664432ef590472eee210f2ea15e5e2e65c3952e631e682e46958b2e28a2bd2e1d68462e11824d2e0e95bc2dfd8d012de0fadb2dd66c822dd5e4112dcf806a2dbb7f932dab107d2d9d3db82d9b9f0a2d9502332d4ca52a2d0b08af2cf45da32ce31b062cd48a3e2cc4464b2cbfb75d2cb5531d2ca651be2ca5acfa2ca409f32c9c3fd02c6ac60c2c60eef42c4c0bc4
  | 7, 10 => 0x35e7bfcb35dbba6535cdfdea35c4726635ac22d835955341358f846f3584da75358231293578c84e3576bc2135747c403564cd08353ffe89353f36783532e67c35196b4935098d5e3508848335017f8434eb81fa34d1c21a34c7ce2534c3851934aeaf2434ae4d7b348ee9a3346824cf3465f32b3457b9423434cfff341c5d5033e01fa233ba9fed33b8069c33ae285833addc96339b3515338c9ad2338aad23337098c03366f94e331102a833102a5c330a93f333036e7132f5b1f632dfb21b32c6243132be679b32b0148932ac8e8132a1551e329dd293327706ba32681bf4325af17f323446193219f934320e33a331eb022d31d54796318eb2df314ce6a1
  | 7, 11 => 0x3bed95723b7827f33b6818b73b6671ed3b62a3043b5fe5fb3b58b4673aeab5b93aea12e13ae0775c3a9deb413a8927f03a728eb63a6372fa3a1fbb5339f7320a39dbb15d39c2e4c239c22cbe39bb472c39b1defc39b00e1039aed48b3977cb6c395f96ae3946c717393591f53928b26a391f6c3e38f267cf38e99df938d450d138d2815e38c4955b38c12eb93895e65338879a07387d4d373872f208382d8f77381516bf3808745f37f131a537c08b4037aba67c376cca45376a4f6937410a953730053637223166371bd7623709d18b36fc90e836db17c736d9930836d7c21c36727dff36712dbf365b88e6362fdbfc362670f83622fc1e3600263635e94e9c
  | 7, 12 => 0x40e7045440deba37408d53e24087a18d40710ef040677ecd40587af6400633023ff414543fd339723fc6f07c3faa646c3f96f1e83f82dc623f73c4e33f633f803ef57a873ef2c9303ec5e1663ec4f5c93eadf8b13e9d0e5c3e7774b13e51fe3b3e4848ff3e4480d63e435d163e41d5433e4085f23e35cb453e294fff3e24e9a83e098a5f3e066e433e0301fa3dd895033dcc107a3d964f053d927cff3d8f133b3d7b3eea3d71fd593d4d12c53d4adaaa3d35d18c3d1bf2473d1bc8603cfa499c3cf600ea3ce794db3ccbd3ca3cc98e253cc314d03cbf200e3ca233863c9e943e3c9d398d3c7ebbf73c7bdb083c5fea2a3c4b2c0a3c1f130b3c104bc03c08061b
  | 7, 13 => 0x45c4616d45bd00e645b5059c4591ff1b458c1b08457ce102457390814566e4914561370c455478e3453113c345256a4c4516de6e4515a4e9450d58f644e60e7844e5e7a444e3171544d8eb5a44d2c58c4488eff644837adf447f138f447355414426bc5643ff470e43f8662a43bdd24743a70ae5434d002343358d1543327a6c42fc4e1d42c12d2342bfc82842bb8ad9429bb670429786a64281d551427c32d8426f3ddc426dd934425b28564258c7cf424c735b42458200423f8f0e4237700041e0677f41cae48541be98b941bbd4fa41ab85e24197cdb14196ac5a418e8d71418d26e241814761414e7062413bc9074132cf25412ab64e40fd5c8940eb971d
  | 7, 14 => 0x4b43e8b94afcfe734ac781234a9c663a4a7269904a5fe4354a310bbf49b6faac49b261b149b03c2b4947c66d49370ffd492a2f2d4902860948fdf2d748c22d9b48b02b1148ae4b2648a98b88489e7dbe48954cda488d5190486b9cc5486a4b0f486466fc4860e5784860daab485e935b485d290d483a13a9480b1a1647e7c53247dc3ca447c2ddf347c0936847b78d7747a969a647a7bf18479e8e80479295b9477e23da477294e6472d1a5946f3f1d646da15bd46d9577146d657e546c6e88746bf151146b0993046a31a044697f60b46961e3b465486874646e00c463514bc462698db461702c445f4fb8345eb319d45e42abb45e428f445dd1c1545c9387e
  | 7, 15 => 0x50909ff3508bf3155089060c5047ce8950429db5503e3f22503c2b805013ea855008758d4ffb3acc4fe884164fd835f04f961a4d4f8a3cb44f88446d4f84e4414f6674a34f5a6fd74f47ef4c4f2d2da44f23cdd54f2308104f1c75a54f1775264f0819274ee29ddf4ed160d14ebdb7684eabf50f4ea2fe414e5a8cf94e31041e4e2ff7f04e1ccc4b4dbe06b74da171e74d7c1ea04d6d7cb44d5a1ec24d5415874d2885244d20604a4cd3f7294cba213e4cb7f0c94ca9aba14ca0b7c64c9ad3b34c980e0e4c8b8f134c87034d4c36b62c4c272b804c1021324bce85a34bb6a0f34b9c124d4b9779ef4b9743124b76f04d4b6d7f204b6ac4ff4b550f714b448057
  | 7, 16 => 0x563a36375618d38c55fdc57d55e3586255d9162255ca845455ca7c5c55af346c5594d997558362095582580355784b9c55733494556da6c7553eb09b553bc600553165315529dc49550f9dbf550ed8f555073dee550243ad54cd266354bb116254b1cb6f54acc0f0548e179a547d825454566bc65431b23f53bbb74d539e2506535def0f534fdb71530f7a3a530dd69552f219fd52d27e1452c0d00a52bc8da352996d67528cf0845286217852856c84524b30b6523ec09752368d01521c231652131f6c52084b2c5205fd8a520551e45200f47051fb152a51e1ba9751d54e5151cea8ce51844103512733bf510843e450f73d0950d632f750d022c950b9f53e
  | 7, 17 => 0x5e0044cb5ddf67e95db8483e5d995c535d4631575d068fe35d017f515cff8ca15cf2064a5cf0a9455cb8336e5cb2738c5c8c99095c8704475c46243c5c393aab5b99d9e55b8a4b1d5b874a8f5b6d297d5b653cca5b60eb4b5b3f064e5b10def85aedd26d5aed0b785adffc4a5ad8fd485a910ab55a757c235a656b815a24f22f5a06035559dd40be59db1ce459d9e0d559cd3ac959c808ea59bf3e1359adaf26599470e7597460c8595bb8d45922ec4659166efa58e5b5ac58b5a95e58a2c85058612ef158509790581791b157c41e7d5789f01b574a3c0757238f005718f8f757106ce856f51c3656f3747f56d73f1f56abf8c156713ef9565e118d565a3d77
  | 7, 18 => 0x62d0213e62bc2e5c62adb27b62a0e5156242ae606241b5f7623f3238622d0e0961f7222a61eea8e661d9161e61d19e6d61b0ce8d616dfee36142791d614251e660fd5a8260e5b79460d3573560ce7e49609fe702608a602b6088d7de607e89b7606da59b605c2bfe603fd012603482b56013f4556006ceba5ffed7895ffacbca5ff7d54a5fcd3a315fbbce315faa2c4f5fa624535f8feac15f66e6445f5909f05f4bcf2f5f48864b5f32ed555f1e70305f16df6a5f165cf25f1383455f0fe0325ef57da95ee6aeb05ee45f185ee0e9d25ee0352e5ed1d7c75ecff8945ec7e9dd5eab043a5e88f3ec5e71f8f65e4e7aea5e4644e35e4575715e2767d55e0eab95
  | 7, 19 => 0x69506ea2693685706930df5d692befcd690ef28568ff83c268e6746468bee2ec68a3fc9b689777d868832f4968349a4e6814c4b167e20fe067d44f0c67bd3c87679b211f677efbbb677c5e4667796d5c67729a9d676ecbc2676e54196767de4a67306bc4672e59816722ad0066f87fdc66e4cb6d667cc29c66650b9c66606e586658320f6653a3d966531f0b664bccff662141df66027f9865c078d865af630c65aea5f0659a579265947a506585fe6f6564da55655c4e5a64ef0a7e6460ec2f6438425e6430b85d640df67563e43a6763aba329639d7a81639a5bfb6397fc72638246a263609ad2634e7c646345f18f6334eff7633477f2632a33a462ec4049
  | 7, 20 => 0x6f43ea976f1f7e7a6ee717a36ed3404e6eb17b956eac48236e991aae6e7696f56e6dbd796e6656486e09f0ed6e02eec26dc5812b6db48a826d939a626d7663b46d6cbf2a6d4f0de56d10cd446d025b646cfa59176cee2f236cdc10756cd1684b6cb455396c98962f6c9372ab6c9139b16c75cd1a6c7367036c6b07056c3d6c836c24c4ee6c2278c76c0ecbaf6c07ccbd6bcc8d236bb684a46b78b4ba6b3555d86aefe1a56ad9b6196ad97ffd6ad963c86ac0678d6ac0491a6ab17fae6a80edbd6a758cf26a4717b66a402a3e6a38ec4f6a03c48169d9224c69cae70769c6108669bd176169bc6b26699d81266991695b69904ec9697c5b6069658e9969627b62
  | 7, 21 => 0x7623de9a76010ff075f83f6675e8794b75923e317590c5d1755313fb753480cf7527fdbd74fedfd274f8aee274e50eb374d9cfda74d7cef374d692d274c1b94a74b13bf67440dbf1743c0a81743129e873f750a373e2600c73c4e75773b7125c739f2b39739519307394462073745ac4736c3eab7365dee37350c39372eaf05e72df806372d86db472d043c072c6c33e727ac8077228d63e720cc2bf7206812871fe46de7168899b71686d2e7141ec5270f7e40370f3945670e551cc70db175f70cd5ae470bb007b70ac39d17084376f707dcbb870397887702a355f702759d96fef05cc6fc727d96fc2e55f6f93c2616f7a8d556f6d0f5f6f658ee36f508a4a
  | 7, 22 => 0x7de629e77dd684707dc7732a7daf3cfa7d5a85507d5383257d4a419d7d3d964e7d15cdf37cf70da37cd453ea7cbd2ffa7c91203a7c85f1297c1ebfe47bd8a2127b7c8fb07b5861207b557b467b3627067b235cc07b103aa87ab821307a578be17a2c29837a2a4a7c7a2269da79e6d0c779c6215579c53e607990bea1797b37ee7976ef16795b686a792ecc9778d34e8978ccefc378ba6f2e789d0a56786911c5785ddb12784a37a478200ab2780206cc77e54d0f77dfd53c77dbdffd77c708b5776e7993775c21417739752877300fd3771e700577188e5176d220ec76d0c1e376cf064c76b872ad76883f0f7683bf93767a28457677772d766a83c4765f42f5
  | 7, 23 => 0x85721f6a8535915b850f3f8384f3169584f2d5e084eb872d84b1beab8490d64484789220846d0fdb841ff6a4840a61a283facee083f73f8a83f6625883bf71ac8394a9d48369a809836650848363c3f6834096fd831991368315c7328307a6bf83079e2782dd11be82c9e5be82b0af5c824705c48236f38f820ee789820cd8fc81957b358147aab08128f3f3810bc5d8810ac0a180de33ee80c5a2ed808a579e8077f719803070bd7ffd68267ff196777fca39d47f9e142e7f995f227f6c93bd7f5e3d1d7f4a638f7f348d087f295a5c7f1dbf9e7f17bc3c7ef9d5ab7eee8de77eeda02d7edf668a7ec250027e9e811e7e54dba47e4c27237dec58af7debd82b
  | 7, 24 => 0x8c82d77a8c50b03d8c47a2068c39f18b8c2b23888c1aa0308c03c8b18bfbe3e68bd8ba188bd6858c8ba664528b90331e8b793b1c8b6e36028b3227778b2f2b7f8af91e358ab5c30a8a9de2f18a7a9db88a6689f98a24d52f8a1fe8d98a1656d289dd480289bf68078952d794893198eb89284873891c294588ddb23a88d6051288c7d117887b09918875e2ba8869664f885bec338856635b8850fe1e88320b9e8820d24187f329e787d4a50f87cfd3d487c39f7c87c248c387ac69898782d64e87529b2f873c288b87276c6e8726336286bb989c866922b4865fd91e865c8e32865a6026864345b38641203785f6bca685dfea1b85b2a22d85a4a1268588fb50
  | 7, 25 => 0x9475b1e394603ffe9437159c94241175941f7fc49413414f940012bd93e16aa793cfe37993593a8c934ff48a93445167933aba0793384e8a92ddd806923619c0922628d291ffdd0791f9a4c091d39d7891ce72329155cba09143acf2910a122a90be542290a631019094369190770b609073fab8906c05739063d3a49061903f905c70fb9050b5da9033b524900e35ef8ff96af68facd3798f912a818f8b65ae8f6f7fe28f533e868f4ddcde8f2f8aec8eeea8918eaed1808e99f7f88e6b60fe8e625b0d8e3270a98e2e82d68e032ec18db72a9c8d9ebf6c8d8425078d7869e68d52e9ac8d4cb4338d3e1d918d11a7158d0a84aa8cbb13f68c8dbcb08c839dfd
  | 7, 26 => 0x9abae1599a91b62d9a6b6b2f9a67f3379a5e5fd59a594c819a533c539a4707359a22a62d9a1dcd2a99ba47d09972845b996dd3cc995d02aa9957211d995097ba9944d26b9914f27f9908aa0498f5fe4c98d545b398b7a53898a6ca1098a41970989a8eb0984429e7983500dc97e6f80697c4975d9781008d9773f44297725d77974a5a399743be4a9737905a9736337096fce5c696fc5d6996f0963e96d72ef996d0132196b97274969c8921965c95899631868096305e1096109a7e95dd2641958dbf9b958664fd957a44279575de8b955cb4e895522fc3954d6df6954c1bfa950e65b494d828fb94c2b3cd94b8dcd494a6be26949a11839492ddb294818a60
  | 7, 27 => 0xa104f34fa101dc92a0fc8ecca0e18795a0cfbfc5a0b62e74a0b0d0eba0a58af5a093d74aa08f5b06a0195ee5a010042ba0079d68a006866aa00609469ff57eba9ff458839ff274499fbd4fc19fb4570d9fa3366c9fa14a3d9eb1c3c19eab00239e9e71419e7559269e5702349e454e899e3bb3879e31fd9a9e0d47ce9deb9d439dd249f19da9a9399d3f16bb9d3e8f329d26726b9d1ecbc39d1d32c69d1c0c8f9cf8b2539cee05e09ce503cd9cc8fe499ca61f269ca0aa3d9c9c72169c992cd19c6395789c3461a49c14133a9c13384c9bd8f2ff9bd4a9df9ba8ca2e9ba5a9de9b9703f59b9190b49b8a85ee9b8917149b778cf89b2678409b0132a19ae0c781
  | 7, 28 => 0xa8d0e661a8866956a86f31f2a862bd1da85b9c23a84315e6a7e3b322a7dcea2da7db6d6fa7d19474a79f1c77a778c454a7752a14a76cd643a74520ada743d37ca721479da715035ca6ea9da8a68498dba627c35ca620a784a61f1203a60fb293a5f1ecc4a57dc04fa54674b0a53f8738a4fda607a4f94880a4f18a74a4d6f960a4d4300ea4d35194a4c21fd8a4bc745ba4a067c7a49a79aaa4796b03a438c53ba406231da3e4157ba3d38329a38e7a68a375a935a3731f65a342579da33be304a2f0f10ca2ded25ea2afbb17a26fa34ca26b8c33a227a957a214873fa1e53f60a1c22db6a19ac5dda176bd35a1607947a1473807a135799ca12c4feda12496a4
  | 7, 29 => 0xb27d87b3b275c1e6b1f1e989b1b80fbab1918fb0b176d427b1215442b0f16da3b0e12fb9b0e0351cb0860dffb06524d7b05587b2b05270f5b03b1c5fb0039671aff61f58afea3a03afe9653dafe46badafe37ca7af3e8a8faef3cacfaee1256baec2b690ae49084eae0bcf42ae025824adf473f8adee40ccadc10b8badb3d1e7ad9e7681ad444677ad3be70cad09eef0acfdeca1ac2bb981ac08d977ac0816faac08012babfb2cebab9fb80bab94a992ab6e1e2fab63b88cab5944a7ab4606c5ab368d94ab33e817ab298762ab04c9ddaaf63e41aadb85f3aab955c8aa98f8b4aa61b361aa4ba25eaa452991a9c2e99ca9925c3da9907e58a98165a6a9536d8d
  | 7, 30 => 0xbc7ca571bc77fd23bc3b9256bc1d1430bbc7133abb887e76bb6bf353bb52bbf9bb35131dbad421dfbabaebcfba4fdb03ba47a138b9f6f76eb995bdf4b9114bf3b8fa157bb8ea9b53b8e2f0a0b8b9d042b87a7005b86874fdb7da88b1b7d3b0e4b7d2bcfab7bc432ab791368db749d50ab73008afb72bfc32b6f57d71b6e5a233b6e02c80b6967739b66db2f5b64186c5b63e8ff7b62871f1b60a28a2b5e1844eb5e0fc76b5c668b8b5b77e2ab5902909b54a1540b4d3a14db4c08736b4901b9bb466e83ab4659c05b4438117b4421ed7b4265a72b4122ae2b401a675b390f841b356b780b313de72b3136853b2d72346b2d3882cb2c3b3c8b2a179deb28cc84e
  | 7, 31 => 0xcac93eebca997948ca06b25cc92a3b87c928a34fc8fd7c87c8f6461cc8b07387c85246a6c846d667c8357a45c8084020c7e4a5b2c7b58e37c75ad77fc746e14dc6d9a3e1c6901734c66c1ee5c6303997c5f87b2fc5d82793c5bbbdecc5945edcc58dfe2bc58d9cb2c4f17c22c4bc0901c4828b8bc46e9559c41bd9efc399cb16c33c1f16c319e2a8c3101f35c2ef53cbc24e86fec23da4f7c23d88b8c2290d86c180557dc1438dfbc124aa0ac1009540c0df4715c0c437dac08a7c9fc0859c4ac0341948bf8928b0bf653cc4bf52f044bf1f539ebeee72e6be159bfbbe14a030bdad5056bd6af5a0bd481cb7bd3ed52fbcd904bbbca697d0bca06b93bc8cd216
  | 7, 32 => 0xd71460e3d707e308d6d828a2d6b0802ad6951e9fd66a58a8d6683848d656c907d632e366d62f68fbd61a4d78d5bd0b15d5297ddcd50ef428d5092c8ed4f26931d4f171c4d4468e80d41890d1d4144138d4034e1cd3fcff7dd3e45aa5d3ca8f6fd3c5c492d3a2fce4d36c6e52d35e178cd3571d07d305e4a5d2f50777d28cb379d281ea23d1fbba63d1b52528d1a0f434d11415f4d110c9c8d0eb3043d0b92cb0d09cd622d094225ed08ab774d000b71fcfed907acee1f822ce777943ce75ef6ace43ae61ce317d5ace13228fcdb26b80cd9bd94dcd8357a1cd77ce1acd6d5593cd66305ecd286b2bcd2585ccccbb04abccaf2f41cc98b11acc1d501fcbca1f4e
  | 7, 33 => 0xe59d96b3e58377c9e56e18dee50d9f78e507ba77e48f5f95e42ad462e41a242ee3e1ae61e3aae467e3a24f90e39722e3e38f2d78e3692534e3609dbae3106e12e30df211e2d1c9bae2ba2073e283c095e26c0d58e1e29518e17cf3aae12ddecce1232a51e10c9b80e107e125e06090f5e04d6edde009c113df99d6a4df8b7ff1df382235df10d925ded7855aded5494ddecfab6edd82ff5fdd5c2e0fdd2c73b5dcd3ec04dcc898cddc8da6cedc761a2fdc20ac21dbff3966dbf3d042db24685edabcacbbdab95c9dda9544d8da910cc1da457359da4401cfda337b5dda2eb777d9b07496d9a4f755d8e17f45d80e38fad7db0a89d7a8fe9fd7806269d7154d41
  | 7, 34 => 0xf3733036f37209e4f367d1f7f21bf636f205c88bf1de31ecf1d454f8f165d328f16191faf1480d4bf1232c5af11de759f0e4d49bf0d7b66ff0c49457f0be3d76f0a7140ff0a4ef4bf07522b8f0746fd6f02bbb01efaeb364ee894606ee39e296ee36c9a5ee12c54ded5f52ceed26731fecf6989eecf44026ecc5cb2aecacc272ec87d0bfec20b13cec192d30ebe840e4ebe30bfdeb9e1ad9eb9e1840eb9651bfeb7c0bb4eb584f55ead47602ea3b5d21e9e08265e9a58196e99c786fe9949632e93213fee8cb42f1e7bc1e00e76c92fde767ab89e755637be74840b9e738f1a8e72b167be7253829e6cd35a2e645392be6047c7ee5f3166ee5b41e25e5aa15ae
  | 7, 35 => 0xffc4a04fffb3f673fed227d0fe7e7e7afe0d06d4fd9d02e8fd875e08fd3ffd27fd03f230fcc3aa8ffc165f8dfbd86522fbd23d8efbc7ad2efbb45d77fb84f944fa7457defa67b133fa250a65fa0187f4f9782e73f9669631f9554771f94b341ff9158fc7f88d3dd8f82ca004f821a1bdf80adb2cf794c018f7712f20f75095bbf68e4a3df5b4f1e4f595cd8ef574dc78f5563a27f543aad1f53d76fff52b5c6af517e2e5f4f4422af4f137b9f4dc5e31f4a1f9dcf4857ffdf469dc77f43e1f1cf3f6334df3e6b4a2f396896af386524e
  | 8, 0 => 0x147387c81444561114352eb41418182c13ec0a33134220d9133606d912a036a6128177ed126f593f11b6e00f116093e1111d5c611106cdc710eee49c10af5719109989db108bef30108a8de8106602d2100de95a0f970d4b0f1c517e0ecd7e060eccb7400eb2ba8a0db3a33c0d4c5b2b0d359d660d31a8270d2e3d660cd29d6b0c5bdf350c23ba7d0c11c00d0c041eab0b8bbf6b0b15b6280a9f6c030a2c5afc0a17817409c8d28f08cb2a3508bba70d0801277907f0d02407a3890607852a5a0769545207540f0806940e5505c078cc0544cdf604e56c6204be9b5d0499b2c10402104d03e57276020fff7e01c0cf2f0132a60a0122554d009cec3f002f4827
  | 8, 1 => 0x27928aca2563fe19250036df24ba3ed62492319723fc0e4423d4986c2358f6eb22f2b3902232fccd2209c14921d460ea21b447422136416c20c3fe2c20bd10b42085ba6f2039fdd71feb40ca1fbe639e1f505e561eb180c41eaec2be1da0f8bb1d43fbd41d42c60e1d22f2e51cc1ea541c91f0b51c8d2d2f1c7f660e1c1160c61c02e4e51b96e8611b54b30e1b36540e1ad3e37a1a6beff41a3039c41a28899f19edd2a919c2d80519b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae189246be1867ad1418097fbf1803566017c028151773f9151741648716ff67ae167ebc1d167506e1159b56a6155b070714f312d414c25be7
  | 8, 2 => 0x414c6349412582f0400015073ff1a89f3fd242ec3fc0243e3f99636b3f643da43eb72f933e0da1cd3d9f9c853d41059b3d0bb5b13ce7d84a3cc117773c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a392a12193889bf72382614fb380b1a5e37fc88ca37a1d1e4376a4f6935e8537e35db239335a8333934d1c21a343759be33c0c90033833edf3354954533513a6032db8bcc32c96d1e3265f7993263f9b831b30d7c315f0dca313507a6307f0a653069bd2d300da5172ff1212a2f1583e82ea7d59d2dbb214e2cf45da32c33b3742bcffa712b61f5292b5379482b384c952a9cb8fe29e93d172990644b293de185292e66d9292c0d9728a5bcb4
  | 8, 3 => 0x5b1760205ab5abb15a9a336259428c4e58652e3d57f3a3ab572b3dcc567ab1f456713ef9563a3637562852a0561e30b35619d07f55b00d5b555e780a54bb116253fc1e2653e9ff7853ad13b652b23514516466395111b38450ba5f8b50a840dd509f8ca34fed6a864f85907a4ee9f7ce4ed13bb34eb1e7524def43ed4dcff4e94d7943df4cae6cf64c8d80f44c11abda4be20cd84b8b4c2a4b43cfa04a0c99e049e5240849c137dd490e14d748a30f484749554c46f3f1d646d9577146cd9c50465f78f845c57163452bb7f644ea4890440fed9243fdcee443ee7c4343cfd02243cb0728436b49e5434d744142ed440f42d860fb42a809fe424b4c73417604ab
  | 8, 4 => 0x75b7bbb07584e27373f742fa739f2b39735a86ea7278be2072675a3b71cfa26f70f1504670821968706ffaba705b213270519bba7011161a6fef2b266f36b6b86f321f156ee55b736e3ca8b56d97aec66d5d4dc16d16df326cb455396bbf6b7e6b58cb236af4746f6a866f276a314b076a20792e69904ec968f8c50e6874221a685bd80f679e3ab8679b211f6716b473664b1a33655e0be1651a01eb63ff7f4763e020e463ce02366371691462a89ff7620d6f8d619f6a456131850561279f2a611f665760f5b64260c081b760965ffb604bbc7e5fecffb25eec2d245ebd6c475e4f53365e471a635c6c86d75c0fa18f5bff01595b919bb95b8b47325b7badac
  | 8, 5 => 0x964fc4fc96292136960bbbd995a7016595546bd09542aab19452b81d9406f9df93a06ffc928a0576924276379150519690c13cd3902d5b0c8faa1b9f8ea1b5b78e5c135a8e349d828e3118c78e0e71cc8d4f66ca8d29a2818cac4f718b3625d88b1d15ca89e954c889941c668969c355895dd9a18911bc2488a3b6dc8726336286bb2776855c728485276cea8402ce37824f20f6824ebd7681c95283816c4ed8814773118124f5e7811ec7de8112770580d29a397fbb0c1d7f2d59fd7ed5e67c7e2a903d7dd7bdf57b9abeb87ae964887ab727867a98c0657a5bb7ea79fc07f67985c0977937382478ba6f2e770282c076e1ad9c76cf8eee7673e45e764401fc
  | 8, 6 => 0xc026c9e4c016ba9bbdf9dc12bdb79b24bd15572dbaa031c9ba7a062eba427f45ba322c81b96ac126b5f481dbb5e0fc76b53fb63ab535655eb52d978cb51da5ecb41a71fab35ff266b2554b98b0bd8805afe37ca7af0a244eae5dd3faadb8d1c0ada97aa9acab5189ac2bb981ab858806ab7128a0aabb0592aa7319c3a9536d8da92e1f67a91c00b9a8fdcabba7de7870a7787976a643b4c5a5ef21d7a5dd0329a52b97c7a4c9dd97a451de4ea3dc3944a304b735a1a94993a07a6a93a022680c9df24a1a9de491ff9c6b500d9c4dfd449c26fc249b87d20b9b4c7f429b237b579a8d182a9a7af97c9a6daa2d98fd6fd79839f57d97a2ad88979476b897181da9
  | 8, 7 => 0xecc677f9ec58a0dbec4ae460ec01c0ebeb500845eace13c6eaa4dc92ea64a11fe9877a69e8f3ed30e78c552be72b167be6a45857e4e004dee2afe6ece03fa7b4deae0fc1de2570bcde139a83ddae2572dc06615adbff73e2db7c6105dac958abdabcacbbda8a437ada025fd3d9e2caf7d80e38fad753c3f4d69e5019d519e096d5053b33d35f5289d2c7c583d271ba71d20f18d0cf7791e2ceca0d03ceb7c1d8ce63f497cdc8ba32cb884e68cb78c448cb5da1a9ca94fea2ca8c625dca1e5d15c92fe007c90dcec6c88323f1c8357a45c7fd48dcc77d5d96c76b3ee8c74aa3c2c6dc9e7ac6579413c6457565c638f60bc492f2f4c1ad5ec7c09467eac088584a
  | 8, 8 => 0xff123350fd8a6278fbadfa39fadbc699fab21684f8d80eccf8037aa5f6b00b97f4ed8e48f452118af3c7c120f36e4cfcf2dc4118f29bf981f1dccc71f1af9c79f179c596f0715766f02ec572eda65fbaed070007ed03ec8b
  | 9, 0 => 0xf9554771f61649e1eab44034c708d5a6c0a94172b40748eeb158ad0fa4234630a0e187958302b3d669904ec962a89ff7448b58423ba4536017a485a00566de44
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x86328829028005943114039003b08682c86200614d84508140082a306a10280105631152010020a86014012006550503812400ce1aa8282480185431142050010282a1840200414020590c400ca9024001c8000043016414c03b08282c862004151835480400caa0a861008014141540431000000000000001f64c8058c9400000b20b20a6009905414039003b28002c80a007650c0590d40000000000000050c0281641500218a0a8082a007650c059054000000000000009d9300163050000000000000009650c05905400
  | 1 => 0x6801440a0061081200c0000c6212091800000000002102000000000000c00000c9320814006c828091800010553101300000004808240a003150c008c00000000086080800000000e101001026019060000064c8300c00006c01205180000d9200123000020a860146000043049048c000000190071028000e0590530000218030246000006485008c00008402c84980000000000000000000002182040031402038c0000c2a1805180001180590c3000030282a186005d46016431003b24002c40a000790c05905400
  | 2 => 0x4090040a00000c800881400c2a180118000000420c12050021a8600460000000000484040000014071028018d4150c300000008418a40a00000c5310814000012002902800000080a2050012a84200600006540e048c00000122807180001014150c300001b04082460000000000284140062a284098000000000061010031882824600000000031040800a6a98829800008142100300000000919040a0000091100814000000009081000000000e105003128081460000304c0124c00002c92a091800000032006205
  | 3 => 0x30a860246000063105028c0000c4a0280180000554500e300000000000c204004140e048c00006098003180000c93201230000318808146000051416430c000000004071028008100806300000000301c40a00000d010481400000000000280000000021010000000208204004150c008c0000000006008080081430023000020a0b2186000061500048c00006aa0a09180001055210c300001aa208246000016514038c00008281409180000593000a300000820502460000000000084140040804071800000603812300
  | 4 => 0xb2a02186000000000038408008602c869800018530012300000004881c40a0063101400c00008698a86180000000010010100282a62126000046081200c00000502c82980000c54500e3000018a050046000035544204c00008620a8018000049028123000000c050246000046481048c000060a0a60180001415010530000312628146000063101048c00006402c649800010c0281230000034a2a186000045144204c000082a18091800000000004101001b20b2026000065508400c00000501c091800010942002300
  | 5 => 0x342aa006000061481200c00008c1aa40180001954308030000282a021860000000410288140086a1840980001854300e300000006099040a006510d038c00002c9280118000109315083000018260014600005150c400c00006a80c0918000000340052050012a4a0246000043545430c000040a280718000081028023000022a860926000041515038c0000c2a2864980000d9059053000030a8001c6000046449038c0000000040310280019250123000022a6a1026000020505200c00004c82a09180000d920480300
  | 6 => 0x12a4a01c6000041514204c000020a2840980000d545081300002888610260000614d5048c00006c12a20980000000180a205000b24a0246000043144204c000000000200810005543012300001b0a29026000035402048c00008608201180001842040e3000018a0102460000000852108140000182601028019543012300003088a90260000000c5320814008280407180000d5350123000032a86102600006050c300c00002080407180000594500a300000b20a01c60000000c8104814006c892091800018542508300
  | 7 => 0x3288481c6000063105008c0000caa1820980000c535412300001b20b1026000000090038814002a80409180000594000a30000232248146000036455048c00002ca90861800010c214023000028a8a102600003540a048c000024804071800018543402300002182a8246000020480018c00008c82c4098000000059052000020a2a8246000020402048c00002a81c09180000020590c3000028a86210600002050c200c0000a602c82980000154010830000000001022060063115124c0000c2a1007180000812000e300
  | 8 => 0x20a861006000016416204c00006a902091800011851481300001aa860826000036095400c00006c9020718000118204063000018a0b2186000065480038c000082a18641800010543081300001b22081c6000043505430c000086a182098000185324c830000308048146000043114204c00008600403180001054500e3000020a050046000010514038c00000281401180001182040e3000000c0101c600001640e048c0000c21aa40980000d925012300001aa62900600000000501881400c2a2840980000d820402300
  | 9 => 0x218050046000063109024c00000d298849800000010404205000040501c60000460d5204c0000a4a9882980000c53508130000102400246000006914204c00004aa1820980000001040e205001020b218600005154c424c00004c882071800010d0590c300003188a9026000035455048c000084a0a841800010901508300000aa05024600001550c200c000062a988498000114414c130000034a620a6000046449048c00006c902031800018420412300000b24001c6000041541430c00006aa18409800011825441300
  | 10 => 0x2128400c60000324c5320c00006c10240180001944140e300000b26a01460000068d5200c000084a18841800018c45441300002128401c6000043114038c00008c1a8409800010c2040630000302648146000006494038c00002aa1864180000d451081300001020301c6000036405028c0000ac980641800008005881300000b26401c600004350c018c00008c80a0518000185531093000000c8a01c6000046009028c000001014031800018c4548030000318829026000063101008c0000caa18641800018c52505300
  | 11 => 0xb28a0046000043148414c00008c1aa09180000c5430123000020a6a10260000104d4204c00006a9a840980000593501230000132208246000036114204c00006281c0918000115430c8300000346a1026000000016104800008a1a8409800010553109300000b2400246000046481200c0000c621220980001180381230000004050246000065081048c0000c29a840980000d9204123000020a6a0246000010416430c00008aa88409800000005881200000002088040a0035505200c00000000003082800c94150c300
  | 12 => 0x23262a18600001040e048c00008aa0a07180001054300e300002324080c6000065081038c00008aa1840980000d90590d300002324081c6000045505200c0000ca20a409800005942002300001aa628246000045514038c00006c102031800000001802205001928299060000604c9320c0000c62120318000000058c520000102030246000001816430c0000ca102031800011545081300002184082460000264c0320c0000c6a0a0718000081038123000028a6a102600006150d430c0000c621224980000d920006300
  | 13 => 0xb09240000000003044140000192031000000041500200000006a824400000001503880000000aa0910000000000c51050000082a184000000016430800000021a86100000003150c200000000a02440000000810188140000192861000000045081200000000019020a000014c4248000000212841000000015508200000006281c40000000c8008800000010240100000004500e2000000040804400000000a00880000001a80510000119314123000030a6a90060000000d1028814004098a401800010c35012300
  | 14 => 0x6299040000000003104140000228209000000031481200000006281440000000d40088000000092091000000000812200000002481c400000000030041400002180910000000350092000000060a1840000000c93208000000028051000000043002200000008081c400000010d028800000002a09100000002140220000000829824000000014038800000012a09100000003200a205000008a982400000000e048800000001409100000003040e2000000084824400000014c414800000000407100000000080a200
  | 15 => 0x10220a0000000014414000000042882800001240a200000008a882400000014c404800000029086100000004300e200000000010020a0000011028814000018064100000004300a200000008080c4000000085320814000018a40100000004201220000000868044000000141414800000021803100000003000a2000000003024400000000a038800000022a62900000002140a20500000860924000000095038800000000c07100000003548020000000a299240000000003244140000202861000000025041200
  | 16 => 0x2081c400000011412480000001a001102800003100a2050000082814400000010140080000000aa40100000004000e200000006aa0040000000c900881400000aa07100000005010c20000000a210240000000554008000000102071028000035449200000002080440000000c1028800000000020082800000240a20000000a0a124000000105404800000020a07100000004040a200000000100c40000000d4048800000010a801000000042100200000000010820a00000001044140000014031000000035081200
  | 17 => 0x8a81c400000010c3008000000228051000000021406205000006001c400000009000881400001000910000000450c5200000000b21240000000c8018800000028a861000000041412200000008a004400000009540080000001800910000000430c8200000008000c40000000c130080000001a824900000003200e20000000a4980400000010c104800000018a091000000030412200000006418840a0000145300800000010280100000003240a20000000862004000000141430800000021a091000000041402200
  | 18 => 0x82900400000010432081400001920490000000414c8200000008290240000000c81048000000202091000000043481200000000281440000000d520480000002000510000000404c82050000040882400000011512480000001820510280000504c5200000004080c400000009404880000001aa0410000000454812000000086102400000000001041400001920910000000314c9200000004081c4000000016434800000029a8290000000434c5200000006000c40000000164048000000210011000000020412200
  | 19 => 0x4a88240000000c5420800000018a0310280000414c920000000648824000000141324800000021a8290000000434412000000084812400000011430480000001000310000000514c8200000006aa10400000010c200800000018203102800004240a200000004001c4000000145424800000022a6010000000424c5200000002801440a0000041048800000018807102800001400220500000a018a40000000d510480000002928610000000454c920000000a290240000000d41048000000200091000000030406200
  | 20 => 0x822000000000018400000021203100000004250c200000008481c40000000c9038814000000004881800005150d200000008a99040000001091248000000192609000000041509200000008488240000001484148000000012601000000031402200000006481c4000000050038814000019205102800001440e205000006402440000000c9008800000022a401000000005508200000000b1824000000149314800000019224900000004340620000000608044000000101008800000018207102800004340e200
  | 21 => 0x4004000000000400800000000109100000000018a200000000020440000000000508000000000c1100000000021020000000003004000000000860800000000105100000000019220000000004044000000000090800000000049100000000001c2000000000008400000000064080000000010d100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x100705c13058150501304c12004110400f0380a0240d0300b0200a0000902007018050100300801
  | 5, 1 => 0x220842104421080170740407c1e0740001c120701b068110640406011
  | 6, 0 => 0xf0120ec3a0e4380dc360d4340b4330a0320c4280c02f0b82d0340d0b02b0a8290a0270982509023
  | 6, 1 => 0x1440d1404f138341344c12c4a124480b44711845110430ec420e8341043e100350a00300c3f0f83d
  | 6, 2 => 0xa00719063188610bc6017c5e174281705b00c271683b1645815c560d44f00c550d43b150531480d
  | 6, 3 => 0xd4750ec741cc7215c720a0711c03d1bc0d1b86d1b0030ac6b0bc6a048470344c1a46819c2919865
  | 6, 4 => 0x20c0d208812005e1c00d1fc280ec7e1f45e15c7c144751c87b1e84b09c280ec791e0660d4771d845
  | 6, 5 => 0x1888f2380d01c8d1ac030a08c0a03b22c282285701c860048900c8816c3e0348701c8613c0321484
  | 6, 6 => 0x2009c09c9b2687816858264472587126097034771ac962549424c341289200c912405e0ec3f03437
  | 6, 7 => 0x2a4a81aca72983f294a411ca300c4522001288a12240711ca00a00d09c810a09f2783f2747220c82
  | 6, 8 => 0x34282dc0b2d8b52182326c602d0b32944b2c8012c46f2c0af0e8ae2b4ac23cab0ec070d0aa1107b
  | 6, 9 => 0xf0c6180c531081114c33083b274c103444300bf2f80d2f4bc2ec9b0a09a26c782e80d114b9258b8
  | 6, 10 => 0x354d02a03b35056114d3034d21b83a290d1340cf338881a40d334cc32cca1946b114983244a320c7
  | 6, 11 => 0x48351f82d37cde178dd0bcb60ecdc1000d0d0b30d05936caf128543684a0ec3a364d835c4735844
  | 6, 12 => 0x3a8e63303b004e93a0c81306d318e73980315c253807500c6f394e40ece3388bd3845a2f0452ece0
  | 6, 13 => 0x3e0e21302f3dcf6178f51543f3d0c218856364f31c4f23b8ed3503b3c4f03bcd20fcee3b4123b0eb
  | 6, 14 => 0x34a8408e60ece840425400fb288db3fcfe3f4fc034ec38081004fb34012360373e8f937c3b16028
  | 6, 15 => 0x1bd1017ccd1004a43d0e4346f4203511c4b4310b100f2429093b50841d061603b415040d4ce40d00
  | 6, 16 => 0x47d1e460fe0d11d118031cc3c4711b4683f465180486d45d164543b26d0f439140bd13448e21fd11
  | 6, 17 => 0x1652c4ac0d1bc2f4a83b261041a9294a12749834495241bc3748cd90ec3b488cc0a0fb485203fcc9
  | 6, 18 => 0x1ac3b1ed354d0281b5164cc7f1c40d1690e0ec074c8454c4de048010e8471d9084c0034bd2e00d2d
  | 6, 19 => 0xa1404fd24115274f93d4f02d4ec014913a43c3b0eccc4e85701d204d8d94e4524e03f4dc5c46936
  | 6, 20 => 0x524520ed460ed371ed4851d46515441589b0dc710e9430dc580a0280a1421d5300349b405410ec28
  | 6, 21 => 0x1c5501642d4ec074e9551683b5507b54c3c5494c4143b544d4540402a03553d4e5354c4d93752d4a
  | 6, 22 => 0x578075115d01c3f571121c11e56c715087b56959504034202d4fd58479550ec3b4310b0ed575593d
  | 6, 23 => 0x338724b4285556355d5626c5a5494c1c927589615353700c3b0e8d500c69491465815d19c5f57d20
  | 6, 24 => 0x5bc705b96d5b16b0a16a0b43a5a53a4040341968575670a1501ad665955c47920569595901203445
  | 6, 25 => 0x5ed761ed7a5e5781ed7700c2801cc226d765d57335574275715cd7209d4000c441c4125c56a5c007
  | 6, 26 => 0x6057160066570590b4ec1c56c5ac0d5a8030a57f0dc345f82701c282c4011bc371982d1c57d5f071
  | 6, 27 => 0x34716289e1ed7d090586244013803621761a5871158661407361840e8030b47f5ccda60d825d084
  | 6, 28 => 0xfd901386f63c4a1ac280a18e6349b350d40b5634bc4e0b56c5ac0b6305701ce94bc3b62d8949d62
  | 6, 29 => 0x1289b0f17b034b80ec6b1c4276592f2b89e0a114654466519164c441c5925f4246448711c7131066
  | 6, 30 => 0x214576819a67c371e84e6799d6719b0359a0ed5c664cb6609e0a00303597475921c80d034303b072
  | 6, 31 => 0x668c21484f1100d0a04868c4b0f0031200d2a1984b82d09c280cc300a09b165a2355a11c49e0cc0d
  | 6, 32 => 0x49035636909b1804e58c581ec0d111630e990
  | 7, 0 => 0x6c8076a56100c0700c4e6bc541c44a6c5b06bdae0d5ad0040d6b1ab1384e6a9a9005a869c01699a5
  | 7, 1 => 0x6fdbe6f5bc131bb6e9b96e03b6dc071684400db609c986d4710e9ad035b41149e6bdb31ec3b11da2
  | 7, 2 => 0x279cb705ca01c017240d1ec0d6ec077209e7184e71dc6714017100d6a1a670dc2705636a1c000c01
  | 7, 3 => 0x1142858427755d86bdb575dd601dd575007005d3748071c45a6303b1c43b745d073c0173803735cc
  | 7, 4 => 0x79807795e41c5b31c5e3789e10d00778001005ae77c7b779dd09ddc035db769d8585b5748037640d
  | 7, 5 => 0x6c1f17c1ef6a1ee1c43c01ded278077b03b01c3c7adeb6d5ea761a8035e97a0031c00779c286e1ae
  | 7, 6 => 0xedc1709f87dc447d80d0edf576444761a6339a8779f46b40d1c0627a801169f316407035f2789f0
  | 7, 7 => 0x800540f001759d00edff7f8d801dfd01c037f1f4789fb0a02d585da00c0d7e9a96ac01698277e401
  | 7, 8 => 0x729f8805fb7f40316a027f6046b4401107180c7171a028043c1c4070343b7096126c0301c7b6d007
  | 7, 9 => 0x82a0976007755c601c5f11a086c2076ec5c8183b7b407815cf808077ec037dda87b85e1106f699e5
  | 7, 10 => 0xa00d18a107620f795a6838700edf76c1e10ee0d1c07b00c0d7b401719ff761c301e0c749d982c35
  | 7, 11 => 0x6e1ea6bc0779a160343b1c80d854353361484c450a1ef6e6126cc71035ea7561101de96dde475403
  | 7, 12 => 0x855c16e5c16d80d0ec28761f57ac0301c28295a60a213865f46ddd803618736177a9a87c1ae0ec03
  | 7, 13 => 0x885f4004710d22087c9e00c471b43400c03879f47e9ab80059860038743b71deb870286ea1b7e61a
  | 7, 14 => 0x9c718a4076fc3b6a4016d02d88e2800e27899d00edd0880988943b00daf01c03825d88922301e22
  | 7, 15 => 0x7f62e8783b8100700c4a8b5dd0d0286ee01894036dd631102877a2c8adb601c3b8a83b115db5844e
  | 7, 16 => 0x6a1a60a00303606719e46be127a83c130016be320d47175a2f6ee310ee300ee07585c61c0016da2f
  | 7, 17 => 0x172367547b0a1f4791bb09e357ddab6ec4001c017143b1d44e83c707161a8d20e8cdd815dd56c056
  | 7, 18 => 0xd1b40340100c718e1b50ede6165fc6bdae6bdfa00637764710044c00e087bc0101c03005b31100d
  | 7, 19 => 0xd454748070063c006180b49e819aa826011b5eb8eda70f0711380300daf6bc4401e198ea3911403
  | 7, 20 => 0x179bf1cc0390622902238fc27704036dc9e6ac7b8f837729cf7ddc26be026d8076f1ae8f62280c07
  | 7, 21 => 0x4276d04e035a8909e169a030ec4c0a1d87d228035b66ec03895ca01c0369a191149b115ea13873
  | 7, 22 => 0x7ea06641e4796127aa3d0063201c079164481c077d18c0340790c46139c600e137ddb6005db801d0
  | 7, 23 => 0x7aa486ee01111ed0ec346edae0a1ad91c7381e4674028761f36bdd58d5b86d49e6bc280340301c3f
  | 7, 24 => 0x714031c24c6ec721c5ae0061b01e4b189c51383c0edab01e4a6e1b91c43a8ddb0924626942782028
  | 7, 25 => 0x80003779b70a071034626bdc20364c00e0993807792297d229111b0935d800c011bc28035b70ec71
  | 7, 26 => 0x8063f1c5e200428709af00c016dc4e01c0301dc20ed8c0ee506d84411c4a0364f0d04a0fc3b8f5b0
  | 7, 27 => 0x6bde500dc40d03476c73956356bc710b5af116546a044841a61c62894dee0d6527625181e1a80007
  | 7, 28 => 0x340d01e1501dd91bdb98f40797161139c66bdfd96e1b96a592de585925395c9b1edad006009580d
  | 7, 29 => 0x7b4077fc0d97a5d6b9ff6bc3b91a3515835005af6d5be01c3b7b403795d30d6121503f1303b6d835
  | 7, 30 => 0x719af6bdd100daf7140d80c7100462115ad9804c004710edbb0047100e2e138716da350f25f0344e
  | 7, 31 => 0x6b8070ed6101c9e6c09e98a290edb76e5db865e9825d81c4037087101dd500561339c11383b11261
  | 7, 32 => 0x99e520a03c99807994031d40d8009b719b7361de74a640343b98c0d138730a1af261d50040d0a1ba
  | 7, 33 => 0x1c4016a007868440ec2800dc21c5ea01c5a7adad356151c040295cd6ba4a954071ec071161b1c561
  | 7, 34 => 0x343c0ec0300c0d6be381c1fc0344a0ee0001c3b0a1f46d8070a2346a1ca699db1100d821d13b001
  | 7, 35 => 0x1c4016de611ec563b0077440d004038d601152226bc036ede5035a51c6686d40182561769cc00c71
  | 7, 36 => 0x278456dc5a904072ea628a5d21bc5e5840d6ec286a1b984e696d44501db9761d8831af779ed5c9b9
  | 7, 37 => 0x9e477a9e4999f8309e57480d809ed034629b1c29ac710d071129be8d1b091c5403407704289a807
  | 7, 38 => 0x5843b0343c6a2309ba6d3b00192df47f5ea18a45795a526c0d0d45a8547186c0d8024b0045e8b1d0
  | 7, 39 => 0x7b40300c3b004340a1f71c4283b1f401c4c6a67101e7093dad01e090366f6dc3b81dc587c706ec0d
  | 7, 40 => 0x17c0716622005b6139b77fa735840100c01695c26edb79ca361383b93dcc8aa0127a0e0a22b1be29
  | 7, 41 => 0x585d60b43b0062474a7500c458d1e48c49b914449d04e01c01004626bc0d01c0d7edb809c3f8045a
  | 7, 42 => 0x6ec3b6a2788b1d591c717a9b001c461b4071c4458a5bb0f2590a0629ddaf69a768fc716b80158dc6
  | 7, 43 => 0xec010ec0d3b03b8c2358983574a4b0a0017d040112336b89b00e5c1c5b0138980ee5b01e1b9e615
  | 7, 44 => 0x585e4709af8ac011bc3b7aa4097dc27e9ea9f62e6be7c09c3b115b69ec0d09e6f6ec019e9c81c5eb
  | 7, 45 => 0x6d5af0ec288d1e473001999c97e27f801c601c2827a221c1f46a1a67d04798a730a27e6edc59c871
  | 7, 46 => 0xa06807a8ec794280a0037884401db0035ae0ee0175407718717aa760ee016d61b7d00300c3c76c03
  | 7, 47 => 0xa0dde6bc0301daf111c289a0c6d43f7347b1c5a97ae284085a6bc5a0edb027857a09c61c44e8f5d5
  | 7, 48 => 0x40d6bc3b0f2846dc3b27a000e9af0340d0ec727087b6f801831b61c1ae745eb7d00d09c07801d5
  | 7, 49 => 0x689726357d1b66ee88035c66be876b61b0ddb809db4a19e509c03a143c279eb7a9b001c441104e
  | 7, 50 => 0x7562a69473a2c3b7924003407a003c6b9d50b403854076bd611143471a1f7b5c28d03b0ea8a1b444
  | 7, 51 => 0x1c568e6090343b6edc201e8f7143a7e9c1a39c66d40d01c716ac0700de926c45114351b68da3201
  | 7, 52 => 0x87e001bdc2139b76be8293057006846c49e7407b0a1b700428825af01c447540da0e906d1c67ae4c
  | 7, 53 => 0x40d00dbd111b68d6078a8758fc71035c4a44077ac0709dc66e6346d9d2754036ddcc8a40d0a1d5
  | 7, 54 => 0x34440f134a50281380300e061661f1c43ba4db6005b9110716a2157ae918de928d40d6bc3b71a87
  | 7, 55 => 0xa568b0ec7113a470367f90071754071880d9e5af00e350b45a6d62a6b45aa01af98e401edfc0a1d8
  | 7, 56 => 0x8183b6be6a0a24b6dc27749bb77a4b035646bde900c0d708711c43f6400791c446d49e00dbb6b964
  | 7, 57 => 0x93c280f0440340d00db0111af0a1af1140d33a56115e2035afa0a4c70a350e8288d2396bc0d819b7
  | 7, 58 => 0x58daf03610035ed796066bc01800448d6156bc4a6dc0d6a034a440d994379d8078540d958ce801e5
  | 7, 59 => 0x1587174807584596bc0d01da96edbba568b719bb9fe961c24001dc26d5ed6dc4e6c1ad1c6003b00d
  | 7, 60 => 0x1c6038fdb713a020edc658471715e5788986e6390edb000e0613a876bde474801756137b5641c612
  | 7, 61 => 0x1c0071c6466a4ec7b22313a0d01cec9a8448546f1889b959d5861ed1c5c60040701deb6a4036ddbb
  | 7, 62 => 0x6ee4c110076ec7100e291c9c61104e115a96e6726de2f00c7b884716a4719bc27a5e00759b601c07
  | 7, 63 => 0x9fc9b6bddc00db001c277ae9201c0d585e50b40d9fc357fc011149e1c9d20044795a751640d755b6
  | 7, 64 => 0xee340ec280a240005bb881c66de2a01db715c03a69e215e097923d111af6a61f88699a629701c47
  | 7, 65 => 0x1389b13a349fc271280d6c1af036356be3885407919e46e4078d5e26c0716a47b75656139af00dbb
  | 7, 66 => 0x11635a71af09daf6d9c28f6890a2218569b70828111ad119bb6e5b70a0016bc3b6c0077982700db6
  | 7, 67 => 0x585b01ee35036800e9af6bc476a1e4699b973202a75c6789a8035bb01db500e0d0a03f641bb9009b
  | 7, 68 => 0x7e044a26006c04ea100d70801708287adb4755b726d8c835b56d40d0a25b7ac9e6ae38709bb01dd5
  | 7, 69 => 0x6989e7ade56ec3b6a04e6bde46be6f1c5a8699e500445111af8d47113807801c67e4fa112008fdb6
  | 7, 70 => 0x6dc271c40d01e4b9d4596be136a5b527a478e0376bdbb6ee000a1ed8d5af6d4376bdaf9c80d7b5a8
  | 7, 71 => 0x6ddaf709c68d03c801b71124f8fdf86dde903639802097098c
  | 8, 0 => 0x40701eaa586a8a9ea96bc0701ea81c6a7a9aa5a92a3a8007a8aa1a7c710a2a0a7e9e01c0103471
  | 8, 1 => 0xa8e9eaa2a901eafa82a4189afac29fa86af6faae006a901ea2aa44eab6ad1c6aaa8eaca8c71036ab
  | 8, 2 => 0xab6a9aa8070ec0101c011c6ae18aa0a8aa501ea0a947101d61aad61a7c07a9c07a8c0d1c6b101e9e
  | 8, 3 => 0xaa444006a30060d0047101c0180c44aaaaa0a2b1ac028aae0380aad586a76e1ffa9dfd01c07a86ae
  | 8, 4 => 0xaa6a4110030a2a2aa6ac1c6ada8ead1c6b0ac6a3aa1beac071a7ea1abaada9407005d60047101ea5
  | 8, 5 => 0xa9c031384400c0daa40780aa1abaa0ac00da8c07a94011c69fa82aba96a41c47101c6277aa501c07
  | 8, 6 => 0xaa2a7a8aa378aa5ab4711c471aaea075801a969faac03a940101c03aaa9ea9ab001eb06beadac407
  | 8, 7 => 0xab807a9c3babea0006ad01c71a929f1c6abab401a8aa90eeac01ea3189afa7dfd01ea901ea80a04e
  | 8, 8 => 0xa7c7101eb0ac69eaa561a8aa90069ea86aea8aa9aa6a3ab6a2a96ad0a2aca8ea3acaaba9eaba85ff
  | 8, 9 => 0x6e2afa8c4e006b001eb2a7ea2aa5af036ad0eea501e9ea9ea31c43b01c7180e0301ea001c2801c71
  | 8, 10 => 0xabc07aa40da8eadac2a501eac006ae01eab01c07110440ec07a8ea5aa6a3abeb0006b1a8aa9aa071
  | 8, 11 => 0xaa801abc71ac0071c6b0006a61c6a50ec711c6a577801a81af836a01c44eaaea56e2afa7a0380801
  | 8, 12 => 0x189afab871aa04ea8aa901ea8a9428a8eb101c28a9428abde2a95fda89fda8aa9aac071c6a3aa1e2
  | 8, 13 => 0xa96af01eb21c401aa2af01c0100561a89e2aa6a2aa071a8c2801c280ec71ac6ab6bc3ba78710a04e
  | 8, 14 => 0xabaa5aa2a5006a8ac471a9ea3836afaa428a86ae00c44a7c07a96a2aa60380803036a8a8eaf1c6a5
  | 8, 15 => 0x1c407abc28ac6a3035afaa07113844ab828a96a3ac6a8006aa0a2b10a2af11007ab84e01eae112b1
  | 8, 16 => 0xa7aa91c6a9a8ea8a8ea0a95af0a1e201c07a7ab113aa01c6a9abeae
  | 9, 0 => 0x1c4280a0280a0280a0281c4280a0711c4280a028
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 43 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 43 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_560 : ∀ i, 560 ≤ i → i < 565 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 560 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 565 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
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
private theorem z7_992 : ∀ i, 992 ≤ i → i < 993 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 992 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 993 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 279 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 279 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (15734108154695449138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129563__k11_aux

theorem PEqualNP.Outside.V_meta_129563__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15734108154695449138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15734108154695449138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129563__k11_aux.upper, PEqualNP.Outside.V_meta_129563__k11_aux.lower⟩
