import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102176__k11_aux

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

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffff8800a0000000c000000000000000ffff8800a0000000c000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_127
def pairsG : List (Nat × Nat) := [(29, 93), (30, 62), (31, 63), (31, 95), (43, 107), (46, 62), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (75, 107), (77, 93), (79, 95), (79, 111), (80, 112), (81, 113), (82, 114), (83, 115), (84, 116), (85, 93), (85, 117), (86, 118), (87, 95), (87, 119), (88, 120), (89, 93), (89, 121), (90, 122), (91, 95), (91, 123), (92, 93), (92, 124), (94, 95), (94, 126), (96, 112), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 117), (102, 118), (103, 111), (103, 119), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122), (108, 124), (109, 111), (109, 125), (110, 111), (110, 126)]
def r1sG : List Nat := [29, 30, 31, 31, 43, 46, 47, 47, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 75, 77, 79, 79, 80, 81, 82, 83, 84, 85, 85, 86, 87, 87, 88, 89, 89, 90, 91, 91, 92, 92, 94, 94, 96, 97, 98, 99, 99, 100, 101, 102, 103, 103, 104, 105, 105, 106, 106, 108, 109, 109, 110, 110]
def r2sG : List Nat := [93, 62, 63, 95, 107, 62, 63, 111, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 107, 93, 95, 111, 112, 113, 114, 115, 116, 93, 117, 118, 95, 119, 120, 93, 121, 122, 95, 123, 93, 124, 95, 126, 112, 113, 114, 107, 115, 116, 117, 118, 111, 119, 120, 107, 121, 107, 122, 124, 111, 125, 111, 126]
def mpG : Nat := 0xffffffffffffffffff
def pool6G : List Nat := [65005862875198, 67273908510014, 103695247962205, 120049658392683, 59778820567358, 100189696061533, 101413294129008, 60676738348094, 121415460011627, 103745931918941, 121287131099243, 67325448117566, 103746787556957, 67325146127678, 121416013659755, 65005863787838, 95791582507357, 113486716419696, 113590465818731, 120187097346155, 65074582351934, 100395854491741, 103729607687773, 121390243855979, 67308268248382, 95894261022320, 59847809397054, 120238941887856, 113452487962731, 99205678849392, 120290178580075, 100430217166429, 121149725700203, 65108943002942, 95998549127261, 103488972091485, 67205088374846]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 33
  | 6 => 397
  | 7 => 852
  | 8 => 378
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd04d06458a8d6b9283b6c2a46a9f7a9460fa6a905ebe237b5de23e904e3d94fe496aa30c493eff724743608841d925394100a6fd3c13cb603a9e20c035df6f17334f3ed72d8be3b12ae9a7cc262b55df22617c201929841c15cc692f14e596510eb092ec0cdf11560aed83960966cb460725dcc4056ba814049c5c92047654f40294083c
  | 6, 0 => 0x85083590835b1c90808b1a807d19ffd07bde13b077d5e330752ae670750ceff071aca5f07111b9306e46e1a067e2832066520dc0641cbc4064141de062a8c40061ee6bc05f1265305e860f205e6434705e582a60588642f05730ba204fce4fb04ee6d6704dc939904d3032204815d57047c4d100453b61d04426fbe042afcf20419fa1104164b0103eb20ac0390d0ff035fcde10351832403500332033fbd940303d34c02eb227402b4a35402941f4d024d93530235835e02132b2d020811230207ef2c01f2ba4a01ecd2db01e7c6d701e5ae7c01e21a6a01b1e65201735e1801294fc50123acfa0120ba6900f0705d00edbce500bef6510086150e003fdc58
  | 6, 1 => 0x1119b18410e595f010e577ac10dc757710c158f01063eb9210459ded10319c8a100e5818100579870fcc42d30fc615a70f4255c90f16fb550f01ab7d0ec867210e56b54d0e492eef0e3b57f50e228d240dfdc9e40df0d01e0dc21a730db140450d7a0ace0d6bdf5e0d49b33a0d4570360d40be1b0d4048830d00aa460cf95e9b0c70d6520c6948570c148faa0bafa45a0ba877a50b7e65010b6e3f9e0b57b83e0b39fd0f0b2cbf290b1fe2b00b116a450ae0a36a0aca6ca00aa923c40aa64aaa0a9dcb530a2f024c0a2d13900a1f0ea909fb626609dd5c2c09d210e409c7979d09b6c20209a901a9093d9a56093469370906655208e9fcee08d0c58a0863b3ff
  | 6, 2 => 0x1d1b50391d1aefd01d03ee5e1cf9c8bd1c560b341c1ed71c1bc314411b94df161b699fb01b5d86931b3e3aa61acf27281ac877751a4f16f01a2adf8919f772eb19dc344219918058196156481929c9fc18d70c1d18925888188d1be71852e55717fa028a17f6bf5a17f366f417a6e83e1765de25175326cb172f504a16f48f3c16e35b6c16b139bd16acae38168b0583165979031654c8f21616782e160aab80153271cb1503b36a14f3f42814e65df8149dbdfb1486977c146de57c140494ed13ee828513d034a8139e9e6c13863b64136587f31348e38e133958aa12b3e27b12a31723125e925711fe130611fb253c11cc76e7118e7edc1182fb25112b4181
  | 6, 3 => 0x2cdc68482cbbca5a2c0753bf2be2e7a72bbbdd222b50a4bf2b3792ec2ae3a6f12a04801329a04cfe28f5b1f228f2400228ef72ff28d42da228c897682883519d28351231280315b1277a4f472769e05e276139882755386f266e6508266796a2264ea145264655242640630b2640582125fdbdde25ef70b325522eea2524581a24f74fc124f4e31b2492db0523dca28723c6f6a12388e11423013fdf22c79ef82276d3a422740e19226559912255a28622001834217804da213c20d721288bc021240a07210104b720ee3355207120d21fd500f11fcb8df51f2e06811f05c2681ee639e01ea0af631df9138f1deb2bdb1db701da1db437791d7b666a1d25c9bc
  | 6, 4 => 0x4a5a6e0a4a219f00487fd2fd478316f74724945d46f2ac164624709c456dd95a4516ff3d44d79c8d44c1aaaa43968a6b4320af3f4311a399429215a041c117103db911283c2562563bfe04363bf33cf83be3f5f63a7f170239d3a6b039cc400b397025b6380da3c337b555da37987c5e378053da37161a5c3701c371368cab0d368c5a8d366a9f0c35e19de9358bcbd434f46af73486a13a346250103438cffa342c55b9334a799e32b83d0132b5acb2324eed48319ed997318a3d2930ba5a9130b5568d307309c3303c45942f0114162ef9eb742e9dd0cb2e8a85c52e8638c72e8298612e7cbbf12e1b38512db6e6062db2f07e2d6cf4da2d5d3ef72d23ed9e
  | 6, 5 => 0x95932e6091fc2bdc91236743907e80cf8ec1e8e08c98cfbe8bef3b978b72df2389b9a84586cc72ee85da132c84ef160b80c817527f771df27f54d1e87a57d5bc7809c70e7027dbb96f04712a6aece4e86a82a47d6a14e89b69cf29c967626a336756decf63984df362f87f2860f5a0e7608a24d7605dd7ca5fced0e35fc49b835f6c19bc5cb08e775c7a160f5c6dce415c00def55be8072e5bd672d05a7f16b6595609c8594311d458150d4357a18a4856d43a3656140c0c55f1f0d755217fe754d3bbeb5459c54652ae7b5850f764f3508c01605083ac37500f70394febebbc4f80e5724f4bbe074e5d17a64e2c07c74b9675304b6ee3a34b06844d4a722e71
  | 6, 6 => 0xf6ab67cada4cc548ca2017aebb75e7d5ba2c5bceb53d67bbb1454f7faeb2476ea038174b9f303d6d992c03d49785147596030ac8
  | 7, 0 => 0x45ad592042d1db20419fa110409a9b203d1490503b6601303ab2eb5039d8bc8039d893d039ca40c038ed979038c13ee037b8987033fbd94032fbc34032be635032b7c5c0307533202f6ee5302e3c52702e1221302df34f902dd727602d6b59702cd2a1102c3a51a02c36ffb02af43b602941f4d0285c8da02802b10027a56cc02608f5602451e7e0239e55f023088800217769f0210f54d01e7c6d701db182601d9bbc601c8edaf01c4277f01c1d4af01c0a2e7019b0ddb0195f83c014f1671014b17eb0149ad360145ee08010903cc00e3454100ddacaa00dc2c9a00ca600300bd3370008cadbf006f4674006590fa003debbf002bd691002734cd0013caee
  | 7, 1 => 0x8426d4b0819a56c080ed28007fb2ad107c812d807c4f17b07b3f6a5079c6dbe07986884079798d607778738076ca8b507689f95072f7f9a072b8fbc07059d9706f1647006eb5efe06e6a5af06e6829306d3d5a706d3cd0b06cb4f9006b1ff09069a9c1e06931115068646f90679547206702c4b065e0f1506477c68064302cb0635cb100630f1ee062a64c90625404d060a6a3f0605157705f7ccac05f3d59705c9aa8f05bbb0bd05adbcb6059368410587632c057d9fd9056a15c80562d82e05417767053fd13905382aab0534e27e052a474c052519cc0508f76c04f27c6e04efe59204d04f7504c9cdcd04c274a204b758f4049854cd048b09aa045d2b9c
  | 7, 2 => 0xcd582ae0ca67d530c88f8110c51f0e90c18ba750bfe21200bf902b20bda75390bd97f010baad0170b9faaee0b840eb90b802fe30b65848b0b5dff560b5aefaf0b57b83e0b39e2650b37ca880b20270b0ac65b250aacf1fd0aa809520a91bd830a8dbed60a8559900a6f5a300a6e173a0a52c2c80a4627ff0a448bfe0a43b18d0a3ba75e0a35e04f0a27a3d70a15f3e70a0e18860a04f85209fcc31209d4292b09c3bd8709a901a909a3f18a0998f671098f4acd098bc15f09892a5e097a66210979dcf50975d7d2093c1ffd09380fd4091783d6090bc32608ff05a508f32e1e08c240fe08b8619108b4d95c08a9fb4608a54ed6089a90f10894db8b0891d3ec
  | 7, 3 => 0x13093ac91302902812d65d86129de70a127fa476126cc616124acf14123acfc01232c1a11224450012101224120d0f3e11f06ad911bef23911a581a21192bda411523d8b113ef7131137c77611191dab10f75cf310d0e74110c173ec10856c471050cf87101b4fa71019c3b40fec53740fe508500fd0eae90fd04d310fc78a690fba4e5f0fa5401f0f6354fd0f544ec70f3ec5f50f3ad1d20f2360c70f160fd70ea52b100e9ae28d0e977a600e6fa2b50e6595c50e41ea2f0e3a65150e150fb00dfd8ba00df4ac6c0ddfc2d80db22c3a0d9699ce0d69f8b30d4d055b0d4560cf0d37c6c30d1cb5990d0c48db0cff68d80ced781e0ce706bd0cdaac260cd661dd
  | 7, 4 => 0x195bc1fb193520121931313f192332671919e21619011df918fa936918c41f8318780cfb1815c0da181305c317c4581e17b4472e179f56e0178e88c91776e90c1775f57017732fe5175808f0174963751727759e171fe5ec16fee69616f48f3c16e0664516ac241d1677a176166030cc165ad6cc1656649f165248d91634d816161db57d161d9c8c1610978315e7beba15e1007b15ce4e6915c963171581e15915670eae1566e6f2152e337514e2356714c0bcb214c0460a14be8abf14a27132148b7a5c146ac20b1424bc5813ffcb9c13fb9da313db80c413cca60e13c0d0781399e5af137d159a135c295e13525e14134bd7691338119413271eb9130cb9c8
  | 7, 5 => 0x1f13ed181efb0e661ed15e401ec9a6f71ec773911ec6fe841ec642f01ec5cdd51ebb6f221eaa42ab1e99ebb21e78be8a1e6fda161e164d8a1dff30a61df8bd821dd37b561d6f7c091d3f5cff1d3c2d0e1d2d173c1cf51ab41cadccc41c9097a41c8e841f1c8d0fad1c8014c21c71e4881c545b141c39af881c1b4f211bf5e1041bea47711be8b7041bd7173a1bd616b41bb5f8361baa94c31b81a0291b6db82a1b57aeb41b56186d1b1d0b451b1c2f171af3f4e61acd78dd1abfa9ea1abab8251aa030a61a8ed1bd1a8af6b41a66aec01a65eb411a64ce491a609bfb1a48c7521a4307a91a3925dd19f6988819edad7f19c58f47196005fc195f3bea195e111b
  | 7, 6 => 0x263fbf252616ccf425fbf88525c8bcd825ba81a225b8ea7e25615580254d36b02543d5b825293389251ff9a024f12ada24e08d7224b64aa324b2ba81248b05f6241b42532413e44d24115f1d23daaaca23d66c0123bd7fd623a2aace2351a01d23345c09231151c22303c0fb22ee679722cbbd572290d028228d49a222853e74227eed502271615e225356d522485010224692d02238671a2192358f2182218f21811b9d2180fbc12133f628212098c8210621ad20e5525020d44a1520b904b820a5f121209df35c2086e9f0205b4efb202c095d2022f7f52014f6c6200d1e75200418631ff036351fd811c61fd4b6831fb5873e1fa8382e1f60509a1f53d4e0
  | 7, 7 => 0x2d8fa4172d82a3da2d7306ce2d3c4e342cc663a72cbbca5a2c6d3d172c5edd722c5170532c4f33532c0bc31d2be83dee2bc41b672bb7946e2ba14e5f2b57f9062b4fb9e82b4a4e572b00915b2a71b0ff2a5c92ff2a5397032a529f2e2a4e6ff529e3487529cea10f29a144a829689b07293cc1c12931c02929019fa528fb3b4428ef72ff28d8faf328c82b4228ab0abf28a985ec28a03c07289b556e28727a44285d8861284b8a6b28370b722822d25f27dc8a7c27b71d742795f4ba278b7ca527848d532769e05e2757fe6827531fb9273ffb7f2738bc492712759926cf67d32699e7922689abb7267a268c267858ab266ee026266796a226668a4326566d84
  | 7, 8 => 0x364a8554362058003602158435fff72035eabe003582d5673580e82b35001e8d34fde58b34c1eb7a34c0a98034b1ebf2347febe2347c9b2f347ab70e3466b384340361eb33d34bc133af252d335a973e3352c3963347d5dc330fd5ca32f7a62632efd1de32ccb9a2328181fc327e91ab327dfa05326d8559325632be3254bfcc321b92e73202a67731fa49f931e4291431b1172131a30c973181ca6130ff640830fe9cc530f8a76830ea050630cc821c30c187483096061d307cf70f306c644e306723462fd35c222fa98a592f8cd8d72f86f8c52f3605002e9e7fe92e51cea52e4893422e450da42e30869a2e1b1a982e17c79a2dff58162db8c1c32da87be6
  | 7, 9 => 0x43f68e9f43a7e3b54391f8bf4361a93f434e2aa442e5da0542652395425f5adc424d1e514234e402421dfd19421ddd714211d0224128b8584119932240ebd22040c821be406ff8b6406732c940438986402ec0493ff6b5433fcdf0de3f66c3a93f4e59103f2e5e1d3eb9fe2e3e4151ca3e02b9c43df1af803daeaf7e3dab0aa53da1925e3d459d153d2edc593d0d0d823c9cdd8f3c763adf3c58ab683bf33cf83bf15eaf3bdd40a63ba5cbe53ba3065a3b4f2ebc3af7f12a39c3ebeb39b5888339900e23397f8a9a3976a0a9393eacb73927368d389862be3892a31838334b8d380da3c3379404a1373cf8c836c2c61036ae23583698b3b8368252be367e9fd2
  | 7, 10 => 0x5497707f5428944e5422d80d53fe5022533f520a52b0354c52286dc1516870d5510ba27b504b4d284f9572af4f52bb704f30de944e350ad14e04f6154df242224deb8f024dcababa4d599d444cd089404ca055284c9ddf6c4c940c4e4c83a5fa4c30b8a94c0f6bd24b96cca04b8fa11e4b26f3ae4a9105ab4a4638e34a43093d4a1c659249d394c249b1e5524991c11b4982a83a49767a6a492d725748eba98648471d1647d8c0a347bfe51347a1cc1a478b049c47518ffe46f7d7e646f2ac1646dcc42c46d6bdf946a5bd27466083eb46516fa5463433174624709c45ea1040459366d14574402345553f88452b12f544a83e89447f0811446036eb4412fe86
  | 7, 11 => 0x6b12ba756a5d6d8d6a1c89146a061bbb6998238368fdd11e68e44eaa68c9207468b495f267d199da6782860065a071736401096263e0daa3637b8abd62fa3f296236c44d62369c91620cfb8261d13c446107235260ad96c66039df8860171ebd600c5bfc5fd6473d5fc49b835f9e2a595ec6fa7f5ea479365e88d4515e542e935dfc1d035d2039a05cbea7345c911fb65c7a160f5c19f3645c00def55bc0aead5b5bdba75b0e71645b03cc9f5ab49b4a5aa9b1995a85d80d5a6ac51a5a659f515a55f5c859c7dc1a59b96e7759b2f5d3597b1e445973576b58b34ed4586e969a58150d43571ac8f056832d61566f9962560b054655e79f9b5596417f555b6abc
  | 7, 12 => 0xa20951b7a12ecd699dede79d9d53e71c9a5d01ff993a6305941ae84e919a97cf916286cc90f27a0090f0952e8df3f5888d2739828bd8affb89c1a69787a8c8a686ef078086cc72ee86a6bff6868e90528687d549847892e483bdb7d7831c7f9982af60f1828dfe7f800163fe7f771df27d2177ed7bfd909a7b87862a7b7562417b6994847ab94d377a74076c79a807f8799058d5790c87ae786cfde47868339678273e6277d0a064776d562d775bb92976d780d676547652758df98c75517b82744b2fc6743fb5d572a0694971c97196718f541670d40c7e6fc74e8e6fb0790f6e6463096df22b9e6dd475796d65427a6cf2899a6c67603c6c30ddd46b47c245
  | 7, 13 => 0xf6ab67caf2366f09e19bcdc4db57c61ada4cc548d275bea4cd679067ca2017aec9b8d592c01cf1c7be28080dbc2492bebb144307ba2c5bceb874fc83b777c4cfb28623cfab3fa912a9d8b1f0a71f7285
  | 8, 0 => 0xa2c15650a1fa6d609d68ccf09c00ece09bf261d09b19a350959750709362f25090539cd08f35af2089092cb085d45d50833f08108132e7707db97c807c4f17b078c230207778738074f616d072f7f9a06f8520306eb5efe069910f8068a0226066678db0630f1ee060e483705dedabf0542e9eb053879fc05133d1404d9263804c06354048b09aa04782a160455b2390449746d03b7b653039fa6b50373a729033fbd940335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c0225911702211b0c0207384501dbcf080177affb012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461002734cd000825aa
  | 8, 1 => 0x13d5d67113b9b2991383d22813753dcd13741cbf13525e141344524f133beb4813172ba712d340b412afea60127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d1134d98b1133706110fb98ac10cf47f7100ddd37100673930fd78a7a0fccaf800fc3b1df0f6354fd0f597a970f5790440f3fa5900f3ad1d20f2555520f0eb80d0ebf39420ebc67fb0e5a47ce0e0eabe20e0815b50dd52f760dadfa5a0d1f0d050cf90b1c0ca67d530c96cc030c8c6ab90c7be21b0c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830b0609310abeb7b10ab35a530aa809520a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a332f51
  | 8, 2 => 0x28c7ba9327b71d742795f4ba2788a41f26e82b01264ef7d726404a90263c19f42617efd525b8ea7e252c39f925050bbd24bbdf5924582c842406283b23d66c0123c8f7f122cbe4a52276c645211ed87820e76f1520d44a15207f55312073dbac20413c611f7a0c981f598dcd1f521a9e1f233dd11f1de2f31ec5cdd51d6cc1251d29cf891d12c60c1cf51ab41cca14431c4f9d401c4397801c429a3b1b5837d81afe2ed51aea0a4d1acd78dd1ac0a6871a8a871e1a69146e1a64ce491a0a904719d9378519cec221194af0fa19056fde18f6971718d249fc17e236e6179e9253168f19c115d5932115c9f8f4158378621566e6f2143b447a13fb9da313e03d40
  | 8, 3 => 0x40c7e707404bf199402ec0493fb6052e3f6bf1183f236fb03f2081f13e70b6583de0fba83d4653de3d421e443cd658e83c9cdd8f3c82caf53c1a0eb13bef7fd43b7a38d33ad1ad2e39b588833958a0f338e1339038334b8d37db8c5937599ab236b8da2f35d682b2357b3705351f28e733af252d330fd5ca32f7a6263281b02f321af59831cd2cc231b11721316d48f43157935130f8a76830ef0df930672346304d10ac2f407caf2e4d59812e1d54c32dbc729b2d9c2f0a2d8fa4172c6412602c54b4db2b745f432b6edaf12b61d0852adb030f2a92cbe42a23fcd82a03bd0c29d9da5e299e18fb298a64c9294880552946da27292cd5a028e43b1e28d33cda
  | 8, 4 => 0x610435b35ffebdc45f0070025ed814615e10b92b5dfdfb1f5cd9d4965ccd19515c4f4d0e5c19f3645b03cc9f5ad971495abc8ed05a85d80d5a659f5159d44cdb598a107858d9d41758afec95586cdc5d56f6dacc56cab36255802c5955229a3554faa4b65497707f547a381d53064a7252f4ce4052d9dbb3526dcb4f4fd860234ef8d9b44ea4dd984d8b8bdc4d1f0d0a4c976bcf4c197ce34b8bd0864a3e12424a1c65924982a83a493fdda9490f85aa48ecdfec48812873485d335648262bfc47fa03ff479eb2bf4729fcca46f7d7e6467d24f3462e36a145c4a49d45189047446905d643a7e3b542a966054273a13c426ce2424210a9cf41a5e610416b83fa
  | 8, 5 => 0xd5785759d2ef6187c4c3a943be28080db777c4cfaec60e88aa8f5eba9fe86e8d9b272991980b978692e93b1e92e0a5cc92b76c1d9222e770904481bd8f76f72b8bd8affb88da37c68379858d802bb5fe800163fe7f07cb617e22d36f7cd1c3137b6994847a74076c7a72d595799058d5790c87ae781b5a2d775fe21d7703944876808453748f851c744b2fc674202eff73effae7728c92bf701cc08b6e9f6f316e6463096dbc6b376c9dac1a6bc50eb069a020e969982383696c7d4d686b79bd66a00faf6684927765a9e55465a07173658d4dec6589e6d063e0daa363c0dad362e4a824615fcb71
  | 9, 0 => 0xb777c4cf9222e770904481bd63e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc3f2081f13d421e442a92cbe41acd78dd19d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc000000cc000000aa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffaaaaaaaa00000000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000f0f00000f0f00000f0f00000ffff0000aa000000ffff0000aa000000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa0000000000aa00aa0000000000ffff0000f0000000f0000000f0000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xff00ff00ff000000ff00ff00ff000000ffffaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff0000ffff0000cccccccc00000000cccccccc00000000ffffffff000000000000000000000000aa00aa00aa00aa000000000000000000f000f000f000f000f000f000f000f000cccccc00cccccc00cccc0000cccc0000
  | 0, 3 => 0xcc00cc00cc000000cc00cc00cc000000f0000000f0000000f0000000f0000000ff00ff00f000f000f000f00000000000ffffaaaa000000000000000000000000ffff0000aaaa00000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff000000000000000000ff00cc00ff00cc00cc00cc00cc00cc00
  | 0, 4 => 0xffffcc00ffffcc000000000000000000ffffffff00000000ff00000000000000c000c000f000f000c000c000f000f00088008800aa00aa0088008800aa00aa0000000000ffffffff00000000ffffffffffff0000ffff0000cc000000cc000000cccccccccccccccc0000000000000000f000f000f0000000f000f000f0000000
  | 0, 5 => 0xaa00aa00a000a000a000a000a000a000ff00aa00aa00aa00ff00aa00aa00aa00f0f00000f0f00000f0f00000f0f00000ffffffff00000000ffff000000000000a000a000a000a000f000f000f000f0008800880088008800cc00cc00cc00cc00aa00aa00aa000000aa00aa00aa000000cc000000cc000000cc000000cc000000
  | 0, 6 => 0x88008800880088008800880088008800ff00cc00ff000000cc00cc0000000000cccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000ffffcccc00000000cccccccc00000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000cc00cc00c000c000c000c000c000c000
  | 0, 7 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000cc00cc00cc00cc00cc00cc0000000000ffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff00000000003333333333333333333333333333333300000000ffffffffffffffffffffffffffff0000000000000000000000000000e000e000e000e000e000e000e000e000
  | 0, 8 => 0xff00ff00ff00ff00ff00ff0000000000ffffffffffff00000000000000000000ffff0000ffff0000cccc00000000000055ff55ff55ff55ff55ff55ff55ff55ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffffaa88aa88aa88aa880000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 9 => 0xffff0000ffff0000ffaa0000ffaa0000ffffffffffffffffffffffff0000000055555555555555555555555555555555ffffffffff00ff000000000000000000ee00aa00ee00aa00ee00aa00ee00aa0088888888888888888888888888888888ffff0000ffff0000ff000000ff000000cccccc00cccccc00cccccc00cccccc00
  | 0, 10 => 0xf000ff00f000ff00f000ff00f000ff00c0c0ccccc0c0ccccc0c0ccccc0c0cccc0000000000000000ffffffffffffffffaa00aa00aa00aa00fa00fa00fa00fa00f000ff00f000ff00f000f000f000f000ff00ff00ff00ff00ff000000ff000000ee00ee00ee00ee00ee00ee00ee00ee00ff00ff00aa000000ff00ff00aa000000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000c800c800c800c800c800c800c800c800a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccccccccccccc00cc00cc00cc00cc33cc33cc33cc33cc33cc33cc33cc33ffffffff00000000f0f0000000000000f0f00000f0f000000000000000000000f000a000f000a000f000a000f000a000
  | 0, 12 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0aa00aa00aa00aa00ff00ff00ff00ff00ffff0000aaaa0000ffff0000aaaa0000cc00cc0000000000cc00cc0000000000cccccccccccccccccccccccc00000000
  | 0, 13 => 0xaa00aa00aa00aa00ee00ee00ee00ee00ffff0000ff000000ff000000ff000000ffffff00ffffff000000000000000000ffff0000ffff0000f0000000f0000000f0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaaaa00aa00aaaaaaaaaa00aa00f000f0f0f000f0f0f000f0f0f000f0f0aa008800aa008800aa008800aa008800
  | 0, 14 => 0xf000f000a000a000f000f000a000a000cc00cc0088008800cc00cc0088008800ffffcc0000000000ffffcc0000000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f08888888888888888ccccccccccccccccffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0f0f0f0f00000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 15 => 0xffffffff00000000cccccccc00000000aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaa0000aaaaaaaa000000000fff00000fff00000fff00000fff0000fc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c033333333cccccccc33333333ccccccccccc0cc00ccc0cc00ccc0cc00ccc0cc00
  | 1, 0 => 0xffffffff0000ffffffffffffa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000cccccc0000000000cccccc0000000000ffffcc00ffffcc00ffffcc00ffffcc00fa00fa00f000f000f000f000f000f0000fff0fff0fff0fff0fff0fff0fff0fff
  | 1, 1 => 0xf000f000f0f0f0f0f000f000f0f0f0f0ffffffffffffffffffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88000000ffffffffff000000ffffffffffffffff00ffff00000000000000000000cccccccccccc0000cccccccccccc0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0
  | 1, 2 => 0xaaaaaaaaaa00aa00aaaaaaaa00000000a800a800a800a800a800a800a800a800fffffffff0f0f0f00000000000000000aa88aa88aa00aa00aa88aa88aa00aa00ff00ff00f0000000f0000000f00000000f0f0f0f0f0f0f0f0fff0fff0fff0fffffff0000ffff0000c0c00000c0c00000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 1, 3 => 0xcccccccc00000000cccc000000000000aa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000ee00ee00aa00aa00ee00ee00aa00aa00888888880000000088888888000000000fff00ff0fff00ff0fff00ff0fff00ff
  | 1, 4 => 0xffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888fffffffff0f0f0f0f0f0f0f00000000033ff33ff33ff33ff33ff33ff33ff33ffa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000ff00ff00ff00ffffffffffffffffffffffaaaaffffaaaa0000000000000000
  | 1, 5 => 0xff00cc00ff00cc00ff00cc00ff00cc00aa888888aa888888aa888888aa888888cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f0f0f0f0c0c0c0c000000000aa00aa00aa00aa00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffaa00aa00ffffffffaa00aa00aaaaaaaa00000000aaaaaaaa00000000
  | 1, 6 => 0xaaaaaaaaa000a000aaaaaaaaa000a000aaaaaaaaaa00aa00000000000000000033773377337733773377337733773377f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c005ff05ff05ff05ff05ff05ff05ff05ffaaaaaa00aaaaaa00aaaaaa00aaaaaa000ff00ff00ff00ff00ff00ff00ff00ff0ffffcccc00000000ffffcccc00000000
  | 1, 7 => 0xc000c000c000c000c000c000c000c000cc00880088008800cc00880088008800fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff0000ff00ffff00ff0000ff00ffcc00cc00ff00ff00cc00cc00ff00ff00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ff00ff0000000000fffffffff000f000f000f000f000f000
  | 1, 8 => 0xcccc8888cccc8888cccc8888cccc8888aaaa0000aaaa0000aaaa0000aaaa0000f800f800f800f800f800f800f800f800ffff0000f0f00000ffff000000000000ff00ff00ff00ff00cc00cc00cc00cc00fcccfcccfcccfcccfcccfcccfcccfcccffffffffccccccccffffffffccccccccc8c8c8c800000000c8c8c8c800000000
  | 1, 9 => 0xaa000000aa000000aa000000aa000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0a000a000a000a000a000a000a000a000c000cc00c000cc00c000cc00c000cc000000ffff0f0fffff0f0fffff0f0ffffffffffffff0f00000f0f00000f0f00000ffff0000aaaa0000ffff00000000000055ff55ff55ff55ffffffffffffffffff
  | 1, 10 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaacccc8800cccc8800cccc8800cccc8800c888c888c888c888c888c888c888c888ccc0ccc0ccc0ccc0cc00cc00cc00cc00f080f080f080f080f080f080f080f080ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0fa00aa00fa00aa00fa00aa00fa00aa00ffffaa0000000000ffffaa0000000000
  | 1, 11 => 0xffffffff0f0f0f0fffffffffcccccc00cccccc00cc00cc00cc00cc00ff00ff00f000f000f000f000f000f000cccccc00cc00cc00cccccc00cc00cc005555555555555555fffffffffffffffff0f0a0a0f0f0a0a0f0f00000f0f000003333ffff3333ffff3333ffff3333ffffffff0000ffff0000aaaa0000aaaa0000
  | 1, 12 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ff00cc00ff000000ff00cc00ff000000cc00cc00ffffffffcc00cc00ffffffff33003300330033003300330033003300f000f000f000f000f000f00000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e077777777777777777777777777777777aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 13 => 0xff55ff55ff55ff00ff55ff55ff55ffff00ff00aa00aa00ff00ff00aa00aa00fffff000fffff000fffff000fffff000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0ccccccccccccccccc0c0c0c0c0c0c0c03333cccc3333cccc3333cccc3333cccccccccccc00000000c0c0c0c000000000ffffffffffff0000ffffffffffff0000
  | 1, 14 => 0xf000f00000000000f000f00000000000aaa0aaa0aa00aa00aaa0aaa0aa00aa00ffffffffaaaaaaaaffffffffaaaaaaaaffffccccffffccccccccccccccccccccaa22aa22aa22aa22aa22aa22aa22aa22cccc8888cccc8888cccc0000cccc0000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c088888888888888880000000000000000
  | 1, 15 => 0xaa00aa00aa00aa00ff00aa00ff00aa00f0f0f000f0f0f000f0f0f000f0f0f000aaffaaffaaffaaffaaffaaffaaffaaffffffaaaa00000000ffffaaaa00000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aaaaaaaaaaaaaaaaa000a000a000a000ffff0000ffff00000000ffff0000fffffffffffff000f000fffffffff000f000
  | 2, 0 => 0xf0f00000f0f00000f0000000f0000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffccccffff000000000000000000000000ffff0000ffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000cc00cc00cc00cc00c000c000c000c000ffff0000f0000000ffff0000f0000000ffff0000f0f000000000000000000000
  | 2, 1 => 0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ff00ff00ff00ff00f0000000f00000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0000ffff00ffffff0000ffff00ffffffaaaaaaaaaa000000aaaaaaaaaa000000ffffffffff0000000000000000000000ffffcc0000000000cc00cc000000000000ff00ff00ff00ffff00ff00ff00ff00
  | 2, 2 => 0x37373737373737373737373737373737fa00fa00fa00fa00fa00fa00fa00fa00f000f000f000f000f0000000f0000000aa00aa00aa00aa00aa000000aa000000ff00ff00ff00ff00ff0000000000000000000000ffffffffffffffff000000000f0f00000f0f00000f0f00000f0f0000ccccccccffffffffccccccccffffffff
  | 2, 3 => 0xaaaaaaaaaaaaaaaa5555555555555555cccccccccccccccccccc0000cccc0000a8a88888a8a88888a8a88888a8a88888aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0f0f00000f0f00000f0f0000000000000cc44cc44cc44cc44cc44cc44cc44cc44f0a0f000f0a0f000f0a0f000f0a0f000
  | 2, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa555555555555ffff555555555555ffff00ff00ff00ff00ff00ff00fffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccc00cc00cccccccccc00cc003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccccc888888888888cccc888888888888
  | 2, 5 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffcc00cc00cc00cc00ffffffff00000000cc00cc0000000000ffffffffffffffffff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 2, 6 => 0xcccccccccccc8888cccccccccccc8888cc88cc00cc88cc00cc88cc00cc88cc00cccccccccccccccccccccc00cccccc000000000055555555ffffffffffffffff11ff11ff11ff11ff11ff11ff11ff11fff0c0f0c0f000f000f0c0f0c0f000f00033333333000000003333333300000000f0a00000f0a00000f0a00000f0a00000
  | 2, 7 => 0xcccccccccccccccccccc000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00cc00cc0000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffffffff00000000ffffffffffffffffff00ff00ffffffffff00ff0055005500550055000000000000000000a8a8a8a8a8a8a8a80000000000000000
  | 2, 8 => 0x5500550055005500ff00ff00ff00ff00333333333333333333ff33ff33ff33ffaaaaaa00aa00aa00aaaaaa00aa00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa8800aaaa8800aaaa8800aaaa88000f0fffff0f0fffff0f0fffff0f0fffffccffccffccffccffccffccffccffccff33333333ffffffff33333333ffffffff
  | 2, 9 => 0xdddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa0000000000000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0ffffffffff0f0fffff0f0fffff0f0fffff0f00f000f000f000f000f000f000f000f00
  | 2, 10 => 0xf0f0fffff0f0fffff0f0fffff0f0fffffffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaaffffff00ff00ff00ffffff00ff00ff00ff0fff00ff0fff00ff0fff00ff0fff00ffffffff00000000ffffffff0000ffff000000000000fffffffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0
  | 2, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff00000000aaaaaaaaaaaaaaaaaaaa0000aaaa000055005500550055005500550055005500ffffaaaaffffaaaaffffaaaaffffaaaaff00aa00ff00aa00ff00aa00ff00aa00fcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 12 => 0xaaaaaaaaaaaaaaaa8888000088880000cccccccccccccccccc000000cc000000ffff0000ffff0000f0f00000f0f00000ffaaffaaffaaffaaffaaffaaffaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff33333333333300003333333333330000ffffccccffffccccffffccccffffccccf0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 13 => 0xffffff00ffffff00ffffff00ffffff0055505550555055505550555055505550ffff0000cccc0000ffff0000cccc0000ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000000000ff000000ff000000ff000000fffffffffff000f0000000000000000000ccccccccccccccccccccccccffffffff
  | 2, 14 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff00000ff000000ff000000ff000000ff00cccccccceeeeeeeecccccccceeeeeeeea888a888a888a888a888a888a888a8880f0f0f0f0f0f0f0ffffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffaaaaaaaa0000000000000000cc888888cc888888cc888888cc888888
  | 2, 15 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0fffff0f0fffff0f0f0f0f0f0f0f0aa00aa00aa00aa00a000a000a000a000aaaaaaaaa0a00000aaaaaaaaa0a00000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00cc00ff00cc00ff000000ff000000ff00ff00cc00cc00ff00ff00cc00cc00
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f000f000f000f000fff0fff000000000fff0fff000000000ff55ff55ff55ff55ff55ff55ff55ff5500f000f000f000f000f000f000f000f0f0f0f000f000f000f0f0f000f000f000ffaaffaaffaaffaaff00ff00ff00ff00f0f00000a0a00000f0f00000a0a00000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 3, 1 => 0xffffffffffffffffffff000000000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccfaf0faf0faf0faf0faf0faf0faf0faf000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 3, 2 => 0xffffccccffffccccffff0000ffff0000fffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffcccccccc0000000000000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaa00aa00aa00aa00aa
  | 3, 3 => 0xaaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaa88888888000000000000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00fffa00fa00fa00fa00f000f000f000f000ffffffffaaaa00000000000000000000fffffffff0f000000000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 3, 4 => 0xfcfcccccfcfcccccfcfcccccfcfcccccc0c00000c0c00000c0c00000c0c00000ffffffff00000000ffffff0000000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0cccccccc0c0c0c0ccccccccc0c0c0c0caaffaaffaaffaaff00ff00ff00ff00ffe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffff0000fafa0000ffff0000fafa0000
  | 3, 5 => 0xffff0000ffffffffffff0000ffffffffcccccccc00000000cc00cc0000000000aaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffff000000000000ffff00000000333300003333ffffffffffffffffaaaaaaaaaa88aa88aaaaaaaaaa88aa88ff00ff00ff00ff00ff00cc00ff00cc00aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 3, 6 => 0xaaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c0ff00ff00ffffffffff00ff00ffffffff00000000ffffffff00000000ccccccccaaaaaa00aaaaaa0000000000000000000000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55ff
  | 3, 7 => 0xffff0000ff000000ffff0000ff00ffaaffaaff00ff00ffaaffaaff00ff00aaaaaaaaaaaaaaaaaa00aa000000000055554444555544445555444455554444ffff0000ffff0000ff00000000000000ccccccccc000c000ccccccccc000c000ffffffffffffffffccccccccccccccccff00ff00f000f000ff00ff00f000f000
  | 3, 8 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaffccffccff00ff00ffccffccff00ff000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff0f05050f0f05050f0f05050f0f05050aaaaaaaaaaaaaaaaaa00aa00aa00aa00f0ff0000f0ff0000f0ff0000f0ff0000aa00aa00aa00aa00aa00aa000000000000000000ff00ff0000000000ff00ff00
  | 3, 9 => 0x55550000555500005555000055550000ffccffccffccffccffccffccffccffccaaaa8888aaaa0000aaaa8888aaaa0000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000ffffff0000000000ff00ff0000000000aa00aa00a000a000aa00aa00a000a000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 3, 10 => 0xccccccccffccffccccccccccffccffccaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffffaaaa0000aaaa0000ccccccccccccccccccc0ccc0ccc0ccc0fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0ffff5555ffff5555ffff5555ffff5555
  | 3, 11 => 0xfafafafafafafafafafafafafafafafaffffaaaaffff0000ffffaaaaffff0000aaaa8888aaaa888800000000000000001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1faa00aa00aa00aa008800880088008800cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00fff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 3, 12 => 0xfa00fa00f000f000fa00fa00f000f00055555555550055005555555555005500ffffff00ffffff00ffff0000ffff000000005555000055550000555500005555ffffaa00ffffaa000000000000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceecc
  | 3, 13 => 0xff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0faffffffffffffffffcccccccc00000000cccc8888cccc0000cccc8888cccc0000aaaaaaaaaaaaaaaa0000aaaa0000aaaaff0fff0fff0fff0fff0fff0fff0fff0f55555555555555555500550055005500
  | 3, 14 => 0xffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00fffffffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00ff55ff55ff00ff00ff55ff55ff
  | 3, 15 => 0xffffffffffffffffaa00aa00aa00aa00aaaaaaaaaaaaaaaaaaffaaffaaffaaffa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0ffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff555555555555555555555555555555550000000000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1
  | 4, 0 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000005555555555555555fffffff0fffffff0fffffff0fffffff0aaffaaffaaffaaffffffffffffffffffe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0f0f08080f0f08080f0f08080f0f08080ffccff00ffccff00ffccff00ffccff00fafafafa00000000fafafafa00000000
  | 4, 1 => 0xffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffccccffff0000ffffccccffff0000cccc000000000000cccc000000000000fffffff000000000fffffff000000000f0ff00fff0ff00fff0ff00fff0ff00ffaa80aa80aa80aa80aa80aa80aa80aa80ffffccccffff0000cccccccc00000000
  | 4, 2 => 0xff33ff33ff33ff33ff33ff33ff33ff33ccffccff00000000ccffccff000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fcccccccc88888888cccccccc88888888ccffccffccccccccccffccffcccccccc00fc00fc00fc00fc00fc00fc00fc00fcfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffcc00ffffcc00cc00cc00cc00cc00
  | 4, 3 => 0xff00ffffff00ffffff00ffffff00ffffffffaaaaffffaaaaffff0000ffff0000ff11ff11ff11ff11ff11ff11ff11ff11cc00cccccc00cccccc00cccccc00cccccc88cc88cc00cc00cc88cc88cc00cc00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0f0f0f0f0f00000f0f00000f0f00000ff000000ff0000000000000000000000
  | 4, 4 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa00ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff00ff000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff
  | 4, 5 => 0xff33ff33ff00ff00ff33ff33ff00ff003232323232323232323232323232323200330033003300330033003300330033ffff0000ffff0000ffff3333ffff3333f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f000fffff000fffff000fffff000fffffcfcfcfcfcfcfcfcccccccccccccccccff00ff00ff00ff00fc00fc00fc00fc00
  | 4, 6 => 0xaa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff00ff00ff000000ff0000ffccccccffcccccccccccccccccccccc0fffffff0fffffff0fffffff0fffffffff008800ff008800ff008800ff008800
  | 4, 7 => 0xcccccccc00000000ccccccccfffffffffffffffff000f000f000f000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbccccc0c0ccccc0c0ccccc0c0ccccc0c0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaa
  | 4, 8 => 0xcccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaafff0ff00fff0ff00fff0ff00fff0ff00fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000
  | 4, 9 => 0xffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333ccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefafaaaaafafaaaaafafaaaaafafaaaaa
  | 4, 10 => 0xffff0000ffff0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000ffffffffffffffff00ff00ff00ff00ffffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 4, 11 => 0xffffffffffccffccffffffffffccffcc33330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffccccccccffffffff00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 4, 12 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00fffffffffffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f088880000888800008888000088880000eeee0000eeee0000eeee0000eeee0000
  | 4, 13 => 0xffffffffffffffffffffffffffff0000aaaa000000000000aaaa00000000000080808080808080808080808080808080ffffffff88888888ffffffff88888888fffffffffafafafafffffffffafafafaffff0f0fffff0f0fffff0f0fffff0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40801f03c0950201507814024126010110040604c056000150740103c13501003008010701b60001a0440c03c135000080280103c195010020600f04c0560000405c02004165000150441404c125000080441003c055000080380c0180950000d0080c02c095000080280101809500008008070180550000400c02004005
  | 5, 0, 1 => 0x8054380dc0950000807801014125000040083603c09500008044350183450002c04401018055000030b433014325000040440c0c409500008054300bc095000040b82d0500950002c0081803c055000080542b0a8095000040081f0a409500008008280182750002600801018055000150942408c0950000800822018215
  | 5, 0, 2 => 0x30b4140e4325
  | 6, 0, 0 => 0x8054020304d131800020150084b128096000081242d0040f065800020150444803c0960001511c110040f04d80001003008011183260000405c020040f11980000c020504503c136000080540c11043025800020110183b10809600008054020300910580002040054110300960000400c3f0500f025800020150083e0180960003d0f00203c3b0258000e81a00c020040f6
  | 6, 0, 1 => 0x1500c02050130c98000200217006108096000080540216c0f025800020150780c0243260001500c5a0040f165800020151600101809600008054571580f0258000201504401018096010030081403c13015c0015408054540080160000814c0103c42025800020520080103c056000080545112843025800010500080103c0960000813c0200406025800138150080c018136
  | 6, 0, 2 => 0x80546b0306a025800020150780c018096000081a40c03c42025800020150080c1a009600055020150446103d8000543c0080104c126000080541119c4d0258080541e004060241370006600c651900f025800154080546304401600008188110300f02580005404008610180960001a00c021800f04d8000205217c0103c0560000400c02004061198000201500c5e174096
  | 6, 0, 3 => 0x80541e1e00f0258000201500c0110c166000080085112842025800020151dc7603c0960007505402030060258000201500c741cc09600072010020300f025800054031c401134136000040b41403c70025800020150086f004096000080080c110420258000543c0b40103c4c60000800c2d030050c98000206e00801018096000080440103c421b5800020021b00103c196
  | 6, 0, 4 => 0x8054182200f02580000c020040f21c0560000800c7a21842025800020150b41803c096000852100220c0f02580002082008280180960001a00c0203c3b04d8000201520401024326000080540120009049800010030080103c4660001500c021fc7e02580001017008010243260000400c020047d02580002015004061f0096000151ec7a03c23025800054030080f1e4096
  | 6, 0, 5 => 0x805402030940258000201524c0103c096000080540101892025800020030089103c216000080549017470025800010030781403c096000080548f00406025800020150780c03c0960000823802030060158001540805402234066000840080103c8c025800020150440103c8b60000400c0222831025800020150440c224096020150441403c05065c000080c0184208c096
  | 6, 0, 6 => 0x201500c2d184090c9c0015485054110040f6000080080c27842025800020490440103c196000152749c0040f26d8000200300801108166000150102e00814025800068020040f1c0136054040440c03c0904dc00020150089a264096000080540103c98025800054111fc0c03c096000080540203097025800020151ac6103c096000080541103096025800198031940103c956
  | 6, 0, 7 => 0x80440110809049800010030b4010c40960000821002030050c98002ac08054aa008016000a905402030a802580002003008a72982160003a054031c40103d800054032940103c1360000805402110a40258000201500c7a28c09600008054a20500602580028408124020040f60000818803008012818000b0030080f0ec05600008054110300f1b58000b0030089f03c056
  | 6, 0, 8 => 0x805401174b302580005402018a408c09600015008330600f02580002084008012c86d6000550201500406201800020150306a10c096000080540103cb10258000543c0440103c4c6000b02bc020d40f025800020150080c2b8096000032740e0040f02580002015008ad0180960001511c710040f04d800020152040103c0960001500c012b00f04d800054570040f08c096
  | 6, 0, 9 => 0x201501011030090c9c000201500c02030166000152e40203c3b0658000206e0080103c196000152e40200409049800020150441803c096000150b002030060258000543c2e00103c096000080083503c700d1800020151840610c0960000805402030b70258002c0150440c03c09600008054020304c2d980005447008011341360000805402018b5025800020152d00c03c096
  | 6, 0, 10 => 0xc105411050060258000201500cc01740960000805463004430258000201500cbf2180960201521002184090c9c00020150b8022f80960000405c0207c0f025800054472f40103c13600008054111d80f025800054bc0080103c096000150b4bb03c23025800020840b40103c6d6000150101105006025800154080542d03006600008054200042902580002015044012e8096
  | 6, 0, 11 => 0x400c110043102580032008054020300960000800c0231cc62818000201531401174096000030b40108c050c9800310030080103c136000b00540230c0f025800020150448a018096000080440c0880f025800010030080103c8b60000800c2d004390c98000201504401014126000550201100406109800020660080c018096000550f43c0080103d80002015308bf018096
  | 6, 0, 12 => 0x85054110500f02580002003008a7018216000081482d0040f015800020111b00101809600015044060ec23025800340030080133c0960000805403338cd025800020150085c1100960000815ccc03c4202580002003008a70843260000800c0103ccb025800010033280103c096000151c40103c7004d800020af008a703c0960003a054470080103d800324030080103c136
  | 6, 0, 13 => 0x8054113500f02580002015008bb02432600008054d30300f025800020840440103c6d600008054113480f025800154080541103006600008124020183b025800054021700608c0960000400c2d004130c9800054030b41404c3260001500c020cc050c980002015344011740960000800c0229c0f0d18002c0030b43503c096000152e402004190498001540805411030326
  | 6, 0, 14 => 0x1500c0103cdf26d800010030b40103c466000080540237806025800020153740103c09600008054113700f02580002015008bb018096000db020030b40101580002003008a703c216000550201518c740058000200336801014326000080541401880025800020030080f3643460000800c2d004d80c980002003158d710809600008054113580602580002015044d5018096
  | 6, 0, 15 => 0xe8010030080105980002015008bb03c0960000805403004e7025800214150080c01809600004398020500f025800054113940f08c0960000805411018e4025800020151ac0c018096000550201518c020ed8000540338c0103c13600008054020604d0258000201500ce238409600055020150440c03d800020150440c380096000080f46b0300f025800020151ac0c024326
  | 6, 1, 0 => 0x8054110f80f02580000c650040f1089560000800c023c8050c98000200e0040f1c009600008054e30300f0258000201500cf1024f060000805402004ef025800020153b80231c096000083b41e0040602580002015008e50180960000805411004ec0258000201500ceb2240960000800c0203cea025808054110300f04c0570001500c9d3a40f26d800020520440103c056
  | 6, 1, 1 => 0xf8054f70300f025800020152e00101809600008210020040f09d800020150080c3d80960000d00c02004a8025800020020042201809600008054110400f025800010030440103c466000080547b1e8090c9800020490080f0ec196000f505411030a802580002003008351f834601003008f403c13015c00154080541119c0f600008054113cc3b025800020111b00103c196
  | 6, 1, 2 => 0x10030080c03c13015c0800c0e0040f04d00700008054ff00801025800020151ec7a03c096054030b401050130c9c00020843f80103c6d6000152741100406025800020150440c3f4096000150086101823025800020150300610c096000150080c1a8230258003f0150b80200409600008054fb030e0025800020150440c3e80960000800c020040f3e5800020151ec7a018096
  | 6, 1, 3 => 0x80550700406025800054034180103c0960000818811004060258150102e008010241370000800c020d40f415800020150080629009600085210020040f02580005403274012240960001500cbd050130c98000203d0080f2900960000800c2d29c0f0858004100800c2d0043260001500c021810304d800020150090201809600008404020300f025800020a200406108096
  | 6, 1, 4 => 0x1504510018230258003f01500d0f0040960000805411004061b580002003044a703c216000080090e0040f015800020490085c018096000080547b03d0d025800020020300f430096000081240205006025800010030080142c096000150f0020040f429800010170080113409600008054110300f09d800054030090903c09600040010030080111980002015420020040f6
  | 6, 1, 5 => 0x805515005140258000201528801110096000150080c018230258000201500cd517409600008054031e8860258001540400c0200431600055020570040f109800021130080103c056000081480201c0f0158004481500c020040f600008054110040f1b5800020030381403c096000080540c019110258000201504401258096000080547b1e88602580015408054020600f6
  | 6, 1, 6 => 0x8054031e91d02580002015144381280960011c020150440c025800020150440c46c0960001500d1a0040f04d800020150451903c09600008054bb0940f0258000208e0081803c05600008055180040602580002003008a713421600055020150b802005800020150300620009600008054031751702580021484008012c80960000805516004cd0258000201500c02004166
  | 6, 1, 7 => 0x85210020040f1b580002015045220180960001500c332200f0258000201500c0f484096000db020150440c025800054032740f0ec9b6000080540343d200258000201500c020051f6000150b0110040602580400c020040f04c057000d02100200406025800054032405d08c09600008054112400602580002015044140180960002c00c024780f0158001540405c020040f6
  | 6, 1, 8 => 0x8054030b414024327000550201518c02005800054031c40103c136000080040f26042025800020150440c0180960000400c02005250258002e44900801018096000080541e00409049800054020040f4901360000800c2d0ec050c9800020150440c0c40960543c0b40103c13065c000201548cbf018096
  | 7, 0, 0 => 0x1500c021fc0f0ec09700008054114b40c03c0970001500c020052c03c097000080552b0080c01809700008054034a80f0ec9b70000805403008014a40970004e054030440103c1370000805403008010189570004e068030080103c137000150081403c7008c09700008054030304d10c09700008054034a00117409700008054030080149c32700008054030080149409700085054030080103c097000080540249801018097
  | 7, 0, 1 => 0x8054020040f4cc09700008054034c80103c0970000805402050610180970000805417008010a40970001500c0103c8008c0970000805403008064c409700000020150444803c096000150089c0040f08c09700008054021800f1c009700008054020183b1c009700008054034c00103c0970000805403008351f8097000084bc020040f4b8097000081000300801318097000f505403044012a0097000080540338801128097
  | 7, 0, 2 => 0x13a020151ac0c03c09700008054030080f0ec6d7000080540331c0f10c09700008054030080102539700008054030441402432700008054030080102538700008054030093703c097000080552b0040f10c19700008054030093603c0970000800c020040f108467000a1020150440103c0970000805402004891c009700000020520080103c05600008054030093503c097000080540300919134097001340201500c020040f7
  | 7, 0, 3 => 0x8054170040f10c09700008054030b54103c09700000054030081404c32600008054032740103c9b700055054030089d0040f7000080540303d4010c09700008208840080103c09700008054030093f03c097000080553e0440103c09700008054020513d03c097000080108400801018097000080548400814018097000550201500c014f00f70000002015044010180960001500c020053b08c327000080540204401024127
  | 7, 0, 4 => 0x8054030441401809700008524030b41403c097000550201500c0103d48700008054020041803c09700015008011fc0f1c0097000080540351c0200409700008054030080f518097000080540300801514097000080540351001134097000080f4030040f10c09700008054030080c298097000080552a0040f1c09b700008054030080c50c097000550201500c0103d42700008054030044302432700008054020300633c097
  | 7, 0, 5 => 0x4e020150440c03c09700008054030080103c9570000800c020304d10809700008054111440103c09700008054030094f5380970001500c2d0300f08c09700008054030080c04c3270000805403044013e809700008054110d40c03c097000fc054035100103c09700008054030094d03c09700008054031200f10c09700008054030080103d4c700008054030054b03c097000f8054033dc0103c09700008054030040f528097
  | 7, 0, 6 => 0x8054030b51003c09700008054030040610c09700152054030080103c09700008054020040f1c06d70000800c2d0040f4440970000800c2d0040f014327001510201500c020040f7054030b4010500f02413800008054020300f2000970001500c020046a08c0970200400c023d00f024058000550201500cfb0040f700008055500440f0ec09700008054033ec01380097000150094103c7008c097000080547b0040f10c097
  | 7, 0, 7 => 0x8054110300f10c097001040201500c0200432700156054031946403c09700008054031e85d128097000ab1540805403008017000080540300801554327000550201500c710040f70000805403008f4024327001540543c0080103c09700008208030083503c09700008054030080f4c409700008054031c40140c0970013a0543c0081403c097000080540203c3b1c00970000800c02004d710809700008055530040f444097
  | 7, 0, 8 => 0x818803008012a009700008054035800103c097000080540300801318a070001500c0257c4a08c0970015e05403008012a0097000150091003c7008c0970000823803008015740570000805403044015700970000856d5a0080131809700008054030095903c097000150b0030b40103c0970000805403044013f409700008054bd3740103c097000080540300801560097000080540355c01134097000084ac020040f108197
  | 7, 0, 9 => 0x800c025940146c0970000800c0f0ec431080970000805403008010a40970000805c020040f10809700008238030440103c0570000805564044010180970000805403008f401809700008055630044d1c009700008054020300f33c09700000010030080103c46600008054ee1dc0103c09700008054030081457409700008054030080f58809700008054030092612809700008584150080c018097000030440103c4208c097
  | 7, 0, 10 => 0x20150780c03c096000553f01500c020040f700008054030096803c09700008054030080159c09700008054030096603c09700008054020300611009700008054030441403c097000e801003008010c40970000805402004065700970000805402030060240570000805411004c303c097000550201500c020044d7000080541103c060ec0970000800c02004420243270000805402004fd018097000084bc150440103c097
  | 7, 0, 11 => 0x8054030fc011340970000800c0200406108097000085bc150440113409700008054030040f10c0970001500c020504d024137000081ec020040f10809700008054030449003c0970000805403008015b8097000155b4030081403c09700008054030445c03c0970001500c025b00f08c09700008054030080c03c467000080556b0080103c09700008054110040f5a8097000080540c03c4302419700008054030080103d697
  | 7, 0, 12 => 0x8008110300f108097000080543c0086101809700008054030083b0241270000805403008015d009700008054ee0b40103c097001730201500d2a0040f700008214840080103c09700008054021700f0180970000800c2d0040f04c05700008054035c80103c0970001500c020040f08d71700008054030097003c09700008198030b40103c0970000800c020049103c0970005502015008110040670016f214840080103c097
  | 7, 0, 13 => 0xf80543c0440103c09700008055790080103c0970000805403008f403c09700008054030084d29009700008055780080101809700008054030080146c09700008054030b44d0ec097000081001500d0f00409700008054110300f1280970005502040054030080170000800d770040f108097000550201500cfe0040f7000080440103c425d80970001500c025d40f08c097000550201500cbd0040f7000080040f10c70108097
  | 7, 0, 14 => 0x80552b0080c03c19700008054035f80103c09700008054021440f128097000080080c03c4202419700008054030b52203c09700008054034a80103c95700008054033ac0f17409700015210020300f08c0970000805402270015f40970201500c2d0041402432800156054031940103c95700008054030081403c4c70001500cbd0500f0241370000805403008015f009700008054035ec0103c09700008054030097a4c4097
  | 7, 0, 15 => 0x15008012ec0f08c097000080542d0044d1c009700008054170080c03c0970000805516008010243270000800c2d00409014327054030f02d0040f0241380000800c020051e03c0570001500c110300f08c09700008054036040103c09700008054036000103c09700161054030087f03c0970000800c020040f1080970200400c020300f0240580000805402004700241270000800d7f0040f1080970001500c020500f04c9b7
  | 7, 1, 0 => 0x805411030bf03c09700008055630040f61009700015010030088a03c0970000856c1500d7f004097000080540300801014327000150b003008015740970000800c5f0040f10809700008054110044d024197000080540360c0103c0970004e054030080113413700008054031e80f2180970011c0201500c02004097000080f4030080c03c097000080552b0080111009700008054030451003c097000080558200801018097
  | 7, 1, 1 => 0x80540130d3c03c09700008054030b46103c0970013a020020300f10809700008054020040f62409700008054030040f6200970000800c025940c03c0970000800d870040f108097000080540230c0f1280970000800c490080c03c09700008054030080c018097000550201500c020ec32700008054110040602412700008055860440103c09700008055850440103c097000080547b0080c03c09700008054470080140c097
  | 7, 1, 2 => 0x8010030040f50809700008054030500f50809700008054030086040c0970004e054032f40103c13700008054020440f29009700008054030080103c1670000805403288010243270000002015044012e80960000805403008016380970001500c022741403c0970000805403008016343270001500c011344308c0970000800c026300f62c09700008054030513c03c09700055054030081403c237000080540362801334097
  | 7, 1, 3 => 0x80555a0080103ca070000856c03004c610c097000080540364c0103c09700008198030440103c097000080540300801648327000085bc840040f10c09700008054030040f644097000fc05403008011740970000805403008016400970000863c030080103c05700008054030500f5200970000800ce20040f10809700008054020040c380097000550201500c021800f7000550201500c020183b700008054035100f0ec097
  | 7, 1, 4 => 0x805403004ba10c09700008054031c41403c09700008054030080103d96700008054020052d01809700008054035fc0c03c09700008055160080103c0970008505403008012c809700008054110040f024127000080540203ca4024197000080555a0b40103c097000085bc020040f6540970013a0543c0092203c097000080541157c0c03c09700008208150440c03c09700008054032880101809700008054030040f650097
  | 7, 1, 5 => 0x8054030b40103d9970001500c020042304c32700008054af0040f10c0970201500c3c0b4010243280000805403008670243270000805402005981c00970000865c030080103c05700055020150080101870700008054110044803c09700008055440040f1c0097000085bc150780103c09700008054110040f0246d70000805411004a801809700008054030080c03c097000080543c1ac0103c0970001500c02004a608c097
  | 7, 1, 6 => 0x8054030080167809700156020150080c0180970201501003008010241280019d0201500c020040f700008054030452203c097000550201500c0203c3b70000805403009030ec097000080080c03c7010809700008670030080103c097000080540317c0c03c09700008054030b46403c0970003a1381500c020040f7000080540266c0102432700008054030080103d9a700003008011344208c0970015600c650040f108097
  | 7, 1, 7 => 0x13a0543c0086103c09700008055570040f1c009700055054030091003c2370000800c020040f4300970000805402005a21c0097000085bc150440103c6d700008054036840c03c09700008054032880103c09700008680030080103c09700008054040440c03c097000080540300890134097000f5020155680200409700008054030091e01809700008054030086701809700008054030b40167c0970004e054470080103c137
  | 7, 1, 8 => 0x8054020300610809700008054840086103c09700008055a90080103c0970000800c02004ba1080970000805403008016a009700008054030040f10c3470005502015540110040f7000080540369da603c097001a5054030080103c0970000858403008350243270000800c02004a70243270000800c0103d4244409700008054020441401809700008054036900f0ec097000082100200406024057000080540368c0f10c097
  | 7, 1, 9 => 0x150081403c7002413700008054030092203c4c700008054030446103c0970011c0201500c021cc097000086bc030b40103c0970000800c02004a7018097000082bc020040f1080970001500cb9009ae03c0970000805403008016b40970001500c020500f6b0097000080540348cbf03c097000c1020150440c03c097001ab0201500c020040f70000805403008016a809700055020150080103c7070000805402004e01c0097
  | 7, 1, 10 => 0x80540266c0103c097000156d0110040f08c0970001500c020040f6cc09700055020030040f10c42700008054030091e03c097000080540300801025b2700008054020300608c0970000805403005110243270000805403008f403c3470000800d570040f6c4097000080540300941134097000c1054030500f10c097000080540300801024167000552c01500c020040f70000805403008016c00970001500c021940103c957
  | 7, 1, 11 => 0x80543c0441403c0970000805403009ba03c0970000805403009b9084327000080545200801024327000080540203ca41c009700008055b80080103c09700008054036dc0200409700008054030045d6d809700008054020500c0180970000800c2d0040f0141970011c1540805403004437020150f0110040f0240580000805403009b503c21700156054031940c03c09700008054030087e0ec09700008054030b40103c957
  | 7, 1, 12 => 0x550201500c0200412700000020153740103c0960000800c020040f6fc09700008055be0080101809700008055b4008010180970000800d630040f10809700008054030b55903c0970000805403008016f409700008054031a40103c09700008054110300f0dc0970000805403008016f00970013a0543c1ac0103c097000080555a0440103c0970000002003008a703c2160000800dbb0080103c097020150f08400801024328
  | 7, 1, 13 => 0x15408054110300f600008055c60086103c097000550201500c2d0044d700008054030040f714097000c100c020500f1080970000800c2d0044202432700008054037100103c0970000805403005c310c09700008055c20040f1c009700008054630080103c0970000805403008017040970001500c0203d4008c09700008054020300f70009700008584030083503c097000080540300801110097000150b00300801134097
  | 7, 1, 14 => 0x805403008142240970000805403008147340970000800c2d0040610809700008055cc0040f1c00970000800dcb0080103c0570001500dca0080103c09700008054af0080c03c097000b005403008011f80970004e054020040f1c013700008054030040f10ca0700008054030080172409700008054037200103c0970003d00c020040f08c097000e8010030080102432700085054840080103c097000550201500c02005c77
  | 7, 1, 15 => 0x8054520080103c09700008054030085e03c0970000805403004800243270000805403009d403c097000150040f10c7008c0970000002015008bb03c09600008054ee0080113409700008055d30080103c09700008054110040f74809700008055d10040f1c00970000800c020048610809700008054020507002432700008198030080113409700008740030080173c09700008055ce0080f29009700003124020040f08c097
  | 7, 2, 0 => 0x800c2d0040f10809700008054030040620009700008210020040f0141970000805403009d703c09700008054030081403c6d700008238030080f0ec05700008054030080c03c3470000805403008017580970000805402050061c009700008054110315503c0970000805403008010c446700008054030095c0ec0970000805403008eb46c0970540400c020500f0241380000805403008017543270000805402004bf018097
  | 7, 2, 1 => 0x8054030040f77009700008054030080176c09700008054020055c1c009700008054030080128c0970000805402004fd1c0097000080540250470024327000080541100406174097000080552b0440c03c097000080543c0080c018097000e8010030080103c0970000800c023ac0f1080970000805403009da03c09700008054020040f7641970000800dd80040f1080970000800d570300f1080970201500c2d0040904c328
  | 7, 2, 2 => 0x805402504061c009700008054022880101809700008054020500f1c009700008054037880103c09700008054030080178409700008054027800c018097000db0201500c02004097000080540377c0117409700008055500441403c0970201500c2d00406024138000020040f1c04208c0970000877803008013180970001500c5f0040f08c0970000805403008010d1dd700055020030080c03c427000080540304401554327
  | 7, 2, 3 => 0x8054030080179809700008054030b47803c09700008794150440103c097000550201558c0103c70700008054030440103d6970000805417008010c409700008210020040610809700008054022400f1c0097000550201500c110044d70013a054020300f08c097000550201500d570040f700008054021700f1c00970000800c02004c679009700008188ee0080103c0970001500d870040f08c097000080540300801019e37
  | 7, 2, 4 => 0x8055ed0040f1c009700008584150440c03c0970001500c02005ec03c1370000805403009eb03c0970000800c02004427a809700008055e90040610c0970000800d571580f1080970201500c2d0040f02413800000020150300610c096000b0054030087a03c0970001500c023d03303c09700008068030040f10c0970000805403008017a00970003d00c3c0080103c09700008055e70080103c097000550201500c02004e07
  | 7, 2, 5 => 0x15b00c02004c608c097001f2054030081403c09700008054030040f7c40970000805403008013cc0970000800c110040f108097000032e4490080103c09700008054031ac0113409700000020151ec7a03c09600008054020040f7c009700008055ef0080103c09700008010030b40113409700008054030b414134097000550201500c2d03c3b70000805403009ee03c097000150b0030089f03c0970000805403008011a8097
  | 7, 2, 6 => 0x8054037e00103c097000087dc030080103c0970001500c020040f7d8097000152bc020040f08c09700008054030080103d71700008054030440c01809700008055530080103c09700008055f50080103c097000080547b0440c03c09700055020150b40103c70700008054034680103c09700008054840080c018097001f4054030080103c097000150b0020040f1c009700008055500080c018097001f3054030080103c097
  | 7, 2, 7 => 0x8054035101403c09700008054840080c03c097000550201500c1e0040f70000805403008011349570000805403008017f80970001500c9d0040f10c0970000805403008147f40970005502015044010300f7000087f0030080103c09700008054030040f7ec0970000805403008017e9f970013a0543c0080c03c097000080540357ce212809700015738020300f08c0970011c15408054630080170000800c020d40f014217
  | 7, 2, 8 => 0x805563004fd1c0097000080540380c0103c09700008054020300602c09700008054038080103c09700008054c50080103c09700008054024880f1c009700000214840080103c0960001500d630040f08c09700008056010440103c097000080540380001174097001af00c020040f6b009700085054020440103c09700008054030084d4c40970000805403008017fc12700008054021343b1c009700008055b80b40103c097
  | 7, 2, 9 => 0x80552b00801018097010030080103c0904c0580001500c2d0040608c097000080540381c0103c09700008054030044d10c09700008054110043501809700008054030081440c0970000805403008018183270005500c020040f108237000080540304414134097000550201500c020055c700008814150440103c097002040201500c020040970001500c2d0042302432700008054020300f018097000000201500806290096
  | 7, 2, 10 => 0x80560e0080103c09700008054030080150c097000088340300a0c03c09700008054030080111832700008054170080103c4670000805411005ff0180970000805403008f41340970000800c710040f1080970020b054030080103c097000080555715c0103c097000080555a0080f0ec097000085bc150441403c09700008054038280103c097000080540369c7a03c097000080540300801824097000080540300a0803c097
  | 7, 2, 11 => 0x8054030080103c46700008054020040f84809700008054170080102432700008054470040f10c0970000800cfe0040f10809700008056110440103c09700008054030300f50809700008054030080122495700008054030313c03c097000080540300a1003c09700008054ee008012a0097000e8010030b40103c09700008054030080101846700008054020b40c0180970000883c030080103c0970201500c020500f04c058
  | 7, 2, 12 => 0x80540300a1603c09700008054020040f1c09570000811c020040f10809700008054030040f8540970000800c02594010180970000800c020044503c09700008054040b80200409700008054ee00a1403c09700000020150440103c6d60000800c025940102432700008054170080101809700008010030780103c097000080547b008010243270001500c110040608c097000080540300a1303c097000080540300848024327
  | 7, 2, 13 => 0x8055231ec7a03c0970001500c470080103c13700008054038640103c09700008054020300f02618700000054020300608c096000080540300801024327000000201500c7a21809600008054030040f10c6d70000805402005551c0327000080540203d311c00970200400c020040f02405800008054030b55f12809700008056170080f3900970000805403008c703c09700008054020440c018097000080552b0080103c197
  | 7, 2, 14 => 0x800c4961c0103c097000080540361c010180970000800c028700f10809700008054033880102432700008054030091e134097000080540300867134097000080540317c01018097000550201500c630080170000805403009413f4097000080540361c01024327000000201500c020041660001500c020500f024397000080540300a1b03c097000080540348c7a01809700008054030b40103d717000080561a00801018097
  | 7, 2, 15 => 0x80540300a2003c0970000887c020040f5d809700008055160080f0ec09700008878030080101432700008054033880103c0970000805402030061c0097000080561d0080103c097000085bc84008010243270540400c020300f024138000550200400c2d0040f7000550201500c021900f7000080540317c0103c09700008054036e53c03c21700008054030080103c09700008054170081f03c09700008054023d00f1c0097
  | 7, 3, 0 => 0x8055ce0080c03c0970201500c0e0040f0241380001501003008140180970000800d570044202432700008054030081803c097000550201500c0203d31700008054020040f89809700008054020300f02625700008054020300f1c009700008054038900103c097000080540388c0103c09700008054030b40104c3270001500c020040f8881370000805411004060ec0970000805403008015e809700008056210080103c097
  | 7, 3, 1 => 0x55020030080103c427000080f4030b40103c09700008054030b40102432700008056280080103c0970000800d570040f108097000080540358c0103c09700008054030440129809700008056270440c03c097000080540348c0f434097000080547b0080121809700008054024780f1c00970000805403008482c809700008054034580117409700008055500446703c097000720543c0080103c09700003008011fca703c097
  | 7, 3, 2 => 0x80f4030440103c0970000400c020040f04c057000db02015008011c009700008055df0045d1c0097000080b0030080103c0570004e00c020040f108137000080540361c0170c09700008054038a80103c097000080540377c5d0ec09700008054030440c13409700008054030080170c0970000002015044140180960001a00c020040f02413700008054038a47a03c09700008054024380103c0970001500c026e47f03c217
  | 7, 3, 3 => 0x8524030040f50809700008054030080f8b809700008054020300f8b4097000550201518c020040970001511c020040f02413700008054031343b10c09700008054030040f1f0097000550201500c02005f970000800c0e0040f024137000550201500c02004447000088b0030080103c09700008054038ac0103c0970001500c710040f02413700008054030080f39009700008008510040f108097000080540103c80520097
  | 7, 3, 4 => 0x154080546300801600008054020040f8cc097000550201500d231e80f700000054031c40103c136000080540300a3203c09700008054030040f8c409700008054030080102412700008056300080103c097000080562f0080f0ec09700000020150440c01809600055054030b40103c23700008054020040f1c00970000805403008bb03c097000080547b008012580970000823815044010180970000800d570b40103c097
  | 7, 3, 5 => 0x8054030b41402432700008056350080103c09700008055230440c03c09700008056340080103c097
  | 8, 0, 0 => 0x805403009e0004060260000201500d230081403c0980000805403009100040f02600002003008018e40f108098000080552b0080103c060260000201500e380080103c09800008054030080103d3b02600005403008010300f08c09800008054030080103ccd0260000201500c020040f8dc09800008054030040f1344302600002236054030080103c098000080540400c020044d026000020150080103c431c0098000002141500c020040f025c000201500c110040f200098
  | 8, 0, 1 => 0x80540377c0103c43026000000080540300443024327000085241500c020300f026000020400540400c02004098000080540348c021e80f0260000201500c025fc0103c0980013a054030080103c230260000201500c02004a8318098000000000805411004060258000201500c020040f025718000080563b00c020040f0260000201500c020040f8e8098000082381500c02004090ca0000201500c0203c4a0ec098000c10201500c020044d0260000201500c020060c03c098
  | 8, 0, 2 => 0x805403009e00040f02600000008054030080f4c40970000805403008018f40f026000000080540203c3b1c009700008054034a802004090ca00000008054030040610c0970000800c020040f13442026000020150080103c4a1c009800008054030080103c130ca00000008054030080103c957000080540300801024323c20000201500c0217c0103c09800008054030f0020040f0260000201500c020040f298098000082381500c02004060260000201500c020063c03c098
  | 8, 0, 3 => 0x80555000c02004090ca000054030080103c7008c0980000805403008e20040f026000020034a8025940103c0980015b3f01500c020040f0260000201500c029040103c09800008054030440103c090160000201500c020040f90009800008054032e4020040f0260000215b054030080113409800008054030080103e3f02600002161054030440103c098000080561700c0203c3b0260000201500e3e0440103c0980000805403009870040f026000000080540300801554327
  | 8, 0, 4 => 0x80564400c020040f02600000008054030040f10c097000082381500c5f0040f0260000201500c020052203c0980001500c020040f08c09086000020030080103c4290c098000080540321002004090ca0003d41500c020040f08c098000000201500c110500f025c0002161054030083503c09800008054030080129c0f0260000200377c020040f108098000082381500c020040f026000000550201500c020044d7000000200300801108090c9c000201500c029080103c098
  | 8, 0, 5 => 0x201500c020051b025c000201500c2d0040f0245980000800c020040f10a460260000201500d2a0080103c09800008054030080103cd90260000201500c020500f174098000080540300801018090ca0005581500c021940103c09800008054030080103c093c20000201500c02005ec03c0980000805403210020040602600002015914030b40103c09800000020030080101842025c004e80805403008011a8098000080555000c020040602600015408054030081403c098
  | 8, 0, 6 => 0x8054030080f9303b02600002015540030080103c098000080540257c0103c7002600092c08054030080103c0980000805403008011840f0260004e81500c3c0080103c09800008054030080103e4a02600055808054030b40103c09800015738030080103c2302600092408054030080103c09800008054030080103d0d0260000201500c0200555134098000000201500c023d00f025c000201500c020300f13409800008054039202d0040f0260000201500c020064703c098
  | 8, 0, 7 => 0xe80540400c020040f0260000201500c020040f81809800015010030080103ca80260000201500c020040f024328000550201500c020043503e0000011c0201500c0200409700008054030b40103c420260000201500ddf0080c03c098000080556400c0103c430260000201577d160080103c098000080540400c0203c3b026000020154ac0300801134098000080540300801024130ca0000000800c020040f10809700008054030040f10c0926e0000224d054030080103c098
  | 8, 0, 8 => 0x8054030080103c0904e0000200355c020040f108098000080540358c020040f02600030408054020040f1c00980000805403009b9004a60260000216400c020040f10809800008054030b4010500f0260000201500c020040f02446800008054040080103c700260000201500c020040f01809800008054030080103c0993a0000201500c020040602c098000000201500c0203006025c0005403008650040f08c098000000201500c02004050c9c001544e0201500c020040f8
  | 8, 0, 9 => 0x8054030080103e510260000201500c020b4010180980000015408054030080f0edc000201500c020044d025f98000550201500c020040f12a00055808054030440103c0980000805403940020040f026000020157a4030080103c098000085841500c020044d0260000201500c020040f02c098000000201500c020300f025c0002015718030080103c09800008054030080103c0993e0005241500c020040f08c0980000002015458020040f025c000201500c2d0047a03c098
  | 8, 0, 10 => 0x8054030080103e540260000216f054030080102432800008054030440103c230260001c808054030080103c09800008054030080103d3102600000055020150080103c70700008054030080c03c0926e0000201500c0294c0103c098000080555000c02004ba0260000201500c110040f1080980000856c150080103c700260000201500c020500f31809800008054032a8020040f0260000201500c020040f948098000000201500ca20040f025c00020154ac020040f024198
  | 8, 0, 11 => 0x8054030081403c4302600000008584030083503c097000000201500c0200444025c000220d054030081403c098000080540300811004090ca0000201500c020503503c0980000805403044011e80f026000020ed054030080103c0980000805403008016d40f02600000008055b80080103c097000085bc1500c0200406026000020154ac030080f0ec09800008054030080103c130660003a008054030040f10c09800008054030040f2a04302600000008054030091e03c097
  | 8, 0, 12 => 0x5502015010030080103e0000201500c110040f33409800008054030080103c0986200095c550201500c020040f8000089581500c020040f0260000216f054030080103c098002550201500c020040f0260000201500c02004090643280000805403008011744a0260000221f00c020040f10809800008054030080103cba0260000201500c020440101809800008524030082d0040f0260000540377c020040f08c098000080552b0080103c700260000201500c023d00103c098
  | 8, 0, 13 => 0x80540300801134420260000201500c020040f9680980000002015008013f470025c00020150f0020040f018098000080540311c020040f026000000e8010030080103c097002590201500c020040f0260000000800c2d0040f108097000080555000c2d0040f0260004e8080f4030080103c0980000805403008011354e026000020150f0840080103c0980000805403960020044d0260000201500d2a008eb03c0980000002015148020040f025c000201500c0200406024198
  | 8, 0, 14 => 0x8054030080103d420260000201500c02004c6128098000000201500c020046a025c000201500c020040f9700980000805403008011e84d0260000201500c2d0040f024138000080540300801018700260000201500c02004090843280000805403008010504d0260000201500e5b0080103c0980000805403008011c0090ca0001540856c1500c020040f800000020150081403c70025c00000db0201500c02004097000000201500ddf0045d025c000201500c020300f2a0098
  | 8, 0, 15 => 0x8054030080103dfa0260000201500c0203c3b978098000000201500c020040f5c5c00470550201500c02004098000080565d00c020040f0260007c808054030080c03c09800008054030080103c090860001540800c020040f10809802015010030080103c090164000201500c020051e03c09800008054030080103c700260000201500d230080c03c09800000020030440103c42025c0002015540030440103c09800008054030080103d480260001540805403008015540f8
  | 8, 1, 0 => 0x856c1500c020500f0260000201500c0203c3b08c0980005502161054030080103e00000008054020300f0180970000865c1500c020040f02600002015988030080103c098000085241500c02004090ca0000201500c020040f98409800008054030440103c0904e00000008054840080c03c0970000856c1500c020045d0260000201500c3c00801134098000080540300a600040f02600097c08054030080103c098000c10201500c020500f02600055808054030080f0ec098
  | 8, 1, 1 => 0x2660201500c020040f0260000201500c020040f6d8098000085241500c020040f02600002015008010500f1c00980000800c020040f109b10260000201500e650080103c09800008054030040f3184302600002015990030080103c09800000020154ac0200406025c0000008054030044d10c09700008054030081403c3b0260000201500c020300f174098000085bc1500c2d0040f026000020150080103c70108098002630201500c020040f02600015408054030080103c058
  | 8, 1, 2 => 0x805403045b90040f026000020150f0020040f1c00980004e020030080103c420260000201500c020040f1340980000805550008110040f026000020155b4030080103c098000e80201500c02004310260000216f054030440103c09800008054030f00203c3b02600000008054030080103c46700008054020040f1c2370260000201500c02004061340980004e0201500c0103c4302600002015009410040f1c0098000080540358c0103c7002600099c08054030080103c098
  | 8, 1, 3 => 0x805403008350300f0260000e808054030080103c0980001500c020040f17423026000020154f8030080103c09800008238150080103c7002600028408054030080103c09800008054030080103e43026000020150080103c70900098000080540377c020040f02600000008054030080102432700008010030080103c0901600002015008110040f0180980000800c020040f10c420260000000805403008c703c09700000020154ac020040f065c000201500c2d0040f508098
  | 8, 1, 4 => 0xe80201500c020040f11a0000216f054033f80103c0980000800c020040f1097602600000008054033880103c09700008054020040f0187002600002268054030040f10c09800008054030080103d6a0260000201500d5f0040f10c09800008054030080130c0f026000000080540317c0103c09700008054030080f0183b02600002015540020040f1c0098000000201500c020040f025c000215b0555a0080103c098000550201500c020041403e0000201500c021440103c098
  | 8, 1, 5 => 0x80540300801134700260000000800d570040f108097000000201500d630040f025c0002149054030440103c09800008054020040f950700260009a408054030080103c098000e80201500c0200406026000021d0054030080103c0980000002015738020300f025c003a0080540300801024328000e80201505c020040f0260080540400c020040f0243290000805403008010180904a00015408054030f0020040f800000020150080c03c70025c000201500c02004090c8128
  | 8, 1, 6 => 0x8054030080103e6b02600002015738030080f0ec09800008054020040f1c0090860000201500c020040f174098000550201500c020040f0260000216105403009b903c098000000201500c0203ce4025c000201500c840780103c098000084ac030080103c42026008054030f0020040f024059000000201500c02005c3025c009a808054030080103c098000080540348c02004090ca00015408054030080103c328000001540800c020040f109c0000008054030b401024327
  | 8, 1, 7 => 0x8054030080103c800260000201500c020044d5700980026d0201500c020040f02600000008054030080102412700000020150080103c70025c000201500c020040f9b009800008054030080103c090e60000201500d2300801218098000550201500c020040f0660001540805403008110040f8
  | 9, 0, 0 => 0x805403008010243270201500c020040f13409802149054030080103c0980201500c020040f0242180201500c020040f1c00980216f054030080103c09800008054030080c03c0970201500c020040f0241380201500c020040f0180980201500c020040f0243280000800c020040f10809702015540030080103c0980201500d2a0080103c09800008054030040f10c0970208e054030080103c0980201500c3c0080103c098
  | 9, 0, 1 => 0x8054020040f1c00970201500c020040f17409815408054030080103c09800008054030080103c0970201500ddf0080103c098
  | 10, 0, 0 => 0x8054030080103c097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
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
  | 0, 0 => 0xc6000ce000d0f0000e318000d800fcc800dd00000fffff0000000000000000000fffff00ffc00ffc00fffc00fff83e0f03f0ef03f0efc639cce38cd0f3ccfe31b5a0db6a00000000
  | 0, 1 => 0x31b5a0db6afccb2add00000f03f00f03f00f000000d8000fffff0dc6000ce000d0f000fe31800000000cc800d000000f00000f00000ffffffffffff0000000fffff000000ffffff0
  | 0, 2 => 0xffc00ffc000ffc00ff31b5a0db6af000000000000fffff0fffff0fc639c0000000f3ccf0fffff0000000000000318000d800f0000000f8000f0000ef0000efc6000ce38cd0f3cc0e
  | 0, 3 => 0xc6000ce00000f000fe00000f00000f00000fffc00f0000ef0000e031b5a0000000000000000000db6a0000000000000fffff0fffff00ffc00ffc00f0000000c6000ffc00d0f000fe
  | 0, 4 => 0xc6000fffffd0000000fffff000000ffc0000c0000f0000e00000ef000000d800f0c000dd00000ffffff000000f00000fffff00f0000ec639cce38cd0000000f8000f00000f0000ef
  | 0, 5 => 0x3180000000ec0000cd318000d800fffc00dd00000f03f00f03f00ffffff000000fffff003000000000ef0000ef000000c000d0f000fe318000d8000cc800dd00000ce00000f0000e
  | 0, 6 => 0xc000d0c000dcc6000ffc0000f000f000000ce38c00f3cc0ec639cfffffd0000000c639c0000000f3ccf031b5a0db6af000000031b5a0db6a0ccb2addc6000c0000c00000ee
  | 0, 7 => 0xf83e0f03f00f03f0efc6000ce000d0f000f000000ffc000fffff0fffc00000000ffc00f039c6331c732f0c330100000fffffffffffff000000000000000000f0000c0000ec0000ef
  | 0, 8 => 0xffc00ffc00fffc00f0ffffffffff0000000000000fffff00f3cc00ce7fff27ff0337ff2207c1f0fc0f10fc0f10fffff00000f00000f031b180db08f000000031b5a0db6affffffdd
  | 0, 9 => 0xfffff0fff2a0ffffffffffffffffff0ce4a5f24950334d522fffffffc00f000000031800cf800fcf800df003180c308d0c308dc00000fffff0ffc000fc6000ce38cd0f3ccfe
  | 0, 10 => 0xffc00f0000ff0000ffc639cc0380d003c0fe00000000000fffffff318000d800ffc800ffffc00f0000ff0000efffc00ffc00fffc000ff7800cf800fcf800ffffc000d8000ffc00fd
  | 0, 11 => 0xf83e0f03f0ef03f00fc0000cc000d0c000fe3034000360ec0320cdc639cce38cd0f000fec6063ce073d0f033fefffff000000f03f00000000f03f00000000030000f0000ef0000cf
  | 0, 12 => 0xc6380ce380d0f3c0fe00000f03f00fffff0ff83e0000000f03f0e0c639cc0380c0f3ccfe318000d800fffc00ff000000db6a0fffff0dc60000000000f000f0c639cce38cd0f3ccf0
  | 0, 13 => 0x318000d800fcf800ff00000ffc000ffc000fffc00ffffff000000000000fffff0f00000ff83e0f0000ef03f0ef31b5a0d800fccb2addf83e0f0000ef0000ef000000d800dcc800dd
  | 0, 14 => 0xf800000000ef0000edc60000c000d0f000fcc6000000000ffffff03034000360ef03f0ef003180c308d0f3ccfefffffffc000ffffffff83e0f03f0ef03f0e0003ff003ff0003ff00
  | 0, 15 => 0xfffff0000000f3ccf0003180db6adccb2add31b5a0db6a0ccb2ad0000000ffff00ffff00fe000fe000fff000ffc0380c0380c003c0ee39c63ce38cdf0c330ec6000ce380d0f3c0fe
  | 1, 0 => 0xffffff00000ff303580c368fcc328ddffc00000000ffffff000000ffc000ffc000fc60000000000f3ccf0c6000fffffdffffffff9800f0000ef0000ef07fff0ffff10ffff10
  | 1, 1 => 0xf8000f03f0ef0000efffffffffffffffff0fc6318ce308d0f308fe003ffffffff000000fffc00fffff00000000c639cce38c00f3ccfe31b5a00360eccb2addc0380f03f0c003c0ee
  | 1, 2 => 0x31b5a0d800fccb2ad0300000c000fcc000ddffffff03f0e000000031b180d800fccb08ddffc00f00000f00000f07c1f0fc0f10ffff1000000fffff0003c00ec0398cc388d0c3c8fe
  | 1, 3 => 0xc639c0000000f3cc0031b5a0d800fcc800ddfffff000000f03f0e0ffc00ffc00ff0000eff83e0f03f0e0000000f78000d800fcf800fd003180000000c308d0003ff0ffff00ffff00
  | 1, 4 => 0xfffff00f3cc0e31b5a0db6af0c308dcffffff03f0ef03f0e039fff31fff2f0fff01303580c368fc0320cdf8340f0360ef0320ef003ff003ff0fffffff31b5affffff0000000
  | 1, 5 => 0xc6000ffc00dffc00ff003180db08dccb08ddc6000ce38cd0f000fef83e0f03f0e003c0e0318000d800ffffffff00000000000ffc00fffffff0d800fffffffd31b5a000000ccb2ad0
  | 1, 6 => 0x31b5a00000eccb2add31b5a0d800f000000039ce731cf72f0cf701f83e0f0380ef03f0ef067ff027ff0037ff00318000db6afccb2add07fe00fff010fff010c639c000000ffffff0
  | 1, 7 => 0xc0000c0000c00000ee000000c000d0f000dcffffff03f0ef03f0efffc00003ff0ffc00f0c6000ffc00f0f000ff31b400db60fccb20ddfffff000000ffc00f0ffffff0000ef0000ef
  | 1, 8 => 0x318ce38cd0f3ccde000000db6a0ccb2a0df8000fc000ffc000ff00000f03f00fffff00ffc00ffc00f0f000fefe39cfe38cfff3ccfffffffce38cdffffffec03980000000c3c8f0
  | 1, 9 => 0xd8000cc8000dc0380cc380d0c3c0fe3000000000ec0000cdc6000c0000d00000fefffff0fc0ff0fc0ff0ffffff03f00f03f00f000000db6a0fffff00ce7fff27ff0fffffff
  | 1, 10 => 0x31b5a00360fc0320dd00000ce38cd0f3ccdec0318cc308d0c308fec6380ce380d0f000fef8300f0300ef0300efc6380c0380c0f3c0fe31800fd800ffc800df31800000000fffffd0
  | 1, 11 => 0xffffff0fc0f1fc6000ce38cd0f000feffc00f0000ef0000efc6000ce000d0f3ccfece4a5f24950fffffff30340f03f0ef03f00ffffff31c73ff0c33f100000fffff0ccb2a0d
  | 1, 12 => 0x3674502765ec3725cdc6000ffc000ffc00ffc6000ffffff0f000ff39c0031c002f0c0001f8000f0000ef0000e0f03c0c03e0ec03e0efffce7f3cf72f3cf72331b180db08fccb08dd
  | 1, 13 => 0xce7fff27ff0003ff22ffc000d800fffc00fdf8000fffffefffffef303400c360fcc320ddc639cce38cd003c0eec639c31c73df0c33f1c639c000000003c0e0ffffffffff0fffffff
  | 1, 14 => 0xf8000000000f0000e031b400d800fccb20ddfffff0db6afffffffdc639cfffffd0f3ccfe318420d862fcc822dd00318ce38cd0f3cc0ef03c0c03e0e003c0ee003180c308d0000000
  | 1, 15 => 0x318000d800fffc00dff8000f03f0ef03f0ef31bff0dbfffccbffdd31b5a000000fffffd0f8380f0380ef03c0ef31b5a0db6afc0000cd00000fffff000000f0ffffff0000efffffff
  | 2, 0 => 0xf03f00f00000ff83e00fc0f1f03f0e0c639cfffff00000000fffff00000ffffffff31b5a0db6afccb2ad0c6000ce000d00000ee00000f00000fffff0f00000f03f000000000
  | 2, 1 => 0x3034000360ef03f0cdffc00ffc00ff00000f3fc7f3fc7f3ffc3f11fffff003fff00000f031b5a0d8000ccb2addfffffffc0000000000c60000000000f000f0003ff003ff0ffc00ff
  | 2, 2 => 0x3fc6733c772f3c3701f9800fd800ffc800fff8000f0000ef00000f318000d800fcc8000dffc00ffc00fffc000000000ffffffffffff0000000fc0f00fc0f00c639cffffff0f3ccff
  | 2, 3 => 0x31b5a0db6af334d522c639cce38cd0f3cc0e003180c368dcc328dd31b5a0db6affffffff31b5a0db6afc0320cd00000f03f00f03f000c6084ce084d0f0c4fef8000f0360ef0320ef
  | 2, 4 => 0xfffff0db6afccb2addf7b5acfb6afcfb2affce4a5f2495f334d522003ff003ff0003ff0ffe3fcfe3fcfff3fcffc639cce000d0f3ccfe3e07c3e07c3ff03c11003180c308d0f3ccdc
  | 2, 5 => 0x3fffffff0fffff0f00000003ff0003ff00fffffffffff0f000fefffff0000000f000f0fffffffffffffc00ffffffffffffff03f0ef31b5a0db6adccb2addf1bdacdbeafccbeaff
  | 2, 6 => 0xc639cce38cd0f3ccfec6000ce308d0f308fec639cce38cd0f3ccfe00000f24950fffffff087ff307ff0307ff00f8380f0000ef03c0ef39c63000000f0c330000000f03600f03200f
  | 2, 7 => 0xc639cce38cd0f3cc00ffc00ffffffffc00ffffc00ffc00f0f000f0f83e0f03f0e003c0eefffffffffff000000ffffffffc00ffffffffce400f240000000000303580c368f0000000
  | 2, 8 => 0xce400f24000ffc00ff39c6331c732f0fff01318000d800fccb2add30340f03f0ef03f0cf000000db6adccb2addfffff0fc0ff0fc0ff0c63ffce3ffd0f3fffe39c63fffffff0c330f
  | 2, 9 => 0xce7bdfe79dd3f7ddfec6084c20840030c422c6398ce388d0f3c8fefff5affffff0000000c0380f03f0e003c0ef07c1f0fc0ff0fc0f10f83e0fffffefffffef07c000fc0010fc0010
  | 2, 10 => 0xffffff03f0ff03f0ffffffff03f0effffffffffffffffffccb2addffc00ffc00ffffffffffc00ffc0ffffc0ffffffff000000ffffff00000000000fffffffffffe0ffff0fffff0ff
  | 2, 11 => 0xf7bdecfbeefcfbeefffffff0db6afffffff031b5a0db6afccb2a0dce400f24000334002231b5afffffffffffdf31800ffc00fffc00dfc639cfe3fcd0f3ccfe31b5a0ff6ffccb2add
  | 2, 12 => 0x31b5a0db6af0c3080cc639cce38cd0f0000e00000fffff0f03f00ffff5afff6affff2afff83fff03ffef03ffef39c6331c730f0c3301c639cfffffdffffffff83e0f03f0ef03f0ef
  | 2, 13 => 0xffc00fffffffffffffce4a0f24900334d02200000ce38c0fffff0ec639cfffffd0f3ccffffc00ffc000ffc000f003ff0000000000000ffffff0000e0000000c639cce38cd0f3ccff
  | 2, 14 => 0xfffe0f03f0ff03f0ffffc0000000f00000f0c639ccfbeef0f3ccff303180c308fcc308dd07c1f0fc0f1ffffffffe7e5f03f0ef03f0effffff0db6af000000000318ce308d0f308de
  | 2, 15 => 0xf83e000360ef03f0edffffff03f0ff03f0ef318000d800fc0000cd31b5a003600ccb2addc0380f0380cf03c0ef39f7b0db6affcf3bddc6000ffc00dffc000fffc00ce000dffc00fe
  | 3, 0 => 0xf83e0f03f0ef0000effffe0000000ffff0f0ffca5ffc95fffcd5ff003e0003f00003f000f8000f0000ef03f0effff5afff6afffc00ff00000003600f03f00df83e0f03f0ef03f0cf
  | 3, 1 => 0xffffffffffffffff0031bde0dbeefccbeeddfffffffffffc0320cdfffffce38cf0f3ccfec639c00000d00000f0f9be0fdbf0ffcbf0ff003ff003ff0003fff007c1f0fc0f10fc0f10
  | 3, 2 => 0xc639cfffffdfffff0fffffffffffe0000000fffff003fff003fff007c1f0fc0f1ffc3f11f83e0f03f0ef03f0effffffce38cd0000000fffff0fc0f10fc0f1031b5a0db6af0032a00
  | 3, 3 => 0x31b5a0db6afc03200d31b5a0db6af0c308d000000000000fffffff00000fffff0fffff0ff9800fd800ff0000effffff0db6a00000000ffffff03f00000000031bff0dbfffccb2add
  | 3, 4 => 0xc639cfe3fcdff3fcff00000c03800003c00efffff000000ffffff0f9fe3f03f0ef0ff3efc639c0e00c10f3ccf031bff0dbfff003ff00f0340c0360ec0320ef00000fdbfa0fffff0f
  | 3, 5 => 0xfffffffffff0fc639c0000000f000f031b5a0db6af000000d00000fffff0000000f39c63000002fffffff31b5a0db08fccb2addffc00ffc00fffc00ff318000db6afcc800dd
  | 3, 6 => 0x31b5a0db6affcbfaff064050240500340500fffffffffff003c0eeffc00ffffffffc00ff00000ffffff000000e318000db6af0000000f83e000000e00000e0ce4a5f24950337ff22
  | 3, 7 => 0xfffff00000f00000f0fff5affc00ffff2aff31b5a0db6afcc800d0c6084f24950334d52200000fffff0ffc0000c639cc0000c0f3ccfefffffffffff0f3ccfeffc00f0000effc00ff
  | 3, 8 => 0x318000d800fccb2addfff9cffc00ffffccff07cbf0fc9f10fcdf10c80a0f03f00f03f02f31b5a0db6afcc800dd00000f03ff0f03ff0f318000d800fcc800d000000ffc00f000000f
  | 3, 9 => 0xf24950334d502fff9cfff8cffffccff003180db6a0ccb2add003e0f03f00f03f00ffffffffffffffc000fffc00000000ffc00f03180000000ecc800ddf83e0c03e0ef03f0ef
  | 3, 10 => 0xc639cfff8cf0f3ccff31b5a00360ec0320cdfffffffffffccb2a0dc639cce38cd0f3c0feff800ff800fff800ff0039c0038c0003cc00f83fff03ffef03f0efce4a5fffff0fffff2f
  | 3, 11 => 0xf9bfafdbfaffcbfaff31b5afffff0fffffdf003180db6ad00000000fc3f3fc1f13fc1f10318000d800f0c000dcc639cce38cd0f000f000000000000003ff00c0380f03f0cf03f0ef
  | 3, 12 => 0xf9800f0000efc800ffce4a5f24000334d522ffc00fffffffffff0fce4a5000000000002031800ffffff0000000f8340f03f0ef03f0ef31b5a0dbfffccbffddf7b9ccfb8cfcfbccff
  | 3, 13 => 0xf9800ffc00fffc00ffc639cce38cd0f3ccfef83faf03faef03faeffffffffffff0f3ccf000318ce38c00f3ccde31b5a0db6af00000d0ffc1fffc0ffffc0fffce4a5f249503340022
  | 3, 14 => 0xfff6a0fffff0f00000ffffff000000fffc00ffc00fffc00fff9bfa000000ffffff0fe3fc000000ffffff0fffffce000dffffffe0601c0fc0f10fc0f10003fff27ff0003ff02
  | 3, 15 => 0xfffffffffffcc800dd31b5a0db6afccbffdd3035800360ecc328dd00000fffff1fffff0f000000fc0f10fc0f10fffffffffff334d522ce4a5f249500000000f87e1f07f1ef07f1ef
  | 4, 0 => 0xf83e3f03f3ef03f3ef00000000000334d522fffe0fffffffffffff31bff0dbfffffffffff03c000360ec03e0ed00300f03f0cf03f0cfffc00fff8cffffccfff9bfa000000fcbfaf0
  | 4, 1 => 0xfffff0fffff0fffc00ffc00effc00ffc639cfffff0fffffff000000000000f3cc00fffe0000000ffffff0003fff03ff0f03ff0f31b000db00fccb00ddc639cfffff00f3ccf0
  | 4, 2 => 0xffc63ffc73fffc33ffc63ff0000000f3fff0cfcbf0fc0f10fc0f30c639c0c308d0f3ccfcc63ffce38cd0f3fffe003fc003fc0003fc00fffe0ffff0ff03f0efc6000fffffd0f000fe
  | 4, 3 => 0xfffffffc00fffc00ff31b5afffffffffff0fffc21ffc11fffc11ffc639cce000d0f000fec6318ce000d0f308fefff40fff60ffff20fff83e0f03f00f03f00f00000ffc0000000000
  | 4, 4 => 0xf9b5afdb6affcb2aff0035a003ff0003ff00003ff003ff0000000000000f03f0ef03f0eff83e0f03f0ef03f0ef00000000000000000fffca5ffc00fffc00ffc639cce38cd0f3fffe
  | 4, 5 => 0xffc63ffc00fffc33ff39862318722f08320100063000730000330000000fffff0fffff0ff03c0f03f0ef03f0efffffff0000ff0000fffe3fcfe3fcf0f3ccfeffc00ffc00fff000ff
  | 4, 6 => 0x35a0036a00032a0031800fffffffffffdfffc00ffc00fffc00ffffc00ffc00fffc00ff003ff003ff0003ff00c639cfff8cd0f3ccfefffff0fffff0fffff000000ffc00dffc00df
  | 4, 7 => 0xce38cd000000effffffffffff0000ef39f7b3df7bffcf3bddc0380ce38cc0f3ccee31b5afff6affff2adf39c630000020000000fffff0db6afccb2afdf9bfa0db6affcbfafd
  | 4, 8 => 0xf3ccfe31b5a00000f00000d0ffc00ffff0fffff0ffffffcffffcfffffcfffffff00000000000f0f7bde0db6afcfbeefdf7bde000000cfbeef0003ff000000003ff00
  | 4, 9 => 0xfff5afff6af0000000fff9cfff8cf0000000fff9cfffffffffffffffffffffffff0c3301c639cce38cdfffffff0000000000000000f0fffffcfbeeffffffff31b5afdbfaffcbfadf
  | 4, 10 => 0xfffff0fffffffffffffffffffffffdfffffffffff0ffffff0fffffffffff003ff00fffffce38cd0f3ccfe07c1f0000000fc0f100001f0000f00000f00f83f8fc3f8ffc3f8ff
  | 4, 11 => 0xffffffff8cffffffff0000031c730f0c3301fffe0ffff0fffc00ffffc00ffc00fcc800ddf83e0fe3fceff3fcef0181a0d80a10c80a10fffffce38cdffffff0fe7e5f27f5ef37f5ef
  | 4, 12 => 0xffffffffffffffffffffffffffffffffffffffbfeffbfefffbfefffff80fff80ffffc0ffffc00ffc00fffffffff83e0ffff0effff0ef000000c30800c3080c00000cfbee0cfbee0f
  | 4, 13 => 0xffffffffffffffffff00000000000ccb2a000030000300c00300ccfffff0c308dffffffcffffffdbfaffffffff07c1ffffff1fffff1f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6908ce100d5f140fe739085d920fcc900ddad6f7fffff6aaebf09ad6f7ab6df0fffff66ffd08ffd20fffd40fff83e0f4bf0ef53f0efd6b9cce38cd5f3ccfefffffffffffaaebf99
  | 0, 1 => 0x73b5a5db6afccb2addad6f7fffff6fffff6fad6f7fffff6fffff6fd6908ce100d5f140fe73908090009cc900d4ad6f7fffff6fffff6ffffffffffffaaebf99fffffab6df9ffffff6
  | 0, 2 => 0xffd08ffd20fffd40fffffffffffffaaebf99ad6f7fffff6fffff6fd6b9c8a28c95f3ccf6fffffab6df9aaebf90739085d920f8880099f8100f4920ef5140efd6b9cce38cd5f3ccfe
  | 0, 3 => 0xd6908ce100d5f140fea8000f49206f51406fffd08ffd20fffd40fffffffab6df9aaebf90ad6f7fffff6aaebf09ad6f7fffff6fffff6fffd08ffd20faac0099ffd08ffd20fffd40ff
  | 0, 4 => 0xfffffffffffaaebf99fffffab6df9ffffff6d0100d4920e55140ef529085c920f4c100dd000005492060000009ad6f7fffff6fffff6fd6b9cce38cd0a28c98f8100f4920ef5140ef
  | 0, 5 => 0x739085d920fcc900ddffd08ffd20fffd40ffa82e0f4bf06f53f06ffffffab6df9ffffff67010054920ed5140ef529084c100d5d140fe739085d920fcc900dd84000ce10045f1406e
  | 0, 6 => 0x529084c100d4c100dcffd08ffd20fffd40ff84294ce38c45f3cc6efffffffffffaaebf99fffffab6df9ffffff673b5a5db6af88a2a9973b5a5db6afccb2addd6908ce100d5f140fe
  | 0, 7 => 0xf83e0f4bf0ef53f0efd6908ce100d5f140fead6f7fffff6fffff6fffd08ab4009ffd40f62946331c732a0c330100000549206551406fad6f7ab6df0aaebf00f0100d4920ed5140ef
  | 0, 8 => 0xffd08ffd20fffd40fffffffffffffaaebf99ad6f7fffff6fffff6f8c6f7a26df0336ff2207c1f0b40f10ac0f1052908000009000009073b185db28f88a0899ffffffffffffffffff
  | 0, 9 => 0xad6f7fffff6fffff6fffffffffffffffffff8c4a5a24950334d522fffffffffffaaebf99f7908df920fdf940ff52b184c308d4c308dcad6f7fffff6fffff6fd6b9cce38cd5f3ccfe
  | 0, 10 => 0xfa908f4920ff5140ffd2b88c4380d553c0fe000000000005514066739085d920fdd940fffa908f4920ff5140ffffd08ffd20fffd40fff7908df920fdf940ffffd08ffd20fffd40ff
  | 0, 11 => 0xf83e0f4bf0ef53f0efd2908cc100d5d140fe7034054b60ec4320cdd6b9cce38cd5f3ccfed696bce153d5f173fefffffab6df9ffffff6a82e0f4bf06a02b009f8100f4920ef5140ef
  | 0, 12 => 0xd6b88ce380d5f3c0fead6f7fffff6fffff6ff83e0a02d08f53f0e6d6b9cce38cd5f3ccfe739085d920fdd940ffad6f7fffff6fffff6fd69088a00095f140f6d6b9cce38cd5f3ccfe
  | 0, 13 => 0x739085d920fdd940ffad6f7fffff6fffff6ffffffffffffaaebf99ad6f7fffff6fffff6ff83e0f4bf0ef53f0ef73b5a5db6afccb2addf8100f4920ef5140ef739085d920fcc900dd
  | 0, 14 => 0xf8100f4920ef5140efd6908ce100d5f140fefffffab6df9ffffff67034054b60ed5360ef52b184c308d5d348fefffffffffffffffffff83e0f4bf0ef53f0ef002f7002df0002bf00
  | 0, 15 => 0xfffffab6df9ffffff673b5a5db6afccb2add73b5a5db6afccb2add056f70b6df00aebf00fe908fe920fff140ffd0380c4380c553c0ee29463655534a0c3308d6b88ce380d5f3c0fe
  | 1, 0 => 0x549206000000972b585cb68fcc328ddfffffab6df9ffffff6ad400ffd206ffd406fd6b9c8a28c95f3ccf6fffffffffffffffffffb908fd920ffd940ff07eff0b6df10aebf10
  | 1, 1 => 0xf8100f4920ef5140efffffffffffffffffffd6b18ce308d5f348fe000005492060000009fffffffffffaaebf99d6b9cce38cd5f3ccfe73b5a5db6afccb2addf83e0f4bf0ef53f0ef
  | 1, 2 => 0x73b5a5db6afccb2add729085c920fcc100ddfffffffffffaaebf9973b185db28fccb08ddffd08ffd20fffd40ff07c1f0b40f10ac0f10ad6f7fffff6fffff6fd2b98cc388d5d3c8fe
  | 1, 3 => 0xd6b9c8a28c95f3ccf6739085d920fcc900ddfffffab6df9ffffff6ffd08ffd20fffd40fff83e0f4bf0ea02b089f7908df920fdf940ff52b180820894c308d4056f70b6df00aebf00
  | 1, 4 => 0xad6f7fffff6fffff6f73b5a5db6afccb2addffffffffffffffffff296f731eff2a0ebf0172b585cb68fcc328ddf8340f4b60ef5360ef002f7002df0553ff66fffffffffffaaebf99
  | 1, 5 => 0xffd08ffd20fffd40ff73b185db28fccb08ddd6908ce100d5f140fef83e0f4bf0ef53f0ef739085d920fdd940ff000000000005514066ffffffffffffffffff73b5a0924a9ccb2ad4
  | 1, 6 => 0x73b5a5db6afccb2add73b5a5db6af88a2a99294e731cf72a0cb701f83e0f4bf0ef53f0ef046f7026df0026bf0073b5a5db6afccb2add07ee80b6d010aeb010fffffab6df9ffffff6
  | 1, 7 => 0xd0100c4100c55140eed6908ce100d5f140feffffffffffffffffffffd08ab4009ffd40f6d6908de920f5f140ff73b485db60fccb20ddfffffab6df9ffffff6ffffffffffffffffff
  | 1, 8 => 0xd6b9cce38cd5f3ccfe212525db6a6ccb2a4dfa908fc920ffd140ffad6f7fffff6fffff6fffd08ffd20fffd40fffeb9cfebacfff3ccfffffffef7dfdffffffed2b988828895d3c8f6
  | 1, 9 => 0x210005d9206cc9004dd2b88cc380d5d3c0fe7010054920ec4100cdd2908c4100d55140fe529080000090000090ffffffffffffffffffad6f7fffff6fffff6f8c6f7a26df0777ff66
  | 1, 10 => 0x72b4854b60fc4320ddd6b9cce38cd5f3ccfed2b18cc308d5d348fed6b88ce380d5f3c0fef8300f4b20ef5340efd6b88ce380d5f3c0fefb908fd920ffd940fffffffab6df9ffffff6
  | 1, 11 => 0x5492060000009d6b9cce38cd5f3ccfeffd08ffd20fffd40ffd6b9cce38cd5f3ccfe8c4a5a24950775d566f83e0f4bf0ef53f0ef7bd6b31c73ba0c3391ad6f7fffff6eefbf4d
  | 1, 12 => 0x7474556f65ec6725cdffd08ffd20fffd40ffd6908de920f5f140ff2940031c202a0c0001f8100f4920ef5140eff03c0d4be0ed53e0efad4e7b3cf72b3cf72373b185db28fccb08dd
  | 1, 13 => 0x2f7002df0002bf00ffd08ffd20fffd40fffd7f7fffffefffffef72b485cb60fcc320ddd6b9cce38cd5f3ccfe7bd6b31c73ba0c3391d6b9c8a28c95f3ccf6ffffffffffffffffff
  | 1, 14 => 0xf8100a00008f5140e673b485db60fccb20ddffffffffffffffffffffffffffffffffffff7394a5d962fcc922ddd6b9cce38cd5f3ccfef03c0d4be0ed53e0ef52b184c308d0820898
  | 1, 15 => 0x739085d920fdd940fff83e0f4bf0ef53f0ef73bff5dbfffccbbfddfffffab6df9ffffff6f8380f4ba0ef53c0ef73b5a5db6afccb2addad6f7fffff6aaebf09ffffffffffffffffff
  | 2, 0 => 0xa82e0f4bf06f53f06ff83e0a02d08f53f0e6fffffffffffaaebf995290800000955140f673b5a5db6afccb2addd6908ce100d5f140fead6f7fffff6fffff6fad6f7fffff6aaebf09
  | 2, 1 => 0xf83e0f4bf0ef53f0efffd08ffd20fffd40ff2fc7f3bc7f3aac3f1152908000009000009073b5a5db6afccb2addfffffffffffaaebf99fffffab6df9ffffff6002f7002df0553ff66
  | 2, 2 => 0x2d46733c772a2c3701fb908fd920ffd940fff8100f4920ef5140ef739085d920fcc900ddffd08ffd20fffd40ff00000549206551406f054170b40f00ac0f00d6b9cdebacf5f3ccff
  | 2, 3 => 0x73b5a5db6af99a6abbd6b9cce38cd5f3ccfe72b585cb68fcc328dd73b5a5db6afddb6aff73b5a5db6afccb2adda82e0f4bf06f53f06fd698cce184d5f1c4fef8340f4b60ef5360ef
  | 2, 4 => 0xfffffffffffeefbfddf7b5adfb6afdfb6aff8c4a5a24950334d522002f7002df0002bf00febfcfebfcfff3fcffd6b9cce38cd5f3ccfe2e87c3a87c3aa03c11d6b9cce38cd5f3ccfe
  | 2, 5 => 0xad6f7fffff6fffff6f002f7002df0002bf00fffffffffffffffffffffffab6df9ffffff6ffffffffffffffffffffffffffffffffffff73b5a5db6afccb2addf3bdaddbeafddbeaff
  | 2, 6 => 0xd6b9cce38cd5f3ccfed6b18ce308d5f348fed6b9cce38cd5f3ccfe000000000005514066086f7206df0206bf00f8380f4ba0ef53c0ef29463214530a0c3300a8240f4b606f53606f
  | 2, 7 => 0xd6b9cce38cd5f3ccfeffffffffffffffffffffd08ffd20fffd40fff83e0f4bf0ef53f0effffffffffffaaebf99ffffffffffffffffff8c400a24000224000072b585cb68f8822899
  | 2, 8 => 0x8c400a2400077540662946331c732a0c330173b5a5db6afccb2addf83e0f4bf0ef53f0ef73b5a5db6afccb2add57d1f0b40f90ac0f90d6bffce3dfd5f3fffe2946375d736a0c3309
  | 2, 9 => 0xdefbdee79dd7f7ddfe84084820840130c422d6b98ce388d5f3c8fefffffffffffaaebf99d0380d4ba0e553c0ef07c1f0b40f10ac0f10fd7f7fffffefffffef07c080b40010ac0010
  | 2, 10 => 0xfabe8f4bf0ff53f0fffffffffffffffffffffffffffffffeefbfddffffffffffffffffffffd1fffd2ffffd4ffffffffab6df9ffffff6000000000005514066fffe8ffff0fffff0ff
  | 2, 11 => 0xf7bdedfbeefdfbeeffffffffffffffffffff73b5a5db6afccb2add8c400a240003344022ffffffffffffffffffffd08ffd20fffd40fffebfcfebfcfff3fcff73b5a5db6afccb2add
  | 2, 12 => 0x73b5a5db6afccb2addd6b9cce38cd5f3ccfead6f7fffff6fffff6ffff5afff6affff6afff83f7f4bffef53ffef2946331c732a0c3301fffffffffffffffffff83e0f4bf0ef53f0ef
  | 2, 13 => 0xffffffffffffffffff8c4a0a24900334d022ad6f7ef7df4fffff6ed6b9cdebacf5f3ccffffd08ffd20fffd40ff000000000000000000fffffffffffaaebf99d6b9cce38cd5f3ccfe
  | 2, 14 => 0xfabe8f4bf0ff53f0ff529080000090000090d6b9cdebacf5f3ccff72b185cb28fcc308dd07c1f0b40f15fd4f76f83e0f4bf0ef53f0effffffffffffaaebf99d6b18ce308d5f348fe
  | 2, 15 => 0xf83e0f4bf0ef53f0effabe8f4bf0ff53f0ff739085d920fcc900dd73b5a5db6afccb2addf8380f4ba0ef53c0ef7bf7b7df7bfecf3bddffd08ffd20fffd40ffffd08ef500dffd40fe
  | 3, 0 => 0xf83e0f4bf0ef53f0effffe8ab6d09ffff0f6ffdadffdb5fffdd5ff002e0002d00002b000f83e0f4bf0ef53f0effff5afff6affff6affa82e0f4bf06f53f06ff83e0f4bf0ef53f0ef
  | 3, 1 => 0xffffffffffffffffff73bde5dbeefccbaeddfffffffffffeefbfddd6b9cce38cd5f3ccfe529080000090000090fbbe8fdbf0ffdbf0ff002f7002df0002bf0007c1f0b40f10ac0f10
  | 3, 2 => 0xfffffffffffffffffffffffffffffaaebf9952bff002df9002bf9007c1f0b40f10ac0f10f83e0f4bf0ef53f0effffffef7dfdaaebf98fffffab6df9aaebf9073b5a5db6af88a2a99
  | 3, 3 => 0x73b5a5db6afccb2add73b5a5db6afccb2add000000000005514066ad6f7fffff6fffff6ffb908fd920ffd940fffffffffffffaaebf99fffffffffffaaebf9973bff5dbfffccbbfdd
  | 3, 4 => 0xfebfcfebfcfff3fcff80280c43804553c06efffffab6df9ffffff6f97e3f5ff3ef5ff3efd6b9c8a28c95f3ccf673bff5dbfff88abf99f0340d4b60ed5360efad6f7fffff6fffff6f
  | 3, 5 => 0xad6f7fffff6fffff6fd6b9c8a28c95f3ccf673b5a5db6af88a2a9900000549206000000900000000000551406673b5a5db6afccb2addffd08ffd20fffd40ff739085d920fcc900dd
  | 3, 6 => 0x73b5a5db6afddb6aff044050240500240500ffffffffffffffffffffd08ffd20fffd40ff00000549206000000973b5a5db6af88a2a995010000000800000808c4a5a24950334d522
  | 3, 7 => 0x529080000090000090fff5afff6affff6aff73b5a5db6afccb2add8c4a5a24950334d522ad6f7fffff6fffff6fd6b9cce38cd5f3ccfeffffffffffffffffffffd08ffd20fffd40ff
  | 3, 8 => 0x739085d920fcc900ddfff9cfffacffffccff07cbf0b49f10ac9f10a82e0f4bf06f53f06f73b5a5db6afccb2adda82f7f4bff6f53ff6f739085d920fcc900dd000005492060000009
  | 3, 9 => 0x8c4a5a24950334d522fff9cfffacffffccff73b5a5db6afccb2adda82e0f4bf06f53f06ffffffffffffffffffffffffab6df9ffffff6739085d920fcc900ddf83e0f4bf0ef53f0ef
  | 3, 10 => 0xd6b9cdebacf5f3ccff73b5a5db6afccb2addfffffffffffeefbfddd6b9cce38cd5f3ccfeff908ff920fff940ff002940028c00028c00f83f7f4bffef53ffefad6f7fffff6fffff6f
  | 3, 11 => 0xfbbfafdbfaffdbfaffffffffffffffffffff73b5a5db6af88a2a990fc3f2b41f12ac1f10739085d920fcc900ddd6b9cce38cd5f3ccfe000000000000000000f83e0f4bf0ef53f0ef
  | 3, 12 => 0xfb908fd920ffd940ff8c4a5a24950334d522ffffffffffffffffff000000000000000000fffffffffffaaebf99f83e0f4bf0ef53f0ef73bff5dbfffccbbfddf7b9cdfbacfdfbccff
  | 3, 13 => 0xffd08ffd20fffd40ffd6b9cce38cd5f3ccfef83f2f4bfaef53faefffffffffffffffffffd6b9cce38cd5f3ccfe73b5a5db6af88a2a99ffd1fffd2ffffd4fff8c4a5a24950334d522
  | 3, 14 => 0xad6f7fffff6fffff6f000005492060000009ffd08ffd20fffd40fffffffab6df9ffffff6fffffab6df9ffffff6fffffef7dfdffffffe07c1f0b40f10ac0f10002f7002df0002bf00
  | 3, 15 => 0xfffffffffffeefbfdd73b5a5db6afccb2add72b585cb68fcc328ddad6f7fffff6fffff6f000000000000000000fffffffffffbbeffbb8c4a5a249502249500f87e1f4ff1ef57f1ef
  | 4, 0 => 0xf83e3f4bf3ef53f3ef000000000001104022ffffffffffffffffff73bff5dbfffddbfffff03c0d4be0ed53e0eff83e0f4bf0ef53f0effff9cfffacffffccfffbbfaa92da9fdbfaf6
  | 4, 1 => 0xad6f7fffff6fffff6fffd08ffd20fffd40ffffffffffffffffffff842948a28c05f3cc66fffffab6df9ffffff6a82f7f4bff6f53ff6f73b085db20fccb00ddffffffffffffffffff
  | 4, 2 => 0xffd6bffd73fffd73ffd6bff8a2df95f3fff607c1f0b40f10ac0f10d6b9cce38cd5f3ccfed6bffce3dfd5f3fffe002f4002dc0002bc00fffe8ffff0fffff0ffffffffffffffffffff
  | 4, 3 => 0xffd08ffd20fffd40ffffffffffffffffffffffd29ffd31fffd51ffd6908ce100d5f140fed6b18ce308d5f348fefff48fff60ffff60fff83e0f4bf0ef53f0efad400ffd206aac0009
  | 4, 4 => 0xfbb5afdb6affdb6aff002f7002df0002bf00002f7002df0002bf0000000549206551406ffd7f7fffffefffffef000000000000000000ffd08ffd20fffd40ffd6b9cce38cd5f3ccfe
  | 4, 5 => 0xffd6bffd73fffd73ff29062318722a083201000630005300003300ad6f7fffff6fffff6ff83e0f4bf0ef53f0effa908f4920ff5140fffebfcfebfcfff3fcffffd08ffd20fffd40ff
  | 4, 6 => 0x2520024a00022a00ffffffffffffffffffffffffffffffffffffffd08ffd20fffd40ff002f7002df0002bf00fff9cfffacffffccff57fff0b6df90aebf90ffd08ffd20fffd40ff
  | 4, 7 => 0x4410040000008ffffffffffffffffff7bf7b7df7bfecf3bddd4394ce38cc5f3cceefff5afff6affff6aff00000000000000000073b5a5db6afccb2addfbbfafdbfaffdbfaff
  | 4, 8 => 0x5514066529080000090000090fffe8ffff0fffff0ffffffcffffcfffffcff529080000090000090f7bdedfbeefdfbeefff7bde8b2ce9dfbeef6002f7002df0002bf00
  | 4, 9 => 0xfff5afff6afaae2a99fff9cfffacfaae8c99fffffffffffffffffffffffffffffaaebf99d6b9cce38cd5f3ccfe000000000000000000fffffffffffffffffffbbfafdbfaffdbfaff
  | 4, 10 => 0xad6f7fffff6fffff6ffffffffffffffffffffffffffffffffffffffffffffffffaaebf99fffffef7dfdffffffe07c1f0b40f10ac0f10000170000f00000f00fabf8fcbf8ffd3f8ff
  | 4, 11 => 0xffffffffffffffffff2946331c732a0c3301fffe8ffff0fffff0ffffd08ffd20feed00ddfc3f4febfceff3fcef0381a0900a10880a10fffffef7dfdffffffefc7e5f6ff5ef77f5ef
  | 4, 12 => 0xffffffffffffffffffffffffffffffffffffffbfeffbfefffbfefffff88fffa0ffffc0ffffd08ffd20fffd40fffd7e0ffff0effff0ef002104c30844c3084ca52d6dfbee6dfbee6f
  | 4, 13 => 0xffffffffffffffffff212520924a0ccb2a445030044300c44300ccfffffef7dfdffffffeffffffffffffffffffafefffffff7fffff7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 72 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 72 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 622 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 622 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 622 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 622 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 397 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 397 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
private theorem z7_848 : ∀ i, 848 ≤ i → i < 852 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 848 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 852 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 378 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 378 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340279933081303626848174002812861022208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102176__k11_aux

theorem PEqualNP.Outside.V_meta_102176__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340279933081303626848174002812861022208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340279933081303626848174002812861022208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102176__k11_aux.upper, PEqualNP.Outside.V_meta_102176__k11_aux.lower⟩
