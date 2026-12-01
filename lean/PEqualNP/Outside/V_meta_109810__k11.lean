import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109810__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfff0fff0ff00ff00f000f00000000000fff0fff0ff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffff0000cccc000000000000ffffccccffff0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffcfffcff00ff00f000f00000000000fffcfffcff00ff00f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffff0f0ffff0000a0a0000000000000fffff0f0ffff0000a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffff00cccc000000000000ffffffccffffff00cccc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfcffff0000cccc000000000000fffffcfcffff0000cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ffffff00f000f00000000000fffffff0ffffff00f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffcfcffff0000ecec000000000000fffffcfcffff0000ecec000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffffff00f0a0f00000000000fffffff0ffffff00f0a0f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcffffff00fcccf00000000000fffffffcffffff00fcccf00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcffffff00fcecf00000000000fffffffcffffff00fcecf00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (36, 44), (36, 100), (40, 44), (40, 104), (64, 72), (68, 76), (68, 100), (96, 100), (96, 104)]
def r1sG : List Nat := [8, 12, 12, 36, 36, 40, 40, 64, 68, 68, 96, 96]
def r2sG : List Nat := [72, 44, 76, 44, 100, 44, 104, 72, 76, 100, 100, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818940841032]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65b34d30
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000000000001111000000008080000080800000808000008084400000044000000440000004402020000000000000202000000001111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

def isoMv_114 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

namespace S_110
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (64, 72), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (96, 98), (96, 100), (96, 104)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 34, 36, 36, 38, 38, 40, 40, 42, 42, 64, 66, 66, 68, 68, 70, 70, 96, 96, 96]
def r2sG : List Nat := [72, 74, 44, 76, 46, 78, 98, 44, 100, 46, 102, 44, 104, 46, 106, 72, 74, 98, 76, 100, 78, 102, 98, 100, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [77026587454536, 46344314308652, 77146440353890, 105717036100708, 41842752243756, 74818970870344]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6fa4df1d
  | 5, 0 => 0xdef7f98aa59fed9b9894e44c79f125725b7c8c2539eefc3e05ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa880000aa880000aa880000aa8955540000000000015554000000022220000222200002222000022220505000005050000050500000505aa000000aa000000aa000000aa0151500000000000015150000000028280000282800002828000028285555000055550000000000000000
  | 0, 1 => 0x50500000000000005050000000000000000000000000aaaa0000aaab515000015150000151500001515002a8000002a8000002a8000002a8000000055550000000000005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x63c505b6315563a105615905315805673105635405
  | 6, 0, 0 => 0x631505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19bf3ff01ff0066cce5c3f843003c1f8019f00780f79ff8000
  | 0, 1 => 0x780003fff8fd9ffbff0f803f803f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbbff7ffa9ff50e6cce543d0438afd5fba9bf51785f79ffd56b
  | 0, 1 => 0xa82f9400154a3fdbff9d40a8015802b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa2ecc04
  | 5, 0 => 0xf4e039d680fe88316ec57d015485778c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (20, 84), (21, 53), (21, 85), (36, 100), (37, 53), (37, 101), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (64, 80), (65, 81), (68, 84), (68, 100), (69, 85), (69, 101), (96, 100), (96, 112), (97, 101), (97, 113)]
def r1sG : List Nat := [16, 17, 20, 21, 21, 36, 37, 37, 48, 49, 49, 52, 52, 64, 65, 68, 68, 69, 69, 96, 96, 97, 97]
def r2sG : List Nat := [80, 81, 84, 53, 85, 100, 53, 101, 112, 53, 113, 53, 116, 80, 81, 84, 100, 85, 101, 100, 112, 101, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [75957120885840, 76025571922020]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb51b061
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc0000000300030003000300030003000300030cc000000cc000000cc000000cc00030003000000000003000300000000088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff00798fc003e3e0063833236d7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8ff42f9afca5febeb46ba33276d7ff5b7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 64, 72)] (by decide +kernel) (by decide +kernel) low_114

def isoMv_118 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_118 : Lower dom_118 roots_118 goal_118 7 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

def isoMv_124 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 52, 53)] (by decide +kernel) (by decide +kernel) low_118

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 80), (17, 81), (20, 84), (21, 53), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (48, 112), (49, 53), (49, 113), (52, 53), (52, 60), (52, 116), (56, 60), (56, 120), (57, 61), (57, 121), (64, 72), (64, 80), (65, 73), (65, 81), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 16, 17, 20, 21, 21, 24, 25, 28, 28, 29, 29, 36, 36, 37, 37, 37, 40, 40, 41, 41, 48, 49, 49, 52, 52, 52, 56, 56, 57, 57, 64, 64, 65, 65, 68, 68, 68, 69, 69, 69, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [72, 73, 44, 76, 45, 77, 80, 81, 84, 53, 85, 88, 89, 60, 92, 61, 93, 44, 100, 45, 53, 101, 44, 104, 45, 105, 112, 53, 113, 53, 60, 116, 60, 120, 61, 121, 72, 80, 73, 81, 76, 84, 100, 77, 85, 101, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [75922764213320, 76090264872016, 75991731687497, 40807648481333, 76025705547876, 106898068352072]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 3
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x5a67283d3e022f6b3492f7bc
  | 6, 0 => 0xab927ca7a22344f873bf584e564fed1413568186
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0ccccccccc0c0c0c0ccccccccc00000000000000033333333333333338888888888888888888888888888888b3330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc030303030000000003030303000000000cccccccccccccccc888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x303030303030303030303030303030300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x435705643255432105
  | 6, 0, 0 => 0x6843a56843a106843590604325058432506
  | 7, 0, 0 => 0x843a506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff1fc1ffff0000fffffffffe38cc1b3996b20000ffc01ffc00000f03c1f83f00000e03e0000ffffc1b3996b2ffff000000000
  | 0, 1 => 0x3f00e03fe73cfc0ff1fc018c3fc00ffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd9bfa16815deb00005695aa214e38cc3b3996b2912affc11ffc04895f43cbf83f26405e97ea214ffffebfbddffbffffa96a55deb
  | 0, 1 => 0x27f05e97fe73cd80fa168018c3fe40ffffea214
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 4 => 1
  | 5 => 9
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7925594e
  | 5, 0 => 0xe6b5a68ad38e7a39c8de6ca2c4fa7d62b3507b8886e678996881d4813d03404b1dd2f814
  | 6, 0 => 0xf476c5d5d61221bdc3e03a50aa938d878b634550411ec775328aca9e20e0c8c4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0xc4101c0102c0102c4101c010280100c0102c4101
  | 6, 0 => 0x200000000020000200001000010000200001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 50), (18, 82), (20, 84), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 50), (34, 98), (36, 44), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (64, 72), (64, 80), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56, 64, 64, 66, 66, 66, 68, 68, 68, 70, 70, 70, 96, 96, 96, 96]
def r2sG : List Nat := [72, 74, 44, 76, 46, 78, 80, 50, 82, 84, 54, 86, 88, 58, 90, 60, 92, 62, 94, 50, 98, 44, 100, 46, 54, 102, 44, 104, 46, 58, 106, 50, 112, 54, 60, 116, 58, 60, 120, 72, 80, 74, 82, 98, 76, 84, 100, 78, 86, 102, 98, 100, 104, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77095306932816, 46344314577964, 57339430457394, 77129529313378, 41911471720492]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 14
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc2a01362
  | 6, 0 => 0xe165d964abe7c392a4a4584a8e7fbdbb88e6c6878870eb7652bfc12f2cc3c1982a39445f135a9b850882b9170794ed700466d66f0114de3f
  | 7, 0 => 0xcaad8994c9dcc0d1c4b9451aafb03a3877c76deb54c670e04900c2cb44996c483b20f4e134e3af2317d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa80000000000000000000000000000000000000005555555555555555aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282800000000282828280000000044444444000000004444444400000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b1111111155555555111111115555555682828282aaaaaaaa82828282aaaaaaad55555550000000055555555000000002222222222222222222222222222222200000001555555540000000155555556aaaaaaaaaaaaaaa800000000000000055555555555555555555555500000000
  | 0, 2 => 0x54545454545454545454545454545454aaaaaaaa88888888aaaaaaaa8888888955555555555555554141414141414140888888880000000088888888000000054545454000000005454545400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4188205
  | 6, 0, 0 => 0x60c4102588311cca660c478a58031040952306209998312de9618a0732586233d496188ee52598310569660c4d32588c188eb6188e052590311cc56
  | 7, 0, 0 => 0xc188e6525c0c188cf4b118311cc9760c47324ae0188e652580c188264b008c188e6660c543992f360c47325d0c188e64bb06291cc97
  | 8, 0, 0 => 0x18311cc96
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0380f9e38f038e00739e6db2f00000000000000007fffffffff0001fe001fff00000707c07f03f0000380f8000000000073980000
  | 0, 1 => 0xf03fc7f061c70c3ff80739fffff0ffe380f9fffffc007ffff80000f1c7fe318649343ff800007fffffffe0000000003ffffffff80000
  | 0, 2 => 0x3fe0e73ffefbefe39fffff9b6cbfff8e03e78e3cf001fe318000000000e73f80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2fc0b85f9e38f078e12f39e6db2f921252940000000036b5aaa4948495fe843fff01092f47ca7f03f2900b85f8a105060812f39a2490
  | 0, 1 => 0xd03f47a061c70c7bf92f39f7ffb2fdeb85f9f7dffe487ffffaa494e1c7b4318649341b78000055b6bffff2529556daffffffffffffff
  | 0, 2 => 0xffe3ef7ffefbeff39fffffbb6dbfffef5ff7df7fe101b431820010e483ef7faa494
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 5 => 3
  | 6 => 16
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xda2062cd68bce00b405ccc5c
  | 6, 0 => 0xcf097fc5cbfa0de6adb1ba19a419e32174da41bc6806fd8b535ce4495204903b447971ea3ae8338a2f03933029bc4947233de51b1bbb854814e06d240bd32a63
  | 7, 0 => 0xef1d8f74a6db65159ea5623e91edaff8743552236b3ea21163fab46e635d6ed160b05f565f4485972faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc0100c430080400c0100
  | 6, 0 => 0xc000000000008404000610100000000000000300000000000e1010000000400c41020031040400000000004840400c0100000000080000001
  | 7, 0 => 0x1000000080000002000000040000002000000080000001000000080000000000000000000000000000000000002000000080000002000000080000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 112), (49, 51), (49, 53), (49, 113), (52, 53), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 49, 52, 52, 52, 52, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 98, 51, 99, 44, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 50, 112, 51, 53, 113, 53, 54, 60, 116, 58, 60, 120, 59, 61, 121, 72, 80, 73, 81, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [78130410826824, 106838271084642, 47448137950252, 43015295095346, 57480070320228, 77095387744592, 62840391216181, 78199344877640, 106821010600546, 46344331151660, 106876925397092, 73852487740514, 77146863381832, 77129545763170, 43015295094837, 43015295224876, 77060964037456, 57480208069200, 62841300340786, 42980935356466, 78233352687714]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 7
  | 6 => 81
  | 7 => 575
  | 8 => 407
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xecd06a918ce0acf7808d764e6490574153088f6e47959cdd24d08519
  | 6, 0 => 0xc1b12858c09000e4bf4eab6bbc6688d1bbdf3272b90bafefb6953173b05e66f0adb525cca8b714caa3da7d74a34614d59c10f58b9b4d48ad991b729694105b5192df2afe87b359da869ef36285403852849b14d884730e92844aa27e7ce179037b7073f173b6d81c6d1feef7671bdde960921b78605e3c145df13d025cce0be85a4f1ffc59c4432b594311d4593e53a954ababc84c82ac444a219f004536117e414c7b4d3f8254213e587c2737c8b84c36a0c49c3192b9762f7076642868188f2432568e22cfaeb7223c27f422031d321f1804311f14fafc1df7785b1d3cb20619218dad15fd8e7214f493d6113629180fe430d20bfdee01041e5ac001c6b552
  | 6, 1 => 0xfddb5f44fb33d1fbf82040eff7260706f284d521ec7fa65ce6ae254be4728466e398693ae315fd22df4548b4dcda0d58d7052b34d12d4ba0cd443f56cc5deeccc25c66ba
  | 7, 0 => 0x1a3cd7d119f11f4919dea58d198ad642191b9f8b1885cd54179f56e0173fb09716d7bf6816d4325316ac241d165248d9163d2d1715e1007b15b1abb614e9bf2214742edb1384f3bd13608136132f3bae12a9864312456c1d12267b1d10c2f50510a1038e10820ec210048b0e0fb4034e0e150fb00dffa8a60ca25cb90b37ca880b36d09d0a8a9ccb0a5a52d60a35e04f09e815d909d6dd59098f4acd090bc3260909518d089a90f1087b508f080ed28007b3f6a5070c7cda0706b2c40585680904dec94f04cf7e760453a71602c7129702c0323a01db182601cc892a018665d40173efe301574ffd00ee7a9a00e3454100cb95c900bd3370008fd607008cadbf
  | 7, 1 => 0x36b585e236364f2936269e4a35dbc0e4338cd1a73375498132c06a0632988ce5328181fc323c2d9e31932a86303fa68f2fa440a72f0f61bb2ea2529b2e5488252d993d4d2d62ead42d0bae422d054bb12ce16d0d2cc663a72be8ddab2bd80c312bd5c8612b53b0b029e34875293bf0c229118cb728e73446289969d027a473212743af6f272ca486265d76572604191425b64e9e258e4f99252081eb24a7126b23daaaca2304fb0d22e00f7c22290fc9221de1df21b6d0cc21aef5ac211b53ae21146e2c20ae5540200418631f5c86281f58caf81f33d85e1ed15e401e40eba91df8bd821dc56f2a1cfaceec1c71e4881c2ddfdb1bf5e1041b594fd71a8ed1bd
  | 7, 2 => 0x56b3e7e0567d76b85670a319563011c7561afe2755f2262555ae46e1556ef3b35566d9d954d16d1a5402e19b528fa1ef5283bea751f3d5ae5171bdfd5149e0dc50447e7d4faf2aa94f7a0c0e4edfaee24e50438c4db334394c83a5fa4bec6c984bdc2bbb4bbd02394b4d97c54afd6da54ab5ff314a6df793496638ed491384b748471d1647c2e0ae4640fdbc45d8cf74459b451e4458a08643ea1d8f433ac4fe428bfec141af5a81416478b3412ec8843fe026c93fc5c2233e9e3d9f3e59480b3dbcd7213dab0aa53cf23fa03c2e3a943bcbb1963bc32dcc3bac22e33b93fa653af7f12a3a7f4e393a292a32390150a3380140bd37ccf3823770dabd36c2c610
  | 7, 3 => 0x708c04e07069c3227063380a7001a38a6f620e026eb8d1a76eaa9c526e93a4626cf2899a6ccbae7c6cc13a4b6c7422766c5f0b096b704acf6b34f9f16b1de3326a9842116a062f5d6937a9b76884795d68825ff867f50e0767ed2e8267828600674794956714e3fa66b90421669967ef65c90ccd6599a71c6566451d649f9cbd644c99156412c20e6403b65763d279b563a10d956368653462e8142261b207b2603392ad5fe5c8375f57bf115ded0e415de5ef405d8ee80a5d557ca95cd8755f5bf9ce315b2f385c5b21f82e5b0e71645aef47fa5a9d9cf05a7d058d5a7aa17659b96e7758bd71e3584c301f5843081a56ef226256e1778d56cf2e8f56be6d8f
  | 7, 4 => 0x8dc0145e8da333cb8d32f1478d1a424e8cb338408c1fe3e28bffee198bbd28898b6ea78d8b25766d8ab0e49f89e0e4fd89931a878891c55588856b3a875bae1686fba0df86815118861c2e0f85af16cb84a63bd9847892e483ad5b25834dc402833e132281e9e95c81c1eef58191f8fd7edf79a77ebd748f7eb5b3787e0913087d9e90e37d0d2faf7c06d0a07bbd82d77b8131bf7b5f54757b205a2c7acfe91f7a5ea1907a3be3f4799459167923b56e78adaf3c786ac26e782cf90777f13b08770b5dba76f2570576ed9d26767f722f765d3c6c7473effc743459d673fcdb2e73803e2a72c0a34f727c228271d4fb0671b80ab4713c407e7126117f70d40c7e
  | 7, 5 => 0xacc4bd5cac65e7a8ac1622fbab980e90ab739c09ab4f7075aa98bc22a9f41e6da9de09e9a8e27163a6f2f3bca6a2b598a6971700a641fffca610798ba5ed39f8a5ecd2b1a5df2d46a5a566b9a5034202a4b5778ca385af78a2ff17c2a2d0fb92a23c358fa1ff4b3ca1bba7cca0c698b29fee25ea9fe3b1b99f9ce0299ef1b5419e5b90519e5a14da9e4b06549d8d93ed9d12b76f9d0baa739ca3790a9c8253ef9b0e5f319a8db0ae98deb09c98dce247983f724e96c5f82596c3850396416d52960ed4269594c7c5946cd41593cbe0d29248a43491e919b991d10b01910866ae90faa97290864efd90243caa8fe80ac78fd751e68f0c4d9d8ec594d28de4625f
  | 7, 6 => 0xc5330afec5321e52c5186684c4a44610c44e8db7c42598aac3b495f9c3aba13ac366cb83c3376a2fc24298edc1dcdf04c1a826a6c10feb56c0c99b53bf83f7c1bf7ad17dbf74741ebedf9ff7bece5cbabea80c7dbe86551cbe844f39be5d8846bd816734bd7d5e91bcf52ed7bc464da1bc21c0afbbd7c7acbbc40b66bbb2d512bba7e2a8bb0ccadcbad5d148baa00935b9f8178bb9a4f6d3b7ee2817b7c8b347b7c2403cb67ec999b6608a90b626b18ab5c516d5b5a3bbd3b57cd63cb55bb435b532e75fb3c35d09b3532f07b30ac071b2d23b4ab20d124ab12eba5eb125e16caff5525cafe89d7eafc50867afa095e0aeb1f0d4ae2de2e9adbefb81ad5428b2
  | 7, 7 => 0xdd008157dc44bed7dc2eb288dc203b73dc198727db2d4183db2135bedaad887cd9f0ae11d9c529f5d895c88ed82b1f97d7f3cddbd7f3419cd72631afd5fe0f03d4f3ebffd4550fcad44bf036d43ee6d4d411b917d40d082cd3dcf19fd34c6c91d27663d3d25ed2d9d240b5b8d19027c3d182e795d16d7dc2d0e7b0b4cfe00e55cf8fac33cf8c4939cf6442f3cf38cdaacf007eb0ced644e2ce973472ce6c3306ce4969fcce30afc8cd9a948acd443f56cd2dcdf1cc9c318dcc478247cc3ff22ccc057ca9cb761153cb214f4fcb03894ccad384d9c98542edc945605bc8c84686c7d2ad64c793c55ac6a56de4c67f23bdc661a852c58aa381c56630fac537b917
  | 7, 8 => 0xff2f85a7ff0e5f39fc792c06fc5fb3e8fb16da05faffe4f4fac76612f9573119f8b68fc1f8b350f3f822de5cf7ae3510f7a0f4e2f7481018f6fc0241f4d1d519f3a53ff6f1e5d68df1a6c6a7f1814993f17fffb4f0b3f493f0343b8cee0f2c2aedc8dd90edc280a3edbdd211edb1d2a7ecc76e41ecc37b31eb477ce2eb05faafeab89a10ea72fa38ea010cc7e9d2a346e984d8d0e8b96856e8aa65b2e8555ecde83bfeede7f9ecdfe75a83ace5abbc3ae592816be512fc49e44858dae441dd62e4281d62e3fe676ce3e02e5be329c42fe31ab5a9e1e899f6e1db59c8e08e32fbdfc005fcde50faa1ddae5ff1dd8dea65dd5f9754dd596074dd5737c6
  | 8, 0 => 0x33af252d333debc0331bd8e2316461b031604e142fb4642a2f822b562ecb0af82e5ad0f42de250752d3767d92cfa0dc62b61d0852b1fd48528c7ba9326c7b76426bb18582603f20d25050bbd24582c842356b2fa210bef7d20e98c7920d53b2f20d44a152073dbac1f1de2f31ebe6d631cf51ab41ca7503e1c92f1f71a69146e19056fde188bc8eb183573b717beeb92179e92531634e8be15ecdf7b14e4c63814d87607143b447a13e03d4013b0aa6912034bf41134d98b10cf47f7107bd7e2100673930f5129f60c995b070c7be21b0c6a0e1c0c5d09e5090539cd08acfdab07778738072f7f9a0706b2c404e2615e039fa6b5030285c30207384501203cb5
  | 8, 1 => 0x5e10b92b5df314645d220a4f5d17af7e5cf92bd15c5e68305c2e1e3b5c09abb45bbbe13e5b104e755abc8ed05a4f1bf45a3189ca59e3bf5458afec95582b812f56bc14ea5627727b554b873752f4ce4052c74340527b426652564fcc51fdb13b5184b1504fd860234f67b15a4ef8d9b44db846f84d5b0f1f4bc1e32f4b7de22049f6a9c14974c04748c49ed0485d3356479eb2bf479b573f4750e8494747e7a84729fcca454ab35b451c491b4210a9cf416b83fa4129e34b411db98440bb73743ee651823ea9d6383e70b6583e01a1153d4090303b256fed3a292a3238b59803379bce5137933a553758d8c136703f89360b263134f2412834ee810e3415ef49
  | 8, 2 => 0x8335bccb82912c5380761e008028538a7f4e6f717edf79a77e64327c7e439ce07dbe67387cc55b347c9d6db97be6454e7b6994847b4f81ea7ae5581c7a915ed17a4a86af7a00961c796de2c778bbf1df7824a817781bbe887761408c7656ba3b75ae762f7432ac4a741e585273fcdb2e73d65445739aba4d72e839917238ba207014b70e6ece9a516deb298d6ddf9bf86dd143dd6dc9ac696d7021b16aef6af06aad1ab56990f250698745fb694327da6810f87c66a00faf6633c4bb65a3f96a648b31c763e72fb76256236e61da8d7c61c4ca0961aab76f619d587e6176ff9361437d3a60de9ed75ffebdc45fe8db155f42f66a5e76f40d5e76281e5e292997
  | 8, 3 => 0xaba938e9aaab0016a90a9eb1a7c9a9c0a7451c10a6ca2c42a6132c8fa2dc573ea2816e63a22ad984a1227608a0580e3aa01ea3699fdffdca9e57715f9ddc40279d7dd3be9d74f3089d4346a79cf57c319abe4f199a24df759a1ae87b99f3538199563c299953801d9856c76d976f1083973ed5bb971b78fa971576b3961097e39579d74f95244d06948b2054943c37c093ef512a924c0e4490ca03d59089b0019016997d8f76f72b8e446f9c8e2a5d028d9f7cfb8d7050208ca426748ca08ee28bf8ef468af699a08a31c07588895147873a781286b12f5d869920c38679d8ee866762fa863e8dca8494356b846c584a84554d61841082cd8379858d8366f5eb
  | 8, 4 => 0xcfa4cb5dcf7e006acf56029bcee4c0d7ce2f4783cdfdc547cd6a2309cd1adb1fcb9ed109cb510693cb10881bcaa8a944ca6f605dc9c2ec3ac9a9074bc963e4c0c95ae30ec949d226c93813c2c92832a7c8056c20c78ef939c74fc98cc647bb61c6160ec4c57e8c6bc4c3a943c3a8c66bc3951c46c24a4dcbc2054b3fc1d0a481c1162fb5c01f313fbf258e37be9151c1be47eddbbceb6dddbcb08eaabca76cc7ba7e2584b94a71c2b7f3667ab7304f88b6e81122b63c66bbb574d8fab4e46663b4ca53c9b3a73663b2f97e81b2eae545b2aee19fb270e6dfb1b9b89cb1969067b1835a13b12b8a76b0ba412eaf3dcd76af29480ead512624acf5c393ac857047
  | 8, 5 => 0xf5d284e5f589f083f4e5aef1f4d26aa8f43ab31cf43262c4f2d80fa1f2301733f1551f9cf062e301ef463ff4eef0d408eee682d4ee4e9137ee18f3a5edc22ff3eb9a0147ea35130de8975068e8509b6ce81538b7e7ab06f8e6c9add1e6b6c017e65117a9e5ca1755e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e231d891e1e9a166e19a597ce08b28c6dffc3c88dfdbee33dfae7212df333469deea97d0ded08536dd999779dd2676c2dc73032bdb9cc1d4da67937ed9997548d980a4dad92f797bd76b586dd7575791d744e4e4d64c5e49d553ab03d4f48d21d4950c5cd395ba5ad382f9b6d303e22ad2ef3c3dd2093797d134612bd1300d07
  | 8, 6 => 0xff27f417feb4916afe9888c1fe1aa226fd6648a9fcfd74c7fc6c8787fc519ce6fc481500fc1715cdfbd7cab9fba678c4fb615ed6fab63cc8fa7fc083fa3b72c5f9eda84ff855826cf81e769cf7705476f6d70d67f68942f1f5fca222
  | 9, 0 => 0xf7e6f7f4f1b3c92fe0183b01ddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eb34acaf8ac905a35aa83b7faa71f529c904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb0136c21e2330be63352efa42272a92cbe41b37b02519d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e003030303ffffffff03030303ffffffffff00ff00ff00ff00ff00ff00ff00ff00fcfcfcfc00000000fcfcfcfc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000eeee0000eeee0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ffffffffffffffffe0e0e0e0e0e0e0e0ff00ff00ff00ff00f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 0, 2 => 0xcccccccc00000000cccccccc00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000fcfcfcfcfcfcfcfcecececececececec0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00fffcfcfcfc00000000ecececec00000000ffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a000000000ffffffff00000000ffffffffeeeeeeee00000000eeeeeeee00000000ccccccccffffffffccccccccfffffffff0f0f0f000000000f0f0f0f000000000
  | 0, 4 => 0xffffffff00000000eeeeeeee000000000f0f0f0fffffffff0f0f0f0fffffffffffffffffffffffffaaaaaaaaaaaaaaaaccccccccc0c0c0c0ccccccccc0c0c0c0eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0ffffffff00000000aaaaaaaa00000000fcfcfcfcf0f0f0f0ececececa0a0a0a0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 5 => 0xaaaaaaaaffffffffaaaaaaaaffffffff03030303030303031313131313131313fffffffffffffffff0f0f0f0f0f0f0f000000000ffffffffffffffff00000000ececececfcfcfcfcececececfcfcfcfc00000000000000005555555555555555f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f11111111111111111111111111111111
  | 0, 6 => 0xffffffffffffffffffaaffaaffaaffaafffff0f0fffff0f0fffff0f0fffff0f03333333333333333333333333333333303030303030303030303030303030303ffffff00ffffff00ffffff00ffffff00ffffffff00000000ffaaffaa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffcfcfcfcccccccccfcfcfcfccccccccc
  | 0, 7 => 0xffeeffee00000000ffeeffee00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffff0000000000000000ffffffffecececec00000000ecececec00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffeeffeeffeeffeeffeeffeeffeeffeeffffffff00000000ffeeffee00000000ffffffffffffffffeeeeeeeeeeeeeeee
  | 0, 8 => 0xafafafafafafafafafafafafafafafafffffffffffffffffffff0000ffff0000ffffffffcccccccceeeeeeeeccccccccffffffffeeeeeeeeeeeeeeeeeeeeeeee00000000000000000055005500550055f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000fefefefefefefefeeeeeeeeeeeeeeeee
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a033333333333300003333333333330000cccccccccccccccccccccccc88888888aaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffafafffffafaaaaaaaaaaaaaaaaa
  | 0, 10 => 0xcccccccccccccccccccccccc00000000ffffffff00000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ccccccccccccccccddddddddddddddddffffffffff00ff000000000000000000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffffffaaffffffaaaaaaaaaaaaaaaaaaccccccccccccccccccccccccffffffff
  | 0, 11 => 0xffaaffaaffffffffffaaffaafffffffffcfcfcfcfcfcfcfcccccccccccccccccffffffff00000000ffffff0000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ff00ff00ff00ff00ff55ff55ff55ff5500000000fffffffffffffffffffffffffcfcfcfcfcfcfcfc0000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaa
  | 0, 12 => 0xfffff0f0fffff0f00000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f000000000fcfcfcfc00000000fcfcfcfccccccccccccc0000cccccccccccc0000030303030303030333333333333333330f0f0f0f000000000f0f0f0f00000000
  | 0, 13 => 0xfffffcfc00000000fffffcfc00000000ccccccccccccccccccccffffccccffffffffffffeeeeeeeeaaaaaaaaaaaaaaaacccccccccc00cc00cccccccccc00cc00fffffffffafafafaaaaaaaaaaaaaaaaa000000ff000000ff000000ff000000ffffffffffff00ff00ffffffffff00ff00ffffffff00000000ffff000000000000
  | 0, 14 => 0x55555555555555555555555500000000ffffffff55555555ffffffff33333333000000003333333300000000ccccccccccffccffccccccccccffccffeeeeeeeeffffffffeeeeeeeefffffffffffff0f000000000fffff0f000000000fafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 0, 15 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaffcfcfcfcf0f0f0f0cccccccc00000000f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfc00000000cccccccc00000000
  | 1, 0 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3cccccccccccccccccccc0000cccc00000000000000000000eeeeeeeeeeeeeeeeafafafafaaaaaaaaafafafafaaaaaaaa00110011001100110011001100110011ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff03030303ffffffff03030303fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 1, 1 => 0xffffffffffff0000ffffffffffff0000f0f0f0f0fffffffff0f0f0f0f0f0f0f0aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffff00ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffeeffeeff00ff00ffeeffeeff00ff00
  | 1, 2 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffeeeeeeee00000000ccccccccfcfcfcfcccccccccfcfcfcfcafafafaf00000000afafafaf00000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffffccccccccccccccccffffff00ffffff00000000000000000033333333333333333333000033330000
  | 1, 3 => 0xffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa888888880f0f0f0f0f000f000f0f0f0f0f000f00ffccffccffccffccffccffccffccffccfffffff0fffffff0f0f0f0f0f0f0f0f00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000f0f0f0f000000000f0f0f0f0fffffcfcfffffcfccccccccccccccccc
  | 1, 4 => 0x5555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0cccccccc00000000ccccccccccccccccffffffffffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f
  | 1, 5 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcfffffffff00000000fffff0f000000000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffffeeffeeffeeffee33333333330033003333333333003300
  | 1, 6 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f000000000ff00ff00ff00ff00ff00ff00ffffffffffffffccffffffccccccccccccccccccccccccccffffffffccccccccccccccccfefefefe00000000fefefefe00000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaaaaaaafafafafaaaaaaaaafafafafa
  | 1, 7 => 0xffffff00ffffff00aaaaaa00aaaaaa00cccccccccccccccccccc8888cccc8888f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0ff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e011111111000000001111111100000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000
  | 1, 8 => 0x33333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0fffffffffffffff000000000000000000ffffffffffff00000000000000000000ffffffffff00ff00ffaaffaaff00ff00ccccccccccccffffccccccccccccfffffffffffffffffffffafafafafafafafa
  | 1, 9 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000000000001111111111111111aaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f000000000f0f0f0f0f0f0f0f0
  | 1, 10 => 0xffffffffccccccccffffffffcccccccc00ff00ff00ff00ff00f000f000f000f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ffffffff00000000cccccccc00000000fefefefefefefefeaaaaaaaaaaaaaaaa
  | 1, 11 => 0xffffccccffffccccffffccccffffccccffffffffccccccccccccccccccccccccfff0fff0fff0fff0fff0fff0fff0fff0ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff00000000000000000000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcffffffff00000000ff00ff0000000000
  | 1, 12 => 0xff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000000f0f00000f0f00000f0f00000f0fffff0000ffff0000ffffffffffffffff00000000333333330000000033333333
  | 1, 13 => 0xff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffcccc00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 1, 14 => 0xffffffffeeeeeeeeffffffffeeeeeeee000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc
  | 1, 15 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffff
  | 2, 0 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fefefefefefefefefefefefefefefefeffffffffcccccccc0000000000000000ffffffffffffffffffffaaaaffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1c08030680140e040183000a070182c140050481c080303281c08030400140e040301400a040180802005
  | 6, 0, 0 => 0x48540e041001980e0401050360060381030230800180e180d0403e0060a81030010800180e040c05c440060a81c08021080180e041000c0c0060481c30170787d82a07020083c0060481c3a040c05d80e040e0403600603810041a0c80180e040c05c2c0060a81004140980182411010401e0e6
  | 6, 0, 1 => 0x3810062d0500183a040c05c260061601c08020803d80e04010ac360060381030171500182a070208018006038105210078018121502008021060381006021400180e040d0404c006038103027080018120702060341060481c08170789980e040c0904a0060a80802100f801808181203c26006
  | 6, 0, 2 => 0xa81c08061a00180e0410018360060901030170780182a330387020006038102e251300180e32020082e0060a81002101880181207020602e2560205c1e2609801812040c05c1e1360381060020d00180e180b8943e0060a81c082d0a00180e040c05c5e0060c05c1e1f0980182a07020085c006
  | 6, 0, 3 => 0x20602e250980182a07020702e006048540e040105180e3902008200060381006021c001812070200c040a6038dc08180b80180e041806034006048540e040e0418080200840360060384430170780180e03010283e00603810040a0280180e0401808340061b01c08030500182a07020706a006
  | 6, 0, 4 => 0x1c08030300140e0401828620060380c16100780182a040e040260061981c3a180b80180e3f02060200060a8104002008018120702060480f603810063e0780180e04010401e3d60381006021e00180e0410060340060a81c0810078ed80e040b83c4c006038e808030100182a070200c0c006
  | 6, 0, 5 => 0x8030102826006
  | 7, 0, 0 => 0x1c3a040106436007000540e04080a8620070005408020811c26007001180e040c05c1e007000540e0a080c43e0070001c040b0803c36007000540e040111420007000540e370206020007000540e040111020007000540e040104086007000540e041000850007000540e041683c6a427000242a07020082e257001042404010401e0e7000540e0401100200070001c04170787c36007
  | 7, 0, 1 => 0x1c0849080bc36007000540802080a8260070000008180b83c2600600054080f1a8c426007000543a04080c426007000540e040105c9e007000540e040103c9c0070001c04190787c36007000540e04011344a007000540e04010409800700054040a0807c260070012c0e040c0901e007000242a0702128200f70001c082d0c05c1e0070001c08490803c36007000540e040104090007
  | 7, 0, 2 => 0x540e040115020007000000e040c05c4a006000540e04128d462007001040e04010401e5370001c08020803c0a0070001c080208148360070001c08180b83c000e7001040e04250401e0e70012c0e040c02820007000540e04080bc62007000540e0401040a2007000d80e04018401e00700054200f1887c26007000540e37020086a0070005408180809426007000540e04011401e007
  | 7, 0, 3 => 0x540e580200820007000540e04100b4140070001c06020803c3e007001040e040c0401e0e7000540802128d426007000242a070202820317000242a0702008ae0f7000540e10128c43e007000540e0401808140070001c081805040360070001c08022b05c1e007000240e040105c1e1b7000540802080bc26007000540e040803caa0070001c3a040180820007000242a0708808200f7
  | 7, 0, 4 => 0x5408021c04026007001040e040115c1e0e7001740e04010401e007000540e042e03c6a0070001c080203040360070001c08020d04036007000240e04010641e1b7000242a040102820137001040e11010401e0e7000540e5b02008200070005404101287c2600700168820702008200f7000540e04168401e5970012c08180803c26007000540e041c04062007000540e042505c1e007
  | 7, 0, 5 => 0x540e0401028bc0070001c040a0807c36007001942a0702190200f7001040e040103c6a0e7001040e1d02008200e70001c08020803cc60070012c0e040c0404a007000540e043103c62007000242a040803c621370001c08020811c36007000cc0e040c05c1e0070001030100784c36007000540e040103cc2007000540e0405040c00070001cbe040104036007000540e0401100bc007
  | 7, 0, 6 => 0x1cd0040c0401e007000540e041685c1e4270005408100798026007000242a07020404a317000540e04168401e6770001c200f1887c36007000540e041806014007000540e3a0204062007000540e040c0641e0070001c08180809436007001040e020803c3e0e70001c0802080a8360070005408660803c260070001c080f1a8c4360070001c3a04080c436007000242a071b81004107
  | 7, 0, 7 => 0x540817078c426007000540e0408094c0007000540e0401040da007000540e040c1b01e007000540e04011884a007000540e0401040d6007000242a04010404a1370005408022f03c2600700008200f0f84c36007000540e04330404a0070005474040104026007000540e1d01040d4007000240e0401808200f7001a40e040c05c1e00700010040f1a84c360070007408020804c36007
  | 7, 0, 8 => 0x540e040803ce0007001bc0e04010401e007000240e0401028201b7000540e020c83c3e0070005408020813c26007000540e04011784a0070001c04101287c36007000540e040c04050007000540e04011b81e007000540e37020082e007000540e04248401e007000242a0702170200f7000540e1d02008320070001c0802128d4360070005466070e860200070005424040803c62007
  | 7, 0, 9 => 0x2408020803c261b70001c08660803c36007000540e1d020606a007000d80e040c05c1e0070005408020b89426007000002a0702070200060005466070e8086a0070001c08023986436007000240e040803c621b7001c80e040105c1e007000540e040c0901e007000540e042502820007000540e040b894620070001c08021c04036007000540e04011c46a007000540e04248405e007
  | 7, 0, 10 => 0x1c74040104036007000000e040180814006000540e04011e81e007000540e043c83c6a007000540e04238d462007000540e04011e01e00700054084a0803c26007000540e02080a03e007000540e042e05c1e0070001c08100798036007000540e0401040ee007000540e0401040ec007000540e040c03cea007000540e18078d43e007000540e04011d01e0070001c08023103c36007
  | 7, 0, 11 => 0x540e042b83c620070001c08490c0401e0070001c3a042484036007000540e04081f062007000540e370207020007000002a070200828006000540e04250404a007000540e0401040f60070001c0817078c436007000540e5f0200820007000540e041682820427000540e041006014007001040e040105c1e0e7000242a0702008320f7000240e04010404a1b70001c08022f03c36007
  | 7, 0, 12 => 0x242a0702008d80f70004808020803c360070001004170784c36007000540e02079d43e007000540e0410008340070001c92100787c360070001c08020813c36007000540e0401040fc0070005422020803c26007000546c0702080140070001c08020506436007000242a070200820717000540e040c0402c007000540e1d02008ea007000540e0401040fa0070001c0849078d436007
  | 7, 0, 13 => 0x1c08020b89436007000242a070c0401e1f7000540e040104104007002040e04010401e0070001004190784c36007000540e04010586a007000540e20010283e007000242a070200820287000242a07020601e357000242a070e8103010700054082d0803c26427000540e0401041000070001c0819078c436007000242a33038740410700054080a080c426007001fc0e040c05c1e007
  | 7, 0, 14 => 0x540e3f0200820007000540e040c04044007000540e04438401e007000242a07021e4200f7000540e04168404a427000242a07020408e317000540e04078d44c007000242a0702008480f7000540e02080583e007000540e040c2181e007000540e370204062007000242a07020090a107000240e04010602e0f7000540e040115c4a007000540e040821062007000540e040104106007
  | 7, 0, 15 => 0x242a070103c6a1f70005466070e8082e007000240e04248401e1b7002300e04010401e007000540e0401050200070001c08030803c620070001c08020c06820007000540e0401041160070001c08020803d140e70001c08020c894360070001c08020822436007000546e040104026007000242a070e81004357000540e8802008200070001c084a0803c36007000540e040105ce2007
  | 7, 1, 0 => 0x548c04010401e917000540e040103d20007000540e180b83c3e007000540e04010886a007000540e04011cc320070001006020803c260070023c0e040c05c1e0070001c08180803c360070001c088e0803c36007000540e1d020602e007000540e042e02820007000540810128c4260070001c08200180814007000540e04010411a007000540e040811cc0007000242a07020081e757
  | 7, 1, 1 => 0x1c0803010404a007000242a0702008201670001c080a080c436007000540e040825062007000540e041000870007000540e043c85c1e0070001c08022b83c36007000540e040b91c62007000540e02080883e007000000e040c0901e006000540e04498401e007001040e0401028200e7000242a0702080040a70001c22020803c360070001c0818080bc360070001c0803012481e007
  | 7, 1, 2 => 0x540e042e0404a007000540e040803d34007001040e04010402c0e70001c08020b83d320070001c0802178d4360070010408020803c260e7000540e04012601e0070025c0e0401040440070001c08490b83c36007000540e04012582000700010040a0804c36007000242a07020401e267000540e040803cc0007001040e040803c620e70001c08024a83c360070001c082d0803c36427
  | 7, 1, 3 => 0x540e490803c3e007001040e04010404a0e7000242a07020090c0f7000540e040803d3a007000242a07020602e0f70001d3804018081e007000540e3a02080040070001c08490c83c36007000540e0401028320070001c6e040104036007000540e044d8401e007000540e042483c6a007000540e1d0212420007000240e040c05c1e0070001c04101787c3600700010200f1884c36007
  | 7, 1, 4 => 0x242a07020094a0f7000540e040c06820007000540e040b83c4c007000540ea40200820007000540e04518401e007000540e040128820007000554204010401e007000540e040c83c620070001c08180803d400070001c0810128c436007000242a070200820227000540e040105c2c007000540e04010413e007000540e04169781e007000540e04010413c007000540e043c9b01e007
  | 7, 1, 5 => 0x540ea90200820007000242a070102c200f7000240e04010405e1b7000540e18050403e007000540802081c426007000242a070105c1e1f70005466070e840620070001c085c0803c36007000540e043603c62007000540e040103d50007000242a070e81004177000540e04010414e007000540e04168409e007000540e04010414c0070005408020c83c260070001004101284c36007
  | 7, 1, 6 => 0x540e04012b01e007000540e040111c6a0070a8cc8c04010404a008000540818078d426007000543a040c04026007000242a0702124200f7000540e040105c44007001040e040c05c1e0070005408021c00420007000540e043c82820007002ac0e04010401e007000540e04080a062007000540e04010644a007000540e040104112007000540e040c04054007000540eaa010401e917
  | 7, 1, 7 => 0x540810238c4260070001c08020803d5eae7000540e04010a86a007000000e1d020602e006000540e1d020d462007000540e040c0405e0070001004180b83c26007000540e04011b04a0070001c084905040360070005430100787c2600700054080200a4820007000540e04470401e007000540e041203c62007001040e0401040440070001d5a04010401e007000540e020d0403e007
  | 7, 1, 8 => 0x1092100784c360070001c08020c05c4a007000242a070206014107000540e040e0404a007000540e04588404a007000540e18080943e007000543a04010d4260070001c08020b8bc36007000540e02080a83e007000540e04079d462007000000e180b83c3e006000540e0f1a8c43e0070001c0802082c036007000540e040c0946a007000540e0401040f80070005408790803c26007
  | 7, 1, 9 => 0x540e02080bc3e007000540e04050404c007000002a07020800c0060001c08025983c360070001c08b201028200070001c08020c8bc360070005466460e80820007000540e04010bc6a007000540e041002862007000540e043c8404a007000540e042485c1e007000540e040c0e020007000540eaa0207020007000540802079d426007000540e04010904a00700054040f1a87c26007
  | 7, 1, 10 => 0x1c08023603c36007000540e040c1881e007000540e04248641e007000540e0401094ea007000242a040c0401e137000540e02128d43e0070001c080239840360070001c084908094360070012c0e040c03c6a0070005408200102826007000540e040104108007000540e04012d01e007000540e040805862007000242a07020080c1070001c0802081c436007000242a070200834107
  | 7, 1, 11 => 0x1c0802080a0360070001c08b8010401e007000242a070e81020317000540e04010504a0070005466071d008200070001c0802082dc360070001c0818078d436007000242a0701028201f70001c3a040c04036007000540e04012481e597000540e040109c2000700054080208058260070001c08b60c05c1e007000cc0e1d0104036007000540eb5010401e007000242a070200820477
  | 7, 1, 12 => 0x1c08790803c360070001c0810238c436007000242a040103c6a1370001c08021203c36007000242a1d0200820137000540e040104174007000242a070803c621f7000542404250401e007000242a0702060202570001c30100787c36007000540e3a0206020007000540e021c0403e0070005408100789826007000001207020602e0f6000242a070203c6a317000540e040104172007
  | 7, 1, 13 => 0x540e04600409e007000540e04080944c007000540e320200820007000540e040808862007000242a020803c3e137000540e04010417e007000540e04078d4c0007000000e040c06820006000540e1d02040c0007000540e04012f84a0070001d54040c05c1e007000000e040b83c4c006000540e045e8401e007000540ebc010401e007000540e044303c62007000540e045d82820007
  | 7, 1, 14 => 0x54080208088260070001c0802079d436007000242a07020084a357000540e04010401ec47001040e04010401ec370001c040f1a87c36007000540ec20200820007000540e040104128007000540e10079803e007000540e040105c8e007000540e04013041e0070005424040c0401e0070005408180b83c26007000242a0702008202f70001c0803168401e0070001c3a04010d436007
  | 7, 1, 15 => 0x540e042482820007000242a0702008701070001c08200102836007000540e17078c43e007000540e040103d8e007000540e04012184a007000540e04010418c007000540e040c05c4a0070a8cc8caa010401e008000540e040803d8a427000540e040105c54007000242a07010404a1f7000540e0408210c0007000540e1d0205c6200700024960702060200f7000542411010401e007
  | 7, 2, 0 => 0x242a0702198200f7000540e040103020007000540e040104196007000540e04010419400700054040b0803c260070001004101784c360070005424020803c3e0070005404170787c260070001c080208058360070001c08490803d32007000540e040104192007000543a040105c26007000242a0702320200f70001c0810178c436007000240e040c0401e1b7000540e040113c6a007
  | 7, 2, 1 => 0x540e020b8943e007000540e020803d9c007000540e04010419a0070012c0e040c05c1e007000240e040103c6a1b7000240e1d02008201b7000540e042515c1e007000540e0418008140070005408490803c26007000242a07020401e607000540e042e1881e007000540e040102868007000540e040104198007000242a0702008c40f70001c08100789836007000540e040105c5e007
  | 7, 2, 2 => 0x1c0818083441e0070001c08020808836007000242a070205c1e317000540e04011cc20007000540e040c15c1e007000540e04248404a0070001c08024303c360070001c08180b83c36007000540e042503c6a007000242a0702008bc0f7000540e04012cc1e007000540e0401041a0007000240e020803c3e1b7000540e04010645e007000242a071d010041070005408020803d9e007
  | 7, 2, 3 => 0x5466071b80820007000540e020803dac00700355a80702008200f70001c3a040105c36007000540e040b83cc00070005466360e80820007000540e040d04062007000540e0401041a6007000540e040103da40070001c08180c83c360070005408180504026007000242a1202008200f7000242a040105c1e137000540e04010416e007000242a0702008204f7
  | 8, 0, 0 => 0x1d3804010401e1b004000001503810400205001c0015038116c180803c01000048540e040105c1e008000540e040102820002140002a076c8100410078020001503811b0020803c010006b8540e040c0401e008000002a07020081e750038000015038081e350f801c00000381092100786c00e000a8d80e04010404a008001a40e04010401e1b00400000150387408021a801c00150381004190803c010000a81c08020803d5e008
  | 8, 0, 1 => 0x35c2a07010401e1f0040002a0755010301007802000000a81c08100789800e000a81004100784c00428000540e04010401e0061c0002a3303aa8041007802000090a81c08020803c630000a81c08020803d400080035c2a070e81004100040000e0401060200f0d80200009208540e04010401f000000540e04010402c00700055b80702008200f004001b615038100410078020001503810041007b6801000000242a0702060200f7
  | 8, 0, 2 => 0x1042a07020082e0f00400012156a01c08020803e0001503aa80802078d401000478540e040803c62008000002a07020602e0f0038002adf03810301007802000150381004101280085000328540e04010401e00800000121503808200f0fb8002a0702009bc1007802000150381004100798001000478540e04010282000800000121503810040f1ab80000090a81c3a0401041c001503b74082d0803c010001b01c08020803c36008
  | 8, 0, 3 => 0x2a070105c1e1f0038011e1503810041012802000090a81c080205040010000ab7c0e020803c3e00800054663602008200f0040002a071baa8080208002000000a81c3a040105c00e0004b5c2a0702008200f8000540e04100401e31004001aa1503810041007802000156f81c3a0401040010000a81c6e04010404a00800384121503810041007c0002a0702008200f7000200015038100417078c401000000540e040104044007
  | 8, 0, 4 => 0x25c2a07020082025004000121503aa808020803e000090a81004100784c010000a81c08021c24820008000540e041000820250040002a0702060200f0d802000000a81c08490803c00e00048540e040803c62008000540e04010401ee20040002a07020800492078020001503810041007b14010000381004100786c00428000242a0702008c81007c000961503810301007802000000381004101786c00e000a81040020803c26008
  | 8, 0, 5 => 0x2a0702060141000380000090a81c08020b83dc008f0381004100786c01000738540e04010401e008000540e040103c6a1b004000121503810041012802000150387408020806c010000a81c08020803dcc008000242adf03810041007c000961503808200f0f8020001503811ca020803c01000720540e04010401e0080012c2a07020081e350040002a0702008200f450020004b0a81c3a040104001000718540e04010401e008
  | 8, 0, 6 => 0x540e04010401e0029c000001503810041023801c00000a81030100784c00e00208540e040803c620080001c0820010401e1b004000001503810040608001c00000a81c08020d04000e000a81c082d0c0401e008000540eaa020082e0f004001d215038100410078020001503810040a080c401000740540e04010401e008000548c0702060200f004000821503810040a080020001503a7008200103c010000a81c04100787c36008
  | 8, 0, 7 => 0x548c07010401e1f0040002a0702008200f1a002000090381004100786c010000a81c08180803c000e8000540e04010401eea004000001503810041015001c00000001c08180b83c00c00000540e04078d462007000002a070e8102031003800124b0a81c08020803e0001502008200f1884c01000000540e02050403e007000548c07020081e350040002a4603874080208002000410a81004100784c010000a8d80e04168401e008
  | 8, 0, 8 => 0x54fe0702008200f0040002a070200820251880200015038b404100787c01000208540e04010404a008000002a040103c6a130038002a076e810040f1a802000150381004560803c01000000543a040104026007000242a0702008200f0dc001d615038100410078020005a0a81c08020803c01000000540e10078c43e007000540e0418008200f0040002a07020b4040f1a802000000a81c08180809400e000a81c3a041680820008
  | 8, 0, 9 => 0x121503810040a08380000150380820250f801c004b0a81c08020b83c010006b8540e040803c6200800054660702060200f004000004b03810301007801c001503808200f0f8001d000000540e04010946a00700055da0702008200f0040002a07020081e350003a0001503810200f18801d90000a81c3a0401040000e8000002a0702008202f0038002a0702008200f350020000702008200f0d8015d0000005404100787c26007
  | 8, 0, 10 => 0x546607020081e35004000d215038103010078020000702008200f1886c010000a81c0802083441e008000540eaa0200814100040001215038105a020803e000410381004100786c010000a81c08020803c0091800000121503810200f18b8002a07020b4200f0010a000150381004170786c010000001c08180803c36007000242a4603810041007c001ae1502008200f09802000000a81c08021c04000e000a81c0818490401e008
  | 8, 0, 11 => 0x242a0702008200f0740002a0701248200f0f8020000003810040f1a86c00e000001c3a0401040360070001dde04010401e1b004000001503810200f30001c001503874080249040010000a81c08ee010401e008000540eaa020401e31004001ae1503810041012802000150381004190786c010152301d5404010401e00900000121502008200f09b800121503b7408020803e000000a81c08660803c00e006d8242a0702008200f8
  | 8, 0, 12 => 0x12c2a0702008480f0040002a07020b404170780200065048540e04010401f000000540e040b83c62007000540ef102008200f0040002a4603810041707802000157801c08020803c01000348540e040103c6a008000540e9c02060200f0040002adf03810200f1880200000048540e04010404ae00000540e04011781e007000000e020803c3e1b0038002a3303a70041007802000155501004100784c01000000540e3a0200820007
  | 8, 0, 13 => 0x540e04010404a220040002adf038100410128020004b0a81c08020504001000478540e04011881e008000242a3303810041007c001ae0702008200f0d802000151b01c08180803c010000a81c0820168401e008000540e04010401ef20040002adf03810049207802000000a81004170784c00e000a81dba040105c1e008000002a0702008204f0038002a070200c0410078020001503aa8080208094010000a9c80e04010401e008
  | 8, 0, 14 => 0x1c08020803c369900400082150381004100783a000151b01c0802078d4010000a8d80e1d0200820008000540e0401028201b004000961503810200f18802000000481c08020803c36e000a81de804010401e008000540e04010401e00574000820702008200f0003a000090a81c0802490401f000000540e040105c4a00700354121503810041007c001e6150381004100780200015038100418078d4010000a81c08020b83c000e8
  | 8, 0, 15 => 0x540e04010401ef6004001be0702008200f0d8020004b0a81c080208094010000a9fc0e040c0401e0080001c0849010401e1b0040002a33038100417078020001502008200f0986c010000abd40e04010401e008000540e0418060200f0040000eaa02008200f0d802000151b01c04100787c010000a81c0810078c43600800024d21503810041007c000961502008200f09802000000a81c084a0803c00e000a81c08022f0401e008
  | 8, 1, 0 => 0x540edd020081410004001f00702008200f0d802000690a81c08020b83c010000a9180e040803c62008003dc2a070200814100040002a0777810041007802000e7048540e04010401f0000a81c082d0102820008000540e6802008200f0040000015038105a1007909c00090a81c08020c0401f0000a81c08020809436008000002a070202820310038002a4603810040a08002000000381004170786c00e00048540e9c02008200f8
  | 8, 1, 1 => 0x540e04010401e007640002add02008200f098020008f0a81c08180803c010002581c08020803c36008000002a071b81004100038002a0416808200f098020001503810040a080001d0000ab500e04010401e008000002a040803c62130038002a07020081e350010a000157c81c08020803c010000a81c082d0803c62008000242a3603810041007c000d24103810041007802000000381004190786c00e000005408020504026007
  | 8, 1, 2 => 0x540e04012d8200f0040002a076e8100410128020001503810041007801f90000a81c08200c0401e0080005408020803c26000740002a07020401e3130002000157d81c08020803c010000001c0803010401e007000540e04168082025004000d21503810046c07802000fa0a81c08020803c01000000540e040809462007000540e04010602e0f0040002a07020401e310003a000e10a81c08020803c010000a9180e04010404a008
  | 8, 1, 3 => 0x2a0702170200f0038011e1503808200f0f802000151b01c08200803c010000381004190803c36008000540e04248401e1b0040000e04010401eaf0d802000151981c080205040010000a81c08021c028200080023c2a07020081e350040011e150387408020800200015038100410128a8010000a81dfa04010401e008000548c07020090c0f0040002a3603810041707802000150381004100b0001d0000005408020809426007
  | 8, 1, 4 => 0x540e20010401e1f0040000007020401e310d801c0015038112410078c4010002301c08020803c36008003fc2a0702008200f004000004103810041007839c00150387408200104001000208542404010401e008000540e04010401e002cc00000070200814100d801c00090a81c08180803c010000a8cc0e040803c62008000242a0702008200f214000d21503810f21007802000157f01c08020803c010000a81c080208094000e8
  | 8, 1, 5 => 0x5600070200820250040002a33038100410128020001503810043808094010151981c08020803c000e9000242a07020081e350040002a0716808161007802000090a81c3a040104001000348540e040803c620080000008020803c261b0038000edd02008200f0d80200015038e8080205040010000a81004920803c260080035c2a0702198200f0040000e0416808200f0d802000150381092020803c01000348540e040102820008
  | 8, 1, 6 => 0x540e9c020401e310040002a0702008300a08002000000a81c08020c83c00e00038104003010401e008000000e04010404a1b0038011e1503810b81007802000157c01c08020803c010000381004100786c000e8000540e040124820250040002a07020082e0f0010a0001503810041007800cf00004a3c2a0702008200f8001042a0702128200f004000d21502008200f09802000150381004100780203000048540e020803c3e008
  | 8, 1, 7 => 0x560a0702008200f0040002a0401060200f09802000410a81c08022b83c010000a81d3804012481e008004102a0702008200f00400000151981c3a0208001c01030a81c08020803c01000208540e11010401e008000553804010401e130040002a3603810040a08002000090a81c0820010401f0000a81c09020102820008000002a070200820710038002a3323010041007802000690a81c08020809401000208540e040c0401e008
  | 8, 1, 8 => 0x540e04010404a4f0040002a07020081e3518802000150381004101786c010000381004920803c36008000560c0702008200f0040011e4103810041007802000000a81c30100787c00e000a81d3804010404a008001042a07020081e35004000821503874080208002000000a81c0802080a000e00478540e040105c1e008000cc0e04010401e1b004000001503810300f1a801c00000a81c3a040c04000e000a8d80e040803c62008
  | 8, 1, 9 => 0x1503810f21007801c00150381004180809401000000540e040811c62007001042a07010401e1f0040002a0702300041012802001070a81c08020803c010000001c08020c05c1e007
  | 9, 0, 0 => 0xa81c08020803c004280a8d80e04010401e0080a81c08020c0401e0080a81d3804010401e008348540e04010401e0080001c08020803c360070a81c0802490401e0080a8cc0e04010401e008000540e04010404a0070a81c08020803c000e80005408020803c260070a81dba04010401e0080a81c082d010401e008000540e040803c620070a9180e04010401e008000540e040102820007
  | 9, 0, 1 => 0xa81c08020803c36008258540e04010401e008000540e040105c1e0070ab7c0e04010401e0080a81d5404010401e008000242a0702008200f76b8540e04010401e008000540e020803c3e007000540e040103c6a007000540e1d02008200070a81c08020803c62008208540e04010401e008000540e040c0401e007048540e04010401e0080a81c0820010401e008478540e04010401e008
  | 10, 0, 0 => 0x540e04010401e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0x3fff8000003ffffff800007fc000000000ff81f807e03f03ffffffffc3e078000fffffffffe00000007e00ffc0007ffe000fff000000000f07e1fffc000000000007ff800078000ffe1fe07f03fc00000000e038000000fcfbf7c001fffffff80000000000000000000
  | 0, 1 => 0xf0e38e3380e719c733332cd96657f80000000000000000000000003c3fe3fc0000007fc0fc03f01f81fffffff8000003fe07e01f80fc0000000000000000003fc00007f8787fc7f9c073fcff9ff9f7efbf380000000fffffffffffffffffffe01ffe000000003fe07e01f80fc0
  | 0, 2 => 0x7e1f83c0000000007ff1c719c0738ce39999966cb32bfc00000ffffffffff000000000001ffff80000fc3fe7fe79fbcfccfffffffc0007fffffc0000007ff80000001fffc00000000000000000000000fc01ff8000000000000001f81f80000fc3f07f879e3cf0c
  | 0, 3 => 0xfffffffc0ff801fffc000fff800000000000003f0ff9e0000000003c38e38cfc39fff1ccffff365ffe01ffe0000000038e07f81980ff000fffffc0000000003ffffffffff8000001c073fcff9e000000000003fffff0001f87e0ffffffffffe000000001e0003ff80000000000
  | 0, 4 => 0xff00000380e7f9ff3c0000000007ffffffff87fff001ffffffffffffffffffe039c671cccccb36599401f80000000fc3f07f801e00f00f0ff800380e7f9ff3ff00fc07e07f800001c0738ce398000000000003ffc000001f87fcfcc0330198001ffff801e0fc3ffffff9ffcffc
  | 0, 5 => 0xf0ffffff80e719c733fffffffffff80001ffffc0f0060061810c0cffffffff03c0007ff0ff03f81fe001fffffffffffffff800000000000ffffc00007e1ff3fffcffe7fe000000003f8c731c666669934cd400003ff03c0007ff000fc07e01e1e00e018fe300c0180182041031
  | 0, 6 => 0xfffffffff0e7ffc733fffcd97ff807ff801fffc00ffe1ffffffffc3fc0fc0ffffe0781f00f0c3861e7fe00007fe1f03c000000600300300000003fffffe0003fffffffffff800001f873ffe3980000000003fc003fffc3fff800f00fc07e01e01f81f801e0fc3ffff879e3cf0c
  | 0, 7 => 0xf0000003f0e7ffff3c000000000007ff800000000fc01e007803c03fc000000000000000fffffffffe00000000000fc3fe7800000000000fff003f0fffe003c03f01f807f87fc7f9f873ffff9fffffefbffffc00000fc39ffffcf0000000001ffffffff01cff3fe7fe7dfbefce
  | 0, 8 => 0xffe38ffff0ffffc73f33fcdfe67fffffffffffc000001ffffffc003fff03f0e039fe7fcff0f3c79e19ffff1fe701cff3fe7fe7dfbefce000000000f180038cc000326800007ff80000000000000000000003fffffffffffffffff0000000001e1ffffe701cff3fe7fe7dfbefce
  | 0, 9 => 0xfff000000001c703300cc06607f800001fffc0f03e01e1870c00003f03f00001f87e0fc0c3061811e1c71fff01ce338e6667f9bfccffffff003fffffffffffc0fe07f8007ff800078000ffe0000000000003fffff03c0007ff0ffffffffffe1fffc6701ce338e666659b2cca
  | 0, 10 => 0xfc0fc00007e1f83c0000000007f800000078000ffe00000000003fc003fffc3fff800f000000000001f81f80fe3fcff1ff9fbe7df3dff0000000000000000000000000007ff800000000e381fe07f03fc3c38e38ce039c671cccccb36599401f81f80000fc3f07ffffffffff
  | 0, 11 => 0xf0fffffff0e7ffc733fffffffff807fffe00003f0fc1fe1e78f3c33fc00000ffffff80000000000000000000001e0003ff87f81fc000000000003ff1ffe38cffff326fff807ffffffffffffffffffffffffc03ffff000000000000000000001ffc71c67e1cfff8e666659b2cca
  | 0, 12 => 0xfff0000000000000000000000007e0000078000ffe1e007803c0003ffc00fffffffffffffffffffe000000001e0003ff87f81fc0ff000ffffc00000000003ffcffe7fe000000000003f0fc1fe1e78f0003fc0000ffffe0781f00f0c3861e7fe000007e1fffc0078000000000
  | 0, 13 => 0x3ffffe1fffc000000000007e07e00003ffffffe1e78f3ffffffe3fce039c671cccccb36599400000000000fc3f07f878000f0cfffffe3380e719c733332cd96657ffffffe000000fffe0000000003fc00000fffffffffffffc001ffffe000007fff0000000000000000
  | 0, 14 => 0x1c71cc7f18e638ccccd32699a807ffffe3f8c731c67fffffffffffc00000fffe0781f0000000000001fffff8000fc3f07f879ffff0cf0ffffff80e7f9ff3ffffffffff80000001fffc00ffe00000000003c3fff8ce039c671cccccb365995fe000007e1fffc007807e03f000
  | 0, 15 => 0x3fff801ffc3ffffff8007f800001c0738ce39999966c8003c38ff8fe039c671cccfcf3e79f7ffc71fff01ce338e666659b2ccaffe38fff80e7ffc73f332cd9667807ff8000003f0fc1e0000000000000000003c0007ff0ff00001fe000000000000fc3f078000000000
  | 1, 0 => 0xfff03c0f0001ffc3fc3fe1ff9807e07e00000000001e1e78f00000000000e039fe7fcffcfbf7df9dffc71c67e1ffff8e7e6659b2cca0f00700c0f180000c00000208007ff1c719c0738ce39999966cb32bfc0000fffffffffff000c00600601ffff80000e038e666619b0cc8
  | 1, 1 => 0xff000003ffffffffffffffff800007ffffe078000ffe1fe07f03fc3fffffffe039c67fffcccb365995fe000007fffffffff8000000000f0e38e3380e7ffffff332cd97ff800000000000000001fffffffffffffffffe039c671ccffffffffffe0000007e1cffffe7fffe000fff
  | 1, 2 => 0xffffffffffffffffff332cd96657fffffffc073fcff9e000000000003ffff00001f87e0ffff3ff9ff9fe000007e1ffff8e7800000000000fffffc0f0001ffc3fc0fffff87ffffffe0003f0fc1fe1e78f3c30000000000000000000000000001fe07e07ffff00000007861c3000
  | 1, 3 => 0xff00000380e719c7333320006657ffe07e1c0738ce39981860c3023fc00000fc3fff800f00fc00001e01f81f87e00ffff07ffffe3cfff00fff0000f0001ffc3fc0fe07f87f8007e1f87fff001e01e00f003003ffc000000000000ff03f81fe001ffff80000fc3f07f879e3cf0c
  | 1, 4 => 0x7f18e638cc0000000007ffff801c0738ce399980660330000000000001f87e0ff0f3c79e19ffc71c67e1cfff8e67fff9b2fff00fffffc0f0001ffc3fc0fe07fffff1c719c073fcff9f99966cb3280000000fffe000000fffffffffe00001ff8000000000007e03f00f
  | 1, 5 => 0xfffffffc0000000003fffffffff807ffffe000000000000000000000000000ffc1ffffff000000000001f81ff8000fc3f07f87fe3ff0fff000003fff801ffc00000000007ffffffff803ff0001fff8003fffffffffffc39ffffcffffff7dffffe000007fff03c0f807860000f3
  | 1, 6 => 0xf0ffffff80e719c733332cd96657ffffffe078000ffe000000000000000000fc01ff8000fffffffffe01f81f80000fc3f07f879e3cf0c00fffffc0007e1f83fc3cf1e78678000001c7f3fcfffe000000000003ffc0003c0007ff0cc03301981e1fffc6701ce338e67fe5ff2ffa
  | 1, 7 => 0x380e7180003332cd9665007e07e0000380e019e1e78f302003ffc0003c0007ff0fffffffffe00000007e1fffc007fffe03ffff00ff80000f0001ffc3f00fc07e0078000003f8c0300600000000003c3fffffe039c671cccccb365ffffe0000001e0fc3fff8000000000
  | 1, 8 => 0xff03f03ffff81e07c00000000007ff1c719c0738ce39999966cb3280000000fc3fff800f00fc07e01ffe0000000000000000000000000ff00000000000000000000000007f800001f873ffe399fff8003ffc03fffff0001f87e0ff0f3c79fffffffffff1fce33ffe7fe5ff2ffa
  | 1, 9 => 0xfffffffc0007fffffc0000000007ffffffe07fc00fffe000000000000000001fc60180300304082063e1c71c67e1ffff8e7e67f9bfccfffe38e3ff0ff1fc733333cd9e65807ff801c07000e38199966cb303c38e38ce039c671ccfffffffffe000000001e0003ff87f81fc0ff0
  | 1, 10 => 0xfffc0fc3ffffffffffc3cf1e7867ffffffe078000ffe00007f00003fc00000fffffffffffffffffffe00000007fffffffff8000000000f0ffffff80e719c733332fffe657f81f801fffc0f03e01e007003c3fc000000001f87e0f0000000001e1ffffe701ce338e666659b2cca
  | 1, 11 => 0xfc0fc3ffffe1f83ffffffff867ffe07e00003f0fc1fe1e78f3c3003ffc00ffc1fffff0fffff81ffe01f81f87fffffff07ffffffffff00fc0fc3fffffffffffffffffff800000000003fffffe0000003ffc03ffff0ffc1ffffffffffff9ffffe000007e00ffc0000000000000
  | 1, 12 => 0x3fffffffffffffffffff807ffffe00000000000000003fffffffc0003c0007ff0ff03f81fe1fff81f87fffffffffffffe3cffffffff003ffffffffffffffe07ffff8007fe0003ff001e000000003c0000000fffffffffffffffffffe0007e07800000000007861c30f3
  | 1, 13 => 0xfffffff007fe0003ffffffffffffffffe0783f0ffffffe7ff3ff003ffff0fffff87ffffffffffff9fe001ff80000000000000000000fffc0fc3fffffffffffffffff8600000001fffc0f03e01e1870c3cffffffffffffffffffff03f81fe1ffffffffffffffffffffe000fff
  | 1, 14 => 0xffff8ff3fffffffffff3efdf7e70000000007fc00fffe0007ffc00003ffc00fffffffff0ffffffffffffffffffe00ffff07ffffe3cfffff000003fffffffffffffffffff807ffffe00000000000007ffc003fc00000fc01ff8000fffc001fffffffffffffffc3f07ffffffff0c
  | 1, 15 => 0xffffffc3ffffffffffffcffe7fe7f800001fffc000001ffffffc003fffffffffc1fffff0fffff81fffffffe000000000000000000000000000003fffffe00000000000007fffffffffffffffffffffffc003ffffffffffe007ff0ffffffffe001fffffffff0000007fffffffff
  | 2, 0 => 0xffffffffffffffffffc3cf1e786007ff801fffc000001ffffffc003fffffffffffff8000ffffffffffffffe007fffffffff8000000000fffff003ffffffffffffffffff8787ffff9c7f3fcfffffff7ffbffbfff03f000000000000000000001fffffffffffe338e67ffffffcca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x884924abfffa409217ffffff800107fc00081a094ff81f807e03f0331b6dbf9024050000aaaead755e884924afe80ffc9287ffe000fff33924901bf6febfffd55454a2a8117ff80097a095ffe1fe07f03fc2212492af6fe902485feffffe001fffffffc91292a495555756baaf
  | 0, 1 => 0xf0e38e3381e719c733332cd96657fc92481244a4a92540000000003c7fe3fcc0f16e7fcafcabf55f9dfffffffe97ab7bff57f57febfef442492576405be4943feb0007fff8ffc7f9c9f7fcff9ff9f7efbf3800000006ddadab6d55551528aa045ffe002168253ff07f01fc0fe0
  | 0, 2 => 0x11900900922fe1f83d41450a2807ff9e799e4fbcef3dd99966cb32bfe49240ffffffffff5551528aa067ffff8336dfd3ff7ff79ffcfec77b6db540005bf6de80000007ffc4249255fffd20490bffffffc0011092495fd01ff9250fffc001ffe23f81f81245fc3f07f879e3cf0c
  | 0, 3 => 0xbbdb6da80bf801b6bc000fff80019c92480cdb7f4ffdea8a2a51503d39e79dfd79fff3dcffff365ffe45ffe0025a8257df87f81dc0ff0006db6fc0000000002aabab5d57f8c90481c9f7fcff9ea8a2a5150047f6fff248bf87e0ffaffefff5e452480025e8257ff82a80a80550
  | 0, 4 => 0xff924903dbfffdffbd51454a2a06eb6dfff685f6a001f55fd5feabfffffffff27de779eeeeefbf7dde23f81201245fc3f07f829e14f00f1ff890393eff9ff3ff14fca7e07fc92481e4fbcef3dc8882241100cfffe4066dbfa7feffe53fa9fc067ffff837edfd7ffffff9ffcffc
  | 0, 5 => 0xf0efbeff81e719c733bbbefdf77e600001f32480b0020021800c04ffffffffdbf56ffffaffaffd7ffe00db6dfb6ed6d5b6affffffffff31ffbfc1936fe9ff3ffbcffe7f6000000001b04310c2222208104408a491bf4bd04afff055ad556abe1c00e018d8200c0180182041031
  | 0, 6 => 0xfffffffffdf7ffeffbfffefdfffd57ffa55fffdb5ffebffffffffc3b80fc0fdb740781f00f0c3861e79800007c8120280000006003003cc6db6fffffffedb57fffffffffffc92481fefbfff7fcaaa224154374003ffb42fb5000f00fc07e01e67fc9f837edfd7ffffaf9ebcf5c
  | 0, 7 => 0xf5920903f7efffff7d55454a2a8117ff800050090fe41f407d03e83fe49240922525492a00000000006324120326dfd3fe7aa28a9454022fff000982a412496a94aaa5507affcffbfbf7ffffbfffffefbffffe49240ffffffffff5551528aa1ffffffffb7fffbff7ff7fffffef
  | 0, 8 => 0xfde38fffd1ffddc73f33fcdfe67ffffffffffff6adb5fffffffeabffff93f0f6ffff7feff4f3d79e99ffff9fe7b7fffbff7fe7dfbefce000000000208001004000102000117ff80004000092415405502a83fffffffffffffffffffffffffffe7ffffe737dff3ff7ff7dffefee
  | 0, 9 => 0x22fff001094109e783b80ee07707701b015b6e80f03e01e1870c14047f03f0248bf87e0ff0f3c79e19e1c71dff03ce338e666779bbccffffff903fffffffffffd4fea7f8117ff80097a095ffe1fe07f03fc08bffdbf4bd04afff0ffaffd7ffff5fffd7793ee33cf67777dfbeea
  | 0, 10 => 0x11fc0fc0922fe1f83fc3cf1e7867fc92481b7eadffff4aa02a0154374003ffb42fb5000f00fc07e01e23f81f816c5fc7f0ff8f9e3cf1cffb6db5648949524aaaab0005579077d80080a084e381dc07703b83f3befbff27de771cceeefbf7dde23f81f81245fc3f07f879e3cf0c
  | 0, 11 => 0xf4efbefff5e7ffcf73fffefdfff99ffffe04d17f0fe5ff5e7df3eb3fe49240ffffffffff5551528aa045b6c0025e8257ff87f81fc055044249257f60ffe5947fff1027ff8036db7edbb5b56dabfffffffffccfffff0020120492aaaa2ad1559ffe79e67fbefffdff6eed9b2dda
  | 0, 12 => 0xaafff4aa4890012482aabab5d50117f200097a095ffe1ea07a03d408bffc006fdadafff5ff53fa9fe0000000024e8255b682a80a80550006db6c00000000002aa8ab455608ec06c04917f0fc1fe1e78f1403300000fd9740780d0050c1060a7ba001205a17da80078028014000
  | 0, 13 => 0xbb924903ffffebfffd55454a2a808fe07e04917f5fcbfe1e78f3d73ffff3fcf27de779eeecebb75d9c23681681245fc3f07f878a14f0cffffff33c9f79de7bbbb2ef977519c9248000000092540000000003fedb6d5fffffffffffffd529fffff249207fffdab6d7aaa8a94000
  | 0, 14 => 0xc30cc3608621844ccd32699a8036db7e1b04310c23777ddbeeffb809000db740781f005001000a023fa5fd1245fc3f07f879f7ff0cf1ffbfff93eff9ff3ffbffffff7d5492001fffdb5ffeaaaa2a51543cbfff8ce279c679eceecbbe5dd5ba001b55a17da8007807e03f000
  | 0, 15 => 0xaadb64abfffb6bffd7ffffffaa87fedb6d5e4fbcef3dddddf7ed103c38ef8fe079c671cccecf3e79d7fbc71fff83ef3b8e766779bbccff5e38f7781e79dc73b332cd966799fffc804d17f0fe5ff4a7d53e808adb4004bd04afff0ff01501fe067249201345fc3f97a828a14500
  | 1, 0 => 0x22fff03d2f412bffc3fc3fe1ff988fe07e0491760d81fe1e78f2830000000064dada36c55451528a81fbc71e67a3ffbb8e7e66d9b6cca0a00600808100000800000208007ffbefbbe4fbcef3ddddde6cbbbffe4924fffffffffff555d52eaa667ffff8312cf13cf77771df8eec
  | 1, 1 => 0xffdb6dabffffffffffffffffaa8117ffb7e97a095ffe1ff5ffaffffcfcf3cce079c679eecccb365995ffffffffffffffffffffffffffff0e38e3381e73bcf73332cd96ed0000000000000000000000000003ffffffff27de779eeeeefbf7ddfeb6d36afefdffffeffffea94fff
  | 1, 2 => 0xfffffffffffffffffffffffffffffffffffedfffeffdffdffffffbc47f6ff0248bf87e0ffaf3ef9f59fb041207a3ffbb8e7a22889444022fff4a92f412bffc3fc0ff5ff87fffffff6d5ffafe5ff5ffdffebf31b6dbf9225250000aaaead755fdc07e07edba0280d007861c30a3
  | 1, 3 => 0xffb6db57c9f79de7bbbbb448777ffff27e1e4fbcef3ddc9c72e393374002d5b42fb5000f00fc02801eabf93fafec5ffff2fffffe3cfffeefff6ff6fd5bfffc3febff5fffee8007e1685f6a001e01e00f003001b6c000000000000aa02a8154177ffffd5b57fc3f97fd7ff7ffac
  | 1, 4 => 0x36086218444441020887ffffc81e4fbcef3dddc87743b804640240248bf87e0f5051428a01ffefbeeffbefffdff7fff9b2fff22fff2552f412bffc3fc0fe07fffff9e799edfffeffdfb9b6edb72a212492afffe902485ffffffe00000000df8000000000005602b00f
  | 1, 5 => 0xfffffffe48949524aaaabab5d578036db7e0000000001555d5aeabdde49240ffdbffffff5551528aa023f81ff9245fc3f07f87fe3ff0fff924903fffffffffd55454a2a87ffffffffe4bffb6f5fffd5afffffffffffffffffffffffffffffffdc05a02edba03c0f807860800f3
  | 1, 6 => 0xf0efbeff81e719c733bbbefdf77ffffffffb7eadffff5ff5ffafffd1092495fd01ff9250fffc001fffbbfb7ffdb57febf07fd7ff7ffaf11fdbffc922fe1f83febffbffd7f9c92481dff7fdfffeaaa2a515408bffc004bd04afff0ff03f81fe1e1df7c6703ce338e67765df2eea
  | 1, 7 => 0xcc6db6ffc9f79cc313bbbefdf7788fe07e04917e0f81fe1e78f38308bffc004bd04afff0ff03f81fe0884924afe85ffc92afffe014fff22ffc0012f412bffc3f40fc07e80700200036080300600200000043c39e79de079c671cccccb365ddfff249207fffffffffaaa8a94550
  | 1, 8 => 0xee03f03f6dd01e07c03c30e1879fffdf7dde4fbcef3dddddf7ef3280000000240a9000050050028001fffffffc91292a495555756baafffdb6daa48949524aaaabab58007fdb6dabfefbfff7fdfffa243ffc47f27f5248bf87e0ff0f3c79f5fffffffffdfef7ffff7ff7ffbfff
  | 1, 9 => 0x77b6db540005bf6de80000007ffddedb6d405fc00db5e0007ffc000000000009000080100100000021e1c71c6723deb38e6e66d9b6ccafce38e3fc1f71dc733333cd9e65d57ffa55e4f984f3c9dddf7efb83c38e38ce079c671cccccb365994452480025e8257ff82a80a80550
  | 1, 10 => 0xfffe4fc3ffffffffffd7cf5e7ae5dedb6d405e800db540007fac003fe49240ffffffffff5551528aa0000000036ed6d5b6aaaa8a94550f0ebaebb81e719c733332efde657701f801b6e80f03e01e007003c3fe49240b6affd7f2f5051428a01e7ffffe713cf33cf77775dfaeee
  | 1, 11 => 0x99fd2febffffe1fa3ffffffff867fff27e16d5ffafe5fe1e78f3c319bffc95ffd1fffff0fffff81fffbbfb7ffffffffff6fffffffffff11fc0fc1b76febfb7fd7cf5e7ae0000000000009524a00000001541dfffff5ffdbffffffffffff9fffff249207f92ffedbd2aa8000550
  | 1, 12 => 0x44249257f76ffedb57fff54a7ff8012492a00000000000000002abfffffe40dbf56ffffaff03f81fe1fffdbfaffffffffffffffebcffffffffb57ffffffffffffffea7ffaa8005aa00024a0014000000003e212492afffedab6d5ffffffeaa00003607800000000005061430a3
  | 1, 13 => 0x446db6fff407fe4943fffab5ffffffffffffffffffffffffffffffeefffffafffffafffffffffffff9ba001ffc812928005005602b00fffff6febfffffffffffffffffae0000000092a00501a00a00200143ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 14 => 0xffffcff3fffffffffff7efdf7ef0000000001b400490a0002a50003bbffdbffffffffff5fffffffffffffffffffd7ffffbffffff7fffffffffffffffffffffffffffffff80249254000000000000055ac003fedb6d5ff25ffdb7afffc001fffffffffffffffebfd7ffffffffaf
  | 1, 15 => 0xffffffc3ffffffffffffcffe7fe7fedb6d5ffff6adb5fffffffc003ffffffffff5fffffafffffd7ffffffff20491292a4955501540aa0cc000003fffffedb5555454a2a87ffffffffffffffffffffffffffffffffffffffffffffffffffffff10db6dfffff481242fffffffaaf
  | 2, 0 => 0xfffffffffffffffffffffffffffd57ffa55fffd20db4bffffffea83ffffffffffffffffffffffffffffffff207fffffffffffa9fd4ff0fffffdabffffffffffffffffff879fffff9dff7fdfffffff7ffbffbfff93f0922525492aa0a2851419ffffffffffffbbef7fffffffeef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 264 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 264 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 264 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 264 then wireAt i else 0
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
  | 5 => 14
  | 6 => 176
  | 7 => 989
  | 8 => 721
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf6890fd4f619fdecd426cfd0d0e123e0c3b7415fa96006969bd7da7c9a0d5b959646be09921371ac8f67959686d071ca576e5cac4ecabc27
  | 6, 0 => 0x529c5f8c5295406f50b57b714fcf5dbf4fb718b54faf2aa94f624fcb4f0994e34e74b6134d6938b54aa3936449cbcec448f9918748714e224829e16c478b0a27466a90b745fbb10c459b867844e647dd42cdc83741f0658e40ff672d40b7b24d402f759b3c7165e53add653437a39d9b35c7345634d3158532a34f53324a56f13202cc1b30a6f4fa2f5fe4742d9d2c3f2d4ad32c2be1db272af21733284b9b1326c51d5c25e3906a20db29821e23edd11d133b191cae2fab1bd258411a30dacf1a2d699816d063f014a1241312aa8ebb101df5500e6cbb740dc5911a0a74f6a70788156a0755ffb706d32fd206a35a5e04ee38bf0467ce7e02bb5ad2021a7928
  | 6, 1 => 0xad91b5cdad31a9fbac7269dea9891051a9356cb6a7659d22a5bb9159a57168daa44907a9a36e0842a25f910d9ebc12ac9da5a1ca9b94b19c9b723b479950a90199309e1e97ef8ab295d99347956c314c942f0d0494060d6192eda2a28eb202898bc8bc6c85ecc09385aed9ab858761a2835940ac8141153a8104f68e8081f476807b35ff7fe9fc567c9867a17bb439837a732c9a7a3ef8fa77c8bf7176678569738c7f3b72d6bb1d71c0dece701b967b6eb06af06b357d296ad703036ab33fbf69f5f421690205e368dd4b4b6861faa6657cbedd610a8fb05efd18ed5c2e1e3b5bbfe1565b79d9c956c5024755f22625556673895522d48a54cb40a652b2e2e9
  | 6, 2 => 0xff9c951cff2ef8bcfe633c6bf9515d1bf7fff600f640db21f3d2fc29f3962dbaf12a4ca5f0cad6b6f0a2c604edb1353cecf5bfb8eb52050fe946819ce74af93de733c66ce613c80de137f26ade205856db9173f8db0bf9deda94d0ddd7cb8dcdd75b2d07d40890bad200181cd14ac519cedeaa0bce0f6823cdd2ce20cb8fef48ca75c2adc9d1642ac9c91773c9a5d449c57362dbc5435591be7dc8a0bcd2660fbc3b499bba460593b7b4bcf4b76c9b45b6313a13b5bbfd39b481adc6af1f9d68
  | 7, 0 => 0xe22d6b90df55ab60dac57240d69f8b30d4eb07c0cd582ae0cbe7aec0c51f0e90c4aed7e0c49e7480c33e2950bc281650ad2e2880a8910280a5779500a40403c0998f6710986335a0980b3f90975d7d209717e680915a7cb0891d3ec0854b334083b5b8507c39a7007ab2e3907778738076ca8b507689f95070a751206da9beb06d864de06be0edb06b831c806931115067b72fa06702c4b05fb3df20573648d056cba430562d82e053fd139052b320004c274a204bc7839049c212e0488472a046c56c7043c606d03d4191c03b66013037872b203747a5c02d6b59702c3ed5002af43b60285c8da028072e901d9bbc600ddacaa00a7770100957acb00828467
  | 7, 1 => 0x22a62f722277646121f97daf21e0260020e55250208cfc25205b4efb2014f6c61f0ebbb21f0d534a1dbcaf411cbc460c1cadccc41ca124e21c1b4f211bbca6341b61e0a31b37b0251b0398801afeb1ca1ad7126d1ac69b8f19edad7f19564e121931313f19011df918755d3d1874ded0183977af183573b71833a235175e0d31175808f0166030cc160187df15ff762c15cdc5e31566f70e150872d614a271321451c209143cdd4213b00445137d159a13675ed8134c178f130dea1f12f79db5129c1f4f124dbd3f12373fbc12344f22120d0f3e11ded80711bc74d31184775f1164664f1101aadf1067e67b103489f20f715d0c0f6354fd0eb4685e0ea94ab1
  | 7, 2 => 0x3224facd31d426d33164e7e8312906ef311bc6c130fdb59830e893b330c1874830be6335300dcf042ffdb8462ff423bb2f3605002ee83a8a2e51cea52e08965c2de1a7bd2cf997152cf4db9a2cdd6e902cb24ee02c5b9b5e2c0bc31d2bdfc8002ba205482b986fc92b60a86c2b4fb9e82ae324b12a8b64882a17e7e329ea6020295b615628fb3b4428a985ec289ed4942891e9e22822d25f280f793f27e6dd3527c49a3a27658a0527480c6d274785bf274327e326fc55d826c7b76426a0a84a268b5817267858ab2650a4c82636069325c807b925c134f6250a137523f4142323dc85f723ca3ab323aa1506234d7525233bb58922fa8dcb22ee679722bcc22e
  | 7, 3 => 0x41320f82412b806d4128b85840bc82d540b0f8cf4088dc53405f465d405a00c33f61959f3f4384b93f0ca2f23e87621b3e5784fc3e5214dd3d6d90453d6446dd3d536e2e3d2e7dc53cca3eb23c58ab683c3132a73c1464d73b762e993a6dfa2b3a0ea20039e0f847399d3ed839886664395d73d2390a1faa386bca8c3843d31437e6f41937535db637246ae4370c12e636e9b4de36a54b3236633b5d365dc2e03652973f3623155936109341360c2dc635d2ac5935c8ed59359441ce358f61dc35179ab534ee810e34d458c734bb01183437b5fd3407c4b833f4f10c33a2557d3382ae1f3347b6d5333fb7c93315346132efd1de32dee432328d461d32607e9c
  | 7, 4 => 0x522f72ed51bceae6518a81b5511a28bf511534a5510f4d9e50ffbcde50ba1ff550163bdf500371b34fdf6d204fdc9dd44fcd1ab84f5902df4e91e46c4e6491014e2650954e04f6154dac8f334dab52544d8ff10f4d616e574d5727714d4045134d3320ad4bd677dc4bd606374b79d37e4b4b224f4b2528804af7ca634abd17144a8dc97d4a8bac234a202d1d49640b98495d7fa1494dc8ea492d725748f03d5148908484480d3d3747bb4e75479b1e8f476700174763d51245a8854c459003fa4567e38b45553f8844a83e8944a77520449cab7f44902830446036eb44376a154417dafc43c02be1435eeaeb42d1484942bf322f428814b9427f1bbf427d6d00
  | 7, 5 => 0x675f9fad67501ccf66afd55565cee4de651e9df964e4a61b64ab6bb263e0daa362fb681962f358f962e40f5e62d1bbfe62ccf2c461dffa8f610e0eaf60a4918560876a4b5fc444005f80e1005f7e12cc5ef28c9d5e2af37d5e0501665d448e255d2738d75cc574705c8581a55c6f06355bfa40e15becf1e45bc1c96e5bb5aa935b4549cd5b143a945b0f29b15b0364165ae670115ae63bb05a6a83db5a3f1ea55a25d205598fc8a559193b2857ef206b57903a02578bf09157896fd0578360915760a783572ffa50571f670657070c4f56b5173b56996fef5627727b55e5f96d55d15a3455cf124055662b08549c90a6547a415053fe502252bede43527949cb
  | 7, 6 => 0x7ae4ab257a2af7e779fe75a079a807f879739b3678975718788e60a0783c078d77f979117799965377805b8c776d562d7759e18377210dc9763e52c0761b00327567283f748ce2ca74371f617431651f73f9fb9573e2558d735349eb73405c567318b35072e8399172b15712719afeef7168e670710571fe710157bd70dfdc7e70d4c4cb70abd6ca7075e59c706c88ad70509656703e3a6a6ee65a116e0f47026dbdcfcb6d82a8a26d33b51a6d309e626d0275426cf638bd6cd6c8606be78ade6bcc5de36bc734426b91a0936b7f01cc6af5956d69fc7646695656b3691f1286682c2ebb6810f87c67f8662167d07421679f640c679e922067886c836770f194
  | 7, 7 => 0x8a702b088a6c67b389b4ce2489aeb17089a81592897363778972a068896d434e896c9c9e882df267881bae0987ef607b879cb8be878ee18487629a468706894b86a5779885bd93b88561294c84b54a5f84a676058494ef12848f9194846c584a84677fe9846045eb844b1cbb8422344c83e04d1683af9fe38395fa128386b1e2831915828294d1fc82649a208255a15a82483f6781d3c32f8159c9f0812d36fe80b868b780b06233806297bd7f34ac6f7f16c98d7eb5a29b7e9994d17e5e499c7e36fe467e36f1407e1641fe7ded75287dd0fff87d870b357d6c15fc7d4e079d7d3b8b527d3b79e17d2cd0197cf4007c7bf5e21c7b4e07a07b2246947ae5581c
  | 7, 8 => 0x9da4174a9d693aad9d1992669cbc98229c8707669beccdd89b67fdd89b33c62d9a82171b9a757b5a9a552cae9a3d755e9a383f6a99d39a8b99ae648c996a544a9965ea74995ed58c993a6305985a6d1697bb0c7997acbdb19757991a96d51fb795b9ba5f95981966957ad5039574a01094b0cd949408121693eac5e893dbdd1893abcbd193aa9007935e2f2d931b15cd928f3749927c3e88923e8a8f91bbdcff9181ceca9162ab099126458f9117501e9113a2ba9110daea90c31ddf90c20f4b9085ce4d901b65d28faa386b8f58542e8f561c6c8f0e14ce8eec82708ee547f88e1ce3428dbefc988d9f7cfb8d31ab898ce6217b8b7232308abe55c88a8d7724
  | 7, 9 => 0xac5bd2c7ac523555ac2d1129abe09f9fab35482eab0af419aafffa6caafa63baaad8b033aaaf3a22aa95e791aa4fffd9aa1d5a1caa06d6bfa9ee4d4ea9cdad30a9be5ca7a93de178a8c8c70fa8b2df49a84df81ca84c7657a71f529ca70ff54ba6d67604a6b6a45ca681b707a664adcfa640357ba62644baa6122c92a5b7b460a5b5c75aa4dd9dcda4d3afe8a4beb52fa4690bd4a39e8759a359989fa3120dc9a2d4b0bba2b7fc6fa25e975fa232fd31a20e0a97a209c314a1d88848a0fd57dfa0c97d86a01408eba00816c69ff826e09fa9bde39f73db939f6208409f43deac9f25729f9ef5815a9ee8402f9e83c1c69e57715f9e176ecb9df97a719dbfc3e4
  | 7, 10 => 0xbd5007a4bd339cbebcb2132fbc870b24bc62989dbc1030f8bb8dba61bb8b5491bb710f51bb45732dbad5d967bace1b3bb9b17a84b9b1511cb99d2edcb9012b50b8c5fb2db8bbdcffb89c9b0fb89a4bd5b82f4b4cb8160f6db7abe818b7a5b791b7a1f54db78e6097b789a7bfb777c4cfb745e89db71603e4b6c80653b6a008e4b690892eb63473b7b5ece8e1b5d52153b5c9bb84b5a47420b574d8fab50de9bfb4ccb289b49679e9b3dd09e5b3ce7facb398956eb374fb76b34acaf8b34a013ab2df2d80b134eff2b12d927fb10fec96b0d0e452b0cee992b0c1209bafcbf7edafc067caaf52cb6aaefa95c5aedc33f9ae5f719fad3007c6acf5c393ac9d4b7e
  | 7, 11 => 0xcc493475cc32499bcb9fec7acb7526edcb6c6a60cae03e26cadb30b7cad1201bca9d12e7ca4f4871ca413250c9e741a6c952a32ec934f044c8c49cb4c89fa145c871f6cbc7aad043c6db6c58c6b7e4fdc6adc326c671ebdfc647bb61c62e0a1fc61e73d1c5fce653c5baed76c5ba0898c507f66dc4a1cf13c49e94e4c465a25dc439c78cc40fe739c29ff45cc26c7280c21db6f2c207bf66c1e6d52bc1af5cdcc19d0f9bc19019f2c18604b2c1816788c1609695c158b9cac1275bc5c11e067bc11c134cc05b82abc047c27ec041c7fec03691f8bfcc71d9bf9eb5febeb6bb41be7db39cbe47eddbbdd8f3b1bdd6c696bdc7ef7ebdbbc94abda6d551bd67066d
  | 7, 12 => 0xdb126aabdafe5c63dae8fa02dac79d07da07c6e1d9ec8cf9d969bdaed90dbaecd8c02ba6d8b3a6c1d8ab8c6dd893e048d8726130d8034276d7d4e6b9d75b2d07d7547389d74b9fccd716ea4ed6fde017d6ecf6dfd69cffafd6867c52d633f60ad61abb1cd6076318d59ba571d52c3a82d4fca1f7d486754ad455c817d445b925d42cda16d3d6489fd3cffe8dd3bf3db6d33df032d31eb0b6d314e09fd2fc7aced2f06e18d1b7081dd17678aed153557bd0ddf4f4d0a00e0cd0808f85d02833bacfcce651cfa4cb5dceb2a2c4ce8db02ace7c4248ce6fb730ce500fd2ce229952ce143b7dce135fd6cdfa28bdcdd1fc9ccd679067cd3d5fe9cced2969ccba9fc1
  | 7, 13 => 0xe8975068e84f7ceae82947f4e7f61a17e7e1bd1ee7c77049e7911db5e776c717e73c13c8e6b42733e6af0601e6422b07e618b202e603d098e5eb0704e5d3c32de519b546e4c54533e4ae3a4ae49709d2e485ba91e42b15fce40cb36fe3e840e8e3e5fccbe3d9d697e2e37376e2e25028e26e299fe24d3f82e2269ec9e21090ece1366727e0f8803fe0cf0ae9e05d65ade05786c3e0466f40e02ea024e01c9ac7e0183b01df591b06df386690df2f56a6df0df2f6defa8b5ededfcd84dea88205de096a95ddbba01fdda7b50cdd6ea5dadd1950dedc9f5b07dc8abbcedc185a64dbef145fdbd98c38dbc2816ddb8b9fa6db8828b0db57c61adb3e4505db33a2ea
  | 7, 14 => 0xfa73d564fa51a22ff9fde3c6f979d8bdf906bdb1f905cab7f85763bff84907b6f8452433f80b89c9f7aedcd5f783d16bf766e720f75ce064f71cb87af6c0d7e3f6be1b59f5ef30d3f5c63c0bf5a8419df494a606f48dc47df46e1d1ff3e65ab9f329fe9df31f4ae7f30e905af2f19ae5f2a5904bf264f621f256d183f25056e8f1ee5b8bf0f93e04f0efa983f0d789b2f06e3af4ef1f99efeefdf988eecbb1d5ee9f484bee9d5c85ee667abeee5db8d9ee5c41c7ede010e7edc161b4ed970bf3ed687d01ed3c9defed3781dfecd6a87fecc76811ecbb661cec953893ec546516ec4c176ceb6391cceb5b6847eae39d92eab87239ea267ae4e9f30323e8e23e30
  | 7, 15 => 0xffb18372ff9e5649ff7013abff6babe3ff057560fee102d9fed01455feb05e48fe9edf05fe9888c1fdacc1effd902d83fd8d0b63fd3cf676fd3ce2a9fcef2995fc72c2dbfc5978d2fbdb7062fb531aaefb48ea22fb44f4a7fb3c0fc5fb1b8d44faf72a31faec58acfaa06856fa838ea4fa82cad5
  | 8, 0 => 0x1398ef5013741cbf13172ba712afea60127e084312621fea120700081203cd3d11f56dd811aa665d10fb98ac1088948f1046f5440fd78a7a0f3fa5900f3ad1d20f0eb80d0f011b9a0e6e27760e5a47ce0e0815b50dc84fe20d82bce40ce9471e0c96cc030c773f860c0d30c80bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a1fa6d6089092cb0833f08107db97c807a8ecb807783f85074f5184072b442106e1b524069910f8068a02260636a78e05dedabf05c70dc8053879fc04d9263804c063540449746d0437229603c5ab7202c61e3b029f3d0302211b0c01dbcf080151f42a012c9525011ae94c00ddf2a300274461
  | 8, 1 => 0x2dc2dfc42d964cd22d85324f2c54b4db2b7606152adb030f2a7f57d22a709c152a4383fa2a134ad929c14690299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a28c111d327b71d742788a41f277001772629e4ba25c7729b254a64ef24ebbc0224b741472406283b23d66c0123771c992337f35b22a83ace224ab55922081eaf216a7a5e209f677720413c611f6c42e51f598dcd1f521a9e1f233dd11e0615001dedaf2f1d6cc1251d48f2521d29cf891c726da01c4f9d401b7a5e6c1b5837d81b23c1681afe2ed519cec22118d249fc182316f117d0b1b81795e897168f19c1165c071915dc6f6415d1728715c9f8f41526407d13f1825713d5d671
  | 8, 2 => 0x41bedf3841a5e61041579f7d4127055140fbaa5140c24e17407127ea404f1c0b404bf1993ff68f7c3f6bf1183f565a033f3c68383f2f8ff33ef803273eeef4383ebff62d3e95daab3e26646d3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163cc69ad73c82caf53c5548163c1a0eb13bef7fd43b772aa23ac240543ab903833a93fdb63a5d6d8d39fd135939b58883394fb8b438bf93663828b64037839df3375cae67367490733665029135a63ddb35758c3a353ad8eb351f28e73517af4534fd8f94346eef69340a2dc333fa8a6f3380ffa732624d2e326090e231cd2cc23157935130f8a7682efde7d02ee480802e8161812e5e87332e33970b
  | 8, 3 => 0x5a04d7e2599a7f125985c23759140b1a583fe4dd5709eed657071c3856fefd6556f6dacc56cab36256b3b5c6566fec9355c416e955802c595531749d551bf51d54faa4b654b439e854acda40547a381d536d36bc52d9dbb35288adbf528823fa5259d3f6520cb61851e8ca485169f3c250a4bc874f47666b4f3dc68f4f23b3f54ee79c974eca5aec4d4d1ae64d1f0d0a4ceeee9e4c976bcf4c3413564c197ce34beff0934b8bd0864b1a6c944a80849f4982a83a48f21333488161e44881287348729a8748262bfc47fa03ff47aa86504732c7a14719203d462a81b7460f7327455186bb44cc331244bce07c44a1f912446b0d1e44542e9c4424224d43007ac4
  | 8, 4 => 0x709f29e0709007b36ffb47d66ff842d26fefbffa6fe334a96fdfd4706fdeeb236f96aa0c6f18262b6ecdba586e9f6f316def1a866d9071996ce1db266ccba2d86caaddd26ca5b7746c7230226c3fb0cc6c2af9786be59fe46b6945db6ad2bbe869f4777369a020e9689a8b93687be4eb686b79bd6845dcd767f6d03567c38335670c27f9668492776673a3f366337e2b65cf86ba65b7cff065ac0cb865a9e554658d4dec6589e6d0650d0185640b0b2163e0daa3632cf89862e4a82462af0649623d59bb61ef8f45616e6cfb615cecf9611f4c955f0070025ec4e5225e46c38d5d9313835d2be6265ccd19515b642e405b4549cd5b0107145ab1743c5a659f51
  | 8, 5 => 0x82ef9226825ef9ea81a0fddb81825f16817a4a4981609163814eb243813494a0811449ba80f8674380bf2f2980a4cea98080963d805cdfa18059a2527fd0a08c7fc58d287f3218677eb1fcf27e6dab6a7e66cd0b7e29b6107e1a41d17e1902957ddf8e827d7af2fe7cd1c3137c35fc257bf5a68f7be224367b34b1e67b0410d47adff66a7a8977857a7d51517a4f05177a32246e79fcbc3979eac4a479925e63789c2ad6777bd8b3775fe21d7703944876f5200b769239d87610422375a33844759e0618757c98e97579939175091c44744b2fc67433b9e773f2d57473c806ee7265fc27724be98d723112c2722f1a6071ed8a3971e3484c712eded371219ea5
  | 8, 6 => 0x96c7ac3d96bfd52d969dce7696207c3895dafd7595a5e4029430861d93ed392e92e0a5cc92b76c1d9292db569258643392251e76920cf37f916cbbed9117501e90bff9e990bdf752904481bd8fd5b8278fac9e2b8f532f108ebcff4e8e8a72468e51afca8dec59b18dbb17a38d8d8c8c8d6ad0bf8d6196138cf9d90f8cac0e998c564a1f8bf9ac1f8bd5dd3d8b313f378b1197d98af104c38aebb8cd8abc432d8a80765f8a59084f8a2c30a98a1e349e89e55ab8891d8b73890870db88f3d1a288d9bf08887fc317879cb8be878f7c00873abcfc866a8faf862c0e7885a5fba6848e7339847d64f5845f52cd84515c6283a7510f834f78638338b34d83350775
  | 8, 7 => 0xacd12ef0acade3f4ac905a35ac88f15aac4113c9ac0707d9ac03c689aba72f48ab8dad2dab8d39dcab8343f3ab31a285aae6729eaa8f5ebaa9dcb0daa9167427a87d0737a854886da8249728a81a4110a7b6a8d1a7b45779a7a52599a787170ba7325707a6ccf1cda6c36e48a69ea38aa641cd3da5e1048ba4219285a381d7eaa2856c09a1f93924a1b7ccb9a1798e489fe86e8d9f8dc5079f7083209f665d639ed6f20d9eb0b8559ea809f79e87d3649e7fde839d99e6009d5b548d9d1eedb49c702a6a9c5f7a039c2db8489c0081ff9bab54569b2729919af4a6149a6fb15599e605dd99d191d898a02c33988a940b980b978697c1956c971b0b0c96f806e5
  | 8, 8 => 0xc550af1cc50d2899c4fea445c4852277c4724e40c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc28895cfc25b793ec1c961a3c1c7c6d9c1a17268bffa6377bf604b5fbed389eebeaa9bedbea0b357be46a967be447e4cbd29a123bc99bf6dbc61b383bc493651bbe65413baf6b536bac7e909ba6412eaba5dd02cba193071ba0fad65ba0d321fb9797ea2b917cd8fb91526ddb8fca74cb8a6039ab89cf869b883a0bab873dd03b6d8d75bb6b87180b6ad522db5f3d32ab55cf615b4005fd8b36f1e86b359fd8cb31d631cb30751c1b2b08fa7b2716118b0def860b07988ffafe6373aaf18598aae42d19aae0204a9ade48d5aade478c5adb40031ada8e087
  | 8, 9 => 0xe1b418c1e079795be052c65fe02ff8c6e0197569dff6d8e6dfdc66f4df7e4a35df632782dd4e61d9dcdb46dbdcae7700dc400327db22e5a3da3e4308da3bba91d9d02d79d962ace9d8bf007fd8a058a1d886ad6cd85ec19bd7202886d714b7dfd5a17579d56e1b5dd56a2110d5615f69d4faffb6d4a43cbbd4a1fb70d4029aa7d220727dd1d1994cd1866965d170931fd0a04b2ccf3c511ccf2bfc21cf1e1ca8cf0f4546cd75390ecd087d4bccf611f9ccaea0ebcb56f0a8cb4cccc0cb4a5d35cb0bf4d2cb078035caea6e3dcaada87dca247a61c9eba3e0c9dc7472c954b4f9c88e04d1c7b2b977c749d4ecc6ac745fc6961c3bc665ab70c5d12534c5abd254
  | 8, 10 => 0xf98187cef9305a69f8213c27f7e6f7f4f7cc7253f6ba45b7f6b1a46cf6775773f65a6128f6318ff3f50052a3f4ea3e47f4d53b27f4a87c20f498f3c6f4985f28f3481209f2d2750bf2cdd8a2f29d48ebf1714c2bf110d2ecf0fa02bdf0f93e04f0ec9208f0cb414af0ca0198f0c94cbff0af7675f09d6ea6efced22eef56e089ed560f72ed4cb68ced407379ec49cb77ec02065ceb94363ceb6e52dfe9c11186e9b0e5b2e98d012ee955a311e92179cde90c618ae7b46f4be7919837e6dd75bfe6593239e646e807e642a797e605e7c2e6004226e5b9d19ce5b3348ae5443967e4f1973be48b24f7e45009ede39c45fae2b31bb3e2699555e1f7d916e1daa23b
  | 8, 11 => 0xff87ae4aff1600c5fea82cddfe2600bafdf39789fdcbb131fdae81a5fcd07d12fbfa4a8afbc218b3fbb7c077fbb254fcfb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9ebca26
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47ebbf6fd7dec9a6b6dac79d07d292fa8ecd087d4bcbc2a3a1c439c78cc2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20820a0060800000801006c208a0982800c4300818000018020600000801020000060081800003004060864a0060800000c010100000400810000000000000001002000000080100
  | 6, 0 => 0x84a08801820010410481000821aa40a1e41100304000004008000104204814008201440a0000002106002084090285904400c1000001002000041100205002088290280000200400000018820c00325002048202c801820000000001c000001420c0000000001052088018200000000000008202c40b00069043042aa0880182000c9058810000000000c0041015205001886010341100028c12080b200609c041504304
  | 6, 1 => 0x208051028000e41081400001802060046041204000000000380000410414000000000200000000030000060080c1016400c100082200408004150420500180621038001a4108140000100201004100e3040000c6490200000000004000000000c004105520500180621038000004841800050824080041016205000000000485904400c1000c4282411044000a30486a088018200000000004000000000e00310c0206
  | 6, 2 => 0x801b28218241100058c10000010020400410812050000000001c7085104c20000000000300410c93040000060080800c43008180000180202000690420500000000000010450481400648244080e4110030400000600818000000000800822104100041016205000006008180000000012008201c60800411152050002a821028000000000c000b08240800000000010000060081c001a410c10000018020c0042104208
  | 6, 3 => 0x2086290280104038814000000000600000000000020a82102c1504400c10006c28240a000000e1060030282102000000000040000000002004100a20500000000008004103881000001802020041016205000000000080188054820002080c409044000a304000000000080188054820000020820a004101520500000000038000030040600821aa608004100e205000000000183904400c10000000c20c5d26015308
  | 6, 4 => 0x60080800003104240082192408000390420500000000038000040041f8082a0860800300c42070020809102800d410481c000000000c0000000009e020a821820000040041c000010020000000c01010000060080800d410481800001802020000080100823008298245504400c10000000000000310c02060003482102800121048100000000003c041504304000000000080000000004008202c40a0000085106
  | 6, 5 => 0x62a0880182001084108200000000002004100e2050001482102800c031081c008210240b006550430400000000038001a410814008200440a0032402204822000518200000300406080b2006080005504205
  | 7, 0 => 0x200118018810000000000800424122040002c0510200000018420000020820a0000041108000000000300000000004000018020e0003900204000000000000000000010000001c20a0000000005000000000480000410414008002c408000000610500230209020000001841c000001421000611012040020a05102000000000140082200408000000000900000000020000000000800000000000000000002
  | 7, 1 => 0x20880102000000544200000000010000000000100200091020018443481000000000080001812204000322a102000000000040009014408004110020400210821040000000000800868244080000080100001aa8010200000410414000020820a0000000001000000708280000000004000001c210000480220400208011020000031041800000000120000000005003088a90200000410420008c082408000000e106
  | 7, 2 => 0x3008a90200006048810000320240800001041050003209102000000000040000000006006211520400000820828000000841800000000080045115204000002088400000000000000020820a0000000004000000a88280000410414000001c20a00000000040001c0110200000054420000002a21000150552040000000004000160488100003200408004111520400000208820000000001c000000000200310c0207
  | 7, 3 => 0x508280000038414000b0244080005904204000000000200115028810004281c4080000016108000000000000000000014000020820a00000061050022a011020010400881000070244080003901204000000a88280000000010000000000a00000000030000c07102000c430081c0000208210004000a204000000000080000028420000020820a0005905204002086090200000000004008c004408000000e107
  | 7, 4 => 0x100189058810000001c20a00000c0103000146090200000048414000000000a0000015108000000000480000000010002c8244080000104105000000908400108410820000022820800460412040000c64902000004204200003082408006111520400032091020000000000c0000100200000000000100200091020010403881400000000100000012105000000000000000018418000000c20a00000c4107
  | 7, 5 => 0x80000054414000301c4080000000007000000708280000000014000002420a00000161080000c091020000605881000c221a408000010410500000010838000000001c0000000008000004110800000090830000a008810008202a40a0000000001000000000280019048810002081c4080000000007000000a8828000000001c000000c20a004150020400000000028000030040400842084100000000004
  | 7, 6 => 0x208051020000000000c00000000060000000001000000000200114454810000010220a00000000010022a0b10200104400810000000000200000000070000c6a9020000e058810000002a210004210420800000000020000004841000800244080041100204002080b10200104008810000000000e000000a108000000308380000000010000001c210000000a10700000820840000000001400000000020000000005
  | 7, 7 => 0x6208380000000010000002420a00000c01060002c0110200184058810000000000e0000000003002288a9020000e048810004282440800655042040002c609020000000000c00000242100000104105000320910200118104810000028220a0061109204000000000080000018414000020820a004041220400000000030008510482000822004080001812204000000708400054154810000002c20a0042104208
  | 7, 8 => 0x18a821020000000001c0000210210000010410500300829020000030041c008022a4080006412204000000000300000008410000000000e000000000400000070830000000001c000000000e000180a20400000000008000003841c008c004408000010410500000000020001602881000050044080016412204000000000180000000014000000001000000000080002c0110200000054420000020820a0000000000
  | 7, 9 => 0x24000001420e0000000005000004288300104400810002c82440800411002040000c0910200000200400000018820c00000000080000009082801040288100000210210000000000600230209020000000001c008202c408000000210700000000048000000000400c01aa4080000000007002288a90200000200400000000000e00410022040001c051020000041041400648244080010412204
  | 7, 10 => 0x280000000004008201440800000000070030884902000c5028810002c82440800354122040002c01102000001044200000000000000000e1070000082082800c9204814000320a408006110d20400000010830010400881000000000060031402204000000000380000018420000000c208000000e1070001c0910200180434810000d2084080041100204000240b1020000000000000002102100041055204
  | 7, 11 => 0xb2091020000004841c008201c4080000000004002080b1020000003842000001922080000000004000000000380104400810000000000c00028552040000000002000003004040003024408000000000100208801020000000001000c22124080006412204000aa0110200114454810000b014408004140e204000000000200104400810002a0aa4080000000002000000000180000324414000002c20a00000c0107
  | 7, 12 => 0x2080b10200016314810000c8244080000000007000000000080000058420000000000e0000015108002080110200000300404000000000a000590020400000820828000001841800000000080000000004000000000000000000004000020820a0000000007000008208280012028810000020820a0000104105002088010200000048410000000000c004600220400000000000000000000400050044080000000005
  | 7, 13 => 0x30000030041c00000000100000000008000000000080016154810000d2084080000000000002088010200000410414000000c20a0000000009000b20910200000204414000002c20800604162040000c8a90200000008414000018820e000000000100000000008010440081000822004080000000009000000308380000054410000001420c0000000001000000000280000048418000020820a004000a204
  | 7, 14 => 0x8208400104028810000002420e0000000007000000000000006008810000001420a000580a20400208869020000000841c000000000e0000000005000000000280104008810000000000c00460022040000082082800000000040005004408001641220400000620838000000001c00031824080005802204000006208300000038414000010220a00411092040020a0910200000028414000722a4080000104105
  | 7, 15 => 0x2088010200000000010000000420c000000000400000000020000010441800000000040042402204000000000200000000010000000000e000000610700000000020000e008810000b20840800611092040002c801020000041041400820244080000000009002080910280184404810000001420e00000000010000000004000000000100082200408000000000400000600830010440081000000242100031500204
  | 7, 16 => 0x20a821028000010441c000008020800000000000000000000801040388100000000008000000000100000820828000003841800000000080000012104000000b0828000a434810000000000800614162040000000002000000000180000000008000000000700230011020000a0088100000000008001641220400208801020000031041c00000a82080043402204000000000180100154810000000c2080000015105
  | 7, 17 => 0x8408400000000010000301440800000c410700000000030000004841400822004080000000001000b2091020000000000c000002420e0041100204000000108380115048810000020820a0005806204000000000080104400810000300440800410162040002c051020000000001000000000020000000007000000000080000000014000000000e0000000005000000000380100028810000018820e0005802204
  | 7, 18 => 0x80000300404000b0044080000000004000008208280000410414000002420c00059092040001c0510200000000004000000000e000004010500000800828000003841c0009182408000000000500000000010001a410810000018820e000000000300308869020000040041c000000000e00001041050002c071020000e0088100000000008000010410500000000008000002841c00000000080000000008
  | 7, 19 => 0x708380000000008000000000c0000000001002088010200184404810000000000e004150420400000000020000020441400800144080000000001000000308400000028414008201c4080005900204000000000000184434810000000000c000580a204000000000380000000014008201c40800000000010002c86902000000000200000000004000000610700024011020000000000c00000000000000000008
  | 7, 20 => 0x800003004180080212408000000a106000000000380104038810000c824408000000e10800000a088400000300404000002420e00001081080002c0110200000204414000000000800000000050002c031020000000002400820244080016412204002088010200104404810000018020200000811050000c62902000000284200000100200000000a10500000000040000030041c000002420a000000e108
  | 7, 21 => 0x80000000000000000000200411002040000c0110200118018810008001440800611152040000000003000c430081c000020820a0000016108000000000180100434810000000000800415042040000000003800000000200000024208000580e204001300a9040018440481000030aa4080000015105000000508280000000020000020820a000580a20400000000040000004841400000000120000000005
  | 7, 22 => 0x200104400810000028220a00415042040001c011020005904881000428044080000000007000322a102000000544140009014408000000000400000000000010432481000052024080041041204000000000280016400810000000c210000180a20400000000020000005841400000000080000000007000000000080000254410000020820a000581220400000620830000041041400090044080003855204
  | 7, 23 => 0x90820010403881000000000120003900204001b28210200104400810008202c408000000e107000008208280000000000000000420c0000081105000000000080104028814000000000e0041012204003008490200000000004006c82440800000c0107000000000280000410414000020820a000010410500000090828000e028810000002c208000190020400208409028000005841400000042080000000006
  | 7, 24 => 0x18a0910200000000000000000000e0000012108000000000380000204414008220040800000c01010000c011020000000000400208144080005900204000000000080104354810000000c20a000000610500000000048000031041c000008020a0000100104000000000000000420420000018820e0041504204000000508280000000000000019220a0032402204000000b0828001600881000c0a084080000104105
  | 7, 25 => 0x200000000004000000c2100000000004000000000000000058420000000c20e000000000700000010838000000000800070044080000000006000000000380000000000000000000c00001041050002c0110200016048810006218040e00000051080002c8090200000410420000001420a0000006105000008208280016018810000020820a000000000700308849020000003841800820244080000040105
  | 7, 26 => 0xd50288100001024408004100a204001302a90200118104810000002420a00000161050002c8010200000000018008c00c4080000000007000000a882801040588140000000002000000a10700000000010000000001c000002c20a0000000000001aa011020000002841c0007014408000485520400000070828000000001c000b01c4080005885204003088a9020000000002000c2202408000580a204
  | 7, 27 => 0x32091020000000001c000001420c00000121060001c8490200006028810000000000c00058c92040002c209020001a41081400000000060000000006000000000000000000000000321a4080000012107000000a8828001915081000050244080000000001000000908400000018410008220040800018022040000009083000000584140000000002000000000100000030830000000001000032124080000000007
  | 7, 28 => 0x58410000000000800460852080000000004000005044140000000002000000000000000000040000e4008100042a004080000000004000a82a9020000000000c00000000000000000007000000000200000000004006218040e0002802204000008208400000400414000302c4080000000006000000b0828000041041400000000080041012204000000000280100048810000000000e0001900204
  | 7, 29 => 0x2c091020010032481000000000080041100204003220b1020000000000400000242100063416204000000000300000310424000301c4080000000004003188a90200012008810000020820a00000c0106001aa0b10200000000024008c00c4080041504204000000908280000058420000002420e000000000600230209020000000000c000020820a000000610700032091020000004841c0082a08408000580e204
  | 7, 30 => 0x70000040882800064008100000000008000010410500000030828010500881000c222a40800000000010000003082000000000240084208410000580620400000208840000000000c00000000080000080102000000708380104048810000c8a8408000000000400000000048001202881000000822100000000008000000000080000048414000020820a0064016204
  | 8, 0 => 0x380000038410000002c208000001210800000000028000000001400000000020000000006000008208200000000010000002c2080000000008000000708200000028410000018820e0000000001000008208280000000010000000000a0000006104000000000280000104420000021a2080000000002000008088200000000014000001c2080000104104000008208200000048414000000c2080000000000
  | 8, 1 => 0x8a88200000058414000000c2080000002107000004a8820000000001c0000200208000000000100000000028000002841000000000100000000003000008208280000404410000000000a0000000004000000708200000410410000000000c0000100104000000000080000104410000000c2080000006104000008488200000058410000000000a000001210500000000038000045441000000242080000000005
  | 8, 2 => 0x6208380000454410000001420a00000851040000009082000000284100000200208000000000800000820820000000000400000000100000100104000000000000000204414000002c2080000002104000000000080000000004000018220800000000070000007082000000584100000014208000000000500000050838000000001c000020820a000010410400000000048000000001400000042080000000007
  | 8, 3 => 0x280000058410000000000a000001210700000648820000035441000000042080000012104000000a8820000000001c000001c208000000000700000000020000000001c00000242080000000008000000000380000000014000000000a0000000005000000b0820000002841000002022080000012104000000000200000000020000000c208000000000500000030820000000001400000000020000002104
  | 8, 4 => 0x1000000184100000000002000000000600000000020000003841c000000000c00000c410700000090820000000001000000000080000016105000004a8820000000001000000000080000016104000000908200000000020000000c2080000016104000006a8820000004841c000022a208000000a107000000000200000000020000000000e000010410400000828820000000841c00000142080000000007
  | 8, 5 => 0x380000000014000000000e00000000050000000000800000000180000200208000000e1040000000002800000000200000000000000000a10400000000038000030041c0000000008000010410500000000028000000000400001822080000000004000000000080000000014000001420800000000050000082882000004104140000000010000010110400000000040000005841000000042080000081104
  | 8, 6 => 0x60882000004004100000202208000000a10500000000028000000001c000012a2080000041104000002a88200000018410000010220a00000000070000003082000002044140000210210000000a10700000090820000004841c000020020800000d5104000000000280000018414000000001000000551040000000000800003244100000000008000000210700000820820000000001c000002c2080000000008
  | 8, 7 => 0x28000031041c000000000a00001041040000009082000004504100000004208000010010400000000040000000001c00002082080000000005000008408400000434410000000000000000161040000003084000003044100000000010000000a104000000000400000000020000000c20a0000000003000000000400000414410000000000e0000000001000000000280000028414000001c2080000085104
  | 8, 8 => 0x5082000000184100000000008000000000200000000038000031041c00001822080000000008000000108200000000020000002c20a0000000005000000000200000008410000002c20a0000000009000000308400000000020000002a20a0000000008000000708200000048410000021a20800000121070000000002000002544100000000010000000610400000000028000030041c00000000100000000008
  | 8, 9 => 0x28000000002000000000000000012104000000000280000000004000000000a0000000004000000000400000154410000002420800000161080000009082000000000100000000010000000000900000030820000000001c000000000e000000e104000000a8820000000001c000000c20e00000d5104000000000300000038420000020a2080000000004000000000080000000014000020020800000c9104
  | 8, 10 => 0x300000000018000000000a0000000007000008a0820000000002000002122080000105104000000b0828000041041400000000100000105104000000908280000000014000001420e0000095104000008208280000000004000000c20a000010810800000000028000001841000002122080000006107000000708200000214410000000420e000000000400000840840000000001c000000000e00000c0107
  | 8, 11 => 0x280000410414000000000e0000006108000008208400000354410000000000c0000000008000008208200000038414000001c208000000000500000840840000000000800001022080000012104000000908200000058410000000000a000000000500000030840000000002000000000080000000008000000000200000000014000002c2080000000005000000000480000058420000001c20a0000006104
  | 8, 12 => 0x20000000001c000002420e0000000008000000000380000048410000019220800000c5104000000000380000000020000000000c0000000001000000000280000314410000000000e000000e1040000042882000000584200000000008000011510400000030838000040041000000000100000055104000008208200000000010000002a20a0000000004000004088280000054414000000c2080000108108
  | 8, 13 => 0x2000000aa2080000000007000004088280000000014000000c2080000000005000000000280000028414000000001000000d510400000000040000040041000000142080000012104000008a08200000008410000002c208000000e10700000800820000005441000002082100000081105000000000380000324414000000000a0000002104000000000280000000010000000c2100000000008
  | 8, 14 => 0x380000018414000022820800000c91040000020882000004104100000024208000000000100000000008000030041c000000000a0000000005000000000000000058414000000c20e000000a104000000000380000000014000000000a00001041040000082082000000584200000000000000000000800000090828000021441000000242080000000001000000b0840000000001c00002122080000000005
  | 8, 15 => 0x8000000000c000000c20800000000030000000003800000084100000014208000000e1070000064882000000000200000000010000000000500000820840000000001c000001c20a0000000007000000b082800000584100000004208000004110800000820820000003841400000242080000000001000000b0820000000001c00000a82080000016108000002a08200000054410000000c20a0000081104
  | 8, 16 => 0x40882000004004100000208210000010d104000000000400000000000000000000e0000012104000000000200000000004000002a20800000000080000000000000000184100000082210000001610400000070840000000002000002082080000015105000000000280000324410000002a20a0000085108000000508200000000010000000000a000010410800000820820000031441000000142100000109104
  | 8, 17 => 0x380000000018000000000a000000000600000628820000003841000000000020000012108000006088200000104410000000000a0000000007000000b0820000003841c000001c20800000000010000000002800004104100000000008000010910400000030820000041041000000000000000015108000000000400000000004000000c208000000a10800000000040000000000000000042080000055104
  | 8, 18 => 0x90840000000001400000822100000000007000000000080000410410000001420800001011040000000002800000584100000004208000000000400000000008000000001c00000042080000000006000008a08200000204410000000c20e0000016104000000000380000150410000002a2100000000006000000908280000000014000000000e000004110400000000020000004841400000000020000016104
  | 8, 19 => 0x4000001504100000024208000000000800000208840000003842000000000100000000007000000908400000000014000001c2100000006105000008688200000028414000000c208000000a108000000000380000008410000000000e000000000800000800820000000001400000142100000000005000000000280000048414000018a208000010410400000000020000040041000000822100000016104
  | 8, 20 => 0x8208280000038414000000000a0000012104000000708200000054414000001c2100000006104000000000380000000020000010a2080000015108000000508200000454410000000c20a00001001040000082082000000184100000082208000001510800000000028000002841000000142100000000007000000b0820000002842000002082080000000008000000908200000038414000000000a0000002104
  | 8, 21 => 0x4088280000000020000000000e000001210400000800820000000002000000142080000015105000000000400000410410000000000a000000e104000000000200000028410000002a2100000000001000000000280000008410000021a2080000000005000002a08200000000010000018a208000001610400000000028000000001c000000000a0000002104000000a884000000584100000000002000000e107
  | 8, 22 => 0x1000000000080000048420000000000a00000000070000000002800000284140000082208000000000000000820820000000001c00000000020000012108000000b08200000000014000000000a0000000000
  | 9, 0 => 0x28000000001c00000000080000000007000000000200000000010000000000a000000000400000000020000000001c000000000800000000040000000002800000000100000000008000000000400000000020000000001000000000080000000004000000000200000000014000000000800000000080000000002800000000200000000010000000000700000000020000000001000000000100000000008
  | 9, 1 => 0x5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 7 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 8 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 9 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 575 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 575 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 407 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 407 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366683253971216440317456343367680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109810__k11_aux

theorem PEqualNP.Outside.V_meta_109810__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971216440317456343367680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971216440317456343367680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109810__k11_aux.upper, PEqualNP.Outside.V_meta_109810__k11_aux.lower⟩
