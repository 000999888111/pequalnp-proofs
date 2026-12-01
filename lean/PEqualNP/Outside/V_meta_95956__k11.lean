import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95956__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1557377715573777557777775577777715573777155737775577777755777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x757075737773777575757577777777707570757377737775757575777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x55f0f5f555fffff555f5f5f55ffffff055f0f5f555fffff555f5f5f55ffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x557075715573777555757575577777705570757155737775557575755777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (25, 9), (11, 10), (15, 13), (29, 13), (15, 14), (78, 14), (19, 17), (25, 17), (19, 18), (23, 21), (29, 21), (85, 21), (23, 22), (25, 24), (27, 26), (29, 28), (31, 30), (94, 30), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (78, 70), (75, 73), (89, 73), (75, 74), (78, 74), (78, 76), (79, 77), (93, 77), (83, 81), (85, 81), (89, 81), (83, 82), (85, 84), (87, 86), (94, 86), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 25, 11, 15, 29, 15, 78, 19, 25, 19, 23, 29, 85, 23, 25, 27, 29, 31, 94, 67, 67, 71, 85, 71, 78, 75, 89, 75, 78, 78, 79, 93, 83, 85, 89, 83, 85, 87, 94, 89, 91, 94, 93, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 9, 10, 13, 13, 14, 14, 17, 17, 18, 21, 21, 21, 22, 24, 26, 28, 30, 30, 65, 66, 69, 69, 70, 70, 73, 73, 74, 74, 76, 77, 77, 81, 81, 81, 82, 84, 86, 86, 88, 90, 90, 92, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x84a6cc89
  | 5, 0 => 0xf6e94972e9ba464dd5ba2735d42ab9a8879752fe5d5da79c3ace65e225d9ea5115a41d68
  | 6, 0 => 0xfe90c564dc0183aab6d73b30981c673a8aed6415755dd7707043c7683ace65e228ca70c62045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0ffffffff0000000000000000aaaaaaaa00000000aaaaaaaa0000ffff000000000000ffffff00ff0000000000ff00ff00cccccccc00000000ccccccccaaaa888800000000aaaa8888f0f0f0f00000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f555555550000000055555555ffffcccc00000000ffffcccc0f0f0f0f00000000ffffffff00ff00ff0000000000ff00ffaaaa000000000000aaaa0000333333330000000033333333ffff000000000000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x832e05d32505c83255825b05325a05835905832505372165325405
  | 6, 0, 0 => 0x8375966837256637254668372e66d3725668725b66832560608325053725a668325f66
  | 7, 0, 0 => 0x8372566
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe72f1e73c78cffffffc104005bfcefbffbff0007bb8006dffc4ff07c97f0b697bbea6edf5bfcefbffbffe72f1e410400
  | 0, 1 => 0x18d0e18c3873a40310400400ffffffffffff18d0e1befbff03b00f83680f5bf8443ff920496844159120fff8447ff920
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70e1e73c78cffffff800000007c6681d9b5000fff8007fff80fe07c07f03681996a264a00700001d800c70e1e000000
  | 0, 1 => 0x38f1e18c3873ff83997e264afff1997ffe4a38f1e1ffffff07f01f83f80f00700001d800c97e6695d9b5fff0007ff800
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (37, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (15, 14), (78, 14), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (45, 44), (108, 44), (47, 46), (110, 46), (67, 65), (67, 66), (71, 69), (101, 69), (71, 70), (78, 70), (75, 73), (75, 74), (78, 74), (78, 76), (108, 76), (79, 77), (109, 77), (99, 97), (101, 97), (99, 98), (101, 100), (108, 100), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106)]
def r1sG : List Nat := [3, 3, 7, 37, 7, 11, 11, 15, 45, 15, 78, 35, 37, 35, 37, 39, 43, 45, 43, 45, 108, 47, 110, 67, 67, 71, 101, 71, 78, 75, 75, 78, 78, 108, 79, 109, 99, 101, 99, 101, 108, 103, 110, 108, 107, 109, 107, 110]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 13, 13, 14, 14, 33, 33, 34, 36, 38, 41, 41, 42, 44, 44, 46, 46, 65, 66, 69, 69, 70, 70, 73, 74, 74, 76, 76, 77, 77, 97, 97, 98, 100, 100, 102, 102, 104, 105, 105, 106, 106]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf7f03da5
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00ffff0000ffff0000000000000000ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaff000000ff000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd0ff07f07e0ffffffd00400fffa047ff908afaf9e7ad79cd655fbe5aef772fc6faffbfffd0ff0500400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe07f07e0ffffff800000fff0007ff800078f1e78c79cc640d964a652303c268319adf80fe0000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(37, 5), (25, 9), (29, 13), (45, 13), (25, 17), (29, 21), (53, 21), (85, 21), (25, 24), (29, 28), (37, 33), (37, 36), (45, 41), (57, 41), (45, 44), (108, 44), (53, 49), (57, 49), (53, 52), (57, 56), (61, 60), (124, 60), (85, 69), (101, 69), (89, 73), (108, 76), (93, 77), (109, 77), (85, 81), (89, 81), (85, 84), (89, 88), (93, 92), (124, 92), (101, 97), (101, 100), (108, 100), (108, 104), (109, 105), (121, 105), (117, 113), (121, 113), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [37, 25, 29, 45, 25, 29, 53, 85, 25, 29, 37, 37, 45, 57, 45, 108, 53, 57, 53, 57, 61, 124, 85, 101, 89, 108, 93, 109, 85, 89, 85, 89, 93, 124, 101, 101, 108, 108, 109, 121, 117, 121, 117, 124, 121, 124]
def r2sG : List Nat := [5, 9, 13, 13, 17, 21, 21, 21, 24, 28, 33, 36, 41, 41, 44, 44, 49, 49, 52, 56, 60, 60, 69, 69, 73, 76, 77, 77, 81, 81, 84, 88, 92, 92, 97, 100, 100, 104, 105, 105, 113, 113, 116, 116, 120, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1c824c55
  | 6, 0 => 0xd61221bdce189fc0c3e03a50ab927ca7a08308d78b6345508a12999173bf584e44e8cb8e328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c11111111111111111111111111111111cccccccccccccccc00000000000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030300000000030303030000000008888888888888888888888888888888b0303030303030300000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00cc3030303030303030303030303030303888800008888000088880000888800033333333000000003333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x8371e564371d568437156c84371643721568471b5684371068431a5683719568437656
  | 7, 0, 0 => 0x8437156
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
  | 0, 0 => 0xb5fd7bd77bb683202208000ffffff820203f83f57f23f6ebcebcebccfad7e0ab5dc495f37f77dfffed7f5ee08080
  | 0, 1 => 0x7c0a80dc090007d5000ed8000001f7f7f143143143305280a10a21125e07d57c8fdbffe0abffc49
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x306d3bd32bb7c3bc23ccb00ffffff000003f03f03f03f0c38e3ce3cc38c180034c8000f10f70cd3fcc1b4ec00000
  | 0, 1 => 0xfc0fc0fc0f000fff000ffc000003fffff3c71c31c33c73e4b10b35120c00c00c03c3ffc003ffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (37, 5), (7, 6), (11, 9), (25, 9), (11, 10), (15, 13), (29, 13), (45, 13), (15, 14), (78, 14), (19, 17), (25, 17), (19, 18), (23, 21), (29, 21), (53, 21), (85, 21), (23, 22), (25, 24), (27, 26), (29, 28), (31, 30), (94, 30), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (57, 41), (43, 42), (45, 44), (108, 44), (47, 46), (110, 46), (51, 49), (53, 49), (57, 49), (51, 50), (53, 52), (55, 54), (57, 56), (59, 58), (61, 60), (124, 60), (63, 62), (126, 62), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (78, 70), (75, 73), (89, 73), (75, 74), (78, 74), (78, 76), (108, 76), (79, 77), (93, 77), (109, 77), (83, 81), (85, 81), (89, 81), (83, 82), (85, 84), (87, 86), (94, 86), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92), (124, 92), (99, 97), (101, 97), (99, 98), (101, 100), (108, 100), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (121, 105), (107, 106), (110, 106), (115, 113), (117, 113), (121, 113), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 37, 7, 11, 25, 11, 15, 29, 45, 15, 78, 19, 25, 19, 23, 29, 53, 85, 23, 25, 27, 29, 31, 94, 35, 37, 35, 37, 39, 43, 45, 57, 43, 45, 108, 47, 110, 51, 53, 57, 51, 53, 55, 57, 59, 61, 124, 63, 126, 67, 67, 71, 85, 101, 71, 78, 75, 89, 75, 78, 78, 108, 79, 93, 109, 83, 85, 89, 83, 85, 87, 94, 89, 91, 94, 93, 94, 124, 99, 101, 99, 101, 108, 103, 110, 108, 107, 109, 121, 107, 110, 115, 117, 121, 115, 117, 124, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 13, 13, 13, 14, 14, 17, 17, 18, 21, 21, 21, 21, 22, 24, 26, 28, 30, 30, 33, 33, 34, 36, 38, 41, 41, 41, 42, 44, 44, 46, 46, 49, 49, 49, 50, 52, 54, 56, 58, 60, 60, 62, 62, 65, 66, 69, 69, 69, 70, 70, 73, 73, 74, 74, 76, 76, 77, 77, 77, 81, 81, 81, 82, 84, 86, 86, 88, 90, 90, 92, 92, 92, 97, 97, 98, 100, 100, 102, 102, 104, 105, 105, 105, 106, 106, 113, 113, 113, 114, 116, 116, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 12
  | 5 => 133
  | 6 => 410
  | 7 => 1359
  | 8 => 891
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd4dcce8dd590838c559e710b72db8caae8634b98ead6c3173e74b2e5aef4a8d36dc3c9c1fd3c98c1e2814011b46138f
  | 5, 0 => 0x6809be9867325b5d66af0b7564d937b5649e5f896166f36760f40f9f5e4782535d37c46d5aef4a8d5ae17bb45ae0d8775a84bb3555fa126b54d4eca650454bcf4ee846724e53f5704ae3b9cb497b9028485659b946406d443dcc79963b3b44c83aaa113d38fdacee3581d9b432defb1031b0394c3047884a2f28be822df9fa2b2dc5f8122b816dda2b2d9ef122ed95dc22d9e9c921df7e9f2116cb0220c503441fd1fdf11fb3bb9a1fb2c15c1df66c611d5dbe781cd0c0ea1cc5a3981bb060d31a49d41a170c3789151a474f1464a71714167361124a94f610a83ff30c73b6ee0c3d83440c19e3850bbd23060b25a26806e7cd3b05d9f86900a604ae00205926
  | 5, 1 => 0xf4838548ef03be69ed1c18a8eb01110aeac59476e8acfca0e80c1c98e78b29fce5fb4a01e112a23adfa52d46dee3b593dd1edf91d9b1e9d3d958ab84d85676add82ad832d7a00c8dd79abea8d17af9fad10a65c2d0ec236bcf42ff9dc92d5482c7a2a937c5a8fccbc3754d5dc097997dbf289a43baa432e7ba85f090b8c02b25b882f959b35da5bab1de6c7fa7742ad6a34152639cab1a609c0645ff97328ed49690788d9636ee0c93bacad8921d0b2691f54cc491a76fe58fa7a3488c18fdc38b5bc9e182ad2d697ef1f7317e1557037d737b967d6778587d55393f78fe4caf789632d9784f6a0377eb51bf74adb52e745f326a71a181f870c437dd68c669e8
  | 5, 2 => 0xfe5c5dfefd9dbebdfb2db3d9f778d515f556f02b
  | 6, 0 => 0x2d0c1b352cd6ae692cb84c4c2c5789b32c0753bf2b54a5692b17ff5f2afdbc662925bac727dc05c0275e69d9271b901425b240d12537b66524711e4224649724228e90a6214ea4272116cb02210bfe4720c37624208567c31ee86bd31e5050f31e2b48491db1e4e21d93a28b1d3b0e2e1d24737b19853d6d18b26c1f1837e1b316f2fb8416e041301653d9f115ef547215a2ccbc15a120bc14ec1e7a133958aa0feca5b70fc615a70f721b4b0efc89280dfe64490dc8309f0d47d0610b0831c40ac17c3b09c798b309b1c7d90764a5c40723a15005a7eae90589a8920507d9a2050179d204bcf6540479715d023cb44900d65e6c00d5012f005edb6000366b23
  | 6, 1 => 0x5704c61456d87e1c560cdaa8550c83e1539e5a16531a5ed652ea9ef752c42e7152a5ec1a524bda185217341451cff92a517ac1f350cc37c55072f3cd5024cbcd4f58d7cf4dc145514d7a721c4c066b9c4b560b5b4a722e7149fe680949048f0148594342451ed8c844786ef44463afa8445458a144323a3244205435438ef8cd431fab0d4297ad3d407a9d6a405c5b133fc4d69e3ebdb34e3ea651063d0b16e53cc5f2233ba165943b9de9403ab28e5d3a885a49398f6d0037f65ec537b4d7023757632f3701c371367d8b8735ea257935d436c8352e6d743469a86b3442de853398352e334a799e32f91cdf31d235a530d6b87e2f84a7862f50a56d2e9e148e
  | 6, 2 => 0x7edfe69a7df7d5237de3a0c07d737b967d65acbd7d55393f7ca8904a7b496c907b2d5aae7ab27a407a88fa0a7a5952647a11cc4479da175e79440f9f77dd82e677b76a30752f3e7c74adb52e749fe655728d31497278f576724ee538724d047571fb1f46714958be6fde43c26f8168e96e95811f6ba6d9c86ad21efb6a81f0266a0765ba6a02cb7069d1321069c64a946950d1d268bd08b86839b8d067bd7f8a679e6f8666e90cbd6663e510647b7c07644c476563b3b6a96377bd9c62cdd2596050aa9f5ec271c85ea98a415e837c1a5e4782535e39b37a5dcddc785cb52d155be71b9e5b316d895b123086591270ca589c58925864a2265784bfc657776ef0
  | 6, 3 => 0xa029d21b9e35c7bb9d3370ad9cf9359d9bff97159b60710e9b6028629b0367e3993dc587991f833098cef3949894068f983dc009981b25e896ea210596e3637396cdd01a96c5211c963333af95df58a6945f1541942ecb52942518dc93b1ea8693a7b88192834151924a2171915a94a6913250a39078155a9077ff1f904c1d038fc8eaed8f8507378f43e8188e54701f8e1d9d0b8ddb37168da3ab1e8da378ab8cf978fa8cbc6d4e8c98cfbe8c03d5198b8da8f78b72df238b59a6de8a65816f8a368e1f88f8940088884eb286bf19f2867c6f318461c2ae8437dac4837840a88307159382a476118266cda78154940b806d9895806a109e7fa0045e7f166cec
  | 6, 4 => 0xc92d5692c8eb47c6c7afbf5ec733aa26c65a18b4c62a5cc8c5f01d54c59d6d64c510bd29c4f27ad2c442ba41c3754d5dc2cc2eaec26ce681c2320e55c188d335c155344ebfdcbc9abf85fd43bed76924be2afdecbd51d2c6bc4af6c1bc2ee042bc109debbbdb311fba1711e3b96108cfb8dc6923b89e50cab882f959b8748743b82638dab8186a01b52b3edeb4e8a36cb38dc137b36cc8c7b36919dab3410d1db2b15729b2202ea6b0ab1fe8b0704765af89ea79ae0131a9addaf325adaca363ac7bf53eab053593aa329beca9e6affba9c1144ba70f3ef4a5ea0885a5e4c3e6a493b278a3e1eae9a3d41c10a3d21006a39cde22a2dbb615a1bdea7ca0baddb0
  | 6, 5 => 0xed3b5214ec5041d1ec303286ebe5029febc1c2fdeb20bb7beb0d498eeb0baa76eaec39f0ea37a9fbe9e9991ae9acac8fe915d757e8ef78ade8b2e77ae806ff14e7c8bc43e704dad0e6c9c847e67bf1a6e5495e09e4d5537be41decd6e1952eeedff78fafdfaf4856df6b043ddea98cecdce5353adc4ed215dba905cfdb3c972edb072a62d9b5858dd9256c03d859b1c7d57f008bd547c4afd4484104d3f10bf5d3f082cbd30b8380d295131dd276d0c6d24163fad1f2e136d1df9f21d18210abd12d4ba0d0ab2e2ccfbb8f4fcf81e84dcf71a7dfcf42ff9dcf3530c4cf28ed03ceb5e3bcce97a165ce57e6a9ce193792cdd62be9cbf529a1ca67af0bc97a126f
  | 6, 6 => 0xffe70b59ff499462ff00760bfed3f6a6fe85eb9ffe3fec38fce22481fca1e177fa780ea3fa47e960fa3ec92cf999f4cbf98672dcf77f3010f6e19d86f6425bdaf4c7928ef49fb024f3ca9cd8f3aa80d2f14e79a4efb0b9f2ef88fb90ef3b1eb1ef0094aaeea6c603
  | 7, 0 => 0xa35e04f0a256e8b0a10275909ec861709a77f170975d7d208f275e108ec67830891d3ec085814c60822b4a30821f78a0800c97f07c4f17b07bfbabc07b3f6a506eb86ba06e68293068c272d06702c4b0647a3af061fa53005d95f5205af99e50587632c052f63ab04fe885e04f14f0b04c274a204597f0c041f7e0404034158040002e003d14905038a2124037872b203652a72034602490313b7cd0307533202e845b702d6b59702ca036002a8b17402941f4d02754faf023627df022761440220a75201eaee5601e988bb01c1187e01c0a2e70176e6f1017599b5016cc13601190eac010daddf00e3454100ddacaa00d441bd005f6598001098fa00090fba
  | 7, 1 => 0x172d7a1716cd84bf1676cbd5166030cc164c7bca1631ff9615e7beba15e1007b15ceaad415b9e7a615568145152fb4ee151c6d69147650d0146ac20b13d47563139d02e9138e4896134d365e1315221412e2719812d5a05c12979c74127d7552127a8f3b1268587c124f85dd1246b2cf122f385d12244500122374611217d218118dc7e410ffd79210ffcc9c10fcc8a610d4bbe9102d253b10138c7f0feaf8120fb3dd720fac48fb0fa26a3a0ee56b980e18e35e0e150fb00d883b0a0d76ae3b0d69f8b30d1d99450cbde4070c68560c0c57e4730c51f0e90c50b1400c4c29960b29201c0af51e030af3449f0ac8f7890ab0b4be0a788b8d0a6e173a0a69e8c1
  | 7, 2 => 0x2279f790224177ba22296db4221fe481221f1fc421d4aab721b0ac8821955250219441182119934a2116cb022108fc2920d44a1520afee1420a3afea2086e9f0206a9523205fdd7a205e06a12014f6c61f3c923d1f3b29621f1e4fe61f0ba1e01ed7b4ba1ed16e9a1ec5cdd51e9ac82f1e99ebb21de3669a1dd253aa1d3c2d0e1ceaccc41caf01861c6b17f01c1b4f211c0542ae1be5404a1be51b771bda33fb1b82ae311b64bb391b1296781b0feac81ae869901ae581921a8af6b41a64ce491a48036e1a35a33b19dea58d19c28f0e1990eb47193520121931313f190ee44f19011df918a97400186a6ab91827dd8517f3691517b089701791d54717586137
  | 7, 3 => 0x2ed47f692ebc2b892ea2529b2e50538c2e3edcf82de2370e2d8fa4172d4f3e1b2cd6ae692cc663a72cbc9bcf2c8ff57a2c6d3bcb2c5edd722c4992882c176c632bbb2e692bb7946e2bac924d2bac62152b7caa832b6264c42b57f9062b30777a2a3bebea299a107d2988d86d29689b072966b31b2907954e28e7344628ab0abf2858199b276891f8274327e32720cd9e271b901426c263c026b2557d267ef69226766aaf265d765726089d1525fbcb9d258e4f99254d36b025436e2a252bac0a25209d8b24a1ae6b249ed5922465667b2460eddc24193e012413eee123f4142323daaaca2383cc20236d872b2355f3872340355e22d9518222b6e41b22a46bf5
  | 7, 4 => 0x3ce114f33cabcc2d3c3d3bb83c0edef13bdd40a63bd1da953bce382f3bcbcbf03b6da7023b1a1a5b3af6e53f3abc37543a86b2df3a78e4063a236c5939ef957239e5478239529d453949673a393f845d38bc87af383f92aa3816df6337d56d43375336a0372a030136b91acf367e3a47364414c635ed609335cd8be0358c2a0f357b20a13566df37356054fc35001e8d348f38a4347febe23437b0023374073f335a973e3329385c3315346132f7a626328181fc3263c0e532574ada318de7f731843197316eb7723143cb5b312a565330c1874830b3d2e530a7b316309f324c30773b9f305d900f3028c1e92fa440a72f3605002f2ce4cc2f0fa6db2ef31ebe
  | 7, 5 => 0x49da3a1a49c3e1524989a3a14982a83a4978b16b495571c948eba98648d1af4748a6f85548a0f85a48a074f048471d16483af84e4831d79c47f5327947a038ad47690df246d8366846a9862346a86dbe46948b3b4654c25f4646964645ee5d0345b7209945637202455c6b0f44aa5868446036eb440fa0724386065c4361a93f42e5da0542aa1d8c428bfec1421dfd1942085da642054ac541e7086e41d2ae97418fb1e94135385240f555e240dca5cb408b77f1405479234018fd083ffabab13fef207d3fe220ef3f28ddba3f2174683eb2c0243eab433c3e95c4403e43a00d3dcec4d33dc5e4f53da1925e3d6d90453d46296d3d42f7223d2c12ef3d28969b
  | 7, 6 => 0x567f2fe3566cd1dc5660ed8c55e8acb955e5f96d55cf86e7554f9bc454ff352254e33bd454b7c9be5489188854754c52542b245f536c05135321b29352e892b352a000825281be2b525e8cb1525b415a51ea315c51991d10519206525143c95d511d87d051052cb450ea70ae50e3852a50e082e4505711a45014689250145d9c4f56601e4f4bf2ac4f4815b24f3dc68f4f051f774efcab694ebea1d94e6690584e1cfbd54df35dce4deb8f024deac8fa4dc7df584db4aeb74d25fd534d1773584ce0b8b64cbe08404ca853ad4c9443764c83a5fa4c2270ed4ba1a81c4b90a0c64b1dc6ec4af02cde4ae2dcfb4ac5b9a74a9db5564a5f063f4a026f7649e3f09d
  | 7, 7 => 0x617bcd026170885560b4ef9f60a0007b601fdef6601628c45fe8db155fd22fae5fb2d2c55f722f0b5f57bf115f26b3f45f0ef2405e8fdea55e2745f25e0501665df28a2c5df0bbc85da43b845d9fa2535d81b6995d3e69435d239d705d19a6835d0f88c95d0ea0995ca815a85c9e08575c9cdde15c9424d75c8767fb5c8038c55bff5dc45bf685265bf3cfaa5bd39b045bc0aead5b5bdba75af9d14a5a75d34d5a659f515a25d20559ff99ab59ef4f8159c7dc1a59a5278e598bd127595f39e2593f69f9592f713858632b7758145f97580bbd6f57f528ec57d5f08357cf4b625795859a5783654a577cac4657725e565744d1d6573ac32c56fee7b256c51a70
  | 7, 8 => 0x6c9037f46c8a5b1b6c525c296c3955c36bf6889f6bdbbe3f6b952bdd6b9213156b6ff1bd6b5bdf6b6b50f7ef6adb7f2d6ac05b686a91573a6a31dc946a1c891469d59c896985103f695d184869507cea694823b469026d6f68b40c9568afb55268aea17d689be09068552b0767daed8f6785f0ee6760805466cac7ce66b227d966a7d9e96688032766411bde662f67c766042fab65d6f4c065d4670165cc2a0565a3f96a65a24d6f65a1aa9e6586c3336524d4b465026af764e4a61b64b2fce3647e4f746452387d6421a20f63d279b5638c302e633b99b562c734b96293a9b2628da2826213a720620d202961f39bf961db57fa61cee55e61ba7c19617c291a
  | 7, 9 => 0x78324c6677eceea577911035775423aa7736e83d77322ee87718ec3976c17edd76ba1dcf76b9ebd7768497d97656a3a87655c9c17638628975ddd2ff75d861e675ae762f75a90ab175a260a675904a5874c31e337480cfe87473effc73f4cb4673d7b1d073a42ebe737fd95e73571da273367b887318b35072edbd6672d43bb37290e2c972882a87725cb80172593328725540b171f9328571f2ce2371c8eb3f71bfeff57199e6aa710c1644708c04e07073cf147063e139703ee753703b6e67703a5e97701ae59e7001187e6fabdfc36f4c31176f1af21f6f0d31046eb8d1a76e7d88a06e21c6c16dea9b1c6de910696cfff41d6cf2dada6cda83836cd6c939
  | 7, 10 => 0x83b1fbbd83adc4538395fa12837e504a8328b1c483134f6282af60f182649a2081f99a1681f845f081f4bdf98147487f80a11a4780980f6f806bd010805dd022805cd3f88056f254802d20f97f6643967f480f877f172dab7efe28f17ef84a7c7ee50b877edfe69a7e9e284e7e7d88217e36f1407e2162c47e19168f7e0913087e0554697dec23c97dc6b32f7d58310d7d4c2e8a7d475ee27d30faa97cfd474b7cea26557cd419eb7cb808097c3d279b7becf60e7be3ffbf7bc7bc8f7b8f630f7b6994847b227e697ae2c92f7acebcfa7acbba4c7a8c90b579e783ce79e3608579da40517959983a7951cb48793f96427911f3f078a11010785df83a784384be
  | 7, 11 => 0x8f5456ba8f0d92708e4a8ecf8e112fb38df15a668dbcef368da15e9c8d1856528ce454398ca8cf508c384a368c2d62ba8bc699bc8bb7e9f88b4ec28a8ad351448abceca08a83415b8a0e8f9289ec54ab89da4aa789a4f14a89630fd8895dd5d789457478893753b2891cd1b188dc4f8288db1f0e88bc9966885e78c2882622d08822531b87ef607b87e6404787d8f01a875bae16871607bc86d07f6f8698f625868e9052868c79978682087885ec700985a3ed95858b4554856fb48c852ba8fd8502ee0384b2bc76849cf0f78496e31e84947a1f8491c2ee846045eb845c56228446f36f840328a083f17b0283e9d2f583d8973a83d55b4e83c1538f83c05f44
  | 7, 12 => 0x9ce9e0779ce38a169cc06a8a9c8e153e9c542b6c9c2f45089c1303029bfd82819bc095f69bab27c59ba497f59b42c2fa9a5a1d339a59a0ef99d9713899bf2c9199a96ef6996fd4f0995bc4f1993a6305986b8f8598640f429805368397ed280797ed1a8297d358d897bde10a97acbdb1979656a296ec295d96a5e729965daa89954d96bb94eb11fb94b41c9b94b35c5a9487959f94791ddb940deeac93f5d1c193d4cecc93c53f1393b1bee3938c4e499347b7de92f80c7e92bfb62792ac29d292a8f0ed928f37499202c2b591e8810f91b2561391b24d65918535209153984891499f6e9131ed27912be3fa90ebe93890cda6e18fa5c91d8f9568fc8f65e471
  | 7, 13 => 0xa999d69aa94b3a55a93a1933a92d13a9a89574a1a890d603a86871caa8564541a84eb3eaa79cf0cba79216d5a73b2015a6a1fa46a699e0a7a68b9523a67cd53ba658e28ba6240787a5df58cea5c41861a579b2b4a55cbd61a4e76e44a4d32d8aa4bc5e18a46f8489a454e127a40c9567a2d4b0bba29e7d11a2939595a23a6db9a22a07cba1e8076da1c4a359a18251f9a17d8512a12ecd69a127f717a1252af4a0b6ecefa0b359d9a096083ea0872445a05b11eda01b88d49f4f3b7b9f2dd7079f0bcb349ef5815a9ed45f539ebf4db09ebe1e089eb96a409eb466349e7462ac9e36c5729d8a44709d5096479d4d5c079d405fc69d2f19b09d1992669ceb1e69
  | 7, 14 => 0xb5bc526bb5a4d64fb55bb435b5186e92b50b1dbcb4c9e499b48bf906b45d2689b3e015deb3aadc01b38e477eb36ec44cb34f9867b33ac233b3269d65b321cb04b2df2d80b25f9167b218955db2115aa0b1e8ccb3b1ac4c58b1743c21b15d7dc9b12b8a76b1227ec1b1011c33b0f637fbb0f0de3ab0a26912b099d506b07fffe4b07dc9feb057dd3db0424f3cb03607c1afa095e0af8bdf04af4fff67af153b88aea20834ae54042aae46bcf3ae398bb3ae322b3fae09dae6ae06a299adc0bf04acfcf248acec869baccea3c8ac9d4b7eac5bd2c7ac52b293ac42de03abb41e7dab595bfdab3b19a6ab1a4f76ab0e20e8aa81d455aa5c049caa1d5a1ca9c2b3ce
  | 7, 15 => 0xc110aa9ec0b00ee9c07bc497c053f05ac047c27ec0219fb6bffec577bfc77b96bfba1f23bfb5ab47bf94e0d5bf6b8354bf3e9b05be72770fbe592a73bde4596bbda6d551bd90129cbd57b1efbca68e0abc74fcc6bc55bb8bbc53f60abc458ba9bbdb311fbba08d2ebb396065bb360bbabb0381fbbade83e6bace1b3bbac04667ba7e2584ba67167eb9ff00ceb9b0e635b99cdd83b96e9fb1b950e592b94cd0e8b92ae425b8d288efb89a4bd5b8665c48b864182bb85bce8cb853c531b7e3b7edb7d3b3b2b7b89e03b7a3eb08b79657c8b78e6097b78e29f2b78cf8c6b73af671b7156339b710088cb6c24fe5b6b87180b67350c7b630075eb5f12616b5d53bad
  | 7, 16 => 0xcedd078acec118a2ceb9b6ddce4fd9a5ce021077cdbd0f34cd88a925cd7fd6fccd5cbc76cd53c50ccd2dcdf1ccfe52ceccf20270cc6544b9cbb32b5bcb9ea67ccb8040fecb59605ccb2211b7cb214f4fcab28e00ca9be243ca8f036bca4bcb1aca0713fec9ed222dc95767d7c945605bc93a6cb9c8fab86ec8ec387fc89102e4c85a0578c7f4ba67c7d6f5bac759f960c70007e1c6d4cfb4c6a88217c66feddcc639282cc5cd679cc59b4121c5984299c56630fac526a1a9c49f11efc4843f77c45af3f8c3ff26cdc3f793dcc3cdb157c320d880c306eabcc2d5e48fc2c952b6c25b0dedc24a994bc1ef4465c18604b2c16ce0f6c16769f5c155344ec13f36db
  | 7, 17 => 0xd9b38a9fd95a882ed91e700dd8dd1b5cd8c49050d8c02ba6d85bfd9ed7f295bcd7a72a1fd7a57b10d74b9fccd739dc77d6d2720ad6cecd3fd68507a9d682407dd673f541d6724d8dd60f97a1d600ba5dd5f4d95dd5ba15f0d5723b89d5669d3bd54b18fcd4fc7d29d4e71ac7d4ba787dd4a27a0dd49630dbd46da0e1d45d1093d43ee6d4d4397df6d40d082cd31e4cc9d317b4a8d30cbe06d2c64fe3d2a0df49d2804852d275bea4d24163fad235db87d20b26c3d1a9d52cd19c3e95d1463caad130158dd11fcec7d0cdacf8d0b39a5ed0aaf3fad06dac55d028c3cfcfe29404cfc5ce49cfa78bf2cfa3e4edcf407144cf1ff9efcf007eb0cef44ef4cee30d64
  | 7, 18 => 0xe7671898e761d9afe74256dbe6a9d267e69c1567e68c42cce651a75de63a60e5e60c1941e6036a68e5f53b92e5d3c32de549403fe53031e4e514bc35e4d4099de4d3fea7e47ff537e452c8bee41decd6e3f062c0e3e7be8ae3bc4c74e392bed3e32d3003e2bb6d3fe2ad2a9ae2ac8e8ee1fed02ae1ed1569e1e65a62e16a10dee16874dae139f5b1e123dac1e0b1fdf5e0921612e0277a65df752a01dee842d7debad3e1de6b731add33b32add1f7e3fdcd3cf97dcd2ce94dc9f5b07dc8699b5dc6e1d31dbbbd8b2db8828b0db78bcafdb73c42adb6edc8cdb6cb036db57c61adb2d59dedb072a62dac51c2bda706628da3c3f16da208f12d9ec8cf9d9c529f5
  | 7, 19 => 0xf1750d29f13b674df0febeaaf0e6f45bf0befecff0af8180f0a2ede2f08b4205f0804fb8f02d621ef016f01defb97255ef20f6efef1f004cef1ce00eeefdf988eec5ff6fee92d322ee5c41c7ee0f2c2aee0badebedd48848edbadfe1edb1d2a7ed6faffaed64e3abed5c99b9ed4b5bdbecc677c4ecb0f16ceca7257eec951fcaec5b0c38ec23d596ebe81eebebcbaa8cebb14bd7eba35667eb84bb7beb7d6d97eb744675eb3759eaeaf3ab7dea9f905bea4e0cccea4e01d6ea3b138cea37daa7ea2c7e8ae9d2a346e9a2dcdfe9819e2ce97b99cce96df958e96ca935e961c1b9e953699ee89a87d5e87bdcd7e877d9dde806ff14e7e61875e7ca3cebe7bf7392
  | 7, 20 => 0xfd100542fcb7da38fc6c42effc699d43fc02bbfefbd296bbfbc97687fbb3eaeffbaa49f4fb7b65c8fb763187fb3a3c78fb3a3182fb0edb59fab421f3fa7b3f14fa7ade33fa6d2ca9fa6b5027fa4df165fa227f4ffa0eb0fff9deadd5f99345e1f9882daaf9632c00f94cd436f905cab7f8df86c4f8d8aad7f89716aff88a6de2f8534844f7cd0935f7aedcd5f778a92bf771dbe4f75b0d17f75b0221f732c22ff6f848edf6d17453f677990ff6677dddf64efb5ff63901fef55246cef5352e2df5339474f5337584f4cab5a1f4a87c20f477123ff47418e3f469caf3f3e928d1f376fbc5f3643e79f35e7998f35013a3f2d4cebaf264f621f1ee5b8bf1e87b9a
  | 7, 21 => 0xfff47b90ffe836c7ffd52eb8ffcfb59fff7b509cfe7316d0fe3e28e3fe2c8ed2fe101df5fe0bbef5fdc43424fdbd80e7fd8dd4b3fd6e4288fd28e004
  | 8, 0 => 0x127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d118dea88113e8acd1134d98b10cf47f7100673930ff546020fd78a7a0fc3b1df0f0eb80d0ebf39420e6d5e210d82bce40d3268a60c773f860c5d09e50c51f0e90bec28f30a7b81a90a79ceff0a6e173a0a1fa6d609de22d109d68ccf09a77f170977b66d08f35af208ed0ac9087bdfb40819403207db97c807c4f17b078c2302072f7f9a06e0688e06dee921069910f80630f1ee05dedabf053879fc050b2bb104c0635403f7cd4703b7b6530335e21d030b9f2e02e845b702ca036002c61e3b029f3d0301bc888d01b5833900e490f200e34df100ddf2a300cfb35b00be36b100a224cf00274461
  | 8, 1 => 0x2629e4ba258b0893254a64ef25050bbd24ebbc0224582c8423c8f7f12365b7f722a83ace22a1785d224ab559224177ba2240676921cb364621746136213adaef211ed87820d53b2f20d44a15207832041fe8ef321f598dcd1f233dd11ec5cdd51e57e5a11dedaf2f1da88e9b1d6cc1251d29cf891cf51ab41cca14431cb620801bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51a8a871e1a702cc51a69146e1a64ce4919adf713194af0fa19056fde18d249fc17f80b7217beeb92179e925317449501166637bb164c2c8e15ecdf7b15d5932115c9f8f4153db50e14e4c63813e03d4013d4756313b9b29913753dcd136e7e0313172ba712f6841612d340b4
  | 8, 2 => 0x36703f89360b263135758c3a353ad8eb351f28e734d4c7a5348f38a4345e83af3415ef49340a2dc333c660013396ca933380ffa73375fbca32f7a626326090e23229dfa7321af59831cd2cc231caa44b31aa0186316461b03157935130f503c12fc98a532eefab222ee480802ed9eb762ecb0af82eaf12402e8161812e615bc42e5ad0f42e47492a2de250752dbc729b2d8fa4172c87fdc02c07c3d52b7606152b61d0852b1fd4852b1385c82adb030f2aa9980d2a92cbe42a55399d2a4383fa2a23fcd82a134ad9299a107d298a64c92946da2729325548292cd5a028e43b1e28d33cda28a63d6f28560be2281f5435277001772753ef9526ce1b85263c19f4
  | 8, 3 => 0x48262bfc47aeab8247aa86504747e7a84729fcca46f5708546e7186a466ebc01462e36a1460f73274553225e455186bb454ab35b44fac76444e8ce4a44bce07c44a1f9124464ac9d439fc80d43007ac44210a9cf419325d2416b83fa4129e34b4123d2d440fbaa5140f0ab7340c7e70740bb7374404f1c0b3f6bf1183ef803273ecda47d3ea9d6383e95daab3e8e344a3e70b6583e5133443d9b02fb3d7fd0903d5b38783d421e443c82caf53c1a0eb13c0edef13bef7fd43b76a8443ac240543ab903833a93fdb63a5d6d8d3a2a281839dce9fb3958a0f338b598033820ffcc379bce513794f8c737839df3377bcee3375cae673758d8c136e56d9c36749073
  | 8, 4 => 0x5cf92bd15c4f4d0e5c09abb45b104e755ad971495abc8ed05ab1743c5aa50f235aa2a1875a6b94de5a659f515a3189ca59966aca58f2430658afec9558804da1586cdc5d57897d185783654a56f6dacc56e4d51856c51a7056bc14ea562eb611561ff84d55cccda355b56957555817c95530597054e37b6a54b7c9be549db724547a381d53fb2ca953064a7252f4ce4052d9dbb352c7434051dcdb1f5169f3c250a5f51e4fd860234fb656414f3dc68f4f23b3f54f0792e54efcab694ef8d9b44ea4dd984e8732a74e1ef0d14e1079c34d8b8bdc4d24897f4c976bcf4c197ce34beff0934b8bd0864b4e8ead4b035ec64999d4f84982a83a48812873485d3356
  | 8, 5 => 0x6cf810de6ce1db266ccba2d86c6fb5386c5cbeca6c3fb0cc6c2af9786bdfc9916b1be9d66aad1ab56aa6156169dfd86269a2686669a020e96992b6f7698f193a698745fb696c7d4d68aea17d686b79bd67fd978d67c3833567a27639670c27f966d67f9366a00faf668492776673a3f36627b9f1661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665241277644ccdc163f73fc6632cf89862d211796256236e623d59bb61c4ca0961aab76f615fcb7160e2837260de9ed75fe8db155faa0f485f8fb3395f7d37875f0070025ed814615ec4e5225e7a70745e76f40d5e48a0085e46c38d5e10b92b5dfdfb1f5df503545df314645d220a4f
  | 8, 6 => 0x7e29734e7e0554697df89e587dbe67387cd1c3137be224367be06ce07b6994847b4f81ea7b0689127b0410d47a915ed17a72d5957a4a86af7a0189a879eed83c79eac4a4796de2c7796cd8a3792ebd06791f4af378a39994781bbe88775fe21d770394487656ba3b7610422375d9148e75ae762f75a3384475835276757c98e97506df3b74c128e3748f851c74755ecb7433b9e77432ac4a73f2d57473d6544573c806ee739aba4d73691db5731197eb723243b5723112c271a9fb3471a4fca77159ccc070c409cc709007b36ffad12e6ff842d26fe72bac6fe334a96fd1ee616fb267426efb5b9c6e4fad386def1a866ddf9bf86ddf391b6db13d6a6d3d8664
  | 8, 7 => 0x8f4f54978e2754df8d8d8c8c8d1b13c98cf9d90f8c564a1f8c18df7f8bf9ac1f8bd5dd3d8b56f2bb8b485b348b0bc2d48af104c38abc432d8a74a4cd8a59084f8a31c075898adeb0891d8b73890870db88c33707887fc317882cc929878f7c00873abcfc86fa61e786ef7c7886ca8c49869920c38679d8ee863e8dca863e57cd85e7037d85d3a58185ac8cf985ab354485618e778552cf1785096e7584be5e8384833e2e847d64f584554d6184515c628379858d8315e72a82b4986e82912c538245fc6c8216ab9881a96b4a81825f1680f84f0980bf2f2980808c4180761e008059a2527fecd8c47f3218677eaa79ce7e66cd0b7e4d01797e439ce07e29b610
  | 8, 8 => 0xa1227608a11191f4a02f27bea01ea369a011c4b79fdffdca9f859b959f7083209f665d639efa078e9e7fde839e6b37349e57715f9e3da5289ddc40279d5b548d9d4346a79cc887c49c702a6a9c2c93259b2729919b1796dd9ac5a49b9a6fb1559a3282559a24df759a1ae87b99f3538199d58c1399a889eb999eced89980045f98c4220c98a02c33988a940b9856c76d981a61ab980b978697628b17973ed5bb971b78fa96d0746a96bfd52d95f6170295beaa369575775e9403e07a93ef512a93808039936e5d7d931eceb792271bc392251e769222e77091b25613916cbbed913ca0a89132947790bb5efa904481bd903fc8419036465c9016997d8f7e85b7
  | 8, 9 => 0xb5665fceb4c98cf1b38e477eb359fd8cb34f9867b2eae545b1c03c6db1b9b89cb12b8a76b07988ffb03aa971afe6373aafb0ccd5af22ab5cae7733f6ae54042aadeac070adda541dad50cfe1ad3efc7bad2b887faceab540ace500f9ac98ce43ac905a35ac857047ac72258eac5812f4ac0707d9ac03c689aba938e9aba72f48ab8343f3aaab0016aa84aba5aa3ca0caa9e83c70a9950cc8a9791b16a9244f92a920f00ca912b9cca9026a7ca854886da850758ba8249728a7d6ccb2a7a34756a787170ba7325707a6c36e48a6b70739a69ea38aa68b9523a641cd3da5cea71aa4dee54fa4bc5e18a3615ec1a2dc573ea2856c09a23e0734a22ad984a1893cd7
  | 8, 10 => 0xc6961c3bc5ef678bc5d12534c5be8018c5abd254c584ead5c4f7e234c4c3a943c423cc4ac401c7bcc3c94e1ec35c2706c31a71ffc2dfe1a9c2838668c2054b3fc1c961a3c1c7c6d9c1a239bcc1a17268c1162fb5c0df66a4c05ae385c03d8b37c01f313fbffa6377bf6f06c6bf50d252bf203be4bf043721beaa9bedbe91d0bebe91cc00be46a967be3cff8dbe33af47bd65de7abd29a123bceb6dddbcde6e47bcb2b5c1bc61b383bbe65413bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb9c254c7b9b7a8a6b988c5cfb94a71c2b917cd8fb91526ddb8abfda2b8a6039ab7f3667ab777c4cfb7304f88b6e81122b6b87180b5f3d32ab588d7b8
  | 8, 11 => 0xdb1f1e4fdaa5403eda67c8b7da3e4308da3bba91d9d7a6ccd980a4dad92f797bd8bf007fd8a058a1d843c6d2d83ae811d7a73494d76b586dd7575791d744e4e4d7202886d6d9413cd5785759d54d50f2d4e71ac7d4e53f99d4cda1f0d4950c5cd4518c1cd4289873d4029aa7d3cc1155d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd292fa8ed271b2e9d1c8715bd1273473d0cad57ccfece1f4cfe6e6c3cf7e006acf539ec1cf1ff9efcee30d64ce077de0cdd18bfbcd75390ecd3d5fe9ccaea0ebcc2fba9bcbc2a3a1cb9ed109caea6e3dcacc134fcaada87dcaa8a944c93813c2c9142890c8e4a6bbc8da1223c894752ec7cdd10dc78e6c5ac702c5f5
  | 8, 12 => 0xeb9a0147eb6e52dfeb5d2db6ea6b2033ea52f08fea37daa7e9c11186e9ac4e8ae991ac6fe98d012ee98519f3e955a311e90c618ae8ec87bde8509b6ce816f027e815afe5e7f0a22ce7b46f4be7a23e5ee646e807e5c574c0e5b9d19ce5b3348ae5a89a31e548998ee5439b84e4fa4eb6e4ee52bee49af9b4e48b24f7e47ff537e3e7eb29e3db6be9e3bc4c74e39c45fae2b31bb3e2466b42e1daa23be1b418c1e145aa89e0dfeec2e086faa7e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469def13f23deea97d0ded08536de19c3cddd836026dd2676c2dcdb46dbdc91d7bddc75c01fdb9cc1d4db78bcaf
  | 8, 13 => 0xff42f187ff1600c5fea82cddfe1aa226fe02d276fd6e4288fcfd74c7fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb43b527fb1df33cfa3b72c5fa227f4ffa21c40af9305a69f886cad6f7ee0caff7965a78f7705476f70383bcf6b4635ef6b1a46cf65a6128f6434feef5fca222f5d284e5f4d53b27f4a87c20f43ab31cf35ebae6f2d80fa1f2d2750bf2d1f2adf2721ab8f1a19d78f1551f9cf12fc9b2f110d2ecf0fd7c3cf0c94cbff08bbb4aef7c4a35ef602a22ef56e089ef463ff4ef3b14b5eee74714ee9ef714ee7f9804ee43f5cfed2e727aeca13251ec02065c
  | 9, 0 => 0xfe45f0f3faf0487bf4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c03d8b37be137c31b777c4cfb398956eac905a35aa83b7faa68b9523a31aba40a11191f49222e770904481bd85e9baae803527297be7163e6aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaa8a8aaaa8888aaaaa8a8aaaa8888f0f0f0f0f0f0f0f00000000000000000ff000000ff000000ff000000ff000000f0f0f000f0f0f0000000000000000000fff00000fff00000ff000000ff000000fcfcfcfcccccccccfcfcfcfcccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf000f000f000f0000000000000000000
  | 0, 1 => 0x555557575555777755555757555577770f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00fffefefcfceeeeccccfefefcfceeeecccca8a8a8a888888888a8a8a8a888888888ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0c0c00000000000000000ff00fc00ff00cc00ff00fc00ff00cc00
  | 0, 2 => 0xf0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff000055555555555555555555555555555555fffffcfcffffccccfffffcfcffffcccc03030303333333330303030333333333ff00f000ff00f000ff000000ff000000f0f00000f0f000000000000000000000
  | 0, 3 => 0xaaaa0000aaaa0000aaaa0000aaaa0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000ffff0000ffff0000ffff0000ffffffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffccccffffccccffffccccffffccccfdfdfdfdccccccccfdfdfdfdccccccccf8f8f8f8c8c8c8c8f8f8f8f8c8c8c8c8
  | 0, 4 => 0xcccccccccccccccccccccccccccccccceeee0000eeee0000eeee0000eeee0000ffff0000ffff0000ff000000ff00000003030000333300000303000033330000ffffffffccccccccffffffffccccccccfa00fa00fa00fa00fa00fa00fa00fa00ffffff00ffffff000000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 0, 5 => 0xffffff00ffffff00ffffff00ffffff00ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f000000000000000000000fffffffffffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000f0f0f0f000000000f0f0f0f000000000
  | 0, 6 => 0xfcfc0000cccc0000fcfc0000cccc0000fcfcfcfcccccccccececececccccccccffa0ffa0ffa0ffa0ff00ff00ff00ff00fffcfffcffccffccfffcfffcffccffccfc00fc00cc00cc00fc00fc00cc00cc005555ffff5555ffff5555ffff5555fffffffff0f0ffffc0c0fffff0f0ffffc0c0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 7 => 0xfefe0000eeee0000fefe0000eeee0000fafa0000fafa0000fafa0000fafa0000fff0fff0fff0fff0ff00ff00ff00ff00ffff5555ffff5555ffff5555ffff5555f8f8f8f8c8c8c8c8f8f8f8f888888888fcfcfcfcfcfcfcfcfcfcfcfcccccccccf0f0f0f0c0c0c0c000000000000000000000aaaa0000aaaa0000aaaa0000aaaa
  | 0, 8 => 0xfcfcffffccccfffffcfcffffccccfffff000f000f000f000f000f000f000f000aaaa8888aaaa8888aaaa8888aaaa8888fff00000fff00000fff00000fff00000fcfcfcfcccccccccf8f8f8f888888888f8f8f8f8c8c8c8c8a8a8a8a8888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0fffff0f0ffff0000ffff0000
  | 0, 9 => 0xfffffc00ffffcc00fffffc00ffffcc00fcecfcecccccccccfcecfcecccccccccf0a0f0a0f0a0f0a00000000000000000ccccffffccccffffccccffffccccfffffafafafafafafafaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a00000000000000000f0f0f0f0f0f0f0f0a000a000a000a000ff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 10 => 0xfcf8fcf8cc88cc88fcf8fcf8cc88cc88fffffcfcffffcccc0000000000000000fa00fa00fa00fa00aa00aa00aa00aa00ffffa8a8ffff8888ffffa8a8ffff8888fcfcfcfccccccccca8a8a8a888888888fe00fe00ee00ee00fe00fe00ee00ee00fca8fca8cc88cc88fca8fca8cc88cc88ffff0000ffff0000aaaa0000aaaa0000
  | 0, 11 => 0xf0f0f0f0e0e0e0e00000000000000000fafa0000fafa0000aaaa0000aaaa0000fffcccccfffcccccfffcccccfffcccccfefefefeeeeeeeeefefefefeeeeeeeeef0f0f0f0f0f0f0f0a0a0a0a080808080fffffcfcffffccccffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 12 => 0xfffff0f0ffffc0c0ffff0000ffff0000faf0faf0faf0faf00000000000000000f8f8f8f8f8f8f8f80000000000000000eeeecccceeeecccceeeecccceeeeccccfffcfcfcccccccccfffcfcfccccccccc00003333000033330000333300003333f8f8f8f8f8f8f8f8a8a8a8a888888888ffa8ffa8ff88ff88ffa8ffa8ff88ff88
  | 0, 13 => 0xffffffff00000000ffffffff00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa88aa88aa88aa88aa88aa88aa88aa88f0a0f0a000000000f0a0f0a000000000ffccffccffccffccffccffccffccffccff00ff00ff00ff00000000000000000000000303000033330000030300003333faf0faf0faf0faf0aa00aa00aa00aa00
  | 0, 14 => 0xff00ff00ff00ffffffffffffffffff00000000333333330000000033333333fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f5f5f5f500000000f5f5f5f500000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffaa00aa00aa00aa00f0f0f0f0f0f0f0f0ffffffffffffffff
  | 0, 15 => 0xffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000fffffffffcfcfcfc000000000000000033333333333333333333333333333333fafafafafafafafafafafafafafafafafcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfc00000000fcfcfcfc000000000ff00ff00ff00ff00ff00ff00ff00ff0
  | 1, 0 => 0xfcfcfcfcfcfcfcfc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fff0fff0fff0fff00000000000000000fafafafa00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa855aa55aa55aa55aa55aa55aa55aa55aa0000000000000000f0f0f0f0f0f0f0f0
  | 1, 1 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fffff0f000000000f0f0f0f000000000fffff0f0fffff0f000000000000000000f0f0f0f0f0f0f0f0000000000000000fffffffffffffffffcfcfcfcccccccccffff0000ffff00000000ffff0000fffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aa55aa55aa55aa55aa55aa55aa55aa55
  | 1, 2 => 0xffffccccffffccccffccccccffccccccff00ff00ff00ff00ff00cc00ff00cc00ffffccccffffcccc00000000000000000f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0faf0faf0faf0faf0faf0faf0faf0faf000ff00ff00ff00ffff00ff00ff00ff00ffff0000ffff0000aa000000aa000000
  | 1, 3 => 0xfafafafac8c8c8c8fafafafac8c8c8c8f0f0f0f0f0f00000f0f0f0f0f0f00000cc88cc88cc88cc88cc88cc88cc88cc88ffffccccffffccccff00cc00ff00cc00f00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0ffffffffff0f0f0f00000000000000000ffff0000ffff0000ffcc0000ffcc0000
  | 1, 4 => 0xff000000fffffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a0a000a000ffaaffaaffaaffaa0000000000000000fffff0f000000000fffff0f000000000cccccccccccccccc8888888888888888c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80000ffff0000ffff00ffffff00ffffffffffffff00000000fcfcfcfc00000000
  | 1, 5 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f000f000f000f00003030303030303030303030303030303f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffccccccccfcfcfcfccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff00000000f0f0f0f000000000ffffffffffffffffff00ff00ff00ff00
  | 1, 6 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fff0fff000000000f0f0f0f000000000ffffffffcccccccc0000000000000000fff0fff000000000fff0fff000000000ffffffffffffffffa8a8a8a888888888f0f00f0ff0f00f0ff0f00f0ff0f00f0faaaaaaaaaaaaaaaa5555555555555555fffcfffcccccccccfffcfffccccccccc
  | 1, 7 => 0xffffffff00000000ffffffffff005500ff005500ff005500ff005500ffff5555ffff55550000000000000000ffaa0000ffaa0000ff000000ff000000fcfcfcfccccccccc0000000000000000fff0f0f000000000fff0f0f000000000fcfcccccfcfcccccfcfcccccfcfcccccaaaa0000aaaa0000aa000000aa000000
  | 1, 8 => 0xffffffff00000000a0a0a0a000000000ff00ff00ff00ff0000ff00ff00ff00ffffffffffccccccccf0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aff00cc00ff00cc00ff00cc00ff00cc00ffffffccffffffcc0000000000000000
  | 1, 9 => 0xfafafafafafafafa0000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fc8c8c8c8c8c8c8c88888888888888888fff0fff0fff0fff0fff0fff0fff0fff0fffff000fffff0000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 10 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaa5555aaaa5555aaaa5555aaaa5555ffffffffffffffffcccccccccccccccc00ff00ff00ff00ff00ffffff00ffffffff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaafefefefeeeeeeeee0000000000000000ecececececececececececececececec
  | 1, 11 => 0xccccccccfcfcfcfcccccccccfcfcfcfcfafafafa00000000fafafafa000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affff0000eeee0000ffff0000eeee0000ffffffff0f0f0f0fffffffff0f0f0f0fffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffff5555ffff5555
  | 1, 12 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffaaffaaffaaffaaaaaaaaaaaaaaaaaadddddddddddddddddddddddddddddddd33333333333333332222222222222222ffffffaaffffffaa00000000000000000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f
  | 1, 13 => 0xff00ff00ff00ff00aa00aa00aa00aaffff0000aaaa0000ffff0000aaaa000011113333111133331111333311113333ffffffff0a0a0a0affffffff0a0a0a0af0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00505050505050505ffffffffffffffffffffffffffffffff0f0f00000f0f0000ffffffffffffffffaaaaaaaa88888888
  | 1, 14 => 0xff00ff0fff00ff0fff00ff0fff00ff0ff5f5f5f5f5f5f5f50000000000000000ffffffff0f0f0f0fffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ffaaffaa00000000ffaaffaa00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffffffffffffaa88aa88aa88aa88
  | 1, 15 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc0000000000000000fffffffff0f0f0f000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffff0505ffff0505ffff0505ffff0505ffffffff00000000ffffffff55555555f0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 2, 0 => 0xff00fc00ff00fc00ff00fc00ff00fc00ffa0ffa0ffa0ffa0000000000000000000ff00ff00ff00ff55ff55ff55ff55ffffaaffaaffaaffaaff00ff00ff00ff00ff00ff00ee00ee00ff00ff00ee00ee00faaafaaafaaafaaa0000000000000000fffffffffffffffffcfcfcfcfcfcfcfcffffffffff00ff00ffffffffff00ff00
  | 2, 1 => 0xaaaaaaaaaaaaaaaa555577775555777755557777555577770f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffffffffffffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcffff5050ffff5050ffff5050ffff505000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505
  | 2, 2 => 0xfcfcfcfcfcfcfcfcfffffffffafafafa0000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fe00fe00fe00fe00fe00fe00fe00fe0055550000555500005555000055550000ffffffffffccffccffffffffffccffccaaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 3 => 0xfafaf0f0fafaf0f0000000000000000000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffffa000a000a000a000ffffffffcfcfcfcfffffffffcfcfcfcf000000000000000000ff00ff00ff00ff8888aaaa8888aaaa8888aaaa8888aaaaffff5500ffff5500ffff5500ffff5500
  | 2, 4 => 0xffffffccffffffccffffffccffffffcc05ff05ff05ff05ff05ff05ff05ff05ff00ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffddddffffddddffffddddffffdddd0000ffaa0000ffaa0000ffaa0000ffaaf0fff0fff0fff0ff0000000000000000
  | 2, 5 => 0xffffffffffffffff0f000f000f000f0000000000f0f0f0f000000000f0f0f0f0ffffffffffffffff555555555555555555555555555555550000000000000000f0f0f0f0f000f000f0f0f0f0f000f000fffffffff0f0f0f0fffffffff0f0f0f0fefefefefefefefe0000000000000000fff0ff00fff0ff000000000000000000
  | 2, 6 => 0xff00ff00ff00ff00ff55ff55ff55ff550000fafa0000fafa0000fafa0000fafaff00ff00ff00f000ff00ff00ff00f000ffffffff0f000f00ffffffff0f000f00ffffffffffffffff000f000f000f000fffff1111ffff1111ffff1111ffff111100000000000000005555555555555555ffffffffffaaffaa0000000000000000
  | 2, 7 => 0xffff0000ffff0000aaaa0000aaaaffaaff00ffaaff000000000000000000ffffffff00000000aaaaaaaa00000000ffffffffeeeeeeeeffffffffeeeeeeeeaaaaaaaa88888888aaaaaaaa88888888ffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffcccceeeecccceeeeccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 2, 8 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0fff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff005500000000ffffffff00000000aaaaaaaaffffffff000f000fffffffff000f000ffffff0f0ccccc0c0fffff0f0ccccc0c0fff0ccc0fff0ccc0fff0ccc0fff0ccc0
  | 2, 9 => 0x55005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff03030303fafafafafafafafaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffffffffeeeeeeee0000000000000000ffff5555ffff5555ffff0000ffff0000ffffccccffffccccaaaa8888aaaa8888
  | 2, 10 => 0xfff0fff000000000fff0fff0fffff000fffff000fffff000fffff000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aff00ffaaff00ffaaff00ffaaff00ffaaffffff00ffffff00ffff0000ffff0000ff55ff55ff55ff55ff55ff55ff55ff55
  | 2, 11 => 0xff00ff00ff00ff00aa000000aa00000000000f0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaa00002222000022220000222200002222f0f0f0f000000000ffffffff0000000000fa00fa00fa00fa00fa00fa00fa00fa0000ffff0000ffff0000ff000000ff00ff00ff00ff00ff00ff00aa00ff00aa00
  | 2, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000fffafffafffafffa0000000000000000ffffffffffffffff05050505050505050000fff00000fff00000fff00000fff0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffccccaaaa8888ffffccccaaaa8888ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffff0a0a0a0a0a0a0a0a
  | 2, 13 => 0xffffffffffffffff0000aaaa0000aaaaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffff000000ff000000ffffffffffccccccccaaaaaaaa88888888ffffffff0f0f0000ffffffff0f0f0000
  | 2, 14 => 0xffff0000ffff0000ffff00ffffff00fffa00f000fa00f000fa00f000fa00f000eecceecceecceecceecceecceecceecc33223322332233223322332233223322afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffcccc0000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0
  | 2, 15 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5aa00aa00aa00aa00ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffaaafaaafaaafaaafaaafaaafaaafaaaffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fafaf0f000000000fafaf0f000000000fcccfcccfcccfcccfcccfcccfcccfcccfffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 3, 0 => 0x55ff55ff55ff55ff0000000000000000ffeeccccffeeccccffeeccccffeeccccfffffffffff0fff00000000000000000000000000000000055ff55ff55ff55ffffeeffeeffeeffee0000000000000000fffffcfcfffffcfc0000000000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0f
  | 3, 1 => 0xf0f00000f0f00000f0f00000f0f00003232323232323232323232323232323200000000ffffffff00000000f0f0f0f0f0fff0ff00000000f0fff0ff0000000000000000fafafafa00000000fafafafa000f000f000f000ffffffffffffffffffff0fff0ccc0ccc0fff0fff0ccc0ccc00055005500550055ffffffffffffffff
  | 3, 2 => 0xffff0000cccc0000ffff0000cccc0000ffff000fffff000fffff000fffff000f55ff55ff55ff55ff55ff55ff55ff55fffafac8c8fafac8c8fafac8c8fafac8c8fffffcfcfffffcfcfffffcfcfffffcfcf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000eeee0000eeee0000eeee0000eeeeffff0f0fffff0f0fffff0f0fffff0f0f
  | 3, 3 => 0x303030303030303ffffffffffffffff00000000ffaaffaa00000000ffaaffaa0000000000000000fff0fff0fff0fff0ffccccccffccccccffccccccffcccccc000000ff000000ff000000ff000000ff00000000303030300000000030303030f0f0f0f000000000a0a0a0a000000000ffffffffffffccccffffffffffffcccc
  | 3, 4 => 0xff00ff00ff00ff00ff00f000ff00f000ffffffffffffffffffffccccffffcccc5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffffff0fffffff00000000000000000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccddddddddddddddddfffcfffcfffcfffcfffcfffcfffcfffc
  | 3, 5 => 0xf000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffffffffff0055005500550055ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffaacc88ffaacc88ffaacc88ffaacc88ffffffff05050505ffffffff05050505ff00ff00ff00ff00ff00ffffff00ffff
  | 3, 6 => 0xffffffff00000f0fffffffff00000f0fffffffffffffffff00000f0f00000f0f00000f0f00000f0fffffffffffffffffcccceeeecccceeeecccceeeecccceeeeffffffffffffffffaaaaaaaaaa00aa000000000000000000fafafafafafafafaaaff0000aaff0000aaff0000aaff0000fff0f0f0fff0f0f00000000000000000
  | 3, 7 => 0xffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000ffffffff00000000ffffffff0f0f0f0f50505050505050505050505050505050aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 3, 8 => 0xffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0faaaa0000aaaa0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00aa00aa00afaf0000afaf0000afaf0000afaf0000fffcfffcfffcfffc0000000000000000fffffcfc00000000fffffcfc00000000ccddccddccddccddccddccddccddccdd
  | 3, 9 => 0xff00ff00ff00ff00fa00fa00fa00fa00ffffff00ffffff00ff00ff00ff00ff00ffffcccceeeeccccffffcccceeeeccccffff0000ffff5555ffff0000ffff55555555555555555555fffffffffffffffffffffafafffffafa00000000000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000
  | 3, 10 => 0xffffffffffffffff0303030303030303fafafafa00000000aaaaaaaa00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaffaacc88cc88ffaaffaacc88cc88ff00ff00fa00fa00ff00ff00fa00fa00fefeccccfefeccccfefeccccfefeccccffffffff00550055ffffffff0055005500000000000000000000ffff0000ffff
  | 3, 11 => 0xfffff0f000000000fffff0f0aaaaaaaaaaaaaaaa88888888888888880000000000000000fffff0f0fffff0f0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffffffffffcccccccc000000000f0f0f0fffffffffffffffff00550055005500550055005500550055
  | 3, 12 => 0xffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaa000a000a000a000a000a000a000a000ffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff05f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 3, 13 => 0xffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccffffffffff000000ffffffffff00000000000000555555550000000055555555ffffffffffff00000000000000000000ffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fccccccccccccccccffffffffffffffff
  | 3, 14 => 0xffaaff00ffaaff00ffaaff00ffaaff00fffffffff0f0f0f0ffffffff00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00ff00ff0000000000ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 3, 15 => 0xffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaa0000000000000000000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 0 => 0xffffffffff00ff000000000000000000ffffffffffffffffaaaa0000aaaa0000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffff
  | 4, 1 => 0x3300330033003300330033003300330000ff000000ff000000ff000000ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff00ff00ff00ff00cc00cc00cc00cc00ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ffffffffaaaa0000ffffffffaaaa0000
  | 4, 2 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaaa00aa00aa00aa000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff00000000eeeeeeeeeeeeeeee0000000000000000
  | 4, 3 => 0xfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffff55555555ffffffff55555555fafaf0f0fafaf0f0fafaf0f0fafaf0f0ff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffff0f00000f0f00000
  | 4, 4 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffff0fffffff0fffffff0fffffff0ffffaaaaffffaaaaffff0000ffff00000000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00ffffccffccffccffcccccccccccccccccc
  | 4, 5 => 0xfffffffffffffffff000f000f000f000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111ff00ff00f000f000ff00ff00f000f000
  | 4, 6 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaaeeeeeeeeeeeeeeeeccccccccccccccccfff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000
  | 4, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2807048064044020041040280203c0640380a008074008070340640280201c0940280c02c0640280201c064020020040940200201c0640140200404400c02004004
  | 5, 0, 0 => 0x2801048240194150041203406508c150881e05940e0680a0080150140206c0108540a0080101c0650282007c1e05940a008140740650700a0080101940206c07034165068020040d019415028190040650540a06001019405008170041650540a0501201940e04c0a008015
  | 5, 0, 1 => 0xbc050080101940e028020041d50b8020b40105940a0081b03c165008010341d01942c0280206c0750540a008010194080082b0041650280107c1201940e0540a0041250142809c0101140a008070580650a80206c010a54030a027004005028020980101940a09402004065
  | 5, 0, 2 => 0xf00a008010194150283b0040650540a0e8010e540a030020040650540a06414019413028010480650540a0080701940a008010e006504c0a0dc01019415044020040650540a0d8010194150d402004065054340cc0101940a008010c80650c40a008010194300280207c065
  | 5, 0, 3 => 0x284700801019444008460041650280200445019444028020040650540a10c01019415028011080650280201c41059415028020500651000a008010414000280201c0640281b01c1205940a0fc020040650680a0041201940a0083e0040650540a008010254150f402004005
  | 5, 0, 4 => 0x13c0a00801019415028020044d50540a1380113540a0084c004065028020041f0194080081b01c16503815028020054150280212c4a5028020ac07059415028020044950280200424019415008010340650280209c0701940a00412074065054020044801941302002004065
  | 5, 0, 5 => 0x280206c07059415028020045b5054020500d01945a028020040650280207c0b019415164021600650540a15c010194080081b0045650540200455019454028020040650540a004530194150b802004065054520080101941502851004065028020045001943c02802050065
  | 5, 0, 6 => 0x540a0080101141302802004095054020880101940a0301b02c1650080107c0d01940e054020040d5028020041d019415028020045f5028030080101940a008011780650540a004120194130280201c0651740a0800105940a0081f05006503815028020514150285c02c065
  | 5, 0, 7 => 0x28020046901940a0081b01c5650540a008011a1467028020040650542a00801019415028020046650540a0080119540a0086400406505408008010194130280205006505463028010194110a027004105028020046201940e028020041f50540a0080118541518002004065
  | 5, 0, 8 => 0x250081b0046a508c0a07c1e01940a0081b01c06504c020040d01941a02802050065
  | 6, 0, 0 => 0x1d415028020040660540a0087400416608c5d0281b0041660142805c270041660540a1cc2700406608c0a1c80107c066038230540a1c80161680a0081b0041660540a0081b0047161c02c0540a0080160c40a080270040661bc151b8271b41660540a1b0270044d60280206c1f02c1660546b028020040660540a00801018006
  | 6, 0, 1 => 0x540a0807a0040660287909c010740660540a1701b02c1660381a0282809c0160540a008010500660141b0a0270042160540206c010340661bc1509c011e016605472080010341661dc6f0941b09c0160540206c140341660540a1c8011d80660282809c140740660700a0a0270040660682809c010340660540a00833004066
  | 6, 0, 2 => 0x540a0081b1fc7e60540a0081405806600015028020040650540a080270047d61bc2506c270506a6028280047c0740660a81b0a027004296028280982700406604c0a0081b01c1660280206c0107c066038150280206c016028250a02700406608c151c8220041660540a0087b004066028720800107c1660280206c1f050166
  | 6, 0, 3 => 0x380a0a0270041d60280206c010741660b8280b4270041660540a0081b0048761bc15028272181660540a080270048560540a210270040661bc1520c270044861bc151182720816605459028020040661bc1506c272041660540a008011041660b015028720800160b0150280206c1460540a0081b2000160a0270040d074066
  | 6, 0, 4 => 0x540a22c020040661bc0a06c270048a61bc0506c27050216054600081b0041660540a1386e004166054020881b004166054350a0270040660680a008890041660540a080270500661bc2506c011f06a608c15028270045b60282809c010c80661bc1506c272201660c00a0a02707c0660bc050a0270040660081b0041f034166
  | 6, 0, 5 => 0x540a1c8020040660540a23827004066028020041f05806603815028020041661bc2a06c270502960540a0082b00416604c0a0081b0501660540a0081b0048d60282809c010e00660540a008010588c60b0150081b0040d60280206c01188166054110a0270040660540a0086e00416604c0a0081b004566054020040d058066
  | 6, 0, 6 => 0x540a0080124c0660540a0087b24c1660b015028020040661bc1b09c011209060540a008920041661bc152441b09c0160542009c010340661bc0506c011f02160542a0081b0041660280206c640041661bc1b09c012406a60b00a0081b0041f60540a1cc270500660540a0088f00416604c0a0081b004066054080081b004166
  | 6, 0, 7 => 0x8c150287b0781660540a0081b0049a60540a0802700499604c0206c010341661bc9806c270046a61bc9706c270046a60680a0081b0501660282009c0107c066038150282009c0161bc2a06c011f02960280206c011a41660543d0a0270040061bc9606c270049561bc1106c270042960f00a0a0270040660540a1c801250166
  | 6, 0, 8 => 0x540a0080107c0661000a0a0270041060540a1c89f0041661bc2a06c2700495600015028020500650540a06c140481661bc2e278270041661bc151b89d1601661bc9c06c270046a608c0a06c1f0781660540a0087a0040661bc1526c2700416608c15028010780660680a0081b0040660283e0a02700406608c0a1c801074066
  | 6, 0, 9 => 0x280206c140741660540a1c8200048760700a0081b0041660540a008011040660680206c0103416611028118270041660282809c011140661bc1b09c012846a60540a2802700406604c0a008010580661100a0a0270040660540a0601b0041660540a008141041660540a06c010480660540a0084b0040661bc1106c27004106
  | 6, 0, 10 => 0x540a00827050066054a80081b0046a600015008010340650541b0041203416629c6f0141b09c0161bc1502827004a660542809c011200660540a0081b004a562902e0b4270041660540a0a00128c0660280206c0101c1660280206c010740661bc15088a224c1660540a080010781660b0130280206c0160287208001074166
  | 6, 0, 11 => 0x38150282809c01608c2506c270046a60540a2ac270040660000a0080107c0650281b0041f0481660000e0540a0080151bc0a09c1f0780660540a008aa0040660680a0080105806605402004410341660540a0a02712c4a60280206c260041660540a2a4270500660540a0a027004496028250081b0041660281b00412090166
  | 6, 0, 12 => 0x540a09c012500660c01502802004066068b00281b00416604c15028020040660540a004120580660540a008af0041660540a0a0270044d6028020041f104166038150280200406608c15028020040660540a008ae00416608c15028012b40660081b0040d0741660540a008ac00416602828130270040660b01a0280206c016
  | 6, 0, 13 => 0x540a0087f0040661bc0306c270046a6054340cc1b0041660540a170020040660540209c010340660280206c010c81660f00a0a0270500660540a0e8020040661bc0a2c8270041660c40a0081b0041660540a2a4011f00661bc2509c011046a60c00a0081b07c1661bc150281b09cb160bc050081b0041660b0150281b004126
  | 6, 0, 14 => 0x540a008b7004166038150280209c0160b00a0081b0041d60540a2d8270040660540a080012b41660540a20c27004b561bc150882707816608c0506c270042160542e0a027004066054a802802004066028020041d0580662d044118270041660282809c011400660b01502802004416054a909c010340660540a0081b004b36
  | 6, 0, 15 => 0x540a0a0a2004066054590a0271600660540a0088900416608c2a06c270042960540a008010a40661c015028020041660540a0081b01c1660681502802004066028a909c0107c06603815028a909c0160280206c010e01661bc15028270045b604c0a0dc1b0041660542809c011540661bc1b09c012e06a60280209c0107c066
  | 6, 1, 0 => 0xf00a0081b0041661bc2a09c011042960540a22c1b004bb604c0a00801104166054ba028270040660280c0081b0041660540a0641b0501660540a1e4270500660282009c01074066000130280200406504c0a06c010481661d40a0082d0041661bc0506c270040460540a2e4200041661bc0509c011042161bc0306c27004006
  | 6, 1, 1 => 0x1a028020040650680a06c010481660540a0081b0045660540a008c4004166028020f81b0041661bc15028c309c0160542809c140340660540a008370040661bc15028273081660540a008010740661bcc106c27004c060941b09c012fc6a60540a0a0141f00660540a008010181061bcbe06c27004bd61bcbc06c270046a6
  | 6, 1, 2 => 0x540a0081b0040660540a008170041660540a008013201660540a008010480660680a0080110416604c0a008270040660547909c010340660282809c1f050066038150282809c1460540a0081b0501660540a09c0131c0661bc1506c27004c6610015028020040660540a314270040660000a0081b01c1650283f0081b004166
  | 6, 1, 3 => 0x28030a027004066054340280200406632415028020040660282809c0117806604c080081b0041660141b09c012fc216054280047c034066028470081b0041660287909c0107c066038150287909c0160280206c0111416600015028010480651bc0a09c4524c0661100a0081b0041660540a10c1b00416604c0a0082b004166
  | 6, 1, 4 => 0x1bc1502827004ce60540a008010187e60540a014020040660540a0a0013340660a81b09c012fc2960000a008010740650281b00412074166054cc02802004066028280041f1f006603815028280047c60540206c011201660540a0081b0042161bc0506c27004cb60540a008ca0040660c40a1c8200041660540a00441048166
  | 6, 1, 5 => 0x280206c0107c1660540a0a027004046054220a0270040660540a008200040660280206c0109016602802004410741660540a0807a0041660540a0d8013201660680a2a4270040660540a008011600660a0270041f034066038150a0270040d60540206c010341660280206c2701c16608c1502872004cf6054cc00846004166
  | 6, 1, 6 => 0xbc15028020040661bcd306c270041661bc150281b09cd2608c15028720500660540a0081b004d160540a1d027004b560540a0080105806608c15028d00040661bcc106c270042160540a0082d0040660540a008010183960282809c011880660540a09c010480661bc0a09427004c860280206c4c0041660380a0a0270041f6
  | 6, 1, 7 => 0x280206c011401660542a0a0270040660540a008d50040660540a008460040660540a0a09d0040661bc2506c27004486028a909c010740661bcbe06c27050bd61bc1b09c013502960540a0a0270046660540a0081b004cf60f00a0081b050166028281902700406613c0a0081b0041660280209c010740660b0150280206c016
  | 6, 1, 8 => 0x54590081b1601660540a15c1b0041660540a1c8200501661100a080270041660680a0a0270500660540a0081b0048560540a008012ec0660540a080d00041661500a0081b0041660540a008010184a60540a06c0114c1660542e0081b004166054520081b0041660540a1441b0041660540a008011a80660540a0a027004686
  | 6, 1, 9 => 0x941b0a0270046a60540a008012684160540a1c8200040661bc0a06c273581660540a0081b0500660540a0080102c06608c151c8010340660543d028020040660540a008010340663240a0081b004296
  | 7, 0, 0 => 0xb06f0283e06c27005cdb0541b09c010341670546b0282809c01019c150282809c010180071bcda06c27004d9059c2c0540a0081b09c017000130280206c0105981502827004932fc0671bc0a09c0107cc8059c6f3600a06c270041671bc15028ca0047c019c6f0540a06c2735c1670540a0a0270049a105c6f0540a09c012b40670540a06c2809c14019c2306c270040d074167
  | 7, 0, 1 => 0x28de06c270041f059c2c0540a06ca909c0171bc0a06c4c09c01019c150287906c270501671bc1502827004dd059c6f0541b004481f016708c0a09c0107c41059c6f0540a06c011f02171bc0a06c270041f019c6f054a809c011046a70386f0540a06c27005ca40540a06c270501670006f0a81b09c010a58233700a06c270041671bc1506c01120a3059c0a06c2009c01074167
  | 7, 0, 2 => 0x1bc0a0942700441059c6f0541b09c010342170540a06c2809c011c5c6f054cc118011f01671c02c0540a0a027005c6f0541b004a30341671bc150281b004e2059c6f0281b09c01074a571bc150281b09c01385cb40281b09c0107c1670680a06c27050bf059cdb02827004410741671bc15328270040d019c6f0540a09c013801670540a06cdf09c01059c6f0283e06c27004cf7
  | 7, 0, 3 => 0x1bc0a0047c1041d059c6f0282506c271fc0173986f0b81b09c01059c6f0700a1b8270041671bc150281b20027005c6f0540a394270041670540a1e41b09c01019c150281b09c01268bf71bca806c270041d1a9c6f0540a06c273907e7290150281b09c01019c6f0540a06c270044d71bc0a0982700441059c6f0540a06c271fc7e708c150281b38c14059c2c1bc150288309c017
  | 7, 0, 4 => 0x386f0540a32827005c150281b0a0141f01670b06f0680a09c01105c1502827004411d816708c310281b09c01059c6f0540a09c011041671bc150281b09c1433dc750540a0a02700406708c300281b09c1f059c230bc0506c270041671bc1502827004413a5c230540a06c27004e8736c0a06c270041f059c1a0281b09c012fc0670b06f0540a06c27051c6f0540a39c27004067
  | 7, 0, 5 => 0x1bc3c0281b09c14019c2c0540a3781b09c0170b06f1100a06c27005c1506c2809c140341670540a0083706c01059cea1bc150281b09c0170b0230540a09c01105c6f06c270041f1201670540a0081b0041d059c6f0281b09c0107c2171bc0a06c2714014059c6f0281b0041f28c1670b06f0540a09c01321c6f09c011040d0741671bc0a328270041f019c230281b09c010c8167
  | 7, 0, 6 => 0x1bc150281b09c013c1c6f0541b09c013bc1671bc0a09c01140c8059c6f3304609c0107c1670540a3781b09c0133dc2c1bc0a06c270044570540a06c280047c019c2c1bcee0281b09c0171bc0a06c27004ed059c6f0540a1b827004a571bc150289e09c01019cec0540a09c011041670b0152d00a06c27005c6f0540a3ac270041670281b09c0107476059c6f0542e06c27050167
  | 7, 0, 7 => 0x540a0a02700414019cf50540a06c270041670541b0a0270040d019c1502827050412fc1671bc0a0f81b28801059c150281b314270041671bc1506c27004d4059c6f0540a09c013d01670b0230281b09c01075c000680a0081b0041663cc1c0281b09c01059ca40540a06c011f01671bc0a06c2700450019c6f06c4c09c010341671bc153c827004f1059c6f06c270041f034167
  | 7, 0, 8 => 0x1bcfa0281b09c01059cf90540a06c270041670547906c270040d059c0a06c2809c1f0501671bc3c0281b09c1f059c6f0c00a09c1f1041671bc15028f809c01059ca40541b09c010341671bc2f0142700441059c6f0540a06c2705085708c0a06c2700438059c6f0700a06c9d0041671bc153dc1b09c01059c2c36c150281b09c0171bc150b81b09c01019c6f0540a06c27004f67
  | 7, 0, 9 => 0xb06f0541b09c01121c6f3240a06c270502970540a0081b00412059c0a06c270501d2fc1671bc1506c2700455019c2c1bc150281b004a370700a06c27004bf059c1502827004412fc0671bc0a09c010c841059c1a06c270040d2fc1671bc1a0281b09c01301c150287b0a0270040671bc1506c27004fc059c130280206c270041671bc150281b09c013edc6f0542206c27004167
  | 7, 0, 10 => 0x54b40281b09c01215c6f0281b09c4524c167400153fc1b09c01059c2c1bc153304609c0170281b0a0270041f019c6f1100a06c27004857038150281b0a027005c6f054fe06c270046a71bc150281b0047c33dc230540a06c7a0041671bc150286e09c01059c6f0f00a06c141f01671bc150281b28814059c230540a1c820004167054f30281b09c01295cfd1bc150281b09c017
  | 7, 0, 11 => 0x1bc3c06c270500d059c6f0540a06c270048d71bc0a06c011407c059c6f0545906c271600671bc1b09c0114048059ca40281b09c0107c1671bc15028270509a105c0a06c270041d2fc0671bc150281b09c01409c6f0281b0045028c167000000540a008010194000540a06c010481660b06f0541b09c01035c6f0540a404270040671bc150281b27401295c6f0549606c27004167
  | 7, 0, 12 => 0x1bc1a41c1b09c01059c6f0540a06c270050671bc150b81b0047c059c6f0541b09c014141670540a06c27004bf295c150281b0a0271fc7e71bc150281b28801019c6f0540a0ac270041670b06f0282700441075c1506c280047c03416708c750282d09c01059c6f0550406c270046a708c1540c1b09c01059c150282809c140580671bc1506c270040d33dc0a1e41b09c0107c167
  | 7, 0, 13 => 0x4306f0540a09c01321c6f0540a06c271c4147054a806c27004bf1a9d0b0540a0802700416700015028020044105982c0540a06c2809c1471bd0a0281b09c14059c150d00a0081b0041671bc0a09c0110438059c701bc150288009c0171bc1b09c011400d059c150281b2002809c0170540a06c2700509059c6f0540a09c93420167324150280206c01059c15028de06ca2004167
  | 7, 0, 14 => 0x540a1e42700416019c6f0f00a06c2744c167448153fc1b09c01059c6f0540a06c271fd1171bc0a06c270041f33dd101bc150281b09d0f70282506c27004bf059c6f0540a06c011f08570b06f0281b13027005c2c1bc0a06c270041f70540a008ca06c01059c6f0540a23c27004167054590282809c01019c6f0281b09c014381670540a0047c104bf059c6f0540a09c01434167
  | 7, 0, 15 => 0xb0a40540a06c27005c6f0680a06c274541670281b0047c074bf059c6f054cc118270048570540a0081b004161f9c150281b0a0270048771bc150a81b09c01059c15028050081b0041670000a0081b0041d05981509c011040d2fc167054cc0280206c01059ca71bc150281b09c0170281b09827004bf059c6f0551406c270041670281b0a00107c7c059c230f00a06c27004167
  | 7, 1, 0 => 0x680a06ca909c01059c230540a1c8460041671bc2e06c270041f059c2c0680a06c27004bf71bc1506c270051a1a9c6f0281b09c014641671bd180281b09c14059c150280206c011601671bc150291706c27005c6f0540a06c2700516706c2809c0107c0d059c2c0540a1e41b09c0171bcc90281b0047c0a5c6f0545906c581f01671bc1506c270040d215cdb0540a09c01268417
  | 7, 1, 1 => 0x1bc0a06c270041f47dc6f0680a20c270041670540a0a0011f016019c6f0541b288010341671bc150282700493019c6f0281b09c1f4781671bc15028011f09a105c6f0540a06c141f00671bc150291d09c01059c230283e06c270041671bcc906c270040d0a5c6f0540a1ec2724c16706c270040d074bf059c6f0540a06c270051c71bc1506c27004711a9d1b0540a09c01104167
  | 7, 1, 2 => 0x1bc1506c2700471121c6f0281b09c014841670b0150281b0a0011f1c150a0270040d05806708c150288309c01059c2c1bc3c0281b09c1471bc1509c0126841035c6f0281b09c0107c8571bc1506c270500d019d0c1bc1506c270044870542206c2809c01059ca40542e06c270041671bc1506c270040d481c150280206c200041670680a0a08909c01059c0a09c0107c412fc167
  | 7, 1, 3 => 0x15028a909c0101986f0541b09c014941670281b0a02700462059c6f0540a06c270049a71bc154901b09c01059c6f1641b09c1f1601670b06f0281b09c01141c6f0680a09c013201671bcc90281b09c01255c15028281b8270041671bc150292309c01019c6f4880a06c27004167000150280209c010198150281b09c010481671bc3c0282700441059c6f0540a06c011c47c7
  | 7, 1, 4 => 0x281b09c010c8bf059c1a2d00a06c2700416708c150281b34001059c230540a09c013201670680a3781b09c01059c6f49cc106c270041670540a06c2809c01235c2c1bc150b81b09c0171bc1506c2700471035c6f0281b2880107c1670c00a06c2707cbf059c2f0141b09c012fc1671bc1506c2700526059c150280206c2d0041670540a0a02700416231c2c0541b0a0270040d7
  | 7, 1, 5 => 0x540a2a42700441059c6f0700a06c27004a570b01502827004412fdc6f0540a06c274b52c708c440281b09c01059c0a0a0270041f058067038150282809c01059c6f0540a4ac270040674a8150282009c01059c6f0283e09c011041671bc150281b09c014a5c6f028270041f2684170540a0082700441059c6f0540a06c270052871bc0a06c2707c14019c0e1bc150281b09c147
  | 7, 1, 6 => 0x1bc750282d09c01235c6f0540a06c8009c1470281b0a06409c01059c150281b09c144b81671bc0a06c270041f1c5c6f0281b130011881670280206c270041d059c2c0281b0a0270041f71bc0a06c2700471241cdb0680a06c270041670bc150280206c01059c15028720a0270040671bc1506c141f00d059c230540a1c81b05016708cee0281b09c01059c6f0540a06c27050997
  | 7, 1, 7 => 0x1bc1506c011f00d019c150280206cd500416708c150287206c01019c6f0540a09c141041670540a0081b11801059c150281b0a09d0041671bc150281b09d311f9c2c1bc151641b09c5871bc150281b09c014c1c0a06ca909c010741671bc15028271fcc81f9c2c0281b09c01074bf71bc1a028ca09c01019c6f0540a06c270052f71bc1506c2739058059c6f054051b827004167
  | 7, 1, 8 => 0x540a2482809c01059c6f0540a06c270053371bc150281b2880133dc150280206c010586a71bc0a20c270041d059c150281b09c014b80671bd320281b09c01059c230540a328270040671bc0a06c270045e019c6f0546e09c011601670281b09c010e0bf059c2c1bc150281b2880171bc1a06c2700448059c6f0680a06c270042171bc150288309c7f005c150a81b0a027004167
  | 7, 1, 9 => 0x1bc154dc1b09c01059c150287b0a02724c1671bc3e0881b09c01059c6f0281b09c140741670b0150282809c01019c6f0540a09c011040671bc150281b09c1421dc6f0281b09c014d81671bc151641b09c6d059c230541b09c011201671bc154d41b09c01059d340540a09c011041671bc1a3304609c01059c230540a06c270042171bc0a06c1f0507c059c6f0280306c27004067
  | 7, 1, 10 => 0x1bc0a06c0107c7c019c0e1bc150281b0047c74f0150281b09d3b059c150280206c01058bb71bc0a09c0111441059c6f4e80a06c271141671bcee0282700441059c152d00a09c0110416708c153304609c01059c6f06c2707c140341671bc150287209c0133dc150282809c0124c0671bc0a06d3909c01059c6f0540a4e0270040670540a3782700441059c6f1100a09c01104167
  | 7, 1, 11 => 0x1bc1b09c0107c0d019c6f0540a06c7f28c7e70386f0541b09c01035c6f0540a06c011f09971d40a0b427004bf059c0a3781b09c010741671bc150281b09c014f9c6f2a02506c270046a708c0a09c011041d059c6f0281b09c010740671bc150281b09c143d9c1a0281b0a0270501670540a06c274f414059c6f0540a06c013340671bc152a00a09c01321c6f02827004c8074167
  | 7, 1, 12 => 0x508150281b09c01059c150281b0047c4b81670540a06c2809c01269d410540a06c270041670540a0081b0040d059c230540a080270040670540a09c014f4c8059c6f5000a06c270041671bc150881b09c14059c6f0540a06c27004a571bc150281b1fc7c1f9c6f0541b09c7f1207e71bc0a06c270053f059c6f0bcc106c270041672d00a06c270041d059cdb0540a09c01104167
  | 7, 1, 13 => 0x1bc1509c0112041059c6f0540a1b8270501671bd440281b09c01059c150280206c0102c1671bc150282700441085c6f0541b09c7f0347e71bc150280128c41059c230547206c010341671bc152a01b09c011a9c2c1bc150281b0507c71bc300281b09c45059c1a0281b0a0270040671bc1506c270040d265c150281b09c014f40670540a06c2700543059c6f0540a06c800047c7
  | 7, 1, 14 => 0x546b0280206c01059c6f0281b09c015201671bc150281b51c01059c6f0540a06c270040471bc153302700546059c6f0541b200270040d71bc15028270049333dc6f0281b09c141881671bc150881b09c01019c1506c270040d4b81671bc1506d4509c01059c6f0540a09c013202970540a0a07a09c01019c150287206c200041672901a0281b09c01059cdb0281b09c01074167
  | 7, 1, 15 => 0x1bc0a06c270041d085c6f0540a1b8270040671bc0a06c0128c1d059c6f0540a340270040671bc152f81b09c01059c6f0540a06c270054a71bc1509c011040d059c000540a0a0270500661bd490281b09c01059c6f0540a06c270508d71bc0a328270041d019c0e1bc0a06c270041f708c15028721ec01059c3c0281b09c012fc167054de0881b09c01059c2c1bc1506c270500d7
  | 7, 2, 0 => 0x1bc150294e09c01059c230281b09d3b07c1671bc0a06c271fc1f1f9d4d0540a06c270041671bc1b0041f1f00d059c230287206c0107c1671bc150294c09c01019c6f0281b09c011880671bc0a06c270041f265c6f0540a09c0152c1670c40a06c2009c01059c6f054a806c270044870540a0a0270041f019c153300a080270041671bc1b09c011201d059c230540a06c7a004067
  | 7, 2, 1 => 0x541b09c014f448059c6f5481b09c010741671bd510281b09c010a5c6f0680a06c27004cf71bc0a06c8009c0107dc150282809c141041670281b09c0107d2e059c6f0545906c271c45871bc1b09c010341d059c150281b0053d28c1670283e06c27004bf059c6f0540a1c8270500671bc1506c270040d21dc150282809c4b0040671bccc118270041d059c6f0555006c2753c167
  | 7, 2, 2 => 0x3b0150281b09c01059c230540a06c27004cf71bc0a0941b09c011a9c6f0284c09c0110416708c3c0281b09c14059c6f0540a09c01550067000150287909c0101986f0540a09c0154c1671bc0a09c0107c41059c15028020cc1b0041671d4150280206c01059c6f0287b0f82724c1671bc0a06c6409c14059c153cc0a06c270501670b06f0281b09c1f051c150281b0053d1f0167
  | 7, 2, 3 => 0x540a1c81b00476059c150281b09c0155c16708c150287200416019c6f5580506c270041671bc1a0b81b09c01059c6f0540a5542700416708c150281b09c011f5c0a06c2809c140741671bc1506c27004480a5c1c0281b0a0270041670540a0a02700441019c1a06c2809c010341671bc150a81b09c14059c1506c270053d0341671bc150281b27414059c6f0542206c011f0167
  | 7, 2, 4 => 0x1bc150a81b09c01019c2c56c150281b09c0171bc1506c270055a059c6f0540a06c9d00406708c150b81b09c01059c6f0540a200270040671bc0a06c2700559059c150287909c011041671bc150286e0047c059c6f0540a06c270046671bc0a06c270041f21dca40540a09c011041671bc0a06c6409c01019c6f0555806c27004167054f30281b09c01019c230281b09c01140167
  | 7, 2, 5 => 0x1bc150281b09c011a1c6f0680a06c270048571bc151b8270040d059c000540a0a0011f00660540a0802d09c01059c6f0540a06c011f08d71bc310281b09c01059c6f0281b09c015701671bc150282724c14019c1502827004c82fc1670281b0a0270041d019c2c1bc1506c011f00d708c6f0540a1c801019c6f0540a06c27004e870680a09c01104bf059c2c08c150287206c017
  | 7, 2, 6 => 0xb06f0540a09c01105c6f0543506c270041671bc150287b09c93019c6f05492118270041671bc1506c270055f059c440281b09c012fc1670287906c270041d059c150287906c270048770540a06c2809c01295ca40281b09c010741671bc1b09c0103462059c0a06c270053d07c1670540a0081b00414059c6f0282d09c015781671bc155740a06c27005c2c0540a06c270052e7
  | 7, 2, 7 => 0x1bd620281b09c01059c6f4880a06c270501671bc15028270044133dc6f0f00a09c141041671bc1a5841b09c01059c6f0540a09c011056070540a0087b06c01059c6f0881b09c0107c1670540a1ecde09c93059c152a01b0a0270046a71bc1a1641b09c58059c0a06c27004452fc1671bc0a06c271fc501f9c000542809c0103406608c150281b09c01215c6f0541b09c010348d7
  | 7, 2, 8 => 0xb06f0281b09c01075c6f0286e09c0107c1671bc0a09c0114041059c0a0941b0a0270041671bc1a0281b09c14019c230556106c27004167054f30281b0047c059c233240a06c2700429708c151641b09c58059c6f0540a06c270056570b06f0281b0041f1f1c6f0540a06c270509a71bc0a06c2700564059c6f0540a06c271fd6370540a0a0011f041059c6f0546b1b827004167
  | 7, 2, 9 => 0x1bc0a06c2700438059c6f06c6409c01034167054f306c270040d059c6f0542e09c011041671bc0a06c270041d33dc6f0542a06c011f01670b06f06c270041f035c6f0540a06c270056671bc150282712c93059c15028282a8270040670680a0a02700416019c150a027004410341671bc151c8270040d019c0a06c28098270041671bc150441b09c01059c6f0680a09c01268417
  | 7, 2, 10 => 0x5ac150281b09d3b059c2c0540a06c270053d70540a06c27004bf085c150281b004a32fc1671bc150281b09c015a9c6f0280506c270042170000a0a0270041f0198150281b09c015a416708c15028270049a105c00038150282809c0161bc0a06c270041f235d680540a09c011041671bc150296709c01059c230540a06c270500670281b0a0011f01d059c15028ca09c012fc067
  | 7, 2, 11 => 0x1bc150282700570019c6f0541b09c01160a57054cc11827004bf059c6f0540a1c8200041671bc0a06c270041d5bdc6f0b81b09c010741671bc150287b24c7c059d6e1bd6d0281b09c0171bc0a06c270056c059c1b0a0270040d0741670540a0a0ac09c01059c6f0680a06c270047170b01a0281b0a027005c6f0541b274010341670541b09c01120bf059c6f0540506c27004a57
  | 7, 2, 12 => 0x282809c0107c41059c6f0287209c0107c06708c150281b09c011c5c6f0540a06c015d01670386f0540a1c827005c0e0540a0a0270040671bc150281b09c82059c150280206c010580671bc150280124c7c019c6f0540a06c27004c070540a0a0ae09c01059c6f0540a09c01104857290150281b09c01235c6f0540a09d735c81670b06f0542206c27005c6f0680a06c27005717
  | 7, 2, 13 => 0xb06f0540a1b827005c6f3240a09c011042971bc151642716041059c6f0540a06c27004cb70282700441074bf059c230540a06c270057171bc155d81b09c01059c771bc152a01b09c0171bc151ec2724c0d059cf30281b09c0107c16736c150281b09c01269c15028282bc270041671bc150881b09c0133dc0a06c270053d140167054590280206c01059c6f0680a06d75004167
  | 7, 2, 14 => 0x540a1c87909c01019c300540a0a0270040671bc150297809c01019c6f0a81b09c0107c1671bc15028a200441059c6f0281b09c0107485708c150287409c01059c6f0281b2740107c1670b06f0281b09c01189c6f1d40a2242700416746c150281b09c01059c6f5dc0a06c270041671bc1540c1b09c01059c6f1740a06c270041671bc0a0a81b09c010a5c6f0542700493034067
  | 7, 2, 15 => 0x1bc0a1ec2707c93059c230541b09c140341671bc155ec4609c01059c6f0550706c270041671bc3c2f81b09c01059c0a06c4c09c012fc1671bc5906c271601d059c300281b0a02707c1670bc0506c2809c01059c0a5e81b09c0107c1671bc1c0281b09c14059c6f0540a09c141040671bc150281b0047c269c6f0681b09c140341671bc0506c1709c01059c230540a5e41b004167
  | 7, 3, 0 => 0x1bc150282700471105c6f0540a09c015f41670b0150282809c01105c6f0281b09c140740671bc3c0281b09c01059c6f0700a06c270040671bc155f01b09c58059c150282809c7f0040671bc1502827004c81f9c6f0681b09c010340670540a06c2009c14059c6f028270041f24c0670386f0540a09c0124dc6f0541b09c012680d71bc0a06ca20041d059c0a06c2809c010c8167
  | 7, 3, 1 => 0x1bc1a0281b09c01609c150288b0081b0041671bc150281b09c14295c6f0540a6042700416708c1506c270040d019c6f0540a06c27004bd7054a80282809c01019cdb0540a09c141041670282809c0107416019c6f0540a06c270058070b06f0281b19027005c2c054f30281b09c0171bc150b81b09c01235c6f0540a5fc270040675f86f0540a06c27005c6f028270049a1041d7
  | 7, 3, 2 => 0x1bc150281b09c01615cdb0540a09c011040671bc150281b09c01611c6f0540a0507c1041671bc0a06c270041f269c6f0281b09c011c41d71bc150281b09c0160dc6f0542206ca20041671bc1a0281b09cd7059c230281b09c1f0501670b00a06c2809c01075c6f0540a06c274541671bc152a01b09c141a9c2c1bc150a81b09c0170540a06c2009c01019c2c1bc150281b274017
  | 7, 3, 3 => 0x55890281b09c01059c6f5240a06c270501671bc0a06c2609c14059c1a0540a0a0270040670b06f0540a1ec2724dc6f05472088270041676206f0540a06c27005c150281b09c012fccf70f00a06c27050bf059c6f0282506c270501671bc150281b09c0161dc230540a06c2735c1671bc151646e09c58059c0a06c2809c010e01670386f0680a06c27005c6f6180a06c27004167
  | 7, 3, 4 => 0x558c06c270040d059c6f0281b0507c0741671bc1a0281b09c7f1f9c6f0700a06c011f01670540a0a08909c01059c150281b09c0162c1671bc15028011f041019d8a1bc150281b09c0171bc150287b09c9333dc150282809c010a40671bc152f81b09c14059c230281b09c0107c0671bc1a0281b09c01265c0e08c150281b09c0171bc1509c141040d059c700540a0a027004167
  | 7, 3, 5 => 0x8c150281b09c7f1f9c150287306c270501670542e06c27004bf059c6f0540a09c012680670b06f0680a06c27051c6f0540a06c016381670540a06c2705076059c6f0282506c270040671bc1a0281b20027005c15028720081b00416708c150281b09c01265c1a0281b09c014b8167430150281b09c012d5c6f0541b09c011207e70281b09c01140bf059c150281b09c01634167
  | 7, 3, 6 => 0x1bd930288909c01059c6f0540a648270040671bc0a09c1f05041059c15164f306c271601674d0150281b09c01059c75028280b4270041671bc0a06c2700591059c2c08c150281b09c1471bc1502827004c8059c6f0281b0047c0740671bd90028270058f059c230540a06c8009c0171bc1b09c140341d059c6f0701b09c010341671bc1509c011040d019c6f0281b09827004067
  | 7, 3, 7 => 0x1bd960281b09c01059c0008c15028720040661bc150288309c011a9c6f3242a06c270042971bc151641b27458059c6f0545906c276541671bc150882700493059c150281b09c012fc8571bc1b09c010341d019c6f0299406c270041670541b080270040d059c6f0540a06c011f0a570540a06c2700476019c6f0941b09c010586a71bc150281b09c01019cdb0540a0047c104167
  | 7, 3, 8 => 0x8c156700a06c01059c150280206c0124c1671bc15028d509c01321c6f0141b09c0166c1673240a06c27004bf0a5c151641b09c582fc1671bc15028af09c01019c150281b09c016681671bc0a09c0107c41019c0e1bc15028270044171bc1506c270040d295c2c0540a0081b0041670540a09c0132199059cdb05427004410341671bc152a01b0047c1a9d9865c0a06c27004167
  | 7, 3, 9 => 0x540a06c270059e059c0a06c2009c0107c1671bc0a06c270c814059c6f0540a09c7f1047e71bc150047c1040d059c150282809c0101810708c150287200441059c6f0559d0281b09c0171bc150282700441265cdb0540a06c270041670540a06ca2004bf059c2306c270041f0341671bc0a0941b0047c059c1a0281b09c014f41670f00a06c2809c01059c6f0bc0506c27050167
  | 7, 3, 10 => 0xb06f0540a09c14105c6f0540a06da10041671bc150288009c01105c6f0941b09c010341670540a09c011052e059c6f0281b09c0107d3e71bc1a0881b09c01059c15028270049a104bf71bc15028ca09c01019c6f055a0118270041671bc151ac1b09c01295c0e1bc0a06c270041d767c6f0540a06c27005c6f0b81b0b4270041670540a06c27050bf019c6f0540a1eca224c167
  | 7, 3, 11 => 0x1bc0a06c2700432019c6f0541b09c0168da271bc1b0047c0341d059c0a0f81b0a02700416708c0a1c81b0041d059c230542206c2700416708c150287206c0121dc6f0281b09c010749971bc0a06c270041f295c150282809c010740671bc1506c2700448059c6f0c00a06c2707c0671bc150281b09c01085c6f0bc0506c270040671bc1b098270040d059cdb028270041f104167
  | 7, 3, 12 => 0x1bc0a06c8009c01075c150286e1b0270041670281b09c010752e059c6f0689606c270041671bc1569c1b09c01059c1506c270040d1d81671bda60281b09c01255c6f0540a1ec276941670540a06c27004712fdc6f0540a06c27005a471bca806c270041f1a9c6f054cc118270041670540a0a02731001059c230540a06c010781671bc0a06c271fc1d1f9c6f0680a1b827004167
  | 7, 3, 13 => 0x1bc0a09c011041d059c400540a0a0270040671bc15028270044121dc000680a0a0270040666a4150281b09c01059c150282009c010580671bc1a0281b09c01235c6f055a806c2700416708c150286e09c01059c6f0540a09c016940670b06f0281b09c14075c6f0280107c7c1041670b06f0700a06c27005c6f0555206c270041671bc150d41b09c01019c2c1bc1a06c270040d7
  | 7, 3, 14 => 0x540a06c141f0bf059c6f0540a080270040670b0150281b08027005c230540a06c270048d71bc1506c27005111a9c000540a1c8200041661bc0506c2700416085c6f09c0107c41034167000150280206c1405986f0541b354270044870b0230541b09c01035c6f0281b09c140e01671bc1a0282b09c01059c150281b09c7f4f47e76b06f055ab06c27005c6f6a80a06c27004167
  | 7, 3, 15 => 0x540a0a027004c8059c6f0281b09c010e00671bc300281b07c7c059c0a06c270041f1d81671bc2f0141b0047c059c2c36c15028270044171bc2f0141b09c01085c6f0540a06c27005ad71bc0a06c270041d21dc1a0282809c011041671bc150282712c93019c15028270053d1041673d4150282700441059c6f0541106c2700406708c150282b09c01059c150280206c0107c167
  | 7, 4, 0 => 0x1bc3006c2707c0d059c2c08c0a06c270041f71100a06c2809c01059c230540a23c270041670540a06c011f0bf019c6f0540a1b8270044d71bc150882700441059c6f0281b004321f01671bc150281b09c016c1c6f0f00a06c27004bd71bc1511827005af059c1506c270500d2fc1671bc15029ae09c01059c150282805c27004167000150280206c0101981a3cc0a06c27004167
  | 7, 4, 1 => 0x1bc0a09c0110462059c230542a06c270041670b06f0282506c27005c150280206c011041670541b09c01034bf019c6f0540a6c81b09c0171bc1b09c010c80d059c6f0542506c270046a71bc750282d09c14059c0a06c2809c011141671bc2a06c27004160a5c6f06c276c4010341670b06f0540a0047c105c0a06c270053d0741671bc1a0a81b09c01059c6f0543d06c270046a7
  | 7, 4, 2 => 0x6d46f0540a06c27005c0e1bc150288009c0171bc3c2f81b09c14059c2c1bc0a06c011f01d71bc150282700441235c6f1641c06c2716016708c150281b38c01059c0a06c2707c142fc1671bc1a0287b09c93059c6f0281b09d3b07c1671bc0a06db409c01059c2c1bc1509c011040d7324150282809c01019c6f0540a06c27005b370b06f0281b09827005c6f0881b09c01074167
  | 7, 4, 3 => 0x540a06c28004a3059c6f0540a06c270056071bc150297f09dbc059c6f0544609c016ec1671bc970281b09c01059c6f0281b0047c0e01671bc156e827005b9059c15028ca0a02700406708c150287b09c93059c2c0540a06c270047671bc15029b809c01059db70540a06c270041671bc0a1b8270041d059c6f0540a06c27005b671bc750282d09c01019c6f0680a09c0124c067
  | 7, 4, 4 => 0x1bc150281b09c011f5c6f06c270041f57c1670000a0a0270041d0198153300a0a0270040671bc400281b09c010a5c6f0281b09c010748d71bc150297f09c14019c1506c2809c011201670281b09c0107cbf019c0e0540a06c27004bf70540a06c2809c01085dbd0540a06c270041671bc150281b09c0133dc2c1bc1b09c010341d708c150282700493019c6f0f00a06c27050167
  | 7, 4, 5 => 0x1bc150281b09c016fdc6f0540a09c015c80670541b0047c034bf059c6f0680a06c270049a71bc151641b09c58295c1533028118270041671bc0a1902700441059c153cc0a09c011041671bd5206c2700438059c6f0541b09c016f8167000150081b0040d0598150282809c010187e70b06f028270041f105c6f0540a06c27050bd71bc1b09c0103438059c15028050a027004067
  | 7, 4, 6 => 0x8c150281b09c01269c6f1d40a278270041671bc150287b09c1e059c6f0542a09c011041671bc0a0f81b09c14059c6f0543d06c270040071bc150289d00441059c6f0540a06c27005c270540a0081b09c14059c6f0540a06c270056f71bc150b81b09c01059dc10680a06c270041670540a06c271fcbf1f9c150282809c011600671bc150281b70001059c6f0f00a06c27004067
  | 7, 4, 7 => 0xb06f7140a06c27005c6f0541b09c011541671bc150281b09c0147dc150280206caa0041671bc157101b09c01059c6f1d40a0b4011f01673cc0a06c270041d059c6f0282770c011041671bc15028270041e019c150281b2a4270501670b0150281b09c142fdc6f5440506c270041670282809c011041d059c6f0289c06c270041670540a06c8009c012fdc6f0287209c01074067
  | 7, 4, 8 => 0xb06f0281b09c010c9c6f0a81b09c010741671bc150288309c14059c6f0540a06c270048571bc150281b09c4b1f9c6f0283e06c270040671bdc90540a06c27005c6f055c806c270041671bc0a06c9d0041d059c000280206c0107c1660540a0081b09c01019c6f055c706c270046a71bc0a06c2707c1e059c2c1bc300281b09c1f70b06f0bc0506c27005c6f0540a09c01718067
  | 7, 4, 9 => 0x1bdcc0281b09c01059c15028280b4270040671bc0a1ec2724c1d059c1b09c0107c0d2fc1671bc1a0282705041059c6f0556106c270041671bc151641b09c58059c230540a06c012b416772c6f0540a06c271fdc150281b09c012fc8770281b0a04c09c01059c150281b2a4270040671bc150281b09c01729c0a06c0107c7c2fc1671bc750b4270040d059c0a3783e06c27004167
  | 7, 4, 10 => 0x1bc440281b09c14059c6f0540a09c0126841704c150280206c01059c000540a008010580661bc157381b09c011a9c230540a09c141041671bc150281b09c14019c001bc2506c270046a61bd7606c270041f059c6f02827004930740671bc150281b09c01481c6f1000a06c270041070540a0802700493059c6f0540a09cc80501671bdcd0281b09c01059c6f0f00a06c011f0167
  | 7, 4, 11 => 0x1bc1502827004c8019c2c1bc0a06c270043870542206c27004bf059c6f0281b09c450501671bc1574c1b09c01059c300540a0081b0041671bcee0281b09c14059c6f029d206c270041671bc1a0282700441019c152d00a06c27050167744150281b09c01059c6f0281b09c017402971bc3c06c270040d059c6f055cf06c27004167054f30286e09c01059c15028de06c27050167
  | 7, 4, 12 => 0x540a06ca90047c059c2c0540a06c011f0bf708c0a06c270501d059c6f4280a06c270041671bc151ec2209c93059c150281b09c0175806708c1c0281b09c01059c230540a09c011040670bc150282809c01019c6f055d5028270040671bc0a0f81b0047c059c157500a06c270041670002c0540a0081b00586f0540a1b89d0041670540a06c2700494059c15028ca2a427004067
  | 7, 4, 13 => 0x1bc3e06c270040d059c6f0281b09c011140670540a1700206c01059c6f3b80a06c270040670540206c270040d059c150286e09c012fc16736c150281b09c14059c152d00a06c270040670540a06c2809c0133dc3c0281b0a0270501671bc157544609c01059c752900a0b4270041670540a3781b09c01019c6f1100a06c270040671bc0a06c270049a075c6f0540a06c27004717
  | 7, 4, 14 => 0x281b0a02700450059c6f0680a06c27004a571bc15028ca09c14019c6f0540a20c011f01670541b2a4270040d059cdb0680a09c011041670540a0a0d509c01019c2c0541b09c01034bf70540a0a04609c01019c230540a2e41b0041670540a0081b1fc01059c6f0540a06c27005d770281b09c01188bf059c6f0540a06c270057171bc4406c4609c01059cb41100a06c27004167
  | 7, 4, 15 => 0x1bc1a2a01b09c011a9c150b81b0a02700416736c150281b09c01019dd91bc150281b09c0171bc1506c2712014059c6f0541b09c587601671bc1502827004414bdc150282809c011a80671bc150281b09c14085c6f1ac0a06c64004167054a80280206c01059c6f0540a06ca30501671bc0a06c270056f0e1c150281b09c012fc8d708c0a06c270041d019c6f0540a1d027004167
  | 7, 5, 0 => 0x540a1c827004bf019c6f0540a06c0128c06708c152a01b09c011a9c6f0541b09c140341670280206c270041f059c6f0540a004c81f01671bc1509c01120c8059c6f054cc118270501671bd180281b09c01059c6f0540a004c828c1671bc150297c09c93059c153cc0a06c9d004167768150281b09c012d5c2c1bc750282d09c0171bc1520c270040d059c230540a06c27004a57
  | 7, 5, 1 => 0x1bc1509c013200d059c150281b0a0270048571bc0a09c141041d059c6f0700a09c011041671bddd0540a06c27005c15028de06c011f01671bc440281b0047c059c0a06c6409c012fc1671bc1a09c011040d059c0a06ca909c0107c1670b00a06c270041f2fdc000540a080270040660540a27c1b09c01059c6f0541b09c011200671bc1506c27771db059c150282809c010184a7
  | 7, 5, 2 => 0x1bccc1104609c01059c150a81b09c012fc1670540a06c27005df059c2305427004410341671bc1506c270040d019c6f1d42e0b4270041670540a06c9d004bf059c150280206c010582971bc150281b09c7f779c6f054cc118270040670006f0141b09c0108586f0540a09c012688c708c0a0941b09c01059c6f3b80a06c011f0167068150280206c01059c152d00a06c011f0167
  | 7, 5, 3 => 0x1bc1b09c011140d059c6f3b81b09c010341670540a0802700441059c152d01b09c010341670540a0a0270040d019cc90281b0a0270042970545906c2809c58059c6f0540a78827004167054cc2d04609c01059c6f0540a784270041671bc15029e009c01059c153781b09c010341671bc4406c270040d059c2c1bc3c0281b09c0171bc0a20c270041f059c230540a06c270054a7
  | 7, 5, 4 => 0x6f0540a09c01104a570540a2a42700416019c150287b09c932fc1671bc1578c1b09c01059c6f0f00a06c27050bd71bc150281b09c4b129c6f0540a06c270058270543d0282809c01019c6f0281b1302705016736c150281b0047c059c6f0540a06c270044970540a06c2828801059c150280209c010580671bc0a06c2707c14059c6f0282700441074067
  | 8, 0, 0 => 0x1bc150281b648270041681bc150281b09c01059e781bc157980a06c270041680006f0281b09c0107c0670000e1bc150281b09c0171bc150281b09c0118816808c6f0540a06c270501681bd930680a06c270041681bc1a1640a06c270041681bc150281b09c017941681bc150281b09c0176c1681bc1502827004141041681bde40540a06c270041681bc150281b2a8270040681bc1a0281b09c010580681bc1506c2700441034168
  | 8, 0, 1 => 0x1bc0a06c270041f1041680386f0540a06c2700406808c6f0540a06c270040681bc150281b2b8270041680006f0540a06c271fc7e71bc150281b5d4270041680006f0541b0047c0341674306f0281b09c0107c168000230540a1c81b0041671bc0a06c27004140741680006f0540a06c270049971bc150281b2b0270041681bc150281b09c0177816808c151640a06c270041681bc150287b09c0110416808c150281b09c01058068
  | 8, 0, 2 => 0x1bc300540a06c270040681bc150281b09d730041681bc150281b190270041680b06f0540a06c270041f81bc156800a06c270041680006f0540a09c011041671bc750540a06c270048d81bc0a1ec1b09c010741681bcc90540a06c270041680002c1bc150281b09c1470540a06c270040d2fc1681bc150297906c270041681bc150281b2bc270041680006f0540a06c8009c017000150281b09c014b81671bc300540a06c27050168
  | 8, 0, 3 => 0x1bc152a00a06c270501680006f0281b09c010741671bc1502827004410580681bd270540a06c270041681bc153300a06c270041681bc1506caa09c010341680006f0540a06c270048770540a06c2809c010741687a06f0540a06c270041681bc150281b09c017401680546b0281b09c012fc1680006f0281b0041f1f01674f06f0540a06c270041681bc150281b09c7f0501681bc0a06c270041d0e01681bc15028ca06c27004168
  | 8, 0, 4 => 0x1a0281b0a0270041671bc150281b09c01694168398230540a06c270041680b06f0540a06c270044181bc150281b09c011601681bc150281b09c01059ea81bc150281b09c7f0040681bc150281b09c017a41680b10c1bc150281b09c0180006f06c270041f0341671bc150281b09c014c41681bc150281b09c010587e81bc15028271fc013201681bc151640a09c011041683986f0680a06c270041681bc151ec2206c27004168
  | 8, 0, 5 => 0x1bc150281b09c140582981bc300540a06c011f01681bc156e80a06c270041681bc150281b080270041681bc1a0540a06c270501681bc150281b09c01058a581bc0a06caa09c0107c1681d4150281b09c012fc1680006f0542206c270041671bc150281b09c017b01681bc15028f206c2700416808c6f0541b09c010341681bc590281b09c010741681bc152a00a06c270040681bc0a06c270041d0580681bc150281b09c01059eb8
  | 8, 0, 6 => 0x7b46f0540a06c270041681c06f0540a06c270041680002c1bc1506c270040d71bc1a0540a06c270040680006f0281b09c011881671bc300541b09c010341681bc15029ab06c270041680006f0540a1b8270041671bc150281b09c011a87e836c6f0540a09c011041681bda60680a06c270041681bc152a01b09c010586a81bc150281b09c016bc1680002c1bc150281b0047c71bc150281b09c140592c81bc150297c06c27004168
  | 8, 0, 7 => 0x1bc1506c271fc010341681bc151640a1b8270041680540a06c27004142fc1681bc152a00a06c011f01681bc150281b09c014ec1683986f0540a09c011041681bc150281b09c0168c1681bc1a0281b09c011141681bc150281b22427004168000000540a0a0270040661bc150281b1fc011f01680006f0540a06c270048d71bc1506c271fc0112016808c6f0281b09c0107c1681bc150281b09c010a40681bc150281b1fc0128c168
  | 8, 0, 8 => 0x7bc6f0540a06c270041683986f0281b09c010741680002c1bc0a06c270041f71bc150281b09c016ec1681bc750281b0b4270041681bc1a0281b09c0124c1680540a1ec1b09c012fc1681bc152a01b09c010341681bc150281b7b827004168000150282809c011041670006f0540a1c8270040671bc300281b09c0107c1680b06f0540a06caa09c0180b06f0680a06c27004168324150281b0a0270041681bd560540a06c27004168
  | 8, 0, 9 => 0x1bc150287209c01104168054cc0281b0a0270041687cc6f0540a06c270041681bc150297f06c270501680006f0542a06c2700416708c150281b09c0124c1681bc156700a06c270041681bdf20540a06c270041685b82c1bc150281b09c0181bc150281b09c011d81680540a3281b0a0270041681bdf10540a06c270041680b0230540a06c270041681bc2f0540a06c270041680006f0281b190270041671bc150281b7c027004168
  | 8, 0, 10 => 0x540a06c2809c011601681bc150281b09c140741681bc150281b09c015c81681bc150281b09c010586a81bca80281b09c0107c1681bc1a0541b09c010341681bc15029f406c27004168054593cc0a06c270041680540a06c2809c010587e81bc0a06c271fc0107c1684a86f0540a06c270501680540a0141b0a0270041680b0231bc150281b09c0181bc150281b118270041681bc150281b0047c0582980000a06c2809c01074167
  | 8, 0, 11 => 0x540a06c27004bf0580680b06f0540a06c8009c0181bc150281b09c017d41681bc150281b09c010781680b06f0c0150281b09c01808c15028ff06c270041680006f0540a09c0124c0674a86f0540a06c270040681bc0a1c81b09c010741684402c1bc150281b09c0181bc151640a06c9d0041681bc150287206c270048780b06f0556d0281b09c0181bc150281b09c010181080006f0540a1ec2724c1671bc1506c270040d058298
  | 8, 0, 12 => 0x1bc150281b09c010589581bc1502827004931041681bc150281b09cc40041681bc1a0281b09c0107c1681bc150281b354270046a81bc150281b09c011201680b06f0540a09c011041680006f0680a06c270501671bc150281b09c015781681bc150281b09c01074068054590281b09c012fc1681bdf70281b09c0107c1681bc150281b09c014441681bc150281b09c017181687d86f0540a06c270040681bc150281b09c010584a8
  | 8, 0, 13 => 0x540a06c280b4270041680b06f054a80281b09c0181bc150281b20c270041681bc150281b09c01059a280b06f0281b09c010741681bc400540a06c270040680006f0680a06c2700406708c150281b09c0107c1681bc150281b7e4270041681bc150281b09c010341681bc153300a118270041681bc150281b09c016e41680006f0540a06c270049a70b06f0540a06c271fc018000230540a06c270501671bc157e00a06c27004168
  | 8, 0, 14 => 0x1bc150281b0047c0741681bc150281b09c01059fc81bc1a0281b09c011041681bc150281b09c010580084486f0540a06c270041684306f0680a06c270041684a86f0540a06c011f01681bc150281b09c017ec1681bc0a06c271fc011401681bc150292309c01104168000230540a06c270040671bc150281b09c014b41687e86f0540a06c270041681bc0a06c27004930741681bc150f40a06c270041681bc150281b09c0143c168
  | 8, 0, 15 => 0xb06f0540a06c270042983986f0280506c270041681bcc90540a06c270501681bc150281b09c018001680b06f068150281b09c01808c150281b09c011041680bc150281b0a0270041687fc6f0540a06c270041681bc157540a06c270041681bc15029fe06c270041680540a3281b2a4270041681bc150281b05c270041684a86f0541b09c010341681bc150281b09c0132016808d0c0540a06c270041681bc150281b09c017f4168
  | 8, 1, 0 => 0x1bc150281b09c014201680006f0681b09c010341670540a06c2809c010586a84a86f0281b09c0107c1681bc750540a06c270041681bcc90540a06c270040681bc0a06c270041d8081681bc1502a0106c270041681bc15028ca06c270501681bc15028270041f1041680540a06c28354270041680540a06c28118270041681bc150281b38c270041680006f0540a09c141041671bc1506c270040d0741686b06f0540a06c27004168
  | 8, 1, 1 => 0x1bc1506c270040d76c168000150281b080270041671bc150281b09c580501684306f0540a09c011041681bc1506e0509c010341680540a1c81b09c012fc168000230541b09c010341671bc15028ca06c270040681bc150281b09c140587e88106f0540a06c270041681bc150280506c270501680006f0281b09c140741671bc153300a06c270501680006f0700a06c270041670006f0540a09c0110406780c6f0540a06c27004168
  | 8, 1, 2 => 0x1bc150281b09c010501681bc150141b118270041680006f0540a06c27004a571bc153301b11827004168054cc2d00a06c27004168000db0540a09c011041671bc150281b09c0105a0784306f0540a06c271fc0181bc150281b09c010187e81bc590700a06c270041681bccc1100a06c270041681bc15029c706c270041681bc150280506c270040681bc0a06c270060607c1680006f0281b09c010740671bc153300a06c27004068
  | 8, 1, 3 => 0x1bc150281b09c018241681bc150287b06c270041680006f0540a0047c1041670b12a1bc150281b09c0181bc1506c4609c011601681bc0a06c27004410741681bc150282e06c270041681bc150141b09c010586a8000230281b09c0107c1671bd3a0680a06c270041680006f054a806c270046a71bcc90540a06c011f01680540a06c2809c010341688206f0281b09c0107c1684306f0281b09c010741681bc150281b09c01160068
  | 8, 1, 4 => 0x6f05427004410341671bc150281b0b4270501680006f0281b098270041670546b0281b0a0270041680540a06c27004932fc1681bc157380a06c270041688286f0540a06c270041680006f0282506c270041671bc15028ca06c011f01681bc151640a06c27004a580b06f0540a06c270041d81bcc90541b09c010341681dc6f0540a06c270041681bc1506c27004580586a81bc150281b09c012b41680b0150281b09c012fc168
  | 8, 1, 5 => 0x1bc150281b004581f01681bc153301b09c010341681bcda0540a06c270041681bc151640a06c271601681bc150281b0b4270040680002c1bc1a0281b09c017000150281b09c011d81671bc150281b0047c0587e81bc1a0c00a06c270041681bc153281b09c010341681bc150280506c011f01680006f0281b0047c0741671bc153300a06c011f01681bc150281b82c270041681bc150281b09c010e01686606f0540a06c27004168
  | 8, 1, 6 => 0x1bc1502827004410588c81bc1506c27004580341680006f028270041f1041671bd900540a09c011041681bc150281b39c270041681bc2f0540a06c270501680002c08c150281b09c0171bc1506c270040d0587e81bcc90281b09c0107c1681bc150281b09c0166c1681bc15028aa09c011041681bc150281b09c0183416808c300540a06c270041681bc150141b09c010341681bc150281b09e0c0041680006f06c270040d074167
  | 8, 1, 7 => 0x8c150281b09c7f0041681bc153c81b09c010341681bc150281b09c0183c1681bc15028b906c270041681bc1a2a00a06c270041681bc0a06caa09c010741681bc150281b354270501681bc150281b118270501681bc0a3281b09c0107c1681bd930540a06c270041681bc151640a06c270041681d4150281b0a0270041681bc1a0281b09c7f0041681bc0a06c270041d8381681bc150281b09c010580681bc0a06c6409c0107c168
  | 8, 1, 8 => 0x1bc150281b118270040680006f0c00a06c2707c1670006f0bc0506c270041671bc155400a06c270041680540a06c270041f2fc1688486f0540a06c270041681bc150281b278270041681bc0a06c270041f0587e808c152a00a06c270041681bc150281b09c140586a81bccc0281b09c0107c168000150281b09c142fc16708c6f0540a09c011041688446f0540a06c270041681bc150281b09c0105a1081bc2f0540a06c27004068
  | 8, 1, 9 => 0x1bc1502a1306c270041680540a06c2809c010501681bc3c0540a06c270041681bc150281b09c011a80681bc300540a09c011041681bc15028ca09c010580684006f0540a06c270501680b06f324150281b09c0181bc15028270044163c16808c6f0281b09c01074168000150281b09c012fc0670006f0281b09c010c81671bc0a06c270041f1601681bc150281b0b4011f016842c230540a06c270041681bc150281b35427004068
  | 8, 1, 10 => 0x85c6f0540a06c270041680540a06c27004412fc1684006f0540a06c2700406808c150281b09c010582981bc150281b09c010184a80540a1ec1b0a0270041680b06f0540a3281b09c0181bc1506c27005a30341688586f0540a06c270041681bc150281b09c010582181bc1506c2d09c010341681bc1a0281b09c010582980002c1bc15028270044171bc158540a06c270041681bc150281b09c0105a14836c6f0540a06c27004168
  | 8, 1, 11 => 0x1bc150281b860270041680006f0281b09c010e01671bc150281b09d2d0501681bc152a00a09c011041680b06f0540a06c270047e80b06f0540a0141b09c0181bc150281b09c017601680002c1bc0a06c270041d70b06f054cc0281b09c0185ac6f0540a06c270501681bc15028271fc011041687a02c1bc150281b09c0181bc150281b09c140341681bc2f0540a06c011f01681bc2f0540a06c270042181bc300281b09c01074168
  | 8, 1, 12 => 0x1bc1506c4609c010341681bc150f40a06c270040681bc1502a1906c270041681bc150281b0047c0586a81bc152a00a06c271fc0181bc0a06c271fc010741685ac6f0540a06c27004068000150281b0047c2fc1671bc151ac0a06c270501681bc150281b09c010340680b06f0540a06c27004588000000540a0081b0041661bc150281b118011f016808c150281b09c01058b581bc150290106c270041681bc2f0541b09c01034168
  | 8, 1, 13 => 0x540a06c2809c010580681bc151ac0a06c270040680540a06c271fc014f41681bc150281b09c010180081bc1506c270040d0586a886c6f0540a06c270041681bc150281b09c013c41681bc150281b09c012684181bc1502a1a06c270041681bc150281b09c011b41680001506c270040d2fc1671bc150281b09c0158c1681bca80281b09c010741685ac6f3b80a06c270041683986f1d40a06c270041681bc1506cd509c01034168
  | 8, 1, 14 => 0x1c02c1bc150281b09c0181bc153300a06c270048581be1d0540a06c270041680006f1d40a0b4270041674a86f0680a06c270041680b06f0540a6ac1b09c0181bc151ac1b118270041688706f0540a06c270041681bc150282700441058298054590281b0a0270041681bc2f0281b09c0107c1681bc150281b38c270501681bda60540a06c270041684006f0540a06c011f01681bc1a0540a09c011041681bc3c0281b09c01050168
  | 8, 1, 15 => 0x8c150281b09c010741681bc0a06c270041f0586a85ac6f0540a06c011f01680000a06c270041f2fc1671bc150281b0047c0341681bc150281b09c011141684a8230540a06c270041681bc1a0281b09c010741680b06f0540a06c2d09c0181bc0a06cd509c0107c1681bc151ac1b09c010586a81bc0a06c4609c0107c1680540a06caa09c012fc1681bc750540a06c270501681bc150281b09c7f0042984006f0541b09c01034168
  | 8, 2, 0 => 0x1bc151640506c270041681bc150281b880270041684006f0281b09c0107c1681bc150281b09c01058cf81bc1506c270040d059a281bc150281b09c0124c1680006f0f00a06c270041675ac6f0541b09c010341681bd510540a06c270041681bc0a1ec3e06c2700416887c6f0540a06c270041680b06f0540a06c270041681bc1a028c106c270041681bc750540a06c270040681bc150281b09c018781681bc150281b09c01478168
  | 8, 2, 1 => 0x6f0283e06c270041670c0150281b09c012fc1681bc150281b48c270041680b06f0540a06cd509c018000150280206c270041670b06f0540a06c4609c018768230540a06c270041687cc2c1bc150281b09c0188886f0540a06c270041681bc151641b09c011601681bc151ac1b09c010341688846f0540a06c270041681bc150281b09c0153c1681bc150281b09ddc0041684a86f0540a06c270049980b06f0bc150281b09c018
  | 8, 2, 2 => 0x1bc750540a06c011f01681be250540a06c270041681bc0a06c270041d05a2481bc150281b09c011c45880b06f0540a06c270046a81bc150281b09c0105006888c6f0540a06c270041681bc15028ff06c270041685ac6f0281b09c0107c1684a86f0540a09c011041680002c0540a06c27004bf71bc153f80a06c270041681bc1a0281b09c011881681bc150281b09c016f01681bc0a06c270041f0341681bc150287b06c27050168
  | 8, 2, 3 => 0x1bc750541b09c010341680006f0540a06c270501671bc150282206c270041680b1001bc150281b09c0180540a1ecde06c270041684a86f0281b09c010741681bc6b0281b09c0107c1680540a06c271fc012fc1681bc150281b4ac270041681bc150287b06c270040681bc150281b09c010588581bc150281b09c018081680006f0540a20c270041671bc154100a06c270041681bc150281b1e8270041681bc150282700441074168
  | 8, 2, 4 => 0x1bc15028270049a1041680b16b1bc150281b09c0181bc150281b09c14058068000230540a09c011041670b06f0540a06c270040d80006f0540a06c270040671bc150281b09c4b0041681bc1a028ca06c2700416808cc90540a06c270041680006f0540a09c013201670006f0680a09c011041671be260540a06c270041681bcc90281b09c010582980540a1c81b0a027004168054a80281b09c012fc1681bc1a3240a06c27004168
  | 8, 2, 5 => 0x1bc1502a2806c27004168068150281b09c012fc1681bc1a0281b09c010587e84f0230540a06c270041681bc750281b09c0107c1681bc1a0280506c270041680006f0281b09c0111416708c15028ca06c270041680006f3b80a06c270041671bd270680a06c270041681bc1a3300a06c270041680b06f0540a06c270050f81be270540a06c270041681bc150281b004141f01681bc151640a06c270501680006f1100a06c27004167
  | 8, 2, 6 => 0x1bc150293806c2700416808c150281b09c010587e81bc151640a06c270040681bc150281b09c011c41681bc155400a06c2705016808c150280506c270041681bc1a0281b09c011601680b0150281b0a0270041681bc150281b09c011041680b06f0546b0281b09c018000230281b09c0107416708c153300a06c270041681bc150287b06c011f01681bc1506c27004140341681bc150281b09c014681680540a06c27004bf058298
  | 8, 2, 7 => 0x4306f0540a06c270046a81bc0a06c270041f0501680006f0541b09c011201671bc150282a06c270041680006f0540a06c270042171bcc90540a09c011041681bc3c0540a06c270501686b02c1bc150281b09c0180006f0540a328270040671bc15028721182700416808c150281b09c011601681bc151ec1b09c010341681bc150281b09c018a41681d4a40540a06c270041680540a06c2809c0124c168000db0540a06c27004167
  | 8, 2, 8 => 0x1bc151640a06c011f01681bc0a06caa098270041681bc1a0281b224270041681bc1a0281b0b4270041681bc150281b0047c0580683986f0540a06c270501681bcda0541b09c010341681bc0a1ec1b09c0107c1681bcc90281b09c010741681be2a0540a06c270041680006f0541b09c010341671bc15028ca09c011041680b06f1d4150281b09c0180006f054cc118270041671bc15028275cc0110416808c150281b08027004168
  | 8, 2, 9 => 0x1bc750542e06c270041681bc1502827004581041681bc151641b09c010341681bc150281b34027004168000150281b0a0270501671bc1506c270040d0580681bc0a3281b09c0107416808c150281b0b4270041681bc150284609c0124c1681bc1506c270040d3641681bc1502827004410587e81bc150281b09c018381681bc150280509c011041681bc150281b8ac270041680006f02827004410741671bc153300a09c01104168
  | 8, 2, 10 => 0xb06f0540a06c270041480540a06c270041d2fc1681bc2f0680a06c270041681bc0a06c270041d0587e81bc150281b09c010588c80006f0281b130270041671bc150294c06c270041680006f0281b09c0107c1671bccc0281b09c010741681bd900540a06c270041680540a06c2809c0107c16808c150281b09c014ec1681bc150281b09c7f0047e81bc150281b1b8270041681bc150281b09c018b01683986f0540a06c27004068
  | 8, 2, 11 => 0x1bc150281b09c015501681bc0a06c270041f0580680386f0540a06c270041681bc1a0281b118270041680b06f0540a1ec1b09c01808c150281b09c011d816808c2f0540a06c270041688b46f0540a06c270041681bc151ac5906c270041681bc0a06c27004580741681bc156e80a09c011041681bd3a0540a06c270041681bc150287206c27050168000150281b0a02700406786c6f0540a06c270501685b86f0540a06c27004168
  | 8, 2, 12 => 0x1bc150281b2002700416808c150281b09c010586a81bc300540a06c270041683986f0540a06c011f01681bc150282d09c011041681bc150281b09c7f0587e84406f0540a06c270041681bc158b80a06c270041681bc150281b09c0105899808c150281b118270041680540a06c2809c011041681bc1a0281b09c010586a81bc150287206c270040680001a0281b09c012fc1671bc150287b06c27004cf81bc590281b09c0107c168
  | 8, 2, 13 => 0xb06f0540a06c270040681bc150281b09c7f0041680006f0281b09c011401671bc1a0281b09c01058958400230540a06c270041681bc150289206c27004168000150281b0a0011f01671bca80282506c270041683986f0541b09c010341681bc150281b09c930501680006f0540a06c27004cf70006f0f00a06c2705016708c6f0540a1c81b0041684006f0680a06c270041680b06f0540a06c270501680002c1bc150281b09c017
  | 8, 2, 14 => 0x1bc150284609c011041681bc150281b09c146f01681bc150281b09c015181681bc152a00a06c270041680006f0542e06c270041675ac6f0680a06c270041681bc150281b09c0124c0681bc150281b09c010588781bc1a0281b09c010341681bcc90542a06c270041680b06f054590281b09c0180001506c2809c010341671bc150287b06c2724c1681bc150281b09ce40041681bc2f0540a09c011041681bc150281b09c1453c168
  | 8, 2, 15 => 0x1bc157dc0a06c270041681bc150281b354271fc0180540a06c282a8270041681bc1502827004415c81681bc1502827004410586a81bc150287b06ca20041681bc151c81b09c010341680001502827004412fc1671bc2f0281b09c010741681bc1506c270040d3c41683986f0281b09c0107c16808d6b0540a06c2700416808c150281b09c010341681bc15028d509c01104168324150281b09c012fc16842c6f0540a06c27004168
  | 8, 3, 0 => 0x1bc150281b09c010592c80006f3240a06c270042970006f0545906c271601670540a0141b09c012fc1684006f0540a09c011041681bc150281b09c016541680000a06c270041d2fc167054cc0281b09c012fc1681bc15028721ec270041681bc150281b8bc270041681bc0a06cd509c010741681bc0a06c4609c010741680000a06c2809c0107c167448230540a06c270041680540a3281b09c012fc1680006f0540a06c27004857
  | 8, 3, 1 => 0x1bc150281b09c01058b580b06f0541b09c010341680006f0540a06c270500671bc1502a3106c270041680540a06c27004582fc1681bc0a1c81b09c0107c1681bc150281b004931f01681bc1502a3006c270041681bc150281b09c015c01681bc0a8681b09c0107c1681bc150281b1e8270040680540a06c27004bf0587e81bc150281b09c1f0501681bc152a00a06c270046a80b06f0540a06c011f01681bc0a06c270041d0586a8
  | 8, 3, 2 => 0x8c86f0540a06c2700416808c750540a06c270041684306f0540a06c270501681bc150297806c270041685ac6f0540a09c011041681bc150281b09c0107c0681bc1506c27004930341681bc150282700441034168000150282809c010580671bc150281b09c010588d80b0e61bc150281b09c0184306f0540a20c270041684006f0281b09c010741681bc750680a06c270041681bc1502827004416e41680006f0540a09c01268417
  | 8, 3, 3 => 0x1bc151ac0a09c011041681bc0a06c270040d0741681bc150287209c0105806872c6f0540a06c270041681bc150287b09c0124c1680006f0540a06c270047171bc150281b09c141041681bc150281b09c010a46a80002c0540a06c2809c0178846f0541b09c010341681bc155ec0a06c270041681bc158cc0a06c270041681bc1506c27770010341681bc150281b09c4b0040680540a1c87906c270041680c0150281b0a027004168
  | 8, 3, 4 => 0x1bc150281b09c018dc1681bc1502a3606c270041680006f0540a06c141f01671bc150297f06c270041681bc1a0281b09c010501681bc150281b8d4270041680540a06c2d09c012fc1680b06f0540a1c81b09c0181bc150281b09c011040680540a06c2809c7f0041681bc158d00a06c270041681bc0a06c270041f24c1681bc150281b09c0105a2484306f0540a06c270040680b06f0281b09c0107c1685ac6f0281b09c01074168
  | 8, 3, 5 => 0x1bc1506c270041f0341681bc2f0280506c270041680006f0540a06c011f00671bc750540a09c011041681be3a0540a06c270041681bc150281b09c018e41680006f0541b09c140341677d86f0540a06c270041681bc1a0287b06c270041688e06f0540a06c270041681bc150281b0041f1f016808c150281b09c010501681bc150281b09c1444c168054a80281b0a0270041681bc6b0281b09c0107416808c1565c0a06c27004168
  | 8, 3, 6 => 0x1bc400540a06c270041680540a06c4609c012fc1680b06f0540a06c270049381bc150281b2a827050168660230540a06c270041680540a06c2809c010582984306f0540a06c011f01680006f0541b09c01034067068150281b0a0270041681bc15028c106c270041681bc150281b09c018181686606f0680a06c270041681bc1502827004930580680bc150281b09c012fc16836c150281b09c0110416808c150287b06c27004168
  | 8, 3, 7 => 0x1bc150281b814270041681bc150281b09c012681680540a06c27004bf0586a84306f0541b09c010341681bc150281b09e3b0041680006f0281b09c1f0501677686f0540a06c270041688206f0540a06c270041681bc150281b0047c1041680540a06cd509c012fc1681bc750281b09c01074168
  | 9, 0, 0 => 0x1bc150281b09c010341684006f0540a06c270041681bc150281b09c010586a8000150281b09c012fc1671bc150281b354270041681bc150281b118270041681bc2f0540a06c270041681bc150281b0b4270041681bc150281b09c011601681bc150281b09c010587e81bc150280506c270041680006f0281b09c010741671bc153300a06c270041681bc15028ca06c270041680006f0540a09c011041671bcc90540a06c27004168
  | 9, 0, 1 => 0x6f0540a06c270040671bc150281b09c0107c1680006f0540a06c270501671bc150281b09c0124c1680b06f0540a06c270041681bc150287206c27004168000150281b0a0270041673986f0540a06c270041681bc151640a06c270041681bc150281b09c010580680006f0540a06c270041671bc150287b06c270041681bc150281b09c010501681bc750540a06c270041681bc151ac0a06c270041685ac6f0540a06c27004168
  | 9, 0, 2 => 0x6f0680a06c270041671bc150281b09c010741684a86f0540a06c270041681bc150281b09c010582981bc1a0540a06c270041681bc152a00a06c270041681bc150281b09c7f0041680002c1bc150281b09c0171bc300540a06c2700416808c6f0540a06c270041680006f0281b09c0107c1671bc150281b2a8270041680006f0541b09c010341670006f0540a06c011f01671bc150281b09c011041684306f0540a06c27004168
  | 9, 0, 3 => 0x230540a06c27004167
  | 10, 0, 0 => 0x6f0540a06c27004167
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
  | 0, 0 => 0x55f79796ff8efd7fd7fefff7ffd794bebce5f8f94014008204003e90801fc44100fc40407c484815e52d0f397e245005002081000ff62007fd90423f10101f5212077defff6d37deff77f7fd56f6fd57de5e5bfe3bf5ff5ffbffdfff5412d0f207e205005002001000
  | 0, 1 => 0xaa086869007102802801000800286b41431a0706bfebff7dfbffc16c05e03b003f03b00f83b403fffffffffffffffffffffffffff45b59784a68add6ed6feaad6dffd27f43f89ff81f89fe0f897f82bca5f5e72fc7ca00a004102001f49fd0fe27fe07e27f83e25fe0
  | 0, 2 => 0xaf296879cbf123ccbc81cf8f807fffffffffffff4014008204003ffc801fff4108fff0407ffc4815410d0d200e205005002001000ffffffffffffffffffffffffff882100092c82100880802a90903e92da1fc4fd40fc4a407c4a4815e4000f3920045000002080000
  | 0, 3 => 0x55f20016fd04217fc100fff12022dacbca77c57eb76b7f77ebefc0037fe000bef7000fbf8003b7fffe400fffa0847ff8203ffe240af297d79cbf1f3ccbcb5cf8f8e7fff597ffedfdffff9b5fffefdfbef7ffb69bef7fbbfbfeab7b7fdf7bffdb4df7bfddfdff55bdbf
  | 0, 4 => 0xcc9cb2ada4bb9f2a726ba8dcdbeef9001ffe8211bfe080fff8903ffc801fff4108fc40407d4848020840024b20840220200aa4240ffffffeda6fbdfffffffaadedffd27f43f89ff81f89fe0f897f83ffffa1fffffc8a00a0041020015e52fad305e3a799796b151d1c
  | 0, 5 => 0xffffe87fffff23ffffc1fffff07d25b43f89fa81f89ec0f897d02bc8001e724008f3200073e040000000000000002ffaffdf7efffaf297d79cbf1f3ccbcb5cf8f8e7d27f43f89ff81f89480f894903ffc801fff4108a0000041000015e52fa80048087997968040408
  | 0, 6 => 0xefb0006da40003eec001aad00077defff6d37deff77f7fd56f6fffdbff5ff6fffcfc4ff07d4bfc1ffffffff6fffbffffffff7ffffea0de86d02fb03e03ec1a00ed05506fff4817def401f7f80076ffffedf5ffffd7cffff6d7fffeb9ffef2fffff1dffffafffffefff
  | 0, 7 => 0xfff2007ffd0423ffc101fff1207ff9003ffe8211ffe080fff8903fdbff5ff6fffcfc4ff07d4bfc1fff4d0fffaea47ffd203fff240efbdffeda6fbdfeefeffaadedff7defffef7fdfff77f7fd76f6febca5f5a60bc74a00a004002000000b2f000515b8002dfc000dbf
  | 0, 8 => 0xefbdffeda6fbdfeefeffaadedfd504b43c81f881e01e40e087c0157da4a5bf63af5ff4dabffd7effec400ffb20847fb0203ff4240efbdffeda6fbdfeefeffaadedff7defff6d37deff77f7fd56f6fd435a0a18d03830cd0d28c1c1c7fff6faffffebe7ffd203fff240
  | 0, 9 => 0xffffe87fffff23ffffc1fffff077defff6d37deff77f7fd56f6febca5f5e72fc7ca00a004102001993bff5b4df7be54fdff51bdbfffffffffffffffffffffffffff82908a8865c0780000000200002bca5f5e72fc7cf00f207143e01f49fd0fe27fe07e27f83e25fe0
  | 0, 10 => 0xefbdffeda6fbdfeefeffaadedfffffffffffffff4014008204003e93fa1fc4ffc0fc4ff07c4bfc1ffef2fffff1dffffafffffefffefbdffeda6fbdfeefeffaadedffd27f43f89ff81f89fe0f897f83bef7ffb69bef7fbbfbfeab7b7fffe400fffa0847ff8203ffe240
  | 0, 11 => 0xaf297d79cbf1f28028010408007ff9003ffe8211ffe080fff8903fffacbfff6feffffcdaffff7efffffffffffffffffffffffffffaf297d79cbf1f3ccbcb58e8e8e7ffffffffffffffff480fffc903fffffffffffffffffffffffffea08f002c271c02e22f81e24fe0
  | 0, 12 => 0xfffb7d7ffff5f3ffe901fff9207fb7febfedfff94014008204003bef7fff7bfeffa00a004102001bbfd657ffb7f7effe6d7fffbf7ffffffeda6fbdfffffffaadedf8000a68001202000064a0001023bef7fff7bfefffbbfbfebb7b7fffffffff6fffbffffffff7ffff
  | 0, 13 => 0xffffffc0024043fffffe0202045794bebce5f8f9e65e5ae7c7c71535e4a5ade3a75ed5fabe7dfef5e52fa80048087997968040408fedffaffb7ff9ffb7febf9fffbfd27f43f89ff81401400800400000000000000000000000000001fedffaffb7ffe7e27f83ea5fe0
  | 0, 14 => 0x5b01780ec00fd7fd7fefff7ff800000092c82100000002a90903ffedf5ffffd7cffff6d7fffeb95e52faf397e3e799796b1d1d1caf297d40024043ccbcb402020477defffef7fdfff77f7ff7efeffffffffffffffffc4ff07d4bfc15e52faf397e3e7ffffffffffff
  | 0, 15 => 0xffffffffffffffffffffffffffaafbcbcb7fc77e0000000200003fffffff7bfeffa00a00410200066c69aa4b688c1ab1b28ae4648fffffffffffffffffffffffffff7defffef7fdffd53d35d66e6dfbef7ff0009010fbbfbf8080810aacd2a0db01de07b06e87d40fc
  | 1, 0 => 0xefbdfffdeffbfe80280104080002908a8865c078a64a5a67c3c73fdbff5ff6fffca00a004102001ffffff80048087997968040408af297d79cbf1f3ccbcb5060a042afbcbcb7fc77ebfebff7ffbffebee1ffa7b1c7fa3ba0fc3b603e00000000000002992969970f1c
  | 1, 1 => 0xaf297d79cbf1f3ccbcb5cf8f8e7ffdbea0012021e65e5a0101023ffedf5ffffd7ca00a004102000a1ad050c681c18000000000000ffffffffffffffeefeffaededffff9003ffe8211400b7f82036febca0c1e726c6cf32c0873e3628a08f002c271c02e22f81e24fe0
  | 1, 2 => 0xfffeb2fffdbfbffb736bfdfdfbfd27f43f89ff81f89da0f896f83fffacbfff6fefa008004102000a1ad052cfa1c58668694eae2e305211510cb80f14c94b4cf878e7fb7febfedfff9fedffaffd7ff016c05e03b003f5c45f03d49fc1ffe400fffa0847e20203ea4240
  | 1, 3 => 0xffffffeda6fbdfffffffaadedfd794bebce5a031e65e5ae7c18233272cab692ee7ca9c9aea3736ffffd65fffb7f7fe26683ea5be0aa996af927f10fc27c8bc15f81ffffffffffffff59b5a59a3c38fffffffe72fc7ca00a004102001ffe400fffa0847f68203fbe240
  | 1, 4 => 0x17800000dd7fd7fefbf7ffd794bebce5f8f9e65e5ae387c23fffffffffffffa00a004102001fff6fa80048087fffb68040408cc9cb2ada4bb9f2a726ba8dcdbe64e5956d25dcf953935d46e6dc0037fe000bef703bfbf82b7b7fffffff80048087ddfdfc040408
  | 1, 5 => 0x8d293539cbb1f34cb4b5cf8f8e5794bebce5f8f9e01e40e287c00410800084010004404004080815e52faf397e3e79950039f1200ffffffeda6fbdfeefeffaadedfeeffdbdfffdfffbffbfffffffffffffff0009010f32f2d0080811ffffffffffffffe27f83ea5fe0
  | 1, 6 => 0xefbdfffdeffbffeefeffefdfdfffb7fea0012021e65e5a0101023ffffffb69bef7a00a004002001fedffa80048087fb7fe8040408ffffffffffffffeefeffaededfd792417ce48517e64125e7c0a8d57de5e5bfe3bf0000000100001ffffffdb4df7bfffffff55bdbf
  | 1, 7 => 0x3ffdbfbc000001fdfdfbfd25343f88ba81f89480f894903ffe9a1fff5d48a00a004102001ffe400fffa0847e20203ea4240efbdffeda6fbde8028010008007fb5bea0012021fededa0101023bef2cbf7b6eeffbbc9afbf776eabe4002dfa0842e20201ea4240
  | 1, 8 => 0xffffffc0024043ccbcb40202047d27f43f89ff8147741f856c07fffffffb69bef7f32f2d62a3a395e52faf397e3e710704319191450d68286340e0d4c94b4cb878e7d6f75779a3f8759b5a5983c38fe93a81fc46fc0fc4cd07c4b7c1fffff5ffffff7d005002081000
  | 1, 9 => 0xfffffffffffffe8028010408005794bebce5f8f959b5a59a3c38f3272cab692ee7ca9c9aea3736ffedffaffb7ffe7fb7febff5ffcfffb687ffff5228028010408007fffffffffffffe65e5ae7c7c73ffffffffffffffffa407ffe4815e52faf397e3e799796b9f1f1c
  | 1, 10 => 0x55f79796ff8efd7fd7fefff7ffaafd340b7eba90bff4807ffc903fffffffffffffea9e9aeb3736e0b602f01d801f81dadfc1dadbffa4217ff1104dff1013ff1212fd5043434803881fffffffdffffffffffffffffffa00a0041020019b7b6f7bdf77feddedffdfbfbf
  | 1, 11 => 0xcc9cb2bdedbbbf2a726beddddbffffffe0012021ffffff0101021435a0a18d03830cd0d28c1c1c7ffe400fffa0847ff8203ffe240ffffffc6364e4ffffffe327275fff90bfffe827fffe09ffff897c16c00003b000803b00003b4001ffe400fffa0847ff8203ffe240
  | 1, 12 => 0xaf211579cb80f3cc94b5cf878e7fffffffffa231fffffffff9922bca5f5e72fc58f32f2d73e3e11ffffffffffffffffffffffffffee9cfaeda4fb9faa7a6ba8dcdb99b1a6a92da2306ac6ca2b91923fffffffffffffa00a004102000a1ad050c681c1866869460e0e3
  | 1, 13 => 0x5b01780ec00fc0ec03e0ed00ffff9002b7e8211ffe0807ff890088053500090102003250000811ffffff8c6c9c9ffffffc64e4ebaf297d79cbf1f3ccbcb5cf8f8e00000000000000bfebff7dfbffffffffffffffffacda404d1e081ffffffffffffffffffff5dbdbf
  | 1, 14 => 0xfa4feaff13ff0ff13fcbf12ff1d794bebce5f8f94014008204003ffffff18d9393ffffff8080810a1ad050c681c18668694000000ffffffc0024043fffffe02020457dcbffcf7f8ffe77e5fe7efc7c148054032003c03200d03a0039fffffffffffffff6ffd7fbfff7
  | 1, 15 => 0xfa4fe86d02fb03f13fc1a00ed07ffffffffffffffdbff5fefffdc00000000000005ff5ffb2e1e380b692f01d815f81d84fc1da0bffffffffffff5f28028010408007ff9003ffe8211ffe080fff8903ffffff0009010ffffff80808115e52faf397e3e799796b9f1608
  | 2, 0 => 0xfa4fe87f13ff03f13fc1f12ff07fb7febfedfff9401400820400016c05e03b003f03b00f83b403fffffffffffffffe27f83ea5fe0fa4fe87f13ff03f13fc1f12ff07fffffffffffff4014008204003ffffffffffffffbbfbffbf7f7ffffffffe27fe87ffffffe65fe8
  | 2, 1 => 0x17fd7fefbf7ffd504b6b48138a140164a8005021435a0a18d03830cd0d28c1c1c7fffffffffffffffffffe0c1408fffffffdeffbffffffffefdfdffffd343ffeba91fff480fffc900000000f7b6eef0000007b7776e00000000000000000000000000
  | 2, 2 => 0x16ed6feebd7dfffffffffffffff401400820400157de5e5bfe3bf5ff5ffbffdffff49fd0fe27fe07e27f83e25fe0aa0000690000028000010000007fffffffdbffeffffffffdffffd57de5e5bfe3bf5c45f03d49fc0abef2f2dff1dfaffaffdffefff
  | 2, 3 => 0xfffb7d7ffff5f2802801040800000434000038800014000004002bca5f5e72fc7cf32f2d73e3e39ffffffffffffff8079038a1f00ffffffefb6ffdfffffffbafeff8000000000000007601f056807d12565e129a2b74a95bfaa35b7ffff4d0fffaea47ffd203fff240
  | 2, 4 => 0xfffffaffffffbfffffebfffffb82d80bc076007e07601f076807c16c05403b003c03b00d03b4039f49fd0fe27fe07e27f83e25fe0dcdeb2afb4bf9f3b736bb8fcfbffff7d7ffeffdffffdb5fffefdc0037fe000bef7000fbf8003b7f5f72fff3dfe3fd005002081000
  | 2, 5 => 0xfffffffffffffeb12b413428700000001ce4d8d8000000e6c6c53fffffffffffffa00a0041020015410d0d200e205005002001000af297d7903f143ccbcb5c30f847ffffffce5f8f9ffffffe7c7c73fffffffffffffa00a004102001fedfd0ffb7fe45005002081000
  | 2, 6 => 0xfa4fe87f13ff03f13fc1f12ff00006ffc0017dee001f7f00076ffe93fa1fc4fd40fc4ff07c4be81ffffff8c249c87fffffc6444e8fffffffffffffe82680b045801fff9243ffea211ffe480fff890000000000000000000000000001fffffffffffffd005002081000
  | 2, 7 => 0xdff8002fbdc003efe000edffffff43fffff914014008204003ffffff0009010ffffff8080811ffffffffffffffffffffffffff55f79784a68add7fd7feaad6dfffffdbffffdffffffbffffffffffffacbfff6feffffcdaffff7effedffaffb7ffe799796b9f1f1c
  | 2, 8 => 0xcc9cb2ada4bb9f2a726ba8dcdbaafb4bc37e077e1fe1bf1f783ffe93fa1fc4ffc0fc4ff07c4bfc1ffe400fffa0847ff8203ffe2400000003ffdbfbc000001fdfdfbffffffe0132027ffffff012902fffedf5b69bc74ffff6d6ab7a39fedd60ffb37f67fb66c3ff5bf4
  | 2, 9 => 0xaa0868690071028028010008005794bebce5f8f9e65e5ae7c7c73ffffff0849110ffffff8488891ffffffffffffff99796b9f1f1caf297d79cbf1f3ccbcb5cf8f8e7fffffffffffff4014008204003ffe9a1fff5d48fffa407ffe481fffd65fffb7f7fffe6d7fffbf7
  | 2, 10 => 0x3fd9bfb0000001fdadfa7ffdb43ffffa91fffec0ffffd02bca5f5e72fc7cf32f2d73e3e38abef2f2dff1dfa9929699f0f1c50d68286340e0c33434a307071fd27ffff89ffeff89ffff897fffffffa1fffffc8fffa407ffe481f49fd0fe27fe07e27f83e25fe0
  | 2, 11 => 0xfa4fe87f13ff03f12901f1292000024140000506000125000028c00000000000005ff5ffbefdffe00020a00040080000928000408af297d40024043fffffe02020402d80bc076007e07601f076807c0037fe000bef7000fb00003b41f49fd0fe27fe07e27f83e25fe0
  | 2, 12 => 0xaf297d79cbf1f3ccbcb5c70f847fffffffffffff4014008204003fffffffffffffa00a004102000001bfa0005f7a0007de8001dbc55f79796ff8efd7fd7fe0602047fff596b7ec75ffff9b57ffafdfe93fa1fc4ffc0fc4ff07c4bfc1fffffffffffffd66d69668f0e3
  | 2, 13 => 0xfffffffffffffe803eff040edffff9003ffe8211ffebfffffbffc00000000000005ff0403efc480001bff000595b8007dfc000dbfffffffd6ffcefffffffefff7ffffffffffffffff40141f820407fffffffb69bef7ffffffeab7b7fffffff8c6c8887fffffc64e448
  | 2, 14 => 0xfff2007ffd0423ffc13ffff12ffd25b43f89fa81f89ec0f897d03737ecafedefe7deddfafe7ffee66c69aa4b688c1ab1b28ae464855f79796ff8efd7fd7fefff7ffa86b41431a070619a1a5183838ffffffffffffffa00a004102001ffffffffffffff99796b9f1f1c
  | 2, 15 => 0xaf297d79cbf1f3ccbcb5cf8f8e2823c00b09c700bfebff7dfbffd435a0a18d03830cd0d2be7d7efffffffffffffffffffffffffffff6ffd7fdbfff3fdbff5ffaffe7ffdbea0012021fffeda0101023ba77ebf69fee7fa9fbafa77f6ffff6faffffebe799796b9f1f1c
  | 3, 0 => 0xafb87fe9ec71fe8028010408007fff597ffedfdffff9b5fffefdfffffffff6fffca00a004102000000000000000001d807c15a01ffffffffffffffe8028010408007fffffffffffff4014008204002bca5f5e72fc7cf32f2d73e3e39fffffffffffffd00500268f0e3
  | 3, 1 => 0x50d2000634040033410030702019b1a6a92da2306ac6ca2b91920000000fff6fef00000073636295f72ff800480879df97c0404080000003ffdbfbc000001fdfdfb80480140120006bfebff7dfbffffdbff5b60bef4ff6ffd6aa3b7800000000000002ffaffdf7efff
  | 3, 2 => 0xfff2006da40003ffc101aad0007ff9017ffe8217ffe085fff890ebee1ffa7b1c7fa3ba0fc3b603ffffd65fffb7f7fffe6d7fffbf7ffffffffffffffffffffffffffd794bea865e079e65e5a67c3c700036de000aef7000dbf8003b7fffed05fffa1c5fff8697ffe2e3
  | 3, 3 => 0x104200021004017fd7fefbf7ff8000001ffedfde000000fefefdc00000000000005f65fd3ee9ff9fdbd65ff6b7f3ff6e6d7f3fbf7000017800000dc00003e00000f800000082480100000002280802bca5f50009010f32f2d0080811ffffffffffffffffffffffffff
  | 3, 4 => 0xfa4fe87f13ff03f13d81f12fa07ffffffffffffffffdb5fffefdfeb7babbcd1fc3acdad2cc1e1c7fffffaffffffe5005002081000fffffffffffffe8ee83f0ed80f82d80bc076007e00000002000033272cab692ee7ca9c9aea3736fffffffffffffffffffffffffff
  | 3, 5 => 0x90028024000c02400a005001d794bebce5f8f9e65e5ae7c7c73fffffffffffffa00a004102001f49fd0fe27fe07fffffff7ffff000000000000017117c0f127f07fff597ffedfdffff9b5fffefdfffffff0009010ffffff8080811f49fd0fe27fe07e27fffe25fff
  | 3, 6 => 0xffffffc0024a4ffffffe020255ffffffffffffff401525820428c00120a00002835ff5ffbefdfff993b6f5b4d77be54edff51bdbffffffffffffffffffffff72ff400000000000000bfebff7dfbffd57c8005bf41085ff0403ffc481fed6faffb7ebe5005002081000
  | 3, 7 => 0xffffffffffff6280280104080002d80bc076007e0760000768003ffffff0009010ffffff8c9c9d75410d0d200e20500500200100055679516db8ef17d97f4ffa7fe7d6ff57f9bff87f9bfe5f8bff8d411a0018403800c40d00c081c15e52faf397e3e799796bffffff
  | 3, 8 => 0xfffffffffffffff12901f529200000000000000019a1a5183838d57c8005bf41085ff0403ffc481f49fd0fe27fe07e27f83e25fe055f20016fd04217fc100fff1207fffffffffffff4014008204003ffffff0009010ffffff80808119939655b49773e54e4d751b9b7
  | 3, 9 => 0xfa4fe87f13ff03f13fc1f12ff07ffff43fffff91f89fe0fa97f83fffacbfff6feffffcdaffff7efffe400fffa6a47ff8203fff240aa086869007103fffffffbffffffffffffffffff401400820400000000000000005ff5f03efdfc1f49fd0fe27fe07e27f83e25640
  | 3, 10 => 0xfffffffffffffe9129011428207fffffe0012021ffffff0101023fdadf5ff6fd7cff6f6d7febeb9ffffffdb4df7bfffffff55bdbffa4fe87f13ff03f13fc1f12ff07fff597ffedfdffff9b5fffefdfffffff0009010ffffff808081000000000000000002dfc000dbf
  | 3, 11 => 0x3ffdb5b0000001fdfdaa2afbcbcb7fc77e952935566a6dc00000000000005ff56d3efdeb8abef2f2dff1dfaffaffdffefff05b01780ec00fc0ec03e0ed00fffffffffffffffffffffd76f6fc00000018d03835ff5ffbefdffe00000000000000000000000000
  | 3, 12 => 0xffffffd6ffcefe8028000400007ffbcbffffc77fffebfffffbffc000400400e0005005203041e01ffef00ffff1c47ffaf83ffefe0fa4fe87f13ff03f13fc1f12ff05794bebce5f8f9e65e5ae7c7c72bca5f5e72fc7cf32f2d73e3e395e52faf397e3e799796b9f1f1c
  | 3, 13 => 0xffffffffff4463ffffff0602047fff597ffedfdfd53935d66e6dffffffffc4d110fffffffcc8c9000000052006200000002001000ffffffffff44628028010400007f6ffd7fdbffcf401400800400000000018d03830000000c1c1c79939655b49773effeffff7ffff
  | 3, 14 => 0xffffe87fffff23ffffc1fffff07ffffffce5f8f9ffffff830502157de005bfe3885ff5f03ffdfc1f49fd0fe27fe07e27f82001400ffffffc0024043fffffefbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 15 => 0xffffffd613ce43fffffef327f47fffffffffffffffffffffffffd57de5e5bfe3bf5ff0403ffc481ffef2fffff1dfd00000208000000000000000000000000f9f5fbffffffffedfff9ffffffffd7ff2b825e1e60fc64f20f287263e29ffffffffffffffffffffffffff
  | 4, 0 => 0xffffffff13ff428028010008007ffffffffffffffff480fffc90336f2deb7b2effcbbc9febb737fffffffffffffffffffff9f1f1cfffffffffffffffffffff72ff40004be800178e8001e5a0007473fffffffffffffffffffffffffe000000000177380000000019b7
  | 4, 1 => 0x12005004800600480140600040006f400017d80001f60000768157de5e432e03c5ff5ffb3e1e39f49fd0fe27fe074074834019a0d84fa03f13bf037137c1f12ff07fffffffffe77ffffffffffbffc000000000000015616514c8c91ffffffadfe88c7fffffdffe648
  | 4, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea08f002c271c00000000000000fa4fe85613ce03f13fc0f127f07fffffeb7fe77fffffff0301023fffffffc4ffd0ffffffc082811bbff6f7fff7ffc004002081000
  | 4, 3 => 0xfffffff903f143ffffffc30f840000000076005e000000066805fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9027143ffffff020a047ffdbebffffaf9fffedaffffd73e91e01fc4e380fc45f07c49fc1ffffffffffffff9950039f1200
  | 4, 4 => 0xfff3157fff84f3ffd5b5fff7ae7ffffebffffff9fffffaffffff3ffde5ffffe3bffff0407ffc480001bff0005f7b8005000001000fffffff9cb4063ffffffcf83047fffffffffffb1fffffffffffa3ffffff03b903fffffff83b483ffdbff5ff6fff3f54f4d751b9b7
  | 4, 5 => 0xffffffffffffffc03c81c50f807ffffffffffffffedffaffd7ff3ffffffffffffffffffffffec90abe62a2dff09e2ffab69ffef5cfa4fe87f13ff03c03c81c10f807ffffffffffffffffedaffffd7088012100010002002000000001f49fd0f207e207e27f83821f00
  | 4, 6 => 0x55f79796138e417fd7fef327f47ffbcbffffc77fffebfffffbfff77fedefffefffca9c9aeb3736ffedfd0ffb7fe47fb7f83ff5fe0ffffffffffffffffffffffffffffffffe865e079ffffff67c3c73a837a1f40fec0f80fb07843f41f49fd0fe268807e27f83e24640
  | 4, 7 => 0xfff797ffff8effffd7fffff7ffffffffffffffffffffe0fffff8157de5e5bfc1185ff5ffbffcc91ffffffffffebe7ffffffffff5c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7000001c000001c00007b00007801e38e1f0f80000000000003c00001f800000fc00007c000001e0000e387c000000000000000ff00007fc00003f00001f0000067c61f06d00cc5f71f1cd42624801ce06007e19d00707181eceda000000e007c000000000000000
  | 0, 1 => 0xff8fffffe3fffffe3ffff84ffff87fe1c71e0f07ffffffffffffc3fc0fe07f007f03f00f83fc03f9ff87c1b783317dffc735ff892000000000000000000000000007807e03f01ff01f81fe0f807f803c00f1c7000600000000000001e01800fc003007e07c03e01880
  | 0, 2 => 0xf000071c3e003cc3c01cf8f807ffffffffffffe0000000000003ffc001fff0000fff0007ffc001ff18fcffc0f317fc7c73f09892fffc3e7ffc198bfffe39fffc491839e0f92ff33a08e0e32bd9db7c00001f80f800fc00007c000001e0000e3800000000000000000
  | 0, 3 => 0x7000001c000001c00007b0000000000001c03800000003c1c30003ffe000ffff000fff8003fffe0e000fc380007e38003ef60000f003c71c3e1f3cc3c31cf8f8e7ffe193ffe0cc5fff914fffe24bfe31f83680662ff8f8e6a131241e007803000307987863101810
  | 0, 4 => 0xcc8c320da0198b2a3229a84c4966780006de000195e000d7f8003ffc001fff0000fc00007c0000060e000e4b80000238000af6000ffffff8da0198bffffffa84c490001c03801f301e01ee0e007d83ffff01fffff8000000000000001e007803000307987863101810
  | 0, 5 => 0xffffc07ffffe03ffffc1fffff07800003f01f001f81e00f807c003c0001c700000f3000073e000000000000000007ffffffffffff0f003c71c00183cc3c31cf8c087807e03f01ff01f80000f800003ffc001fff000000000000000001e007800000007987860000000
  | 0, 6 => 0xcf80000da00003ee0001a8400067c61f06d00cc5951914d42624bc03f01f80ff9cfc0ff07c03fc1ff1ffcff47ff17fc7ff3f09ff2c00c000c001803e03e01a00c407fc7fffff1ffffff1ffffc27fffffc0f1fff0060ffff0c7fff021ffe703ffff0cefff838fffe76d
  | 0, 7 => 0xcff0000dbc0003efc001aff00007b80038ee0001e6e000e7d8003fc3ff1ff0fffcfc0ff07c03fc1fff8fcfff8f317fffc73fff8920f003c01800183cc3c3000000067c61f3ef1fcfdf71f1cd4262483c00f00600060000000000000000070300070ce800038c00076d
  | 0, 8 => 0xcf8fff8da3ffffee3fffa84fff8000003801f001e01e00e007c0001c000007000000700001ec001fe0000ff800007f80003ff0000cf8c3e0da0198bcc3c3000000007801e00c000c00000000000003c3ff0e38f07830cf0f38c1c1c7ffe078ffffc3e7ff8003ffe000
  | 0, 9 => 0xfffc007ffc1803fffe01fffc4066461906d00cc5f51f14d426248000001c00f81c0000000000001991fff1b47fffe547fff509fff0f73bdf1dfe7f401c1c607b3b68000000001c03800000000000003c00f1c70f87c0000000000e01e01f80fc07fc00000380000760
  | 0, 10 => 0xcf0c3c0c001803ec3e31a00c407ffe1f3ffe0cc40000000000000000e01c00f9800000700000ec1ffe000fff80007ff8003ffe000cf8c3e0da019880000000000006007c00601cf01f01fe0d007f830030003000600f80f806803101ffe000fff800000380000f6000
  | 0, 11 => 0xf003c018381f000000000000007b80038ee000000e00003d8003fe30c9ff80662ff8c8a7ff31259fff7f1b7f3fffdfffff5fffff0f003c71c3e1f00000000000007ffe1f3ffe0cc5ffe000fff8003c1ff07f87ff9dfc7ff1fdeffda00070000070c00000380000760
  | 0, 12 => 0xfff03c7ffc0183ffc001fff0000781de38e1f3f800000000000003c00f1c70f87c000000000000199f8641b78331657e4535ff892ff8c3e0da0198bfe3e39a84c490001e6c001f33a0006eb0001db43c00f1c70f87c0000000000001e01f80fc07fc07e07f83e01fe0
  | 0, 13 => 0xffffff80000003fffffe0000000000003801f039e01e00e3c7c30000e00000e1800000700000ec000000000000007807800000000fc8ff27fa3ff8bfa3fe9f84ff97807e03f01ff000000000000000000f06000f99d0000718000eda1e0778e387cfe0000380000760
  | 0, 14 => 0xff03f81fc01ffffffffffffff800000392ff33a0000002bd9db7ffc0f1ffff87cffff0c7fffe381e0078e387c3e7987863101810ff8c7e00000003fe3e3800000067c61f3ef1fcfdf71f1cf7e7e7bfffffffffffff0000700000ec01e0078e387c3e7ffffffffffff
  | 0, 15 => 0xfffffffffffffc01c1c607b3b68039c0c00fc33a0000000000003fffffff78fe7e000000000000066e79be4bfcce9ab9bacaf676d0f73bdf1dfe7f7cdfdf7cfbfbee7c61f3ef1fcfd951914d42624b3e30f80000000fb8f8e0000001fe1ff81f803fe07807e07f00fc
  | 1, 0 => 0xcf8c3e7de3f9f80000000000007846210711cc3c1901041be1e3bfc3ff1ff0fffc00000000000001ee77b000000079878600000000f003c71c3e1f3cc3c300000000001c00001c3380000e003c1db3c1f107f871e1dfc7f81fdef11a000000000000079878639f1f1c
  | 1, 1 => 0xf003c018381f3cc3c318f8f8e7ff81e00000001e61e180000003ffc0f1ffff87c0000000000001e1ff871c783c18000000000000ffffffffffffffee3e39a84c497ff8003ffe0000001fff0007ffc3c00c1c700060f30c0873e30201f077c03c70f101c03f0108772
  | 1, 2 => 0xfffc327ffc198bfa3229f84c497807e03f01ff01f81900f806203fff0c9fff06620000000000001e1ff87fcfffcf867879cefe7ef000000000380700000000783860781de38e1f3f9e61ef8e7c7df03fc0fe07f007ffc0ff07c03fc1ffe000fff80000000000000000
  | 1, 3 => 0xf73bd81800183cdfdf7880c0807801e38e00001e61e18e7c00030030003000600c80c806803101fff864fff83317e06403e0188000f003f03fe00fc3fc0fc07f81fffffffffffffe19e1e7183838fffffffc70f87c0000000000001ffe000fff80007f40003f08000
  | 1, 4 => 0x3f800001ffffffffffffff87801e38e1f0f80000000001c03c1ff07f87ff9d0000000000001ffe07800000007fff860000000cc8c320da0198800000000000006001800c000c1841810c406040003ffe000ffff03ffff83fffffffffff00000007dc7c70000000
  | 1, 5 => 0xc0030018381f30830218f8f8e07801e38e1f0f9e01e00e007c00c1cf060870181047071840c0c21e0078e387c3e79800039f0000ffffff8da0198bee3e39a84c49667fd9c6dfcfff95f9f7d7ffffffffffe0000000f30f0c0000001ffffffffffffffe07f83e01fe0
  | 1, 6 => 0xf003c71c3e1f3cc3c31cf8f8e7f87fe00000001e61e180000003fffffe36806620000000000001fe1ff800000007f87fe0000000fffffffffffffc0000000000000787e1f8e00f07e601e7e7c038c01ce06007e19dff8f8e7e13125ff1ffc1b403317fc7ff3509892
  | 1, 7 => 0x7ffffffc000001fffffff806203f003c01f81f00f806203fff1f9fff1e620000000000001e0e000fc380007e00003e00000cf8c3e0da019880000000000007f801e00000001fe1e1800000033e30c9f780662fb8c8a7bf312400e00000380000000000000000
  | 1, 8 => 0xffffff800000000000000000007807e03f01ff0007e01f07f807ffffffe3680662f30f0c62030201e0078e387c3e6106043101810f0ffc38e3c1e0fcc3c31cf8f8e07b9def8ee33c3e6fefbe41e1c7c03001f800600fc0c807c03101ffffe4ffffff10000000000000
  | 1, 9 => 0xf73bdf1dfe7f400000000000007801e38e1f0f819e1e7183838c3000c006000600000000000001fe1ff8ff87ffe7f87fe3ff1ffcfff0007fffe0000000000000007fffffffffffffe61e18e7c7c73ffffffffffffffff0007ffc0001e0078e387c3e00000000f070c
  | 1, 10 => 0x7381801c000001c1c607b000003e3f000e3cc400ff1c03de24bfffffffffffffca8c8a6a131241fe07f03f803f81ffffc1ffffff0003ffe0001fff0003ff0000fffc63f3ff03cc400e0e303d9db73ffefe36fe7ff00000000000019918641b4733f65464535f9f9e
  | 1, 11 => 0xcc8c327de3f9fb2a3229efcfcf07b9dec0000001e6fefb0000003c3ff0e38f0783007071800c0c3ffe0001b780007ff80035fe000ffffff8e3c1e0ffffffe307071fff81ffffe00ffffe01ffff807c3fc00007f000003f00003fc001ffe000fff80007fffc73fff892
  | 1, 12 => 0xf000071c38073cc0001cf83867ffffffffe0001fffffffff80003c00f1c70f800f30f0c73e3e01e0ff83fc3ffce803838c0f676dff8c7e7fe0798bfe3e39f84c4919b9e6f92ff33a00e0e303d9db7ffff07fffff9d0000000000001e1ff871c783c1ffffffff0f8f3
  | 1, 13 => 0xff03f81fc01fc01c00607b006fff800000e0001ffe00003d8000cc0f37c90f99d3503759400edbffffff00380c0ffffffc0060610f003c71c3e1f3cc0001cf838678462107100c05ffffffffffffffffffffffffff0cf0000c1c001fffffffffffff803838c000000
  | 1, 14 => 0xf00fc3fe03fe0ff03fcff00ff1ffc63f3ff1fcfc0000000000003fffffe38f0783ffffff8000001e1ff871c783c1867879c000000f07fc180000003f1ffc600000007f81ff8fff0ffe7fe1fe7ffc7c3c00f0070007c03000c03e0039fffffffffffff8000380000760
  | 1, 15 => 0xf00fc00c001803f03fc1a00c407ffffffffffffffd1ff4fc27fc80000000000000fffffff3e3e381fffff03f83ff81f87fc1fe0ffffffffffffe1f00000000000007ffe213ffe0c05ffe104fff820bfffffe0000000fffffffe131241e0078e387c3e79878639f0000
  | 2, 0 => 0xf00c007e03f803f03e01f00fc07807e03f01ff3800000000000003fc0fe07f007fffff8fffff13fe0ff83fc3ffcefe07f83e01fe0f00fc00c039e03f03fc1a00ff00039c0f80ff33a0000000000003ffffffffffffffb8f8e7bf3f3dfffffffc07fc07ffffffe01fe0
  | 2, 1 => 0x1c1c607b3b6ffc7fffff1ffffff1ffffc27ffffffffe3ff07e30ff0ff8e1c1e7fffffffffffffffffffc000000fffffffde3f9fbffffffefcfcf7ff81e3ffe30c1fffe18fffe040000001f78fe7e0000007bf3f3de118841c403010640410608082
  | 2, 2 => 0x3ee3e39efcfcf7ffffff8eff3fa000000000000001c000007e01c00700001ece19801f00f807fc07c07f83c01fe0ff80007fe00003fe0001f840007fffffffd1ffc5fffffffc27fc801ce06007e19d0000700000ec000e703003f0cefffffffffffff
  | 2, 3 => 0xf703c71dfe1f000000000000000063f00003cc4001f1c00062483c0001c70f81cf30f0073e3e19fffffffffffff8000000000700ffffff8fbc1f8fffffffb87c798000000000000007e01f07f807c000e06000e19d0000718000edbfff880fff8f007fffc03fff880
  | 2, 4 => 0xfffff27fffff8bffffe9fffff97ffe3fc7fe0cfe1fe11f1ff827c3fc0f007f007c03f00c03fc039e00700fc07cc07e07b83e01f60fcfff38fbc1f8f3bf3efb87c79fffe3f3ffe3cc5ffff1cfffe248003f06000ff9d000ff18003fda1fe07fe3ffc3f8000000000000
  | 2, 5 => 0xfffffffffffffc3003c030007000000038e1f0f8000000e7c7c73fffffffffffffff8f8e7e13125ff18fcffc0f3100000000000000f003c7003e003cc3c31c00f807ffffff8e1f0f9ffffffe7c7c733ffefff7fffff0000000000001fe1f80ff87fc00000000000000
  | 2, 6 => 0xf00fc07e03fe03fe3ff9f84ff90001dec001f3fa001efb0007df7c03f01f80f800fc0ff07c03e01ffffff1c003c07fffffc6000e0fffffffffffffc03c00e007001fff8263ffe3001ffe608fff80000000000000000ff8f8e7e13125fffffffc3ffce8000000000000
  | 2, 7 => 0xfff8003fffc0001c60003b6f83fe03f0fff000000000000003fffffe00000000070718000001ffffff1b7f3fffffffff5fffff0073818000000001c1c60000007fffd9ffffcffffff9f7ffffffffff0c9fff0662cafc8a6bff125fe1ff8ff87ffe79878639f1f1c
  | 2, 8 => 0xfc8c720fa0198b3a3229b84c497fffffc7fe0ffe1fe1ff1ff83ffc03f01f80ff80c80cf06803fc1ffe07cfff80317ff8073ffe0120000007ffffffc00000007b3b6ffffffc01e0007ffffff003800fffc0f03680060ffff0c6a13021fe1860ff803307f86443ff1890
  | 2, 9 => 0xf00c407e007803f03e01f00c4006001838c1f0f9e41e10e7c7c73fffffe0870181ffffff840c0c21ee77be3bfcfef9878639f1f1c0000007003e0700000000783867fffffc6dfcffe0000000000003fff1f9fff1e62fff0007ffc001fff864fff833100380000f6000
  | 2, 10 => 0x7fc3fff0000001ff8ffe7ff8003ffff001fffe00ffffc003c00f1c00f81cf30f0c71e3e1800e703003f0ce80000000f070cf07fc18e1c1e0431c3c6303070f807e0ff01ff3bf81fe3f807fb7ffff01fffff80fff0007ffc001ff1ffcffc7ff17fc7ff3f09ff2
  | 2, 11 => 0xf00fc07e03fe000000000000000007e1c0000f060001e7000038c0000000000000fc7ff1fdeffda00070300070ce800038c00076d0f003c00000003fffffe00000007b81ec0ee00fa06e01b07d8074003ffe000ffff000ff00003fc1e01f80fc07fc07e00383e00760
  | 2, 12 => 0xf003c71c3e1f3cc3c31c00f807fbffeffeffffa0000000000003fffffffffffff0c80820c10104001ff80007ffe0007fe0001ffc007381801f867401c1c60000007ffe19000e0001fff91403d8003c03f01f800600fc0ff07c03101fffffffffffff803838c006061
  | 2, 13 => 0xfffffffffffffc0001c60003b6fff8003ffe0001ffffffffffffc0000000000000fff0007ffc000001fff00070ce8007ffc00076dffffff801f8677fffffe07b3b6fffffffffffffe00001f000007ffffffe36806620070718000001ffffff1c780007fffffc60e000
  | 2, 14 => 0xfff0007ffc0003ffc03ffff00f8000003801f001e01e00e007c03323ec8368e7e2ca8cfa6a13fe460e783e43fcce9a39b8caf676df0ffc38e3f9e7c33c3ce37f3f78039c0c00e030200e0e30018187fffffffff06620000000000001fffffffffffff80000000f070c
  | 2, 15 => 0xff8c7e7fe3f9fbfe3e39ffcfcf0001c00001c301fffffffffffffc3ff0e38f07830cf0f3ffffffe00e703e03fccef83fb8f8f7f6df00fc07e03fe73f03fc1f78ff607b81e00000001e6fe1800000033230c9f68fe62fa8f8a7a13f25ffe078ffffc3e79878639f1f1c
  | 3, 0 => 0xfffc7ffffc79fc0000000000007e7e193fde0cc5fdf914fffe24bffffffff0fffc000000000000000000000000007fffc7ffff89ffcfff3ffbffffc0000000000007ffe1f3ffffcfc00000000000003c00f1c70f87cff8f8e7ff3f3dfffffffffffff800000060e0e3
  | 3, 1 => 0xf0f0000e3c000033c00030700001b9c6f82ff33a62e6eb23d9db4000001fffffff00000073e3e381fe07f000000079ff87c00000000000071dfe7f4000001cfbfbe807801c01e0007ffffffffffffffc3ff03600660ff0ffc6a031201f007c03c00317ffffffffffff
  | 3, 2 => 0xfff0000da00003ffc001a840007ff801fffe0007ffe007fff800ffff1fffff1e7fffff8fffff13e1ee060e3b803079be0439f7810fffc3e7ffff9fbfffe39ffffcf07801e0001c039e61e1803c1c30003ece000e7ff000cfb8003fffffff87fff83c1fff879fffe0e3
  | 3, 3 => 0x3073c1821c0607ffffffffffff8000003f0fff3a000000fbdffb40000000000000ff0ffc7fe3ff9f91864ff403317f46453f0989200003f800001fc00003e00000f8000003821f03800000023c1c303c00f000000000000000000001fffffffff83317fffffffff892
  | 3, 4 => 0xf00fc07e03fe03f03c01f00f807ffffffffffffffff914fffe24bfffffffff1fe3fffffffe1f1e7fffff8ffffffe0000000000000fffffffffffffc0fc03e0ff00f87f81fc0fe00fe00000000000033230c83680662ff8f8e7e13125ff1ffcffc7fff7fc7ff3ff9ffe
  | 3, 5 => 0xf003803c000c03c00e00700187801e38e1f0f9841810c7c7c73fffffffffffff03800e0210025e01f80fc07fc07ffffffffffff00000000000003f03fc1f00ff0783e003f0e0c01f8f900fbde203fffffe3880602ffffff8c10105e01f80fc07fc07e07fffe01fff
  | 3, 6 => 0xffffff80001e0ffffffe000071fffffffffffffe0001e7000038c003f0e0000783fffffffffffff991f671b473ffe5467df509ffffffffffffffffc01c1c60003b000000000000001e6fefbe7dfdf43fc00007f000003f00003fc001fe0078ff87c3e0000000000000
  | 3, 7 => 0xfffffffffffe0000000000000007f81fc0fe00fe07e00007f8003fffffe0000000ffffff8c1c1c61e0078e380c307987863901810000380000386700001c00783b6787fe1ff1fff07f9ffe7f83ff8fc03f0038007800c00f00c001c01e0078e387c3e7987863ffffff
  | 3, 8 => 0xfffffffffffffff00001f000000000000000000019e1e7183838c01c0000070000fff0007ffc001e01f80fc07fc07e07f80000760f0f0000e3c000033c00037f0007fc7ff3ff1fffc0000000000003fff0f80000000ffff8e00000019f187c1bc033165c6473509892
  | 3, 9 => 0xf00fc07e03fe03c03dc1c00fb07fffe03fffff01f81fe0f807f83fff0c836f0662fffc8a6bff125ffe000fff8f317ff8003fff892ff8c7e7fe0798bfffffffffffffff9defffff3fa00000000000000000000000000fffff07ffffc1e01f80fc07fc07e07f83e00000
  | 3, 10 => 0xfffffffffffffc11c1c610303087b9dec000000000e0e30000003fc00f1ff0f87cff0f0c7fe3e39e0ff8318003007e3ff8f401880f00fc07003e603f03fc1c00fb067fe193efe0cc5f7f914f7fe24bfffffe0780062ffffff821002400000000000000007ffc001fff
  | 3, 11 => 0x7fffe1f0000001ffff8e0039c0c00fc33a00000000000000000000000000ffff0c7fffe381fe77f03ff0ff81f83fc1fe77f007001801c007401c00607b006ffffffffffffffffffffd42624800000038f0783ffffffffffffe1f007c03c003101c0070108012
  | 3, 12 => 0xffffff801f86740000000000007839c0ff0fc33bf8e0e3fbd9db4000000000e0000000000000e01ffe700ffff0c07ff8383ffe760f08fc27e23fe0bf23fc9f04ff107801e38e1f0f9e01e00e3c7c303c00f1c70f87cf30f0c01e0e181f007ce3c7c3f79c78739f9f1e
  | 3, 13 => 0xfffffffffc0003fffffe0000007ffe193ffe0cc5951914d42624bfffffff800000fffffffc00000000000ffc0f310000003f09892fffffffffc00000000000000007e47f93fd1ffc4000000000000000000038f07830000000c1c1c79918641b403317ffffffffffff
  | 3, 14 => 0xf07fc07e1ffe03f1ffc1f7bff07ffffff8e1f0f9ffffff000000001ce00007e18000707001ecec1e01f80fc07fc07e07f80000000ffffff80000003ffffffffffffffffe0ffffff3bffffe3fffffb7ffffffffffffffff071fffcedbfffffffffffffe57e7df5fffff
  | 3, 15 => 0xffffff80038603fffffe0003b07fffffffffffffe6fefbe7dfdf401ce06007e19d00700001ec001ffe703ffff0ce800000000000000000000000000000001ffffffffffffffe1fff9ffffffffc7ff03000c1c60f860f20f087203e21f9ffe7ff7ffffff7ffdfffffff
  | 4, 0 => 0xfffffffe03fe000000000000007ffffffffffffe00e00003d80033ff0fe37f067fcbfc8febff13fffffffffffffffffffff9f1f1cfffffffffffffffffffff00ff000001e0001f0f8001e180007c733ffefff7ffffffbfffffbffffe0000000007fff8000000001fff
  | 4, 1 => 0x3700d805c007405c01607b0068007e00001ff00001fe00007f8001ce06000e01c00707181e0e19e01f80fc07fc06406403401880c00f800c039e032033c1a00ff07fffffffffc33bfffffffff9db4000000000000035737595ecedbffffff00380007fffffc0f6000
  | 4, 2 => 0xfffffffe1ffe77fffffff7bff6fffffff8eff3fbffffffe7dfdf7ffffffffffffffc7ff1fdeffda00070000070c00000000000000f00fc000038603f03fc00003b07fffffc00fc33bffffff0000003fffffff80ff80ffffff800000199ff671b7f3ff8000000000000
  | 4, 3 => 0xfffffff003e003ffffffc00f8000000000fe00fe00000007f807fffcef7ffff9fdffff7dffffefbfffffffffffffffffffc0f676dffffffffe0798bfffffff84c4907b81e38eff0f9e6fe18e7dfc73c00e01f80e180fc00707c00ec1ffffffffffffff9800039f0000
  | 4, 4 => 0xfff0007fff8073ffc001fff3867ffffe3ffffff9fffff8ffffff3ffce07fffe19dfff0007ffc000001fff0007fff8000000000000fffffff1c00003ffffffcf80007fffffffffff01fffffffffff83fffffe07f007fffffff83fc03ff91fe4ff47ff16546453509892
  | 4, 5 => 0xffffffffffffffc03c01c00f807ffffffffffffffe1ff8ffc7ff3ffffffffffffffffffffffc00000e000003f00e00380000f670cf00fc07e03fe03c03c01c00f807ffffffffffffffffe18ffffc70cc0131c9018003503041400001e01f80e007c007e07f83801f00
  | 4, 6 => 0x73818003860001c1c60003b007b9c0f8efc33be6e0e3e7d9db733fece36fe7ffca8c8a6a13125fe1f80ff87fc07f87f83ff1fe0ff7ffdffdffff7fdfff7ffbffeffffffc001c039ffffff03c1c33003001f00fe00f80f807803f01e01f80fc000007e07f83e00000
  | 4, 7 => 0xfff381ffff867401c1c607b3b6ffffffffffffffffffe0fffff8001ce06007000000707181ec001ffffffffffc3e7ffffffffff1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 572 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 572 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 572 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 572 then wireAt i else 0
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
  | 5 => 1
  | 6 => 91
  | 7 => 523
  | 8 => 417
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa3e1eae9
  | 6, 0 => 0xb515d777b2bfe0e2b1f900a8b0d1cfc7a94b3a55a56c9844a2b3650b9f3ffc059cad0eb59ba31a1f9b4cd79399f97d0b9594b1fa94058aa493b7997890265b438e69e1f68d76ebb58a3e6daa8651b4f2801a76447efe28f17eaa79ce7d9f57c9784c4c4976386289729fbbd4702908596cfcd79568b40c9567e18dc6674d87d86168b165612f858660f05cdb60d21a845fd22fae582a96734aa6407f49c79969461f38a844cc0cbf41e3ce1341c463983ce114f33a86b2df330bcd80307309c32c09d3572ac707502885b4dc28351231267cc84222a1785d1db701da1c2f604a19d7d279195643000c12a2140968a1000750ceff02941f4d017599b5004f7e07
  | 6, 1 => 0xffc37a6dfcf95f62fc567250fb1b24fcf94cd436f6b22716f6677dddf1735119f0144a0ceff607b5e83f5fc1e74e83a4e677bb2ee392bed3e36f5443dea385bcd5ddbf54d1fe8ff3d19620b7d0e850c9d0cdacf8bf778c79be57dd98bc55bb8bb8e66c9eb86bc760b7cdad9d
  | 7, 0 => 0x2240ad0f215c1ba8211c5a1e2003596b1f9d386a1ebb6f221e0394241cf51ab41cbc460c1c463f541bf5e10419f6988819b0e46b19a3723617aac0af17858bd81720c06616fa6d0e16d9da46169b1275167a1b6a15f0300115615c6913e77ce4137d159a134569fd12d31a67124b3c5712373fbc120d0f3e11d1d2a611b81b06118dea8810c2f50510c14a931097216f10538fae1019c3b40ff546020e657e930db707c50a9871590a6cb8d80a54219e09d207ff0977b66d09380fd408730c6c075ed48a0754c317072f7f9a06be60580630f1ee060a6a3f05e3e99d05dfd8d605d345b505adbcb604d91a410493ac470409a9b20375c24c030047100284d823
  | 7, 1 => 0x440b69fa43de31664128b8584103030f40f0ab73406ff8b6406ea0784062af313e06d4c33e02b9c43dc675113dab0aa53d9b02fb3d60f7483c1464d73b76a8443adea3863aa7b3f83981c7e7395d73d23820ffcc38095fd835e31d6e349c32e333f602c433e8466d33a2557d3362da7f32a90edd30e893b330be6335304c1ebc2fdca1542fa98a592f817f762f29cf832e9f88dd2e7bff952e615bc42df7d7e62d0125432ae907422a9d14172a5c92ff2a55399d2a4c4b222a2fc90329e3487528a985ec28a63d6f289455042866c5e228560be226fac46d26bde4b626041914244f18fe23981680234bcf81231151c222ee679722a1785d22853e7422776461
  | 7, 2 => 0x6a5d6d8d69c6793a69a650e0694455b468d835336810395f67a27639677801c766fc4fcc64e7d4c564b7501c644ccdc163e0daa3639ff5ea6333ab2061c4ca096145a5536075211c5ff78f175f8fb3395e7a70745c09abb45bc1c96e5b447cf45acaf7bb5aa7cd8a5aa2a18759ea211c59b50b9858aed3c8582d2a5957a2c9bc571c0e9656bebb4c5490727553fb2ca95205269551e7ab6751dcdb1f51b27c0b4f794c924f0792e54f06ffe54e8732a74da7f8d84cedd1544cafc42b4c50723b4c30b8a94b74e1084a172c4a49b16d44499828dc496f69e748a7e7ea485aadf0483e998a4816ac164673658a4626bdb046087b5945d30e8d454df6fc44e23270
  | 7, 3 => 0x85c5752985325e86848f9194847892e484554d61842f236c83b5fb2483b3d10982fc66b88278ac338246d52881f1649781ae02be81ab1ba08159c9f08149338980d97af480b06233805f57a7803527297f7740317f0541c27ebd748f7eaa79ce7d895e067c0430ef7bce4ab17b4e07a07b09d40b7a0cf46879c30f1678bc5d157878a239780f5ad7780dc6ad77fcaf7477347abd769300ed75fe789e75b65fd3756defe773a361e873691db5731197eb7201586d71b3b5b47118fdbe70c409cc709007b370570559705096566fa0a9fd6e295eb96e1597c36e1219f96def1a866d5bcc216cf2899a6b7f01cc6b7def1f6b34f9f16af397156a61d7f46a5e80fa
  | 7, 4 => 0xa3b2e774a3615ec1a30438a1a20951b7a1bba7cca19495eaa13bc272a11191f4a0d8e4b1a0380265a02b5c09a0197d10a000a7f39f777cdf9f5812649e57715f9e3eed729dede79d9d75028f9d44cbb39ca4ddc49a9f79e19a9628919a74c3bf9a552cae9a1ae87b99bc5e8a9999954098c4220c98b737d6988b170a981a61ab97f641b7973b541a97332a14971f5f5595fee26793b799789334d6a19148ac6d9113a2ba90faa97290a8663e909f7c4c9044f7018ff1716e8e758db28d52bdc68d44168d8d2739828d1b13c98d025f3b8bc91b058b2e630f8a1f9058899d8223890870db88abae2b885ab61c881b80c887d8ba97877f3099867edc2c861963a8
  | 7, 5 => 0xc0df66a4c067bbb5c03d8b37c000232dbfed32dfbf9f4a40bf96f89dbf6579babf602095bf2e94b3be840ba7bd816734bd65de7abd280bd1bcb3d9d4bae5d9d9baabbde5ba9b00b4ba7119f9ba4e0582b8b7f651b7df36a2b7ae08a2b7a1f54db777c4cfb75a3104b6f5ea46b678c9cab5c738d6b5be453fb404888cb3aefa91b398956eb2fb50d6b2de4f3db288bb04b2754e97b1a7239cb17be717b105acbcb07466e9af8218c1af476e04ac72258eac013418abf300d8aafa63baaa7ec95eaa5a5c52a9791b16a920f00ca8d2b317a89d5860a80d0559a7a3524ca7a34756a6c33ed8a6b70739a6b5c5a1a610798ba5b70c88a4d55030a4d21593a43b28cc
  | 7, 6 => 0xde2370f6ddae2510dda7b50cdc91d7bddc595cb3dc2a033fdbef145fdb330695dae8fa02dad0c3ddd969bdaed92f797bd800194bd72631afd6da01e5d633f60ad5c5a368d51ca4d3d3cc1155d39c51fed354e00dd30e7a80d286161cd271b2e9d1ee115ed0a7e05ad02833bace860bb7ce143b7dcddbf9b7cdbcb725cd8b460ccd679067cd3d5fe9cb83e059ca265cfdca2017aec952a32ec926dd4dc91bed65c88fb962c87414b8c861f688c80e4eb0c79ace1bc7663b93c6cb47d6c671ebdfc577fa23c5753c92c55a2346c5321e52c4e136a4c4cb2b35c4ba4fedc410931bc362495dc2dfe1a9c2bb2232c2931cfdc2735837c18a3427c1609695c10e3cb7
  | 7, 7 => 0xfc29e059fb06ad9efaf0487bfaa106b5faa06856f9f4c989f936c8ebf930d5e1f78d2bd7f66ec204f6434feef582bbddf4eaee5df494a606f48dc47df431bfd3f3730772f319198cf2fdfe74f2801299f21d0764f1993970f19545e5f1927c23f14b4844f0c94cbfee8ec002ee5d5774ee587d50edba0a0fec214fa1ebcdba36eb0a9a81ea86bbdde9ca0d1ce991ac6fe90ad821e8ec48f7e8adb58be85b1d81e7f9e7d9e7d21c76e78defcbe73833f0e6a74c72e5a89a31e575d4bfe5714e56e4cb9d88e485ba91e3d9d697e34fb9cce2b1e16ee2a5312be2147b08e1693461e1022bdfe0ad09c4e03824dde02ea024e01c9ac7df7e4a35deea97d0de7753ce
  | 7, 8 => 0xfeb72d36feb1e411fe45f0f3fde11fabfd9c6aa0fd567865fd0d7f4dfcd3aad1fc966f7bfc792c06fc5978d2
  | 8, 0 => 0x29c14690299e18fb29652ddf28c93b4a27b71d742603f20d2406283b2337f35b227957f7209f6777204ed0fe1f54e0291f1de2f31d80e1ab1cf928861c4f9d401b097c1b1aea0a4d19d9378519cec221191da0511804c8c51795e897176c4d7916fa6d0e168f19c1165c071915fa28451526407d13d5d67113741cbf12afea6012a47fcd12859ef011f56dd810fb98ac0fb337cb0f4fc88e0f3fa5900e0815b50dd52f760dcb36fc0c0d30c80bfe0a830b22bf1c0b0609310ab35a530a944c7d0a7c280e0a39349c09b19a3509362f25090539cd0833f081068a02260674480d05a2ea150542e9eb04d926380449746d039fa6b501dbcf08011ae94c0028e6e6
  | 8, 1 => 0x5091ad404f47666b4dfdabbe4d654bd94d582e4a4d1f0d0a4b7de2204aa803464a0285d248c49ed047eda46b479eb2bf475dbbe84732c7a14719203d46710d2045189047447cadc94328eb014273a13c426ce24241bedf3841a5e61041579f7d41270551404bf1993ff68f7c3f3c68383f2081f13e5b36bf3dd5d1c13d4653de3cecc7523c5a87423c32dd5e3b7a38d33b26574a3adea3863a91b274394fb8b438e13390378e462f36c21e2336b8da2f36650291362acaa03517af4534fe295634f24128343d60ba33e8466d32b0539f31e4c1ee30f8a76830be63352efa42272e4d59812dc2dfc42d85324f2d0125432c54b4db2b6edaf12a709c152a2fc903
  | 8, 2 => 0x73f5bfea716e180b712eded371246430709f29e06ffb47d66fdeeb236ee24f846ecbe70b6e9f6f316dc9ac696d7021b16be59fe46ba28d866b6945db6990f2506905f1de68cac957687be4eb676d939b6633c4bb650d018564fe0ced6417eb23640b0b2163e0daa362e4a82462275b13619f9a7f619d587e61437d3a611f4c955d6ec2905d5d45e55cd9d4965ccd19515c83f2055c7df38a5c4adc025b74ce775b642e405a2a1e475a079d6d58d9d417587892815843cc14580d2cd35709eed657071c3856cab36255eec6f455e4d37255ca6f1f5522ea0954faa4b65443a88853af9a6d53a138d5536d36bc53166aa95288adbf5259d3f651e8ca485146eedb
  | 8, 3 => 0x9af4a6149a74c3bf99e605dd9953801d983b62c4971576b39615928f95a5e40295555ecb93ed392e92e93b1e92e0a5cc92bfea1792b76c1d924c0e4490bdf752909a114e909790b68ef665cc8e6174548dbb17a38d7050208cf5db518ca08ee28c3337a98bfe1f158b313f378a80765f8a08766887d44ae6878bfb7785e9baae848e73398335bccb81cb3c7180f8674380df7e4d805cdfa1803527297fd0a08c7f4e6f717ed6088b7eb1fcf27d7af2fe7c5139427bf5a68f7be7163e7ba151157b9742f07b9511f57b71e4607b34b1e67a7d51517a73dcc578bbf1df789c2ad678328dd47761408c76f5200b76e81b3a769239d87635e81975799391744b2fc6
  | 8, 4 => 0xc577fa23c56e85b2c4fea445c397ce49c2f82f95c25b793ec24a4dcbc15abd81c0b1d38bbf932072be9151c1be3fcc75be137c31bca76cc7bc493651bbec2fc5b8d96746b8c5c946b6c6f64cb54ee1f2b5416367b43e4dd5b3a73663b398956eb36f1e86b2f317fab288bb04b24b7788b1835a13b0e8a55db0ba412eaec60e88adb40031acd12ef0aa913bfaaa8f5ebaaa83b7faaa179779a9dcb0daa9769521a9167427a8d2b317a87d0737a7b45779a7a3524ca7451c10a6132c8fa4219285a3bc95ada3ba6c7ca31aba40a1f93924a17540dba0580e3a9fa8003b9ea809f79e2ebeaa9e024f449d99e6009d7dd3be9d74f3089c5257c39c2db8489b7d3285
  | 8, 5 => 0xecc251f9ec49cb77e9ca0d1ce9b0e5b2e95cc9d1e7919837e7484ecae682d354e5af2f94e4f1973be2699555e1c2d238e1693461dfdc66f4dedce255dec9a6b6de6d29c0de2301cdddcd7784dd8e0151dcae7700db22e5a3da3858d9d9ce1a0cd9859841d8a178c2d89d82d7d85ec19bd7f1c289d70629ebd64c5e49d62fefc9d5a17579d56e1b5dd4c82989d3019eb3d2e7ae7fd2cc32a8d170931fd12c9509d0a58c92cf476480cf2bfc21cee4c0d7cea2770acdfdc547cd087d4bcbf8a2e1cb56f0a8cb4cce92cb4cccc0cad798a1ca247a61c95f5877c88e04d1c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6d80480c66be3ffc647bb61c609afff
  | 8, 6 => 0xff4ee851fef3f0d1fe45f0f3fdcbb131fdae81a5fbb07c3ffb10db2cfaf0487bfaea3f8cfad91c3efa8ae9a3fa15893bf98822def8213c27f7e6f7f4f59dd27af589f083f50052a3f4ea3e47f3f7ad9df3b5d1abf3481209f1b3c92ff1585dc2f14b4844f11ca230f0cb414af0ca0198f023cf4befced22eee40ed3bed4cb68ced407379
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faaa1797797b9511f5475dbbe83f2081f1343d60ba19d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x41494200
  | 6, 0 => 0x1a820348414802004a10006894200011284000e2508012842900000d41012a20840400350404244a100008942004a12a40054410808a882101250122002a20840505250800a88210125494200a42004001a250802900710015104202a400c40094414800324a10015104202a400440000350404008288052015200
  | 6, 1 => 0x4a10a40012250800a88210125085200000a820505250800006a080a50c12000d12840105250800006a080951042022a2084040e250800144a10001894200a402a40054410808a882101000d4101801284009440080000000000089420009290400940388012842900151042020d12840104150808204a10015104202
  | 6, 2 => 0x1041508080000001151042022a2084040035040400a6080951042022a20840500250800344a100250482000712840054410808006a080818942004a200400940388012803100151042020112840012250801280110006948200002082045441080a082a10104894200
  | 7, 0 => 0xa82040052040000000010000e10200024200002504000060081000000000000000400028400000000080000001c020a400000000000009081000000010002c20000000000000508100000000001282000000840800000008000610200180204000000080082880000941004a92840000250400008288000000001
  | 7, 1 => 0x20a200000000040000000800941000000000400000004004a080000161020000c204000404000009080000000010012820000018408000000000012102000000000000000000000010000000200208204004144000009080000000020000420000000008000b081200942000001c20400048400000000080054102
  | 7, 2 => 0x4a10a4000035040400000008010410200128200000084000009080000021020000000400000004000708000000001001802040004840800000000000e1000001c20400028400000000080000002000a8204940088000003080000061000000000200000004004a080000000010000c20400250400004a0800000e102
  | 7, 3 => 0x20820400300408000908100006100000a820400000004004a080000161000000000400000000000308100000000000a82049403880000030810000210200024204002504012803100000121000000420400300408002a0810000000100128200000000080005080001001000020020000048408000000000000000
  | 7, 4 => 0x180204002504000000000801041020000000200018408000508100000002000000040000000400820810000a10200200200000000080007081000c01020000000000000000008208100094100000000040025040000000010000000100000002000000000005080251002000d12840000000000004a0800000e100
  | 7, 5 => 0x2000000080000000000941002a20840400000004000b081000000020020820400008408000000000016102000000040000000800000010000e102000a8204000000000060081000c01020000000200018408000b0810000e1020000000000058400006008100104102000042000041040800000008000e102
  | 7, 6 => 0x400008400002a0810000000100128200001504080008080000000000012820000250400004a0800000000100000002544108080001081000000010000000200000004004a0800000e10200004200004144000000000000021000020a200000584000000000800000010029020000008408002a08100148100
  | 7, 7 => 0x4000484000007080000121000001c2000025040000000010000a1020000000000000008004a0800000000200000000000000040005081151042024a20a400000184000082081000000000001420000150408000508000000000001282000000000800000010000a1020012820000300408008208100000000
  | 7, 8 => 0x91284000040040000000009510420200000002002504000000000801481000002c20400028400002a08100104102001802040002840800070800005410200000002005204000080080000000022a2084040000840800600810010410200000002000000000082880000941000000420400028408000000100104102
  | 7, 9 => 0x208204000184080000000800000010000000000028408000108100002100000000040015040800000000005410200000000000484000001080000941000001420400028408008008000016102000a8204000084080000000000000000002c200000584000005080000121020000000200300408000000100104102
  | 7, 10 => 0x400250400000108000000002000000000040040000010810000a102001282000000000800600810000e10200000004001504080001080000000010018020400300408008008000000000000a8204000000040000000000000010000000000018408002a081000000000002c20400000004004a08000016100
  | 7, 11 => 0x1c204003004080080080000000010012820000000000000000000054102000000020000000400800800000610000004200001504080000000800000020029020000000008a8821010000e102000000020000000800010810000a1020001c20000058408002a081000000010000000400038400000b08100012102
  | 7, 12 => 0x2c20400058400000b08000100100002902000002840000000010000000100000002000000080001080000061020012820000000008000b08100104102000000000004040000000000000000000208204000000040060081000000020000000200250400002a081000000000012820094028800000708000000002
  | 7, 13 => 0x400400400000b081001001000000c204003504040007081000021000000c2000000000800050800000a100000a82040005840000600810000610200208204002504000007080000000010020a2000025040000010810000000100024204003004080003081000000010001420400250400008208100000001
  | 7, 14 => 0x20820400038408004a0800001610000024200000284080003080000000020000000000410408008008000000001000042040025040000000008014c1010000c20400038400000b0810000a100000000000000000400070810000000200128200002504000000000000121020002c204000000040009080000c0102
  | 7, 15 => 0x1c2040004840800000010000000000024204003004080082880000c01020020820400018408002a081000941000000000400048408000b080000000020000000000018408a88210100000001001802040003840000000010000a10000000000000084080000000800000000001c20000018400002a08100000001
  | 7, 16 => 0x250400000b081000000022a20840400000004004a0800000a1020000000000250400000b08000012100
  | 8, 0 => 0x20a20000000004000000100000000000a82040030040800000010000000000000004000000080000001000121020020020000048400000000000000002000000020000840800000000000000000000000000000080005081000c010200128200000000000000001000000020000000000000004000908100002100
  | 8, 1 => 0x2420000000004006008100000001000000040005840000050800000000200000002000284080000001001001000000000000000000000000100016102000a820400000000000000000000001000000020041040800000010010510000000000000384000000000000000000000000400000000000b08100006100
  | 8, 2 => 0x400000008002a081000000010000000200000000004a0800000000000004204000000080000000000021020002c204000000040001080000000010000000000000008000000100000000000000020000000000000000000000200004204000000080000001000000020002c20000000004000000000000000
  | 8, 3 => 0x2082040002840800000010000000000000004000284080007080000000020000000400000000004a0800000610000000000000000080003081000000020000000400000008000000100002100000000020000000400000010000000100000004000000080000000000000010000000400150408000000000000002
  | 8, 4 => 0x40000000000000000000e10000128200000000080000000001041020000c2040000000000828800000e100000000040003840800600810000210000000004000000040000000800c0102000000040000000800030800010010000000002000000040000000800000000000c20400000000000000080000001
  | 8, 5 => 0x4000084080000000800121000000000400000000000000000000001000000000005840000000000000e1000000000200000004000508000006100000000000000000400000000000000200000000000584080000000800000020000000400000008000b081000000000020020000000000000b0800000e102
  | 8, 6 => 0x420000058400002a0810000e102000000000000000000000000001210200000000000000040000001000000020000420400000000000000000000001000000000000000000000008000e102000000040000000400000000001610200000004000000000009081000541020000000400400400000308100000002
  | 8, 7 => 0x1c200000000000009081000000000000000000018400000000100000002000000040000000800000010000000200000004000284080000000000000020018020400000008008288000000000000000040000000000000008000000000000000000000040000000000000010012820000028408000000100000002
  | 8, 8 => 0x142000025040000000008000000000000000000000080007081000000020000000200000000000b0810000e1020000000000000000000908000006102000000020040040000000008000610200180204000284000000000000000020000000000000000000b0810000000000000000004144000000001000c0102
  | 8, 9 => 0x80000001000000000000000000000004000508000000001000000020000000800000000009410000000004000000000000000000000010000000400008400000000000000001000000020000000000000000000000200024200000000080000001000000010000000000414400000b08000000000
  | 8, 10 => 0x4000484080000000000000000000000200000008000000080000002000000020041040800070800000000000000004000000000000001000000020000000200000008000308000000002000000020000000800090810001210000000004000284000000000000000010000000000410408000000000000002
  | 8, 11 => 0xa820400000000004a080000000010020820400018408000108100000002000000000005840000070810000000000000004000000000082081000000010020a200000000000000001000000020000c2040002840800000010000000100000004000000040000000000000020020020000000000000000000000002
  | 8, 12 => 0x1282000000000800000010000a102000000040000000800000010000000100000004000000080000001000000020000000000000000002a081000121000000000400000004000108000000002000000040000000000000000000000000000004000000040000001000021020001420000000004000708100000002
  | 8, 13 => 0x2
  | 9, 0 => 0x2000000040000000000000010000000000000004000000080000000000000000000000400000008000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 133 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 133 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 410 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 410 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1359 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1344 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1359 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split z7_1136 (range_split z7_1152 z7_1168)))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 891 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 880 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 891 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (7098018681939097354914828383275153271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95956__k11_aux

theorem PEqualNP.Outside.V_meta_95956__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098018681939097354914828383275153271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098018681939097354914828383275153271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95956__k11_aux.upper, PEqualNP.Outside.V_meta_95956__k11_aux.lower⟩
