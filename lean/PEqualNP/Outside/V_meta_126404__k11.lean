import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126404__k11_aux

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

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55aa55aaffaaffaa55aa55aaffaaffaa55aa55aaffaaffaa55aa55aaffaaffaa
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xffffaaaa0000aaaaffffaaaa0000aaaaffffaaaa0000aaaaffffaaaa0000aaaa
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffffcccc0000ccccffffcccc0000ccccffffcccc0000ccccffffcccc0000cccc
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f00000f0f0fffff0f00000f0f0fffff0f00000f0f0fffff0f00000f0f0
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff000000ff00ffffff000000ff00ffffff000000ff00ffffff000000ff00
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x55fa55fafffafffa55fa55fafffafffa55fa55fafffafffa55fa55fafffafffa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffffeeee0000eeeeffffeeee0000eeeeffffeeee0000eeeeffffeeee0000eeee
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55ff55aa0000ffaa55ff55aa0000ffaa55ff55aa0000ffaa55ff55aa0000ffaa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffffafa0000fafafffffafa0000fafafffffafa0000fafafffffafa0000fafa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff00000fff0fffffff00000fff0fffffff00000fff0fffffff00000fff0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55ff55fa0000fffa55ff55fa0000fffa55ff55fa0000fffa55ff55fa0000fffa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33ff33fc0000fffc33ff33fc0000fffc33ff33fc0000fffc33ff33fc0000fffc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x11ff11fe0000fffe11ff11fe0000fffe11ff11fe0000fffe11ff11fe0000fffe
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (41, 9), (32, 33), (32, 40), (41, 33), (41, 40)]
def r1sG : List Nat := [0, 0, 41, 32, 32, 41, 41]
def r2sG : List Nat := [1, 8, 9, 33, 40, 33, 40]
def mpG : Nat := 0x7f
def pool6G : List Nat := [45256758329601]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9ed4246980d00bcb4435cab70f3f1529
  | 4, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0f030000000000c0000000f0000000300c00000000020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x429c40e066883
  | 4, 0, 0 => 0x1103
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc3793264
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f8535a82d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 5 := S_41.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(0, 1), (17, 1), (16, 48), (17, 49), (32, 33), (32, 48)]
def r1sG : List Nat := [0, 17, 16, 17, 32, 32]
def r2sG : List Nat := [1, 1, 48, 49, 33, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [18764997394689]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300000000c0000000c0002000200020002
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb1b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 4 := S_49.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49

def isoMv_52 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49

def isoMv_56 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49

theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 0, 4)] (by decide +kernel) (by decide +kernel) low_41

theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 0, 1)] (by decide +kernel) (by decide +kernel) low_50

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (17, 1), (24, 8), (25, 9), (41, 9), (16, 48), (17, 49), (24, 56), (32, 33), (32, 40), (32, 48), (41, 33), (41, 40), (57, 49), (57, 56)]
def r1sG : List Nat := [0, 0, 17, 24, 25, 41, 16, 17, 24, 32, 32, 32, 41, 41, 57, 57]
def r2sG : List Nat := [1, 8, 1, 8, 9, 9, 48, 49, 56, 33, 40, 48, 33, 40, 49, 56]
def mpG : Nat := 0xffff
def pool6G : List Nat := [62917932286209]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 2
  | 4 => 27
  | 5 => 62
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd975908a2ec7028c
  | 4, 0 => 0xcbd0d352cb3bc753c034f378a7f89431a7a917609fc2153c951e274d6ee98a7762b7dd1d5e5c1e4151ef252d500842654d7975d047eaac9d41656b064161b8f73a91fb4128090183280731982561859624b780b023b03fd21fc943801b8bb54f0867204c045780d801fd319a
  | 5, 0 => 0xfda35008faf8d490f51da3e7f1f128aaed15e3d2c6c134d6c5edba36c319f472bdee9c71bd5436e0bc812eccb0ec79fcb04f8172abf3c296a779a7979c9c2a5a978d478d94ac7a34861926d884cd895a7ccc7b357b0002d47a9e726779d7059177b214ea758bbaa274b6275e748257416f1f533f6ee98a7760f54a395a830f6e57cbd92c51ef252d4f2d943b4ebb767a4c0dfc714b2642b7486fccdc47dac0dd3b80903b38818283375b82033662dcf1359af85a2e9a222b2d06ce12271e8309244810ea1f95b6f61e7224811b871d391a0f5a331960ee32128a9dd01266b5ce12235c1c120bb1360b8640c60adf0943029b51ac0012a677
  | 6, 0 => 0xfda35008bc812ecca81ab3c3861926d86d2d5b4b5ffe5a235fbb00714c0dfc714b3af45d3aad88272a9cc6690b8640c6
  | 7, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c02020202000000000000c0c00000c0f0003000003000380808080808080b03030300000000c0c00000c0c000201020102010201
  | 0, 1 => 0x8000800080008000100010001000100000000c0c080b030202030300004040404040404040300030003000300000000c0c0c0f03030302020202
  | 0, 2 => 0xc0c0c000c0c000303030000000000c0c0c080c0c0c0b030303000001010000000040404040000030303030380808080c080c0800000300000303
  | 0, 3 => 0xc0c0c0c0c0c00030003000303030300000000c000c0303020200000000c0c0c080000000302030203020302c0c08000000000303030203030000
  | 0, 4 => 0xc0c00000c0c0c0e02020203030303c0c0c000c0c0c0303030303000300c000c00000000030302020303020200c000c0000000303030302000200
  | 0, 5 => 0xc000d00010001000100c0c0c0c0c0c0c030203020300030000004040000040400000000000303c0c08000c0c080302030200000000
  | 0, 6 => 0x303030303020302
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x440cc20403
  | 4, 0, 0 => 0x6411c340981c345d61c3409504f408b28545011c3404719340470d243070c9404744940870d040813ce40470cd408c0ca404b28942071854
  | 4, 0, 1 => 0x7010ca47dc1c3405e0dd420118a47011cb409a3c546c11c340472c9405a3c941cb14940812ca4
  | 5, 0, 0 => 0x9c11c325411e60c950a50472d5f0470c950816a30d640810ca50870ca15420478cb500804719220470c950470cf25420470e150816870d600811c357c204329423011c35
  | 5, 0, 1 => 0x20204719411e30c950811c3a9400812ca40870cf15428811cf50811c325627011c350a5043295f0a51c350870c525640470c950a90470d407011c340025c70d020681c35
  | 5, 0, 2 => 0x810ca85425411c350878c315411c32c959020470d427011c350816872d420470ce50a70470d480810ca50810cb29640870c550811e60d4206c1c350811c3ad400472c94
  | 5, 0, 3 => 0x11c325026870c55c020470d420470ef50070c525020472ee50a50630d411c325d505a1c325420472c950020472d2d0811c3500205a3d000872c54
  | 6, 0, 0 => 0x11c325000811cb40811e30d640811c357c20470d428811c350811c33d420470c950020470d000870c540811c3294205a1c35
  | 7, 0, 0 => 0x811c34
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf138f0203e23f0e7f0b4fe20c1dcfe73
  | 0, 1 => 0xf0300e4301dcf1fc0f4b0ec701dffeb4
  | 0, 2 => 0xf1fcf020f1fcfe23014b0fdff1bc0e03
  | 0, 3 => 0xfffcf1ff0118f020f020f1bcf020f1fc
  | 0, 4 => 0xc1dff1fff1fcff38f020f1fc0e00fe30
  | 0, 5 => 0xc70108fffcf1380e030003f1fcf020
  | 0, 6 => 0xffbc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa53a5280363fa50552b5ffc0c9c00870
  | 0, 1 => 0x3008400035dbc0ad4a5ac5003ffff5
  | 0, 2 => 0xedc0edc0ffffffca000a123f52bf123f
  | 0, 3 => 0xffc0a53f003adbc0ffc0f7bfc9c0ffc0
  | 0, 4 => 0xc9ff52bfedfafffaa500dbf55ac0fff0
  | 0, 5 => 0x5a50afffaf7ba240a003fc9f0f780
  | 0, 6 => 0xffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 29
  | 5 => 57
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfda35008ed15e3d2eb20c4bfd8a686c2cb5075a7cb08eebbc77d95a3bff4133fbc812eccb04f8172abf3c296a931e4717a404f7778338fb571167e49607973fb51de405f4b3af45d3aad882737116e793662dcf1359af85a34fa622730d605d025d570bb14a1588c128a9dd00b48ec7b08c04146
  | 5, 0 => 0xe1d513cce14016f7d612712fd1013ae0ca7fa084c930177fc7c704b3c5cb340ac445a283c12b0e64a81ab3c3a0b2f29097416faa881205c184a9a0b182d2beee80c9b9af7c5993c77a2f605e75daf61a6d2d5b4b6b0f0360665355275ffe5a235fbb00715c9fef1552e4b0964f70eded4ebfb7024b3af45d49a9cb55481a87d64528f4284208c1b93de1cb1e3d88aa243aad8827390d3f2238dd114b384d8d8d3511aa23344bfe2230a9ef412f6cb8212a9cc669293a54582081fd481840b54f1637b010154854b113af89f712f70a7712ac3a6210b198c70cff040805eb7cd002f472a6
  | 6, 0 => 0xc7c704b33511aa232f6cb821
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841000a100021000000200000000010610080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6d908a254ccb46e8918688
  | 5, 0 => 0x6dc79b9e3a9379c68c45a8db
  | 5, 1 => 0x64916db52b49c79b51a
  | 6, 0 => 0xdb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 62 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 62 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 8 := by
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

theorem low_57 : Lower dom_57 roots_57 goal_57 8 := S_57.noCircuit

def isoMv_53 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

def isoMv_60 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (0, 8), (17, 1), (20, 4), (21, 5), (24, 8), (25, 9), (41, 9), (28, 12), (29, 13), (45, 13), (16, 48), (17, 49), (20, 52), (21, 53), (24, 56), (28, 60), (32, 33), (32, 36), (32, 40), (32, 48), (41, 33), (45, 37), (41, 40), (45, 44), (57, 49), (61, 53), (57, 56), (61, 60)]
def r1sG : List Nat := [0, 0, 0, 17, 20, 21, 24, 25, 41, 28, 29, 45, 16, 17, 20, 21, 24, 28, 32, 32, 32, 32, 41, 45, 41, 45, 57, 61, 57, 61]
def r2sG : List Nat := [1, 4, 8, 1, 4, 5, 8, 9, 9, 12, 13, 13, 48, 49, 52, 53, 56, 60, 33, 36, 40, 48, 33, 37, 40, 44, 49, 53, 56, 60]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 8
  | 4 => 96
  | 5 => 902
  | 6 => 1054
  | 7 => 222
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcb3a5fffc54f547dcbff406dc61434ec96959598cce7629840bf8d80f69f7d5
  | 4, 0 => 0x915a5a598f4a5c228e3db2fa8db71ba9888b03f287bb54ad8775becf850a3cfa84db02f08218963b8104dfc27f9977fa7e8bd23e71e318fb7138df2c6a8c030d6a2d52556387c65b5f97320d5c8823d75c3fe7d55c30de1a545ecb394a5dbd9548e94d284618aaef441ff8233fbc412f3a2ec59539ea8d82390d433b37e503d7368b6ab7362cb9ff2e9c67c62e3db70e2d36df632aea92c626f13df2266dff7326434b8824aacf6b225ee8261d88daf41d3401091cbfb5a41c542b311a5433cf19199142182a129b17709b5e14c3d31f13bb0f8213b32e6412ecb0db11cc5d650d25c8ae0d0418600cc9ecbe08bf7e8c06abce860481001803935af00349a698
  | 4, 1 => 0xf92e67d0f8f3bc25f54bf138f0ba7765efa750ccef7bd4bfef1d2407eb2d797ae95d0b52e7b97594e74c7501e3761a0bcc3a541fcabc333fc9695959c73e2d02c680202eb9426a2ab87ec6dfb53bd933b3ed4d0ca9f52712a90a96bfa64529b4a5e678fca4b0f506a47aa34ba452444ea41bf2939a50e25c93c21ab392ad5b5b
  | 5, 0 => 0xaaaed3f0a79fa840a75427f0a5461dd0a21be2c0a0ed9400a02992c09f5b12509caad4209c15048096bfc8a0959293a08e2478708ded5f4088396cf07f03c7a07a789120783c8ca06fd59b106b98eab06afc42f06a05232068d6e04067c3b0d067399550668474d06614ee7063b643006359c1e06045f0b056cd7cf05687d90052dce8c04e5127304cf1dd404c5b8cb04c186a1049c5546048c7d40046cdcf40458ee04043da48e0403c02803fc4d4b03c5120b037d02090366615302c6710102a122dd0294454c01dc25f601c0d8ed01b9a23c01b6bf6701983e5301907031017592b4015ed70f0158f2df0125348800c4e0a50084d3910055e00e000f94af
  | 5, 1 => 0x1673938815990cd2150bd06814b7e44714a57554147d435c147c5e31141d847713eb18b913bc27c013662f5c130fba0013077ea412d0b34412b664b312b62daa1266adaa1190269f115e582411435f521135ddcc1114efab10c8f01410af02d31092d87e105cc6de104b4d791036e39110368691103427c6101a6e041011acf51004f9360fe4229e0fe383630fcae1ad0f67f3f30f66fe310f4d3f640f36aa730f084d790eb9b5b90eb987c00e5b76dd0e5b05010e3a8a350e37af8f0e110efa0e0cd5f10e04a81a0e00d42f0dfcc6250deb6c250da13b630d9c82570d6667e60d252aae0c78a1430c030c170ba45b5f0b8c13510b104f960ae17de20adc1102
  | 5, 2 => 0x1f62675f1f5568bf1f521c641f3702e11e9d98a31e9981631e204fc81e0c7ee61dfb0b3b1dd649bc1dd05c8c1db21fb91d45a9ae1d3dadac1d2e1dc71d23e8de1d107ae81d079a451cf3e9341cebb9691ce912a51cdee35c1cc7cd4f1cad08361c93eb771c6976b81c60ca5f1c5ab1681c4c29231c3ce6111c3216ce1bfca3621bf0333d1bb766841bb0c0651ba95b241b6e876a1b45cd191b16b7001aff96fb1a70ca2b1a4e33f419ef2f9319bde1a219b9bc2719ad7d2b19559b6418a39c01187be3a91867a04218440943181e8be717f0cb0517e1335d17af728117943f3b176892c61766440116fbe55c16e3ea8a16b53c0d168ff297168b0b011680e897
  | 5, 3 => 0x2c222e072bfd8dba2bd571fb2bcac30b2b90933a2b6fbd1d2b379db42b1e36712b1675dc2ae0beb52ad101892ad05f0c2ab2e7702aa75c762a9f1cb22a8b082e2a792cb42a3b3ee02a2e50d22a2ce65e29dbd47f29b22374298f5ef5296752a2286f9828284aafa32825e0a4280e7ef427d2f8de27cf9499279999f42786c52a2772fafe26dce84726bc32af267a135e266eba6a2625de3d25dc19c525c72d85257d690d256c4d3b25418c33249a010c24564219241f8ac1241e6c7623e79ce3234618e52334d00a22d60a5e228241fa2218e21122033f4521ba315921ba276b210d759e20aec4e62076f962204f66212023fdab1fb8032c1fab05871fa92f81
  | 5, 4 => 0x38dc4ec738c4530b387625b038702237385df6a93801077f37d9b6be37b9d1b637afeaec378591e436f4b74536b8792b36b642d136ac7d433699d14e368d915d363b20963638993e35f4481835dec2c035b42861357731ae354fac1435421c73353ec92835357d95346d6f9433f7fae433bce94033bc6dab33a3d25133994a2c336c695533635e78334c3604330d980c330bafd931ee621f318420883177d9483160eb163151a5e831282de531083c7830b9da9e30a883b8308ffee93067159530643156305b29e62f6dcaa82f2e0a932f016f5f2ec522172ea310882e7d29672e1bff7e2dba82f92d5400d82d0248d32cf96eac2cf2a6b52ccdef692c5c3e72
  | 5, 5 => 0x470425d046bbe4cb4684c57046281b36450285764490e2ee44653e0d43bacc0342f7d24942e538ec42c8b26d422b309f420846b241d2b9a741b23ccc41a995fa40debca940ce7a2f40954037408c49cd403aee8b400625b63fec3e573f51f3e33f425e833f1cc04f3f04d66f3ee3adcb3edc57323e8b92f43e8a50d93e5a67b13e5425f93e279c363e00fd1c3ddff1603dc8eb7e3da24c643d7cb2043d39be023d2c84f73cbc57433cb7f7eb3caa0d693c8d718a3c7ab5423c3bcaeb3c0c7b7c3bf3e06a3baea5363ba2e1373b952fb23b55600c3b3a7dcf3b1b6cf43b0d512b3aec227a3aaea0733a8604573a754fa83a4bb25439cc0e3b39ad1eab38e56ee9
  | 5, 6 => 0x54fb1b5354fa535754af662354a80f4953bda56d53645704535e9e53529d5fc65243e44e5221d82d5214aa445209bde751ea88d651b1025e51ad22195181f039515251a650f896a750df79e850df610750969dc95047e23c50249bf94e91187c4e8509884e3267c44d8456884d75aa804d66be474d5bd7454d34a18b4d2957974cd5f0d34cba79eb4c95492d4c603a3c4c3b759d4bc8cc484b8d7e314b7ade4d4b50e54a4b3453a24b21a6634a67178b4a5212a749f361ef499ac7ed497ef7eb4924881b491533c7490bfad248f5e0c248e94d2848c5d76348b6830f48b5d7f94875117a483e17be48216a7f47d403ec47bd314447a1df8c476d5a1e475e808c
  | 5, 7 => 0x6813d26467c8753c67ba71c8671831c86532f0126509fa666436149563c06e9a63327ffb6331c01562e4dc3e62862b86626ea9136263f572625eea55623a7cee620544ba61fd122061c03a82618859d66157b33a6138a56a612dd4b06129a91e60c936d55fbf53895f14cbff5ebaf1f25e8778e75e8639f95e24b09f5d81d5df5d4a4be75d3aaf2a5d3957115cffe9965c92b1e25c582b305c21f5455c1f6c7a5bb31bb35b6a283a5b4a008d5b2c14df5acd64275a238acd59d1a19b592a806f59186aa658a1d08a5879563257be589357bbd8ba575d28025752aca65751d066573a07175735686057321c9357061799569261435648e46055464d3d55255c33
  | 5, 8 => 0x752a4b1a75128bbf74bb263774a211017476412673b1a28572f13e6172d44b07727a99bd72733b4a72719061725aa98c724349947239b0f871e498dc71b44a9f715599e77131881370ddf09370d2d75b70bc63ce70672213704b5602700062596fe046df6fa1b1a16fa0ee7d6f9054176f20ac466f130cff6ee8a8316ecf926b6ea20e1b6ea1a0816e7581f26e33e9876e3382dc6d4d27a16d283c486ceee2ca6cad50946c9ce0b56c9032126c7aabcc6c3343226c2525a76bd4926a6b975de36b6180936af95ec16ad8151c6a5884876a450b466a026bc669fe25b56994320b69646282695b19036927953668f4574a68c8e47e6894b1796850ee04684d4628
  | 5, 9 => 0x84759804844ac31083a32ae483137b9982f7892a82b4cae18298d872826b1ea8823f42de81efa93981eca21a81e0922681a5e3228154060a8132d908812c92378126f460810211c780e3033780b29c48804b8c69804511967ff496c67fb5aa017fa321ce7f4d9f427eeff1cd7e9b04097e0587f17d3cf53b7c9cfcc87c85922f7c833ee17c4f00417c4466857bca62177badf3697b37013d7b12ce9f7aaf9e677a8e76097a661b0979c6d88e79c4c44c79a55d8e79a4945f7945e3a779397cc778d7b4a378a464ce786df51077f9614177adbe9f776e244977668221772ee27676f850fd76d2561b76a3987d7591179b7589368a7582c547754fef0375346945
  | 5, 10 => 0x970880b196bf898996beb02c96a9fb419674441a965483bc96159362960d14b795d30e4e94e9a773949072b6946b1ee09455c835944b84b693e13a7793c0c07b92ee8f079280fd81924f24e9922c366791dfd2e7915a5a59915814099124089e9118a1319116b8a490fe22b290131d7c8ff7955e8f545f6e8f4acd7b8ed99e4a8e0627ff8dfc16208df2788b8dc8e1668dc892708d8c13898c817ec18bb2e0418bae414b8b964ed28b5bcdbd8b22e17c8afcc1d58abd1cce8a982dc08a1237cb89fe2c45895406db88a4239f8881207f8879b12c881b4e8987e010e68750bc1b86e8ee378659efde8642c1d8860fdb7285e6121f859f69fe84f192af84ca130b
  | 5, 11 => 0xae6f42eeadd11d09adc34d36ad32cb95ad151ac7acd41addaa773330a9e2c114a8579354a84d6d1fa80436caa7af1907a7a92db6a7941144a6ea692ca67dfb6ca676e49da4aeaeb6a4205ca2a3493ab5a335cc4fa2f0e5e5a13a0b23a118655da0db5a6ba0bc20bfa0abb911a0872dbba000b04b9f84e4779f44ed329f2c14ae9f1495ce9ed01fff9ebbea449dcf420e9da70c919d7fa5c29d20f50a9ce0081a9c4750869be5942e9b9b385c9b437b539b2f31ea9b06edc09af9582a9a50ecf099dc30e8999b3dba99886884993c8d02990e5af49900941898e52c0498d4682698c6b02098ba027c98482d5c9811219f97e97ca497cc32b19791131f975b94f7
  | 5, 12 => 0xcd746be1cd3b4d8acd16dafeca3f9091c9f84280c9d17745c9bfa0a4c8f0af60c7f3eec0c73e94afc702849ac6b94dbfc6a3d3e2c677161cc62c13cdc4c5fd14c47ffa71c2de45c6c20036f7c1cc8445c1adfb6bc1167097c03f563abf758dc2bf16dd0abeee8bb2bdfc6effbdf41eb9bd29a893bd09c058bcb250f8bc8ffd9abafa510fba489460b9e4b2ddb9dab9e0b9648b53b9426a2ab8fa228ab8c22226b8a63bd6b79164f4b79149b8b696f669b5e8cfdab51be9acb4f31ce8b4d110c7b3b40ab4b34fcdbdb3194982b3103f21b1f6fbf1b1712379b125dcbbb0787784afe40d0cafd7f20faf90c460af3213a8af20fd3baf084d02aeefa0b0aed4e523
  | 5, 13 => 0xf93c4df4f7fdab4ef79efa96f69c78faf613820af4a97941f3af5009f344fd4bf23b1c21f18d9e4bf125262defce4b90eeacf062ed6b6649ebc525deeab0e3f5ea946dffea2da9f6e9da5376e97ba2bee671de20e63509bbe5a7ff4be57ba87ce57b04d5e5712d08e5130d8fe4ae2140e4a710a1e282bbe4e10a9242e030cfc0dfda977cdeea3c2bde57b1e8dd97b041dc283960dc253a12db92d150db18d5b4daba24fcda96500ada765c03da3dbfb4da18be3dd9bfbf8bd97cb05cd9610ed3d946aff7d66fabf9d5c4cd63d419a917d392855cd25fe059d1ce2845d1bc72e2d107eecdd0605b05d04e22e9cfe8f93dcfc00391cf77926acf18e1b2ce7ae290
  | 5, 14 => 0xfffba197ff7b6ce3ff1cbc2bfdcdc7c7fda8254ffa6639be
  | 6, 0 => 0x87d782607fd437207e4c917079e92ba073490940713faa406e00d0c06a2801306a1b0d006a0ae94067e45d2066e03e106550912064a00410643cf5b063e65740607b0b905933f29057ab12e0522537c0515ad5c050f8ed604e366e104c3a2c404503709043da48e043cc70f041496a103fc830603fa344103e3978603880e42036a2b7103693831036223b3035967000311f2b302cca79b02c6710102b9f6a902a122dd01d5f49601bffa5201bcffd201bb25e701b9a23c01b3e7d601a0b04b018aaa500186dbfb018441e90165ceae00ec6a2800de038400ac87d7009b257f00905378007aec16005b5bd0003c74c70030e67c002613bb000f94af0001d9d5
  | 6, 1 => 0x1126828111018ee310fee08010e8f32d10e6cc7210e4428b10c8f0141071ec05104e2ef010341efb0fbe106d0f8b17c00f7f30400f73d1ac0f70c5ed0f4d19f10f47d8700f1313880f126e600f0b55500eefe14a0eea1ddc0ee927b80ed4e4720ed3801a0ed26e860eca94130ec247640eb831e20eaca4980e9a356e0e8941590e86359a0e4b342b0e3b84b60e2f04ca0e2d19890deeeb1f0dce68d10db6daf10dafa51b0d50f4630d45e3bb0ceeae850cae073a0ca45fbd0c87acd80c794cc50c6c11b00b4d55750b02fc800a599e0f0a105bd409f5b12509ca87c409bee77809b090d7098045f80962e8c9094a8c4d090b75d708d4572508b32f4d08b2383a
  | 6, 2 => 0x1908f2861905a3c518fa42c118c30c7f18afa434188a4ac318646a99183fb3bf183c1d96181e8be7181a09cd17e8d4c017ceed3517bb591517ab75b7178a240817346d81172f797a170c809616ec555116d0c8c216cb3fd3168835501643edb01610b7f515ef8e4915dbf44f15daff1b15cc54e915b4aa2d156da4311556df3a152c8f43151694ff14fa77d214f2a75514e144fd14bc695b14829445147c5e31147a7c80145db8a31455329c1423099f13878129135345c51341c7bb132db72a1328d071131e458e12ec658512cf439012b473af12857f18124326d71232fd6a1211f9e711ec1f3611c9e35c1179c0a11171a79d115e58241147a3e51145219e
  | 6, 3 => 0x24f45aa124393d132413134823ebde2323c08f3623bf89b023748709234336a122927868228213ca2257c21f224725392244cecc222299e321eb1e1521d771f32197575a214e683c214d9a3f213db2cd20ce2c4420a16037206309ec2056e73a2021a2ef2020f11d2016c003200ac41b1fefcf3b1fc3c20f1fa668601f691af11f37129c1f271df01f11461c1f0c50991efa85091e82f8591e26b5c91dfb0b3b1dd0451d1dbc760c1d633ff11d3ce80a1d107ae81ca87acc1ca167861c9f5b061c782fed1bab66d01b8c03ca1b7d1dae1b19cc521ad8428f1ad677731ab4fd6419de7292199726c7197754bc196ddea8195a01f6192c838e192a44121921bd37
  | 6, 4 => 0x2fac90092fa4b5962f7217c02f1fdc6f2edc00042eb1ac052e4aa2d52e2d17932dec950d2dd851c72dce903b2d8447b82d79a10f2d0434492cacd4432c3cc1332c222ee92c1dab4c2c05adb12c00dc7b2bebc3d62be0e5702bbfe14d2bacaf8a2b9f8d4d2b7e2d3c2af890b62af746f72ae8076b2ad101892aaa626f2a60e2bc2a5fe1a72a41d40d2a1e0f2929f5347329f3870f29dca44d29bd703d29bd424c2991d2842983ef24297065a7294d0ecb2908a1ea289d45bd286de9f327d73f4e27b6b67e27b453502763369c271af394270a88fa2703527026e4041b261f2f6525fa6de625bbc8ca25aff45625ac5da42594ed48255aeae3253e98fd2516a70b
  | 6, 5 => 0x3b0c897f3afb52a03ae705583aca53653ac7a4e93abe23af3aacdd583a943ea53a8e376e3a63ed503a053c9839de06de39c815ad38d2cfbb38b86b6538912ce0386973fe38662fdc3857d178382e90ec3725938936fb77fa36f308cd36c87cc5362dfe9e360bf27d3608787a35cded6e35be991a35b5602535863def353f972e3539d81c352fff2c34ed3eb934e779d234cf4cd834cacfd234a9f5973489776f346696973457488a343d686b342bf2e933dfb60633ad81e7337ede0f3379a68732f01cdd32bfb59e32a243d23291ae20326104e6322258cf31f1f00431b3831f314b69633133177030cc863230abe52830821498307a0564306431563028d617
  | 6, 6 => 0x47fdeb2447d57a3247ce016f47940318473552604722b7284700022046ccf02046a972c5465be7e8465831f2464ac20d45fd373045eda77545c839264590b00f45816c3d45572b394554f866453e2dd24503c5834465fc7544653e0d4454c1514452d66c445087a743bf601d43bc545e439799af4355f4de42f9249342f7263742d7160242d4fca742c13dea42b67b934296c29c4232702d422ef53a41dd90fb418fcf6340a9073940942ec73f935be03f40a2ee3f02ee013ef57bdd3e8a06443e63842b3e5a67b13e2b4c813e0a75e93dcf2f403d759f8a3d73b7573d5704483cb983e73cb8cbd03ca1eda63c60ae623b9c3f383b801f053b3a7dcf3b108b36
  | 6, 7 => 0x53a143f9524699ac524059415221d82d5209e70a518d82455161109651025fde50f6580250df79e850c8618750a5caf8503af4e850164eb84fef30ad4fd6fd164fd66a694f8e41914f3dbb5a4f0d5ac54f0cdd894f06b03b4f05282b4ed6b9b24eb8fc114e7808fa4e43d9ee4e31bf294de529364d99e4c54d75d2834d32abaf4d2b07ea4d1cd7494c76fa964c1a444a4beac60e4b9eac244b9e31014b845def4b64f28c4b3ffb6c4b23f84b4b06bf5c4b05fd154af487934aad072e4a97dab44a5261f24a3860cd4a34135b4a2b3b3249e1687149de66a54984c7cd4954f66248f39a7248c8d1cd48c248d24869cbeb4852439c48219e154809494f48087f24
  | 6, 8 => 0x5e18cdcb5ddaed665dcf7d955d90feb25d5391525d511bcd5cabebcc5ca9c7ac5c7cb1c25c4ce0575c1b230a5bfc824f5b4bd9885b3371f95b14910f5ad4c1415ac79b195a5a285c5a569ccd5a0ead0059f7ec155998481d598e4854592f979c591874585908f24d58ff407b58dca8755884b3de585e2c5458376c94582dd943581f1d515816dec357ef95d457cec5c5579ca909577cf5a65760398b573df85157275d22571e44ee5715faca5712ef0b56d8228356b74a1256b43e5356ac8f8b562b326055e2e5cb55ddadd455d0fa895559040f54fa535754d08b4754c287d354866192546d31605463d85b543226eb5427b0da5404796453e4a7f653a37cf2
  | 6, 9 => 0x6babfa8e6b90307d6b4ae8f26b1282506ac16a3b6a60589f6a0de4bf69901a9368efc35d68ef806568b2b73a67d2a57767ca75ac67c3cc0d679a5fa067651b556710d3116708108866fc635966f9d7c766ad7399668a8a7b664df9b26622ef6565f0d2a965acbcc665941c5d659221f165356ba56505da2364da01bf64cdebd66434f242641b058c63f8690063ee41f763adeb6e634f3ab6634cfdd062a69682623a7cee6223e03862092bc561eb5cf261cc3be861c52f80618a807c613f5b9260cb5c8a6091ceba60874bb8606cabd26014cc166014c13e5f5d82335f5bff9f5f41c7035f3174415eecaee75ee3164b5eb096645e5daff25e42261e5e2138bd
  | 6, 10 => 0x7b938ce87b664bb67b0e3e0a7b042c2b7af0fa4d7a6869d77a661b097a46bbb57a09b91f79e80afd79deb990798994cc79163cc578f0e8ef787cda1e78621d6e77bd7dca7789e4f177847768776682217746deb477068b8f76e82dfc76b5596b76ad7ef8769f549e7570b959754ab5b0752a4b1a751208a17503f77974e3a5d174a546c1746a734473fa216e73e3ab4e73dde6657341b66b72e305b372aac89a724c17e27210b7ce72026a7771803946712618427110b7c070f59bda70c7678a705728297010131170091dfc6fbce0ec6fb162596fa0ee7d6f5b7c7e6efdb0d66ee8a8316dc4f0fa6db4c6a16d537d9a6d281fbe6ce8631d6cbdc00c6bce3212
  | 6, 11 => 0x8b8efbde8b4b0ab58adb12158ac905b08a7c6c018a793f208a290b158a27b9b18a1a8e688983291888e1e14c88993fae884b3057883657e5881a311c87d7a72d87cc12aa876d61f287551a4f869158c68644a30d8608491c84f192af844e718b841524d4838b5b0a836a0b79834ede7a832e7123831da96d83053ddc82cfc06b82644e278260face8248af1d82415543822b18978196e9f48190c1c481836f0a817678f681766a7b81444dbf80e59d0780b188898087040e80145ab97ff13e087f4dda897ebebec37ebc55d67e881a727e84db917dea6c1c7db40f0d7d5945df7d3c52857c8fd8bb7c41f4567c3cf0c37c3128037c2af2387c1c521d7bbda165
  | 6, 12 => 0x9b8282949b5dd5899b2ea25f9a844e269a38400e9a2434da99e3de1e99dc30e899d856a79918bd15986693fd982aa9fb97e54dd197cde5b7979f1391968acc5c9688a3a7967f13299620627195d2248b957373d3955fa95f955c2c569555832a94e09430947b58ff946faef3944a693c9447e521943c2bee94366f9f941ccdd793f1466993e3e8f593dda44c93dd7b3693bb9d069360afdc92e927fd92bc348b925d83d391b5da2c91a0655e9195b2e4917cc58691581409906afa549034dbe990205bcd8fd990988fc538aa8f6c0d158f39de4b8e1f3f328dfb956e8de370768dd983d28dbd48968d9b9a908d7ea37a8c9720158c9413278c93257b8b964ed2
  | 6, 13 => 0xadf067ebad302a03acd0409cac401ebaac32f402ac1ef315ac179c01abc3a638ab6fe623ab58fe01ab5134f3ab2d0baeaa4ce502aa4841b2a966352aa923f1c2a886c921a8223017a7adeb3da7526591a750aa6ba6fe28bda6f1f9b3a6b74a89a6a95258a6a865e3a69f7805a68ed805a65899d1a630274da612a4b4a5ccba36a5b3f3fca56e097ea4e5e5c5a4c92715a430b761a41d0eeba405fddca3f9b541a3dcf672a388c44fa23eb0b4a1e4d3dca18204a2a07f8743a071669ba034621aa01229499fe9bcfe9f9036f89f44ed329eded6209e54e4dd9e4941f59e2f579f9df48a4b9dcf420e9d22a0919cbaf0f89c7b27499c3a29b39c172f039b9b643f
  | 6, 14 => 0xc4b44772c317c9a4c30e4354c30de679c2cce36ec26e32b6c1e32095c1e2531bc183a263c0f33c6abf5b2466bf548206bf3808afbea7cfa0be4f9053be491ee8be457991bdf0df9bbdc36daebda5b93abd687110bd2ad0debd09c058bc60b320bc20f7bdbb9b2011bb82f89bbb770395ba986848ba78d280ba284365b9e4b2ddb9201b10b91813d9b8fa228ab8940c8ab85ec83fb68bcedbb54188b0b3abe9edb36186d4b32c4c0fb2f28ea7b2b5749db276f681b1de4772b1bc5d7db0e964d4b0ae9157b09cdb87aff981daaff87e65afc32a09afb7f27eaf8a5aa5af73113eaf1ec7faaf0fa927aeffd1fbaee179eeaeb61176ae9f0fdfae5892aeadfd1476
  | 6, 15 => 0xe570f64be5124593e4a710a1e4a5c732e3e339b9e3182699e29a94cce26b7784e241961ae231117de1f0ff94e1e2e562e00b26bfde1c98fbdca0a585dc84e243dc41f4cddb6443fedb4caba2daf91602dac86283da8db37fda765c03da2f02c7d8f93450d8e62c89d8c3b38bd7ae49cdd6f953e0d683b8c9d66fabf9d58d9f71d54b6b2ad440d18ed3259304d2c6e24cd2b01556d2794313d21a5b9ed1bc72e2d0c052c8d0afca3ccf6bba51cf3b244eceb37405ce7fc725cd3548ebccb48c12cb4d2461c9f81d40c8f9de8dc85c2637c8507f30c7e1dae6c7c23b07c7b5f8c0c771c7d6c7044f5fc6a7f0c5c66924dec618c586c612bf9cc604b4f5c4b65fd8
  | 6, 16 => 0xfffcab18fc106384fbf9cff3fbc6d3dafabcf2b0fa0096f8f9a6fcbcf6b9aaabf473e4edf441d76af3bc7482f34c419cf335c643f332ba84f2ed90e4f2d60438f2af8085f25c2a05f1ff73b9f1fd794df1a0c301f145ba99f07289cded4772e4ed04c123ec24d236ea06ef1be98c68d1e8804a03e71a0f5b
  | 7, 0 => 0x384811773627e8cb34d6177a343d686b33f9da02337a67453352d81833054d3b316e12802fa6a07b2f563d172c9b71eb2c3cc13329aa03b12962e93a28384c9b280368ab27f405f927a4b7f3270d52a325c08170256e45e72561d0b8251a2e001f99c42b1f691af11f4d06a41d3015511c9766421c3278921a81b71a1a404ce91a0469c918d4033b17ff5d021794ea1716efb456165524d614c1a58d145db8a3120450360f58b4be0ef334200e1515b80e08a3cd0dc70b680d9783eb0b8b0e640900182605cb228a0599a84b04dd395404c36f2004923a1303d8decd03b5e5e9036b99820367beeb0275ba3c018aaa500182928b0165ceae005bada70030e67c
  | 7, 1 => 0x69393e0e6933084368c5b77067f910586711cf2a66f02108648c8d7363f04407621a1eac61ad5ccc5feb1bbe5fe3e2c85f542ded5dcf7d955cb9786459e07bb958b4109957c980465636ac86559928b054a275ab546d3160529a37fc524699ac523d81b05105c3a050e66cfc505750c14ecd458b4d75d2834d74c1dd4d4c88cf4c65983e4c06e7864beb2c564afc364548cb8ba947dcd74c470002204637ada745325ae344460e5c4441741444265af944099ede43e2c35c43bf601d43bc545e42e5c3df428713274202696241cac517413a3cf6412fc6e54096061c401671513f11fd153e0a75e93de862883d0c9a153c618c953b801f053aed3f413a331df5
  | 7, 2 => 0xbfcef857b8651bf4b67a6c83b61bbbcbb3ce3ca8b1ba6d0faf7648c1ae8bb86eae1a988cac5c9811ab5134f3aaf8f5a6aa11d663a87f19a0a78aa80fa7305970a70f0fe9a67660daa664eb58a5b49906a3868a3d9ff788ff9fbd8aa89f7059159d0094709956c53d98459a62967ced4493fa0fbe93a78e109360afdc93383d5892bc0a079282389a92761f899204ffa791af0a4290f5561d8fd6f0de8d9537d68b84ec7a8852739a862dcc4c856ec4e7841563778328787c827b89de81357f02812c2c8f80e591417f6599de7c198fe07bbaadb3789e64dd77e328207722a47376fc678f75a9f64d74f495aa74dfbd38747577fd72b1ae6f6fd7d6766dedb312
  | 7, 3 => 0xfffcab18fad67edcf4a6a8c5ed04c123eaadceb4e708ad03e702f0b4e6a9fc4bdff5a6efdf058f58dea8d90cdcc2a81dda4f88efd8d4ca31d79d5069d2bea29ed21d3d83d21a5b9eceeafb6dcd133ccaccb48c12cc4b2813cafecd51c9f928a4c9696d97c94a0ad8c7d0788ec771c7d6c73718d2c7097340
  | 8, 0 => 0xd3b21256c57e2f84b9bca21db479dde1a323d1d68cff9f0a788d0285782e51cd6921a5eb433ec291390efd9130ead9672f8f29321944d73e14accdfe1269e6c3
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc00000003333333388048804880488051331132113311328804880400040007333333300000000cccc0000cccc0002200220122002201
  | 0, 1 => 0x8844884488448847232010132320101cc00cc00cc00cc0222222222222222200004040ccccc8ca2002200000000000004000400040005132113211321132
  | 0, 2 => 0x880088008800880320132013201320144cc44cc00000003311331133113311888c888c888c888f33233323332333288008800cc00cc03333303033333030
  | 0, 3 => 0xc0c0c0c0c0c0c0c1111111111111111cccc0000ccc80003232333232323332cc00cc0000cc00cf2323232323232320000ccc80000cccb333333233330000
  | 0, 4 => 0xcc44cc40cc44cc43333333000000000ccc0ccc0ccc0ccc3300003333000033ccccccc8cccccccb33322220000000088cc88c888cc88cb333000000003333
  | 0, 5 => 0xccccc8c8ccccc8ca22222220000000000000000cccc000000000010000000144cc44cc44cc44cc033003333003300c8c8c8c804040407333333333330000
  | 0, 6 => 0xcccccc8800000003333330000000000444444404444444333333300000003088884444888844473320000333200000088008c0088008d122112211221122
  | 0, 7 => 0x8888888844444447330333030303030c0c0ccc8c0c0cccb333330033333300cc00000ccc00000e200220033333333cccccc0c0000000f333333300001111
  | 0, 8 => 0x88cc88cc88cc88cc032003200320032cc04cc04cc04cc07322332233223322ccccccccccc8cccb332333200000000cc00ccc8cc00cccb333333200000000
  | 0, 9 => 0x44cc448844cc448b333000133330001cccc8800000000033333332333233328800884488008847333222233330000cccc000000000000033003300330033
  | 0, 10 => 0xccccccc0ccccc0c3333330033330000cc00cc0000000000000111100001111ccccc8c80000000222222220022002288888888cccccccc000000300000003
  | 0, 11 => 0x88888888cc88cc8b333323233333030000000000000cccf33333303333333000cc00c000cc00c3300330033333300cccccccc8888888b333333333003300
  | 0, 12 => 0xccc00000ccc3333332233333322ccc0c8c0c0c0c0c33332222333322220c0c04040c0c0407333323230303030cc00cc00cc0ccc0f232303032323030
  | 0, 13 => 0xccccc8c0ccccc0c3333220033330000cc00cc00cccccccc000000033003300880088008888888b333333033303330cccc0404cccc0407030303033323332
  | 0, 14 => 0x888888008888880010101010101010100004444cccccccf33300033333000300cc0000cccc0003033303030333030000044cccccccccc000000033333330
  | 0, 15 => 0xcccc000088880003330333033323332ccccc8c8cccc0003300330033223322000000008888888b311330033113300888888cc888888cf333330033003300
  | 1, 0 => 0xcc00cc008800880330033003332333288888888cc88888b030303032323232c0c0c0c0ccc0ccc22220000222200008888888888880003333333333332222
  | 1, 1 => 0xcccc888b331333033313330ccccc8c8c8c8c8c8000030300000303cc00cccc0000cccc000000000330033c8c8c0c0ccccc0c1111111100110011
  | 1, 2 => 0x4444444488888888000323200003232000000cccccccccf300330033000000cc0ccc0ccc00cc02233222222332222cc00880000000003030333030303330
  | 1, 3 => 0x88888888cccccc8b333332233003300ccccc0c0ccccccc0000003300000033ccccc8000000000000001010303030300000000cccccc00000323000003230
  | 1, 4 => 0xc00000c0c0330033000000000000000ccccccccc00000110000001100000404cccccccc000333000003030000044440000cccc000010100000303
  | 1, 5 => 0xcc000000cccc0003232000032320000c8c0c8c0c8c0c8c0022003300220033cc000000cc000002233223300000000c8c8c8c8c8c8c0c0001000100030003
  | 1, 6 => 0x8c8c88888c8c888b131303030303030ccccccc0cccc0000000222200002222000044cc0000cccf333313033333130c0c0c8c8c0c0c8c8003000300030003
  | 1, 7 => 0xcccc88888888888b333303032323030c4c4c0c0c4c4c0c3333333300003333cccccccc880088033333030303030308880888088808883232323230303030
  | 1, 8 => 0x40404040407311331133003300000000cc0000cccc203020302030203ccc0ccc0cccccccc00000003330333044444444cccc4447030303033333030
  | 1, 9 => 0xcc04cc00cc04cc03330323033303230cc44cc00cc00cc00000001133333333ccccc8c0ccccc8c3333323000000000000c000c0c0c0c0f333303233333032
  | 1, 10 => 0xcccc4440cccc4443333000033333333ccccccccccc0ccc30303030333333308888cccc0000cccc000010100003333ccccc0c0ccc0c0c3333333300000003
  | 1, 11 => 0x4444404044444043333000033000000444044404440444111111113333333300000000444444473333333323232320000040400000407333333333333330
  | 1, 12 => 0x4040407330000033300000cccccccc44444445111111100000000cccccccccc88cc8b230323030303030ccccccc0c0c0c0c3333333300000033
  | 1, 13 => 0x4444444440404043333332233223322c0c8c0c8c0c8c0cb30032003300320000000000cc88cc8b30033001100110000cc008800cc008b232323200000000
  | 1, 14 => 0x88cc000088cc000000101010001010144444444cc44cc440330033002200220000cc880000cc89100110011001100c0c0c0c0ccccc8cb332333232323232
  | 1, 15 => 0x8888888888cc88cf33333323333323288cc80c088cc80c3333003333330000cccc0000cccccc032323232333233320c0c0c0c000c000c000010300000103
  | 2, 0 => 0xccc0ccc000000003333332233330000c4c0c4c0c4c0c4c3131313031313130c0c0ccc0c0c0c0c0033003333333333c800c800c800c803300220033002200
  | 2, 1 => 0x8800880088008b333333233303330ccc0c0c0ccc0ccc3333323233333230cccc880088008803333333333333300ccc0ccc0ccccccc3333220033332200
  | 2, 2 => 0xcccccccc0000888b030303032323030ccccc8c0c8c0c8c323032303232323200cc00cc00cc00022222222333322228888888888888083333333233333330
  | 2, 3 => 0xcc00cc00cccccc8b333303011111010c0c0c8c0c0c0c8c3333333233333030cc00cc00cc00ccce233223322222222ccccc8c0c0c0c0c2200000033333333
  | 2, 4 => 0xcccc0000cccc0c0f232323032323230cccccccc00cc00cd111111100001111ccc8c8c8ccc8c8cb300332233003322cccccccc000044ce322232223222322
  | 2, 5 => 0x40c040c040c040c011001100110011ccc0ccc0c8c0c8c0000001100003333cccccc888888888a222220000000000ccccccccccc00000000000032323232
  | 2, 6 => 0xccccccc8c0c0c0c0033003200330032c0ccc0c8c0ccc0cb332303033323030c8c0c0c0c8c0c0c303030303230323000000000cccccc8b333333300000011
  | 2, 7 => 0xccc4c0c0ccc4c0c3333333333333030ccccc0c0c0ccc0c3333323233303230000400040c0c0c0f3003300000011008888888888008802222222322222223
  | 2, 8 => 0xcccc00000000000000033332200ccccccc8c8c8c8cb3331111333311114444000044440003232323233333232000000cc00cc00cf332333230303030
  | 2, 9 => 0xcc000000cc000333030303330303088880000cccccccf322000033220000cccccccc0088008b333333322220000888800008888888b311000033110000
  | 2, 10 => 0xccccccccc8c80003332333222222222cccc8888cccccccf333000033330033cccccc88cccccc03333333333002200cc88cc00cc88cc00000330000003300
  | 2, 11 => 0x4444cccf333333300330000ccccc0ccccccc0cf3223322000000000000000000000c0c000000022002200cccc000000cc0000000330000000000
  | 2, 12 => 0x4444444444440001111110011111100ccc8ccc8ccc0ccc3333111133330000cccccc00cccc8800011001100000000c8c8c8c8c8c0c8c3333003333330033
  | 2, 13 => 0x400040004000403333303033333333cccc4400cccc44033333333333332320000000044cc44cf322332233333333ccc88888ccc8888a222333322222222
  | 2, 14 => 0x8800000088000000000333300003300cccccccccc00000000000000011001100000000cc000000003000300000000cc88cc8888888888101010100000000
  | 2, 15 => 0xcc00000003322332233003300cccccccc88808883333313133333131cccccccccccccc8b333333333222222cccc0088cccc008b333003300000000
  | 3, 0 => 0xcccccc88cccc8888033000000000000cc00cc44cc00cc44000220000002200cccccccccccc88033332222330022000404000004040000000113300001133
  | 3, 1 => 0x3322222233222222ccc8ccc0ccc8ccc333332003333320000000000000000cc000000000030003c8c8c8c8cccccccf333333332303230
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10200e60104018c04050398040a063010040a60200810c040101980802003
  | 4, 0, 0 => 0x1004240540083442064100343e1e40107424174010702e0740086c340c4010042e1940106024174010042c0c401004241540100428134008482206401040020f4010341c0c400834180b40100414094
  | 4, 0, 1 => 0x10481407400848140640107c600740087c60064178345c2d4010042e2c4010044a0540108c022b40105c0e19408004182a40905c0e06400834520c4140084e1e4118980217401094480c41188802174
  | 4, 0, 2 => 0x87c1e0641c8041a0c41c0343e334118dc021740d87c180741b0903e0c401004283541a0041a0c40086c3e0c4100941a0c4010bc1a3340108c64174010043c31401090340c40100424084010040a174
  | 4, 0, 3 => 0x108c02174011042e0741190002174080041a3f40f83054074008f8360c41300424174110042417400848740641207c18064010041a054010f42e074010f0760c401004243a401004560940107c1e074
  | 4, 0, 4 => 0x250343e3f4010044e1e40108c020a40107c6648400924240a40087c7e48400834343f40111c8c0740091c8c0640108c2e0740104856074118042e0640084856064010048a13401004880542180484174
  | 4, 0, 5 => 0x10040a094200042417414008461741412424174010043e4f40105c120740085c120640113802174000080208326804241740113002174010043e4b40089c3c064010400230400008020531b80424174
  | 5, 0, 0 => 0x10401a0c2ea8a0045c0605d4040106878b6a28130941a0c5009683e0c032964204a068b9450101103418a582b958aa0c520004240d0628081a1f1995145e53008345ca02080041a52506868a2070328041a1b0f8314204d0083418a020083418505
  | 5, 0, 1 => 0x1110341703a808c80112829402440d05c0ca0206830c607531088020d0f28081a1f2f81d404011298418a25061200e06500834c01e0328041a1f2f819450260803418a02178041a2b501094180a03a808bc010687940225060280ca560687c18065
  | 5, 0, 2 => 0x10041a720f28041a1f061c54042f008482ea5c0083418705080309007032808de6e068314026d0f878d8a0112830d606535098020d0629986e010f85d404690083090a01069a018065010343c0733a808cc010d05d444013283418a0d0d05c0e065
  | 5, 0, 3 => 0x9f03e513da808027a0d0794040106868f2a02129b418075140401a1e0328085e010f1214045c2b15418a01129b41806501034347703a808f0010d05d4020d0d1dc0ca0106944ec065011d01a0c03a988020d061d54e801068300ca1f06120e6065
  | 5, 0, 4 => 0x10043447232835080c038194dc4d0687c18a010685cec0652f088020d0629284a0d060194026d418300ca4a0687c182d5320343e823aa80846010d05d4040d0d2040ea010686902065401fc1a1f172804fc0d0601945e7d2983418a220687c182d5
  | 5, 0, 5 => 0x8030900616a840940d06019402550f87914a0106a24180651b1b81a1f06280004120b81d080011283418a022e004281e50000424170320084a870601d4020d0fa200ca020685cec075008950e0c0328050c1a060194020d0fa140ca5c068300e065
  | 5, 0, 6 => 0x1794c020d0ba900200106831404010fa4890a2200895220c50107d04482a2835200c038194020d0f8311ea5e299281a0c5011881a0c03a9e002550f8794040d0d208a8a0200a381a1e5140091a0d062988020d060194020c242300ca02458343e1e5
  | 5, 0, 7 => 0x103418074c28401a0c03175404010687d2ea01068312c065401241a1f40a8bc4401061214020d0f8312aa36009103e175140081a1e462808b8014a0314040d0601ca0a0200895260c50083418500328d84a0d0601d49a012207c2ea0235004aa0c5
  | 5, 0, 8 => 0x178041a0c51a8084601068794040d0601d44a020687c18a15011281a0c5028f06c010d05d404010687d3ea0d0f97c0e06514008b80c2429701a0c030b553c012a87c18a024e8041a0c50100434174e2a6c020d0d031404010683134a013687c18995
  | 5, 0, 9 => 0x2b1543e0c4528a092440f85d4ac361f03418a4d00834340c5010041a0c0ca80004010f8c1004012283012a020083418a85010041a0c53a80830120683144401128343ca022e00418a65008941a0c52a808940d06231404010f85d48a37250343e0c5
  | 5, 0, 10 => 0x1b0041a1a0628bca60d570314440106ab418a2811034340c52c8343e2e50a808021f0f2b1404231e2ac18a020086954485268043e0c242958f0550f8314504906aa418a26008941a1e500834346b0328081a1c0601d42022008343ca100083418a55
  | 5, 0, 11 => 0x1034188c2ea8084a1703ad1404550601ccea020687c18b3513040020d0f28096401068794040d588b80ea0112834187551b0043e0c2428a0441f0612140456080343ca02178041a47501074240d062888020d062c14045c0085c3ca1006abc18065
  | 5, 0, 12 => 0x142e81a0c032800040109029046220083418a62320881a825010481ab903a8681848038194021206ae40ca561b094aa0c5012e0184803a805700c24019404572b03090a100083418755010041ab73b2808020d5b0794045c5a83418a260083418b05
  | 5, 0, 13 => 0x8357a0c032840020d289ed4040d1207c18a022e0f1280c55e1281a1f0628081a1e5801d4040d568780ea010687960065008355a1e0328a0b0102a831446260083418a0112834a27b50087d24480328343e0c03a3d4c80d0fa040ca285d8401a0c5
  | 5, 0, 14 => 0x924342e242808020d0f311402c30683184a010687d820654e8041a0c03280802c0061214042f008b890a0206a0c180752f14c020d0629986c010f85d404181283418a0d0601d2c0650687c18074aa8085e644112157e01128345ca595f0041a2e5
  | 5, 0, 15 => 0x2507c18480328041a0c64819404010905c12a02640041a0c5010041a1f1fa808020d0631d4940d0d0300ca02008958c0c50687c18a10328481a0c038194043c008682ea02468041a1e50086c3e0c4528041a1f4f8194043e068318aa59128345c075
  | 5, 1, 0 => 0x1b8041a1f0628043e522401944c011f03418a0206ac42e0751794c020c2428081a0c03865404016687c3ca010687c18cc514008ae0d062958922506831596ca0083418a22008f81a0c5009683e0c36280492122a8314b210068b80ea020683192075
  | 5, 1, 1 => 0x10041a0c162a00041006a054200d2a8305aa2824895280c5110044a55062808d4010605d404230095418a026580488175008941a0c3828d83e0c2401d41a1f062545aa2f250881a0c50107ca44803a8084a55063154046406a0960a360686818075
  | 5, 1, 2 => 0x834260c032964020d172314040d0d031a4a38178041a0c55f0041a0c03289802252a8314dc0d0f8300ca02688041a1e546888020d0628044a6d061b15a05c0083418a026703418075010059e0c3b2804881f088194200106830e0a016703418065
  | 5, 1, 3 => 0x9b5060c3628a0b836068314040d5c34c18a220087c3c485010f0020c23280802440f8554045e0683142a02320041a135320884a0d412888020d0d079404565d03418a28178341806529840020d0f28a0920d5c0314040d098300ea020084818a65
  | 5, 1, 4 => 0x1094aa1e03a8041a1f1f8b94020d0d030eaa01129543c0650132c020c242808cc010f85d404d7008343ca0206aa4180756b0343e1e16a8041aa90601946c4a0687c18a2801040881756a8096a0d0628041ad406265404011285c12a022f12818485
  | 5, 1, 5 => 0x2c22caa1f062808781a0b81d4040d0f3740eaba008343c0651e00434170328041a1e6e8194020d0fb71b6a4a06ae01806501004280c582b6804010905d4500206831b2a0160030900650087c18483aa8096a120683141a1f061cc0cad8130041a0c5
  | 5, 1, 6 => 0x1384020c2428400255062294504906830ecae05587c189c51b0343e0c2ea96020012a8794500206879bea3c6f1543e0c50115418b003a8080225060e94f0011295418a012a831600652e098020c2428044a55062294040c0b81ccea02178041a1e5
  | 5, 1, 7 => 0x251241a1a17280878010b9d94042300bb018a010687ca2eb500925d41f0f2808021f23ba540401128314ca370687c1807500835d00c73a808b8e6068795ca0d0fb900eae3010042417501035c40c03a95cac360683145002320942ea0106b8818065
  | 5, 1, 8 => 0x13c01a0c03a809d41f0601d4b21f171200ea02118041a17500004361f062005e00d06019402ea0f8300ca022b8041a1e5010041a1a77a8084632068314b20d0d0b80eae5008343e515013b4184803a9584a5506019404ee0087c2ea017683090065
  | 5, 1, 9 => 0x894281e032b40020d06141404b50803418a020083418f652b1243e0c242809620c2401d4020d0fbd40ca020089418f452b1241a1a0628985e01068314041f0b81de6a022b0bc1a0c5010503ef203a804281f790194040106bc418a02378041a0c5
  | 5, 1, 10 => 0x178041a1e032808020d0d2a949a010687c18afb0687c182d51400802120bab80020d0f8794047406830a0a023307c2e07500835f45f032998021f0b8194020d063e40ca020083418f85010044a147229103e1703819404250a0780ea023207dee485
  | 5, 1, 11 => 0x250881a1f0f28041ab80601944c01128302eae01e2ac3e0c51e0d9561f0f280878104a0314040c2401ccea02083f018485110044a0c0ba8a0440d0f83140225060e80ca5300834341e531088020c2428085e0d0f01d5940106ab418a013003090065
  | 5, 1, 12 => 0x250343e0c3aa8041a1f4901941a1f411500ca5c1e0d9560c50109418a603a8044a0c530194040106869fea02008343cd95013f8ac0d06280004010f83d17e0106ae05ca2200834342e501171560c4e280802fd061214c8220686904a020687d02545
  | 5, 1, 13 => 0x5a8941a0c032809161f061214042300c0418a0211806000c500835e20c03280802120b819402550d03114a2f11034180750108c02440ba9586c0d0f8795964d0083418a021285c3c075008942e1e0329641ab81701d470010687c3ca585d004aa0c5
  | 5, 1, 14 => 0x8360a0c03280418482d8194440106831b2a022207c1407568040020d062808020d82031450023103418a012207c1406501036060c03a9f4a610068315a0011283418a0200af43c485110044b0006296004010905d5b4012103418a580f83204075
  | 5, 1, 15 => 0x110041a1a0ba804e40c240194ae56068300ca2200894184850108cc8010ba88c6e010683149a0d0f8300ea0208005d41e5010041a1e04ac18920d0f8314040d0d3700ea0106869b8065248343e1e2ea8081b050601d404660087c14ae11b0041a0c5
  | 5, 2, 0 => 0x178041a0c47a808ac100612140401068306aa020687c3cc55010bc020d28a8044a55060b54046600ab42ead612834182d570004aa1f062840440106121404445685c0ea028400424175009115a170328044b073683141ab80601c0ca7d24834340c5
  | 5, 2, 1 => 0x687da60c0328080245061214c44a1103418b0a1b2ac3e0c5012e802440ba808025a0f8794700d0f8780ea02090942e07500c241a0c0329605e012a831402121285c0ca5c1b004aa0c50103434f203a808028e3d0794020d0d3c80ca0208004882b5
  | 5, 2, 2 => 0x894182b0328085e0d1701d40401138343ca2f008345c0652e088020d0628041a0c6f8194050c0083418a0212878900750108ccc010ba8044a1e24019404cb0083418a10068305a6c500008481f0620bcc80d410194042f008342ea28858343e0c5
  | 5, 2, 3 => 0x1384020d062808c80d413654020d0fc491ea02178041b11501440020d062808b8010643d402491283204a02320044a2b501438020d06280878240f8314030d068300ca022e1581a0c5010403c4803a834187603819420010f1200ca021283056075
  | 5, 2, 4 => 0x1004da0c5828080227060794500d0f8312aa02468041848514008b8940628801a1f061754020d0f944f6a0200894191352c15c0255062808020d1736545e53068300eae11b03418075010044a6d0f280802473b121450020fa4890a000087c182a4
  | 5, 2, 5 => 0x11281a0c5828080255060254a60106831b2a59008343e975010043c484628041b16060194fa530686818a01248345c76501454020d062afc020d0f8b948602008482ea0106c50180651e2ac3e1e032808b80d0f01d4b801068780ca0106a103c065
  | 5, 2, 6 => 0x9244a0c0528a06c0d0d0314040112c6c18a020086a34485009fc1a1a172804b41f0f0196324d0083418a0106ac418065268041aad0628041a1f064615c0011283418a02008343c5051b0044a0d0f28bc020d2881962e0d0f8b80ea490687c18c55
  | 5, 2, 7 => 0x1004820d06280a380106831494221283418a021f030900750132c1a0c03a8047c0c2401959601068300ca026880418485010bc1a1703a80a0c1006831450360f83090a2f008342e065010bc02440ba8d8020d062c15c0100083418a02080343c5d5
  | 5, 2, 8 => 0x9f03e1e0328044a0d890194504906ab418a01129b43c0651c0044a0d0628081a3d0601d404010685db2ad5838341807501041f80d0628063e1f0623d4042f00834eea028f0041a1e508128440d0628a09225068794045e0083418a0206c7418075
  | 5, 2, 9 => 0x350041a0c032806460d060194027c420300ca0200869c84856a898020d06288802120683145e0d570300ca5c1b00418175468041ae80628a0200d06019405220f85c0eb21008343e0c51b8bc020d0628343e51039ed4040106c80eca561b0941a0c5
  | 5, 2, 10 => 0x802472320081aae063654b2010687c7ea0200835085151b0041b2606280004230085d002550f83114a0001004242b41b0047c0d0629244a0d06175478364a07c18b250800418a6513004240d0628041a1f0f23d4020d0fc900ca28012e81a1e5
  | 5, 2, 11 => 0x2e0041a0c4aa88c8001068314020d0d14650a020687c3ca15010481a1e03a80821270683140212068780ca02178041a0a5011985e010ba8080293062c14b05c0095418a022e005d80c5140dc1a1f06280a3201068314040112831d2a02008342e095
  | 5, 2, 12 => 0x108c020d06280a5a0d0601d404623203504a0196834180652c8041a2e5828084a0d06315400200687c188020687c192c500835702e6da8041a84170194045e068300eb2b008343f2a52f0041a0c032808820d0601d404010687992b29011701a0c5
  | 5, 2, 13 => 0x980041a1f062809561a06271450491295418a26008941a0c5830dc1a1f0628081a0c9781d4020d064bc0ca02009103e3a50108c5e010ba804aa1f2f819404100085e5ca020803418c5521804840d06280802121905d4b21000835b8a025d034185d5
  | 5, 2, 14 => 0x320343e2e16a9543e0c03a29450490f87890a023e86818485141241a1a0f2808027c0f9454040d0d11c0ea220687c18a1500834344703280820010697d5b4017403090a5c1b00418485008343e0c98a888020d06269404560803418a28011983e175
  | 5, 2, 15 => 0x836660c0328041b32060194042f06830baa021183418075320343e8247a88c020d06019404012a87960a4a2487c1848514034188c0328f04aab06019404018083012a0200879be485351e002550628041a830f0194020d0d4480ca02009102e095
  | 5, 3, 0 => 0x80041a5f0328dc78ab0f8314045c320042ea6e248343e0c50100424420ba8044a0d2f81944c25068300ea010687c3c995010401a1e16a804881f1d019404122a8300ea01091541806500cd01a0c03280802120694546e010687c3ca010687c5c8f5
  | 5, 3, 1 => 0x251241ab80628355a0c03819444010f83090b371b8041a0c51e2bc3e0c032800040113879044010686818a28011c81848500894f80c032808b8010640940401061226ca020686818c55009f03e5103280803350612149a01128302ea28268343e0c5
  | 5, 3, 2 => 0x103434d31728a004100f12140212069440ca28010bc1a2e5320941a820328d9561f0627142001068311ea0206831ba0750083418dd0328085e0106ce540225068311ea282489418175010041b380628044a55060194802f0083418a026b8041a0c5
  | 5, 3, 3 => 0x100418484b28883e0c2401d4053c0083418a28011701a1e53c0043e0c812809200c2401d404010683276a0231004184851c006741f0628a05e5306831404120685c0ea020085cec485008481a1703280492ea0f831450e11b03418abc0687c18c55
  | 5, 3, 4 => 0x8343f12172928440d0f83143e1e2401c0cb3e130041a0c514009960d062b28200106831404103703418ae0008343e0c5014f4020c242894aa0c03819404660087c56a0232004241751b804240d062808881f1581d402440f8ac0ca560f83090065
  | 5, 3, 5 => 0x1b840020d06280492440f829450bf0687c5ca37008941a0c501004349224280004010b8250020d0d0311ea02a00341807500d001a0c032808cc010905d4040106868a2a0200894181550100492120ba80824440b81d404019f8343ca01091102e065
  | 5, 3, 6 => 0x8343451172808b82f0085d404102205c0ea10009102e065010400214792808400d0f8316880d0fd0c0ca02311281a0c52b958920d062c181a1f060195c00d0f8300ea0106d0a24065010041a0c04a804aa1f0650540423008482ea010f83090955
  | 5, 3, 7 => 0x14124240d0628081a0c0481d4020d060240ca025d0043c4852e09878ab062aec04010905d4044e0083418a02009102e8c51b804881f0ba80a39060683140423080042ea02260041a0c5014dc020d0628a0400d0f83168a360083418a023304002175
  | 5, 3, 8 => 0x4010905c0ea020f85e5c0750087c2f2e0328a0042306831404100091014a010687c19465
  | 6, 0, 0 => 0x85008020d0f831800220687c180752c808940d0f83180401368343e0c6010043e1e7212180508008355a0c614008200d062058040d0f83102076009244a0d060b99b402178041a0c6013581a1f0601d8020d0f83102066010f002550f83180401090941a2e600008020d0614140401068683ce46
  | 6, 0, 1 => 0x9244a0d060198020d0f83292066010f0020d061418026d069543e0c614008020d0d07987836008941a0c6001581a1f0601940401a40343e1e600008200d0617540401128341947600008020d0625940036080041a0c501190020d0fa05800012d07c1806501040020d0b8798040112834189c6
  | 6, 0, 2 => 0x110041a1f0615180466009103e1760114c2001068318042506831600760100492440f85d87836080041a0c6010343e0c41151802250683160066010047c0d06019800010687cbe0651b990020d0f8318040d0f8300e6c614008021f0f1218020d0f8780c2d601040020d06271850021b0343e0c6
  | 6, 0, 3 => 0x1004240d0601d8040d0f8325c076010f00212068318020d0f8325c06601088021f0612180028248941a0c50119803000f8318043e0695418076010bc021a061218040106830905b62c008023e0683190002178041a0c62c8d8020d0f8318042200834340c6008f81a55060198000200834340a5
  | 6, 0, 4 => 0x10041a7206121804010f8302e9c65d808022506831804011295418066000343e1e0381940001129b418065012e8020d060b98044a0087c18486013581a1f060b5804010687c194d600d301a1f06019804010687c5cdb6a5808021f061218044a00834340c6010041a1f06285a9402320343e0c6
  | 6, 0, 5 => 0x1198020d0d0318021f061229e066009103e0c240199b002008941a0c6010343e0c0501d85059248343e0c6008343e0c050198000200ae018485011101a1a0601d8024406868180665d8082001068318000200d3818485010041a0c412c1804ba00834180662c00802252a831878360087c18176
  | 6, 0, 6 => 0x928081a1f0601d80466320043e176010bc020d2a831800020d03090075010343e1e039518cc37008343e0c6928041a1f0601981a1f061200e066010041a1a0f0198b0025d0041a0c62c00820012a83180002008481ab956d008020d0d0b9800010d03090065011103e0c2401d8040106868185d6
  | 6, 0, 7 => 0x8c80d0fa054b00200834341e601170022506121a88010687c3c06600924aa1f061218020d0f830d6066000041a1f0623d5b002080041a0c6000a004ba06831403510687c18066010043e1e24019804550f8300f506010bc021206831804010f830905d601198021f0612180464008343e0a6
  | 6, 0, 8 => 0x1e004aa1f06019aa402008343e0c6011b8020d0f83180002008343cb05010043e0c2422980002008355a1e5011e0020d0d0318042f320041a1e601178020d5c0318b0020087c3c486010041a1a0622980544008343ee46010f002140f831800020087d24485015101a1f0f01d804010faa818486
  | 6, 0, 9 => 0x10941a0c03d1d80002068300e9650108c020d0d031a1428010401a0c6850081a1f0601d8046d0687c18076850041a1f06019800010687c18955001901a1f410194026d0687c18066140085e010683180401221b43e0c6010f0aa1f0601d9ac0d0f8300e06601170200106121804780087c18486
  | 6, 0, 10 => 0x1640225068b94046406868180760687c1807031b180464008355a176320041a1a060199aa02008941817601040020d0f12180401220341876600008020d418314b0012a87c180760154c020d0f8318046400835700c6010355a0c0b81d804010687ca2db6008355a0c0b8198b03c009543e0c6
  | 6, 0, 11 => 0x1554020d0f831800020083418c950100424250605d8020d4387c1806672808200106879a2e02008343e0c62c808020d0fce58000225034340c501040020d060ad800020687c18a15011903e0c2401d8000209034180751e0041a1f062558c8010f8309006601550020d0f831800010903418065
  | 6, 0, 12 => 0x8343e0ca68198440106a443e0c614008c80d0f8798042f3203418826010041a1f17151804ba008341817601128020d5c031804100083418db601006ac2506831804010686818a66001642001068b94045700834aa0c6011901a1f411518b002688041a0c600008941f061214040d4387c18076
  | 6, 0, 13 => 0x10041a1a062718040d0f8300f586009243e0c171219c002008343e0c6ab808020d0d0318020d5587c3c066009241a1a060b9800360087c184851400802250605d8040109034342e600008021f291214042f00834182e6000d8020d0d0315ac0d0f8300c2d61799044010683186c01220343e0c6
  | 6, 0, 14 => 0x10043e0c243d180464250343e0c61e0d8021f061218041000834195b60114c020d0d0318000200b381a0c51e0d8020d0d031804010f83091476010043e0c242718020d0f8300d5a6010bc020d060198040124835700c601006b21f061218046400834187665d80802440f85d8043c0087c18176
  | 6, 0, 15 => 0x1005e03e0683185049220343e0c6010bc020d760318041000830910f6000a0042f068314044a110343e0c600926b80d0f8318000200834260c514008020d0d0b98043c1b2ac3e0c600008dc0d0f8315b40200835d00c62c0085e01068318045c1b0041a0c6009243e0c24019804010687c18a46
  | 6, 1, 0 => 0x8020d548314da0d0f8300e06601234020d0d031802443687c180669f008200106879804640687c185d62c808020d3003186c64008343e0c614190440d0f83185002248343e1e601170020d060798021f061200c8a6000a0921f06121400582a87c180750115802252a83180425068300f506
  | 6, 1, 1 => 0x10f002440f85d8000225035700c52c00802550d03180457080041a0c601004920d061d99c602008343e1e6010343e1703ad18055d080041a0c6010044a0c0b819976020087c18486010041a1f8901980225068300e066000041a83060194000200894aa1e50100434e80612180425068300eb46
  | 6, 1, 2 => 0x2b0d81a550f831844010687c181e6958d8020d0f831aaa010687c18066000080255062c162e020687c180762c00802250605d8043c00c003e0c66a8080225061218044a248343e0c601004881f0b81d87810008341806600009740106879400021e0043417500008020d0f37550002008343e1e6
  | 6, 1, 3 => 0x12e8020d0612180410009541848600394020d0fb91400020083435395010428801068318000200835c40c5010bc020d0605d804010687c195f692808021f062998041f061214c07601004242506121a140200a503e0c60087c184853019abc020087c18486141640410068318b2010687c18066
  | 6, 1, 4 => 0x1170020d061418043c0f8302e076008941a0c030b585e1000834180661e0043e0c0b8198b00200836c20c601040020d238318042f320041a2e601004240d74031804490687c185d6330d8020d0f83180410b0004184862c008020d0d0b9804013f87c18486000dc020d0f8314024906ae0182e6
  | 6, 1, 5 => 0x1590020d0f83180563008343e0c6008941a0c0330985002080041848640088020d0f8318005900834342e500008ac252a8314f036008343e0c60000802ed06121404010903418096010f0021f06121804010f83286486010f0c8010f85d8041f061200f476010041a1f06589804010d03090466
  | 6, 1, 6 => 0x141241a1f06175a94010687c18066010f0021f0640980464008343f3961794cc8010683180002008503ef25010043e0c2436d8020d0f944187b60142002250605d85002840343e0c6010041a1a0636d8000200bc01a0c50000802ea0f831400590087c5c485010058c0d0f831878010687c18996
  | 6, 1, 7 => 0x14008c80d0f8b980010068300e065012d40225068318000124894aa0c5010bc020d808318040106868a206600008d201068314b14a008343e0c6010bc020d80031800022207c2e07500004881f0b8194000200894281e55f8041a1f060b98b202008343edc6000941a0c03819404100083418d96
  | 6, 1, 8 => 0x802254a03140002178041a1e5010043e0c240b58044a008343e0c601040020c171218504906a503e0c6110041a550f831a9602008343e0c62c8343e0c1701d80401b28941a0c65f8041a1f060199b4020086818486251241a1f060b980422008343e0c600008cc010f85d4040d2a87c18c56
  | 6, 1, 9 => 0x2c0082001061218b24a008343e2e6010bcc8010685d85022008343e0c6008343e0ca78198041000d701a0c6010044a0d06025804010687c3d6762c008020d0d05d8041000830900662c0080225061218b20d0f8300e066010041a1f0f5998043c008f8aa0c6014ac020d0f831800020098018485
  | 6, 1, 10 => 0x81a1f41151404572b0041a0c6010f0020d5c0319b402008481a0c62c80802250687980001068311806500008022506299450022b0343e0c6000a004100612140010068300c2d5010041a1f0617580466008343e0c60107c184803d41804010687ed00c67180802550f83185002081101a0c6
  | 6, 1, 11 => 0x10041a840601980002008942e1e50087c1848038198043c0f830900761e0043e0c24019844010687c18756010041a1f062298005900835702e5010f01a1a0601d8040d2a87c3c0760107c184803ad187801068681806600834aa1f0f0198040106ae01807601006d22506831804010687d540c6
  | 6, 1, 12 => 0x96a25068314b0022e0041a0c614008c82506831800580087c1902540008020d0f8b98c8220687c18826010041a1f060e980401b50343e0c600834aa1f062298002f110041a0c5010043e0c241518043c5587c180662c808020d062c190002320343e8262c804920d0f8b98b202008355a0c6
  | 6, 1, 13 => 0x8941aab060198043c009b43e0c61400820640683185002320343e176010041a1f7f831850020687c3c076110041a1f060b9ad802178041a0c601004241a06121850010687c3c06600008020c0bac1404010687c196b614008780d0f879850020687c3d436718080212068318b0021e2ac3e0c6
  | 6, 1, 14 => 0x10041a0c3b01d800020083434dc5010f0020d061d980002008360a0c5010d8200106831850022e0f01a0c600008020c2416d404220687c180760132c020d56831844010687c18066010bc1a1a0601d80002009103e0a5178041a1a06019804010687ca21e600008940d0f831450020083434816
  | 6, 1, 15 => 0x9f0085e010683180036008343e0c500164940d0f8b940028110343e0c52b034aa1f06019804010687cbe066011281a1f0601d894010687c1806614009ac0d0f8318004d008343e0c5010f0940d0f83180508008343e1e614008021a06121804560687c18066013b8020d0f8318056d008343e0c6
  | 6, 2, 0 => 0x10041a0c3b5bd804010687c18f46220343e0c0381980002009115a175000081ab80601d4000106ae01806500008027206121400022b9581a0c5010343e2e0f01d804010687c189c61400892250683180001a703418065008343e2e0f0198056e080041a0c6010041a1a063658040d0f8300ef36
  | 6, 2, 1 => 0x7196002550f8318b202008f81a0c60092488550f831804010a0343ee46010501a1f0f01d8040d0f831b8076010343e1e03819802140687c3c06614008200d061758020d0f831b8066010343e0c03975804660687c18076010bc020d061d98020d0f8300c5d6330041a1f060198040d0fda018076
  | 6, 2, 2 => 0x718082001068318041025034182e6010343e0c03a298c464110041a0c6008343e0c0322980002008484a1752c0081a1f0f01d8b0010687c3c0661400802120683190002008941a0c6010041a1a065c1800020083434f2571808022506831a4a012487c1848601040020d0643d8050b008343e0c6
  | 6, 2, 3 => 0x10041a1f0623d80002178041a2e55d808020d0f83180410009101a1e6008343e0c035cd8046a3c0041a0c6110041a1f0605d80002008943c485008343e0c1d0198036a0687c18066000085e6406a09404010d0309006640008200106831805710687c18076010041a0c585c9803710687c18066
  | 6, 2, 4 => 0x10343e0c7901d8020d0f9443c066010041a1f065d98020d0f831e406632088020d0f8b9878013687c18066320343e0c038198042f3200418486000081a0c3b01d6ea02008343e1e60000820010f1214000106830ec065010041a1f065d18000200894182b5008355e1f060198040112b981a1e6
  | 6, 2, 5 => 0x108c024406831805780087c184862c008c80d0fa09850d60687c18066010941a0c0f01d80225068303c066000bca60106831404640087c8e486003846c01068314040d0f8314c076009244b070683180464008343ef26010041a1f062558020d0f8314c06601004881f062998020d0f832ee066
  | 6, 2, 6 => 0x1040c801068798b002008481a0c6b7040020d06019804560687c18c560000878ab0f87945058009543e0c600008b80106879404100083418e46010401a0c0f01d85002320343e816010343e170f01d82001068303c066008343e170f019850bb008343e0c601004240d0601980464008941a1e6
  | 6, 2, 7 => 0xaac3e0c24019804d6008343e1e6010d8021f061218045c008341848600835561a060198043600834340c60687c1807031758b2013f8343e2e61e0d81a1f0601d8440106c003e0c6320343e0c030b580464008355a0c614008c80d0d0318040d0f8300e9c6008343e0ca38198020d0f83138066
  | 6, 2, 8 => 0x10044a0d0f2c18040d0d3a0180762c8041a1f1736d80002008f8184850083434e80601980002658041a0c5010041a0c0f23180401248941a1e6000085e010685d6f602008343e0c60108cc801068318b23c008343e2e67180802440f85daf402008343e0c600008020d58831405790087c18486
  | 6, 2, 9 => 0x8941a55060198020d2a87c182d6003540307068316fa02008941a0c6010343e0c03dd99aa0212834180766a8044a0d060198b0022a87c180762c004aa1f060198057c080041a1e601004920d56831844010687c184865d8081a1f0601d8020d0f8300c8f6000041ac006019576010687c18066
  | 6, 2, 10 => 0x9fc1a1f06019900020087c18486008343e0ca8019800010687ca27b5010401a550601d8041000df81a0c6080041a5506019804ba009101a0c60104002442a8319000200834340c6010484a0d0601d804010fc681848600009c20106831402121283418066010941a550601d8027f0687c182e6
  | 6, 2, 11 => 0x1400802440f85d9ca01248343e0c600008d401068314000200c8c1a0c50687c1807a38198040d0f87890076002fc020d0f8b9450021283418076008343e1e24019850011283418066010043e1e2453d80002178355c0c52c040020d2a8318041000835d80c60138478010683180423330041a0c6
  | 6, 2, 12 => 0x1420022506831804010687c197f6010f002550f8799ac010687c3c06601040020d288318046400894aa0c6010dc020d0f831802490687c1902601190020d0f8ad9ca020687c3c076010044a0d288318500200835520c6728041a1f0f019850100083418066010343e0c1581d8020d0f83056066
  | 6, 2, 13 => 0x1190020d0d079804010f831c8486218080212068318020d0f8780c6c601035620c03ad1804010687c1913601042100106831804fb008343e0c6009241a1f061b1804010686818e4601034340c0f01d8020d0d0303c066010041a550623180056248343e0c5000081ab10601d40401368343e1e6
  | 6, 2, 14 => 0x107c18488781d8021f061221e06601004881f0b81980410320041a2e600008032d0683140425068300e06600008bc010683140464008941a2e6010041a0c3b60585002178401a0c6010041a1f06601804640087c3c486010941a0c1701d80002008481a1e52c808021f1712180225068305c066
  | 6, 2, 15 => 0x9241a1f06029804018d8343e0c60687c1807a80198043c2b1543e0c600190440d0fa094b002080341807600008020d064bd4042f009101a0c62c040020d060198b002009103e17601040020d0644580582008343e0c6010401a0c038198b00212834180760100492252a8318b0011283418066
  | 6, 3, 0 => 0x2180802250683180456080041a0c6008343e5f031b18041000836000c6008941a510601980410009101a17685009bc0d0f831800020083434475ba8080225068318c8220087c18486140097e0d0f831804012487c3c4866d008020d061d98040124834341e65d808020d56831800280803418065
  | 6, 3, 1 => 0x142002440f85d8b00200834188c6014881a1f0601d80225068302e066013f0021f061218b0020087c18486009b41a1f0f019805440687c18076a20041a1f06019804010683118066010401a0c030b58b0020083435396080041a5106019800012a87c188a5928041a1f062298040d0d0300e966
  | 6, 3, 2 => 0x14008020d5c03180410068302e076080041a0c0b8198040d0f91c18076008343e47060198002801034188c50119002250685d800021e095560c5010044a0d0f01d9f6010687c180662c8082001061219c60200a1c3e0c6010f002250687980425068302e076010044a0d0f50d8b20200835702e6
  | 6, 3, 3 => 0x8343f1206019802550f8300c6c6010041a55061d98043c0087c18a66013580225068319ca02080041a0c6010343e0c03e1180002118041a0c5010041a1a28831b0602008343e0c6015e0020d0f831804010687c19416010041aad0601d850490687c181e601040c8010685d8043c080041a1e6
  | 6, 3, 4 => 0x9820010683140401068302e8c62c808940d0f8b9800022b0401a0c5140085e0d0d03180466178041a0c6010041a1f063a58044d008343e0c6010f0021f0b87980026008941a0c50119002250605d80410008341881601041ac01068318000200848aa0c501040020d06409804010903418766
  | 6, 3, 5 => 0xd701a1f060198b0010686818066010043e0c2461980423178041a0c6010070a0d0f8318041000834192e60115cac0d2a831a9402008343e1e62c808ac0d0f83180401090c81a0c62c888020d0f8318046400834342e6010069c0d0601990028248343e0c614008020d061d98041000834186c6
  | 6, 3, 6 => 0x10044a0c2453d8043c008364c0c614008cc0d0f831804012489418176000081aad0601d4042f3203418076000041aad060194b0020f8309007601170030706831805440687c1854617990020d0601980002080343c0752c0043e0c2401980010008343c065015701a1f0601d8b0020686818076
  | 6, 3, 7 => 0x1005bc1f061219ac011283418066008343451060198b002009b43e0c6010041a0c3b019800020083418dd501158021f061218020d0f8780c7b6ba808020d0d0318b202008343ee4671808020d0f8318045600834340c601040020d060298c84a110343e0c60119002258003185049069543e0c6
  | 6, 3, 8 => 0x8343e0c169b18042f298041a0c600008020d0f231450640687c180662c808021a061218020d420300c7b6013846c0106831820d600834180661c190020d0f831b1002008355a0c601004880d0602580401090355c0c600008c82506a09405872b0343e0c68516002550f831804011295418076
  | 6, 3, 9 => 0x10044a0d066298040d0fb4c182e600088020d0d031450020687c19476140081a1f062718500208034181e601040020d4383180002008481a175010043e1e2401d82001068300c6c601190020d0d05d8780d5587c18066010041a1a0f01d8043c00834341e6010041b890d03180225068300c6c6
  | 6, 3, 10 => 0x10041ac0060198020d0d4041806684134020d0f8318042f080041a2e6000084a550601d404010687c198b6000044a5506019400d60687c182d50000802440f8ad4045c320041a0c600008ac1f0612167c10008341806600008ac0d0d03140401091081a0c6141241a1f06019800220087c18485
  | 6, 3, 11 => 0x837121a0601985e53080041a0c6009f01a1f0601980506008343e0c6000083e1e2401d400010f878900655d80802250605d80002068683c075000041a1a0f0195c0010687c189c6268041a1f0605d800ba00834180652c004da1f060199c6020687c180760103435010601d9c6010687c18066
  | 6, 3, 12 => 0x87c190224019804100083090a66010041a1f49121850490687c18176010048425068318500208034aa0c600008034006831404bf008343e2e600834aa1f0601989422008343e0c60119878ab0f831800020084888175011702001068798b059009543e0c6011e0020d0f879804010687ca27b6
  | 6, 3, 13 => 0x2c008020d30031800020089488175000085e0d0601d4002f00834180650000a880d0fd0d40002830343e0c501420020d0f831800e0008343e0c5010043e92061218b826008941a0c60132c2001068318040106830ec486010bc20010685d8020d0d0300c6c6010044a0c0b81d850010687c18066
  | 6, 3, 14 => 0x44a0c0b81940466009543e0c601630020d0d031804d60687c185d6069543e0c03819804442a87c1807600008020d0d145402442a87c18066010bc020d0d0b9850020803418066012fc020d0f85d8020d0f9440c7b601170020d0627180002080048817500128440d0f8314000200896000c5
  | 6, 3, 15 => 0x14201a1f0601da10010687c1806600008020d06025404010687c18156001241a1f0617540466008481a0c60100492120683180401128343ce4601048880d0601d80401c68941a0c62c808020d0fa05802122203418066140343e0c03819804cb0083418176000084a0c0b81d404cb840041a0c6
  | 6, 4, 0 => 0x836001f0601980466008343e176011705e0106831804102203418076011101a1f0b81d820012203418066009101a1f0b81980002008343e5f501190022506ae58020d0d2b81806601358020d0f831800020087c2f2e5010bc020d0d05d80423008481a0c614008020d56831850020803418176
  | 6, 4, 1 => 0x6b0041a1f06019800000100424174008343e0c033ad8040122034188c61b804880d0f83181a1f0605c0e0660108c2001068318b0020083418b06012fc020d0d0318040106ab418066010400214068798040d8007c1807601040020d0617580466080041a0c6
  | 7, 0, 0 => 0x14008020d2a87c18e00010041a870f8318b002008343e0c0f3c28043c008343e0c700008c8010f83090c000000802120683140002320041a1a063000020d0f8300c6c6010041a1f060780ce0232004880d0f831c0002008355a0c0bb0021402008343e0c60000004640687d04a0001004da0d0f83190028010041a1f063800043c009543e0c6
  | 7, 0, 1 => 0x14008020d0f8300ce5901004fe0d0f831c00021e040020d063008cc64008343e0c72c008020d2a87c18e00010044a0d0601d80401069543e0c033800026d0687c1806600000b0012a87c18a0232088020d0f831c0002009243e0c243008cc01220343e0c70000802490686818ce32c008020d0f831c0401249101a1f063800040106aac3e1e6
  | 7, 0, 2 => 0x410068300ea58010041a1f06019c0000080041a0c0328000002009103e175000000425068300ea00a5008020d0f83180000008941a0c03296004010687c182e7000085e100083418c00010f0021f0605d8b202008343e0c6db96404010687c180772c80878010687c18e282c008020d0f831c00020087c184853300004010687c187b6
  | 7, 0, 3 => 0xa004010687c3cc58010041a1f0605dc00020087c184803b000043c0087c18486010041a1f0605c0ce02009101a1f0601dc00021e0041a1a0630000401069543e1e60000004010683118a022b0041a550f831c04010687ca20c033800b2020687c1807600164020d0f8300cc00012fc020d0f83180059008343e0c1730a004010687c18177
  | 7, 0, 4 => 0x8880d0f8300ec00009101a1f0601980000010041ab80628a004010687c18817000000401a703418a00010041a1f1707980508008343e0c0bb96004010687c1882700008ac0d2a87c18c0001128020d0f831804010687c18820338a004010687c18487010f0c8010687c18e0001088020d0f83180002178041a1a063000040112835560c6
  | 7, 0, 5 => 0x8c80d0f8300ec00320041a1f0601980000010041a0c3b296004010687c1848700008020d4a07c18c0001006e20d0f83180002008343e0c453000b002008343e1e600004920d2a87c18c0001004280d0f879800000107c184803a80004010687c18dc600008020d0f8780cc00000043e0c2401940002008343e0c2eb0000466008343e0c6
  | 7, 0, 6 => 0x802ab0f83090c00010041aab0d03180001248343e0c0330007836008343e0c600008020d0f8328ec00010041a1f0627180002080041a0c0f30000036008343e0c500008020d0f85c3cc02008343e0c031b1c0464008343e0c2a3800040112834181e600008020d0f8314cc0000008940d0f83140002008343e0c793009ac010687c18067
  | 7, 0, 7 => 0x39404010687c3cc001400820010683180002008343e0c15b000040d0f8300f47600008020d0f87890c001400802250683180002008343e0ca83000041000834aa0c60000802121283418c00010044a0d2a831800d5010044a0d063200b202008343e0c70016004012a87c18c005d808020d0f831800020083434e80630000028248343e0c5
  | 7, 0, 8 => 0x1004920d0f8303ce00010044a0d0605d80002a20041a1f063000020d0f8300e0662c16404010687c18e00000a0041006831400020687c1807a83000b002080041a0c601190020d0f8303cee301004880d0f831c0002080041a0c033000b002008941a0c600008021f061221ec00010044a0d0601980002008941a0c173000040106868181e6
  | 7, 0, 9 => 0x8035c0687c18c02009241a550f831c0058010041a1a0631600401220343e0c72c808020d0f83104e000000802250687940401220343e0c0338a00464008343e0c7000001a1f0601c0ca02320041a550f831cb002008343e0c9cb800020d0f8300c2d61400802440687c18e0001040020d0605d80002008343e4706300005600087c18486
  | 7, 0, 10 => 0x10041a1f060780ee021e0041a1f06079c04010687c181ea1b9600401248343e0c701004920d0f8300ce0000835561f06019800021e035561f063000040106ae0182e6000a004640687c18c02320041a1f06019c5002008343e0c2eb808c8010687c182e700000040106ab418a00010bcc8010683180058010043e0c2430000002080041a1e5
  | 7, 0, 11 => 0x42f0083418a0200834aa1f0601dc00020687c181e03b000020d0f8303c06601190020d8007c18e02009241a1f0605dc0000010043e1e242800000200834341e50000802440687c3cc0000009740106831400e3010041a1f06300004010686a020c60000004011295418a009f00820010683180464008343e0c0bb8005002248343e0c6
  | 7, 0, 12 => 0x10041a1f0605c0ee02008343e0c030b5c04010687c18485338000508008343e0c60000802122203418c00140081a1f0601d80028008343e0c0332ec04010687c181772c00878010687c18e00010071c0d0f831804010687c180703380000020089418175000081a550f8300ec0000834aa1f060198000200910aa1f06300004010686818766
  | 7, 0, 13 => 0xd6008343e0c03300004010687c180a600008020d0f8325cc0001358020d0f831800e5010041a1f063000040d0f8302e07600008020d0f87a86c00008343e0c0b8198000200836001f0630000410009101a0c60000802440687c2ec00010044a4406831800020083434ae063000040d0f8300e066
  | 8, 0, 0 => 0x10041a1f0605d804010687c1806614008020d0f83180401069543e0c6010041a1f060798040106aac3e0c6000081a1f0601d400010687c18065010041a1f0601d80401248343e0c601190020d0f831800020087c1848501004880d0f8318b202008343e0c60000820010683140002008941a0c5
  | 9, 0, 0 => 0x2008343e0c5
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0241c003f6fffff0761c003f278fff0641fffc0900f00fdbe3ffc0d87
  | 0, 1 => 0xfff1765fc3ee6bfff0c3f03fc0ada8000fdbe3fc0090000f0401c003e278
  | 0, 2 => 0xff003603ffe1f8700f00003fff5fd7fff2f6bffc3eff8ff0c3f03e83fef8
  | 0, 3 => 0xaa0b38c003f5257f00f9be3fc2efb8ff03e4fffc2efb80f002403fc3fff8
  | 0, 4 => 0xff0d7f43fc00900ff0f3fc3c3f06c7ff0fffe3fc00900ff03f6e3c000007
  | 0, 5 => 0xff0fffe3fc00900000fdbe003c000700ffc9fc03f06c0ff04651fffffff8
  | 0, 6 => 0xff002403fc00900000d4943fc00900f0f292bfc03e6f800f280bc003a268
  | 0, 7 => 0xff0d6d5ffc2cf30af0b3cc3fc3fff8f0fc1b1ffc3fffffff0241fffc0907
  | 0, 8 => 0xfff3f6fc000e038fffc7f1ffc3afe8ffffbfe3fc00900ff0c3f03fc00900
  | 0, 9 => 0xfc9e3c3ff6ffff002403fc3eff8fff0361ffc3fff8f000000003cf03f
  | 0, 10 => 0xff0fffe3fc3fff8ff00240003c0007ff002403fc0a928ff0ffffc03c0007
  | 0, 11 => 0xff0ebfa3fc3fff80000001ffc3fff80003c0e3fc3fff8fff2b6a3fff0fc0
  | 0, 12 => 0xf002403fc3fff8ff0b3cc3fc3fff850f4c33ffc2cf30ff0cff3fe82eeb8
  | 0, 13 => 0xff0fffe3fc3fff8ff0ffffc00306c0ff02b6a3fc3cff0f0ffdbfea83eef8
  | 0, 14 => 0xff02b6a003d104700ffdbffc3ff6ff000fdbe2a82fe3800ffdbfc003f6f8
  | 0, 15 => 0xf00292a3fc3eff8ff0fffe3fc3afe8000292a3fc35fd0fff2b6bffc30fc0
  | 1, 0 => 0xff003603fc3eff8ff0ebfa2a82eeb8aa0f3bc3c00a4a8ff02b6a3ffffff8
  | 1, 1 => 0xfdbe3fc3dff0ff0bbee017c0107fff0241c000f03ffa0ffbe003c5017
  | 1, 2 => 0xf292a03c0090000ffdbfffc30fc0fffc3f03fc0fdb8ff002402bc2cf30
  | 1, 3 => 0xff0fffe3fc30fc0fa0ffbe003c0007ff00240003d30cf000fdbe03c00900
  | 1, 4 => 0xf0001c03c000000ffdbfc03c000700ffdbfc3c0090000f0001c03c0007
  | 1, 5 => 0xf00fdbe3c02e6b8ff0b3ec003ca02ff00c1b03ffc0900ff0bbee003c300f
  | 1, 6 => 0xff06f7a2a82ce30ff0fffe03c0090000f0001fe83fef8af0b3cc003c300f
  | 1, 7 => 0xff02b6a3e82eeb8aa0f79c3ffc0907fff03603e82ce30ff023683fc2cf30
  | 1, 8 => 0xf4411ffff0fc000f0001d57c318fff0ffffc003c6f000ffdbfea83fef8
  | 1, 9 => 0xff0c7f03fc3cff0ff0c3f0003ff6ffff0fffe3fc0090000f4c33fe83fef8
  | 1, 10 => 0xf00fdbe3c03f6ffffff3fc2a83fef8fff0241c03c0007fa0f3bc3ffc0907
  | 1, 11 => 0xd4943c0306c0000d094003ff6ff000d495fffeefb800f0001fffffff8
  | 1, 12 => 0x4411fc03c6f0fffd6d5c03c0000fffebfa3fc2cf30ff0b3cc3ffc0907
  | 1, 13 => 0xf90843fc3afe8aa0bb8e3fc30fc0000e9ba3fc30b400003c0e3fc00900
  | 1, 14 => 0xf003d2e003c100700fd5b5c03ca0280f0024000030240aa0ffbe3fc2efb8
  | 1, 15 => 0xff03f6fffc3fff8fa03f2e3c3ff6f8f00fdbe3fc3eff855f0c43c03c0007
  | 2, 0 => 0xff002403fc3fff8aa0f39c2a83de70af0b3cc003ff6ffff083e03fc30fc0
  | 2, 1 => 0x280a3fc3cff0fa0f3bc3fc3fff8ff003603ffffff8ff0fffe3fc3fff8
  | 2, 2 => 0xfff02402a82eeb8ff0b3ec3fc2efb800f3c0e3fc3fff8ff02b6a3fc3fff8
  | 2, 3 => 0xff0fffe3e835a50af0b3cc3fc3fff8ff0c3f1fffcada8ff0b3cc3c03f6ff
  | 2, 4 => 0xf00fdbfffc2efb8fff3e4fc03c0007ff0fbfe3fc30fc0fff0241ffc1ade8
  | 2, 5 => 0xf4c13c03c5017ff0b3ec003c0007ff02b6a3fc00900ffff3fc0002e6b8
  | 2, 6 => 0xff0b3cc0000f038aa0bf8e3e83eef8fa0b3ac2a82ceb0000fdbe3ffc0907
  | 2, 7 => 0xfa0f7bc3ffffff8fa0bf8e3fc3cff000f4c33ffc00900ff003603ffcadaf
  | 2, 8 => 0xff02400003f6f8ff0bbee3c3ff6ff000d4943fc3fff800f3c0fffc2cf30
  | 2, 9 => 0x3c0e3e83cef0f00fdbffc03a6e8fff2a4a3ffcada8f00292a3c0356d0
  | 2, 10 => 0xfffbbee3fc0ada8ff0fffffc03f6ffff0fffe3fff0fc0ff0ebfa03c00900
  | 2, 11 => 0xd495fffcf938fafffbfffc009000000001c0000480f003c0e03c00900
  | 2, 12 => 0xfd49400035250ff0f3fc3c3ff6f8ff0fffe003c0000ff0b3ec3c3ff6ff
  | 2, 13 => 0x40103e83fefff00fdbe3ffffff8000fc9fffc3ffffff0fbfe3ffcada8
  | 2, 14 => 0xf00012003fc0900fffc3f000005017000c1b0003c0000ff02b6a003c0000
  | 2, 15 => 0xf00003fc30fc0fff23683ebffeffffffffe3fffafe8f00fdbe3c3c0000
  | 3, 0 => 0xff0fffe00000000fffc3f1c3c00900ffffffe3fc30fc00004410003c0007
  | 3, 1 => 0x3fc3afe8ff0fbfe3fc3fff80000001c000300fff0fffffffecfb0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf703ffc0000fff00807603ffff27f00804003ffff000f08fc0000000d80
  | 0, 1 => 0xa1764ad12e044cc4c3f10cc4ada908203eec000000000804003fdfe27f
  | 0, 2 => 0x36022221f80ffffc00333b5fd63392f6a7fdfefff00003f13eabfe32
  | 0, 3 => 0xaa2b38cb33b5256f08fc002fdeefffcc4c00eeeceefbb0f703fffffff000
  | 0, 4 => 0xcced7f5bfbbf000ee6f3fdb0cf003bffffffffce7f00033b3f6efc23ffff
  | 0, 5 => 0xfbbffeeccc4a000000000000000000ffffc9fccecffc4bb3b8113ffff000
  | 0, 6 => 0xffdfc003f33f000cced495bfbbf0323c62895bc03e000331280a7fd7a26d
  | 0, 7 => 0x3312895bb9bce32af7b3ffff33ffc4c11c00240000ffffddfc027ffff256
  | 0, 8 => 0x33b3f6ecccce03bcccc7f13fd7afedfffffffffdfe000cf7c3fffffff000
  | 0, 9 => 0xffdfc9b7c23f000f08fc003fffffff0020364bce7f000f08fc000cecf03b
  | 0, 10 => 0xfeeff8cbf33f000cc4c00003180256fbbfc000cc4a0293312bffc0440009
  | 0, 11 => 0x3312bfb7eeffe3200003ffffbbfff632a3c0cb3130fc4fffff6a7fffffc4
  | 0, 12 => 0xe603fdbff7ffedea2f38cbce7fda954c4c113eeffe32cc4c3f36e8aee32
  | 0, 13 => 0xfaaff8cbc23f000cc4c3ffc0000fc4000036a7fbbfff6f4cfc112a8acfff
  | 0, 14 => 0x3002b60113110440c603fffc67f0093083c002eaafe320f703ffc0000ff6
  | 0, 15 => 0xf08fc003b9bcffffbbfc0033130fed000036a73335fc43332b6eff33ffc4
  | 1, 0 => 0xcc4c36033130fff3312b6a6a8acfbbaa2b3fd8c00a00033128003ffffda9
  | 1, 1 => 0x36a7bbbdff6fbbffeec15401cdcf7c3ffc000003bba2bb8cb33b5012
  | 1, 2 => 0xcced76a42cc0fbb03303fff3130000dddcff10ce4fda9c00c0002b9acff6
  | 1, 3 => 0x3312bfb7ff7ffc4faafffd80cc003bf88fc00011001cd00003f102880fb2
  | 1, 4 => 0x1100734cecf00001103ffc008001204403ffc3980e320c603ffc11001cd
  | 1, 5 => 0xc00c0002c02e000aa2b3ec8ccca03bc00c0000cecf000bb3bb8c80201009
  | 1, 6 => 0x7396f6a7aabde32feefc0000c40da90f703ffffbbfe76ab3b3eec4643009
  | 1, 7 => 0xf39ff6a7eabfe32eaaf78cbffffffffffff603eabfe3222023682eceee32
  | 1, 8 => 0x440011333b5fc403303ffc4643189ee6f3ffc0000ff6cced495aa8ace32
  | 1, 9 => 0xcccc7f13a8bcfb2cccd7f100080ffffaaffecbeabf0001190c737eeffe3b
  | 1, 10 => 0xfcefc95bc23ffffffffffdaa8acff63f72bffc1100ffffaaff8cbffff009
  | 1, 11 => 0xc8ad484bc23f000cc6d095b33b5fff0000095bfffffbb04400113ffffff6
  | 1, 12 => 0x113803c000ffffc95b33b5000ffffffb6a8ace32feeff8cbffff03b
  | 1, 13 => 0xcced484bff7ffedbb3bb8ef2030f8000003fb731302443393c0a6ecee000
  | 1, 14 => 0x3083c0001301044cced7f58cecf0290f503fb73130244aa2b3eeffdfefbb
  | 1, 15 => 0x3312b6effffffbb32a3f0cbceff000f08fff12eceefff55d4c024154004d
  | 2, 0 => 0xee6f0003ff7f000ee6f39dbbbbde76ae6b38c8cecffff88083e030030d80
  | 2, 1 => 0x331280a7ffffff6ea2f3fdbeefffb2f08ff603fffffc4ee6f3fdbc23fd80
  | 2, 2 => 0xfffff6a6a8ace32faaffecaa8acfbb33b3c000cc4ada93312b083ffffff6
  | 2, 3 => 0xcc4c3fb7eabf212aa2b3ecbffffe32cc4c3ffccecfda9faaff8c80000fff
  | 2, 4 => 0xf08fc736e8aefb2ffffc0ef33b5256fb3fbeef3d70fedffffc9fddd5aded
  | 2, 5 => 0x55d4c1340285012ee6f3ec80080fffffdff6a4c00a000ffffc0000000fbb
  | 2, 6 => 0xfffff8c8cecf03bbbbbf8efe8bee32aa2b38caa8acfb200003fb7ffff012
  | 2, 7 => 0xeaaf78cbffffe32faaff8cbeefffb20080473731302443312b600cc4ada9
  | 2, 8 => 0xf7000000000d80fffffeeff3bf256c08d4002eceefbb033000effdfee32
  | 2, 9 => 0x3083c003a8bce323002bfffc03a000ffffc0a7ffff0003002b6a70235000
  | 2, 10 => 0xffffc003fdfeda9f39fffffc23f03bffdfff13ffffd80fc4ebf103100fc4
  | 2, 11 => 0x3fffffff000fbbff8effd7a000000007340000d80f08fc0003100000
  | 2, 12 => 0xcced40033335244ff7fbfdbf3bf000fccff6000285000bb3bbecbceff03b
  | 2, 13 => 0x44440113eabfffffccfc913fffffbb000009fffd7affff31fb6a4fdcada9
  | 2, 14 => 0x3dc0fc4ffffc0000000012000000004643000ff5eb6a51311000
  | 2, 15 => 0x3300003fd7afc4fffff683fbbfe76ffffffb7ffffda9f39fc0a7ceff000
  | 3, 0 => 0xffdff6a4c20f000cc6c3f580000d80fffff603ce7fd80408440003dc027f
  | 3, 1 => 0x3cc7ada9fe6fbfdbe23ff80000000ec0000009bb3bbffffffffb2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 399 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 399 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 399 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 399 then wireAt i else 0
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
  | 3 => 1
  | 4 => 42
  | 5 => 812
  | 6 => 1307
  | 7 => 263
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe95d0b52
  | 4, 0 => 0xfc106384f2f5132bf19b8fd7ecec5aeae0562a51dc253a12d534c45bce7e0810cc9904d7af9ac9edaf3c19359e53414699452914937064407bf3c175753469456786c39f5de7c7065c40117e5b888baf5735686055f47b024ee540a0463f31e745bb4eac3ffe4a813ddfce3c3d47774c33f8deb3296326b727f823ac264aa9c42334d00a1ca1ce671b45cd1916e487ff0fec72950f9ead410f66fe310f3ffc890f084d79053228a6
  | 5, 0 => 0xbfb81b70ba2110e0b8bd6bf0b5319700b372e0a0b208a4c0b1975900ac9b51b0aaee60b0a2bfee90a26e22309f61ba209e802dd09a354170985f7bf095cc0d109543f2e08e64b6408dda31108bb2bbb08b47a6f087bc7fc0849987807d09b6807b4043607846c1806ec2a7706dcf23906be1a17060693d206015aa505f3ce8a05ed7eda0552be73051fda9104ed6e9604d0126704b79ebc04923a13046e5a0c044a05cb043fbde503b21ede03b1cd6e03349c3e031cf8db031249b10278bce1025fb02501d10a2d01cd119001bffa5201bcffd201ab3d3201a9d08c0186dbfb0182928b01825efd0180322c01328607008fa66500887a56007f4161002da1ca
  | 5, 1 => 0x192a44121910213a18fba06518bcd4b11853eb89183fb3bf17e8d4c017ad0356179589db178a24081734fc69172f709d16e5ac2516b2d2f916a40046163e86ff162ea6f01623d9bf161b612c161561c51610b7f51606d3811603879115d8f6e015b64ad215a4d6d9155ea957153d64e6151694ff15139a7f15103ce915006b3914f5b0d114f51c6e149754ac14954c3f147b110913e0f28413493ebc1342d6d012a75a581286cdf1128161af1269e6c3125ef5d712045036115c9c03112682811123b9b610ce23ca10a8cb8310791ebc1059adeb1022f6fa0fd0b37f0f5770040e8f1b8b0e78c2d00e38b4500dcd7eed0dc217210d2fb6c00c424f880bfece12
  | 5, 2 => 0x25547fbe24b4f2d1242032902417423a23fe67a823e4638623d99ab623cc615d23c08f36236db0a5235b106d234336a1227960382257c21f222948b62219a95d21ed4cd92196ef4e21789e4c20f5579720d26ae720c483b6207f30002052e9432032ec632015292f1fa37d131f921b4c1f81bcf01f3e38491edbf36a1ed51cb11e7e44541e411b561e35c0a31df2024a1de26a9e1db8bfe61d9513f81d7d7cd01d76ac901d633ff11d3f08bc1d0a3a7d1ce46e4a1c39ce9e1c184d191bffd5ce1bd76fe61b967bfc1b8d75511b6070f41b42b3201b27dec41ae87a1c1ac5990d1ac1cc541aa4219b1a9bcb651a78c2ae1a01df6619b2c1e6198d349a192b8464
  | 5, 3 => 0x34bf801134a9f59734a66de0346696973459be5534378c8633e6f46a33abd58d338843b23249646f3209dafb317754d5316e128031589db2308fc807308bd77b2ffd6a342f7803b42f4c351d2f1fdc6f2f0c5acb2e9e576c2e97d6ca2e39fd572d6e99742ce8d9242ccaedca2c8e56282c065a2e2bb4bea62b33b62c2b1d565e2b0969f22ada45832aaa626f2a980e8f2a89b6432a40a0c82a1ddc052a096da629dc812f299605b3296ad3102908a1ea29084ea928c992d428a344a6289d45bd284d5be528250256280368ab27e79d7c27bb3d7a27a4b7f3270d52a326f40bc426d248e72674056226356e1925e938fa25d6bd6125c08170258b60162561d0b8
  | 5, 4 => 0x429d7ff64216d5ec4202696241aec00741786e4c41709ad1413a3cf64111bc9440f9240140f43e7b40cc3f6940c7f81c406d8eb140549a10401d119f400803a63fe20f973fae92fd3e63842b3e3ea2183dbc026e3d4662973d1b52d93cbf1a733c8ed4053c6d305a3c64f3ff3c6241b63b8d1f933b3f226d3b01e0723aca53653aacdd583a8c6c933a600f1b3a461ec23a2053b83a0e67f539fdcd8239f2d22739de06de39c21b5439933fc43989bb783982549639636a9c395cadf93923d7a238baf3f3389de4d63895943c388efa403872319b37e40ed837d791a237cdac3c37cb0bb636e6cef735cded6e35be991a35b919d33547c11634ed943a34c24f33
  | 5, 5 => 0x5206decc52059abe51e4245751e0a0f151974cc4518358eb5168c01a514a792d5140969f51216fc95104b26d50af715150789f0e505d9e734fbbcedd4f8e41914f54aac04f3209e14f0d5ac54f05282b4ed21afc4ec4511f4e37f1b44e20ee124e19e2344da95bd14da6397b4d75d2834d412f9b4c5488884bfff5e04beb2c564b53d98d4b3660154b0abfb14a60f0364a5261f24a2b3b3248d98d2248c8d1cd48bf8f0748161abe47b76a064711e7e146dede5f46ccf020467acf96466de13e465e01164658d65f464daa6145a9e69545816c3d44c3948b445087a74441741443e2c35c43d4b3f943c6e2b5431acb0d42f3ac9042ba94be42b148b742a2cfca
  | 5, 6 => 0x625bc2d8624ed2d96244d278621aebcc6205955561f19aa861e295b461cfa01e61bc3b146170150e6111cc29604253e15f2826b05f0495f55e9c13515dfdb1e55ddaed665db522635d6f381e5d58da2b5cf5e6c25c2dab805c1b230a5baa24265b7cc9f85b59a0cc5a2edbaf5a1fe3eb59e07bb95998481d58dff60958dca87558ada9e858a45d57584ef93057bc97225783801a574fe458570040bc568fb98c566b470e566754ac5644c3cd561b405655fb87a6555b0e695542b4af551f453a54c287d3546f07f454190ecb53e22a0c53e1931353dfb5a953b48541534180875320991a52e6e60c52a319c4528ca9c7524699ac52405941522e5fb8522df90f
  | 5, 7 => 0x7379789e734ee07272f02fba7278461371e5d33371d9ca24719a1937711bddb570c5d2cb708412a27020bf3b6fb851eb6fa7c9606f4516946ef9e6b86eb7d21a6e34ed966e30df2d6dcde3076d3243436cbdc00c6cad3bea6c65f3b06c600bd06c2f9d496c023ffb6be6772e6bd719466b8ce89a6b325d686a80ba8e6a242e3169cc712869b2182269824dff695476a86946621b693013f4690b0e8268f7093e68dcbd5b68d1633c68b67786682725f467db3f5b6788c19867750f77676650a66686b87b664df9b2664192d265fb554b655ca6526557d1d46540b9bf653667d8650e548964c1d5486473dd4c6412aed2634cfdd062ff172a62a3e95a62756175
  | 5, 8 => 0x844c3687837ca4e9830abe4a830522dc823d008982267b7c82001a5d81f4be878174e6088138775081385c3e80c5ccfc80bcb4a38087040e80320d5b80145ab98003d6977fe394417facc1fe7fa525df7f8637f67f792f2b7f5694c67f13a9ec7ef2b1a77db5f3b77cf5670f7ce5b7f07cae6b907ca255a97c8bc7947c7a6ab87c61a92f7c02f8777bc92e6a7b5d0da37b2a6cd07b0e3e0a7b0696927b042c2b7afe5ceb7ada268179ee8a667934c0c879194a2f789e64dd787662f278549047782e51cd77a01b7377744a497766597e773260c2770910167706425076ed86bd76d8d6d77694385076817ae0764bff5a7647d06f75a0be3574fae991737b6301
  | 5, 9 => 0x97d75a559729a00d966158f7962fbd8a962b0d3f96110b4c954e0a99952ec80c94fe5875949c274f949733169401d67693fa0fbe93f81db193b53beb9381202b93599fdf93383d5893198db092eb25f5927bba2c91b07a8890f5561d9062e75d9018814a900e3b218f5db41f8f2a59478ec84c0f8e64d8b78e5ac6d88e131ba08de370768dd036418dbcb5b68d44fa808d339c7a8c4b059e8c424a4b8be7e14c8b96ee168b84ec7a8b80a4718b7a1ddf8b6dc1508ab8a87e89c92b4289a717bd8964ee6c88fd42b788edaa39884985dc880fb7cf87e25139877dd67a8774d75a8744799e87117db586e5c8e686c4d4738682769d85c2188785582f7b84ecd35e
  | 5, 10 => 0xb4790c38b3bdf515b3abe9edb368c3f6b30c4dd2b3054767b27263c4af7dccd2af7648c1af730a30ae8bb86eae638d51ae507ae9ad8fd1a5ad3d1b5fad2bfdebac6bd0efac5c9811ac4ee0cdac1ef315abafcf86ab7b83e7ab669892aae558c6aad31096aa90545aaa11d663a8fa33a7a8d2f61ba8cd4367a842bdcaa7b1e473a7a9febfa74b4e07a6abe5d2a66ca15ea65fa35fa4d071a4a39dc2f9a36eaaaca35a46dea3280ca2a25c9da2a257d0b7a2237292a1f91fffa1ef992ca17dc170a0e33179a0571e1aa01229499f1bc9179e7939849e5ee7609d2d44349c442f409c3a29b39bfa67369bb7af649b4e8277996fa02699585121994d3bae981b98de
  | 5, 11 => 0xd2794313d1912341d16a7515cf8b410aceded5e3cd151de0cc457999cc311b24cc2c4f65cc192bdbca414cacc97afe11c9503065c94a0ad8c93a6a13c9289dfbc90867c5c8fba35fc7b5f2c1c66924dec63f2b80c5d38c23c5b112dec5a7f557c549449fc4dad68bc469a2eac285cda4c1951374c160cefdc0d4be4ac0660ca2c02eba7fbfcef857bfbb63dfbf7f3721bf5cb327bef102dbbde071e7bd9841f5bd687110bd5e83f1bceef385bcd36dcbbc9db6fcbc60b320bbaa0d38bb82f89bba986848b992861bb939d9cab9384cb2b933d563b92ff5feb863494bb8049893b7376393b715b9cbb683e30ab67adc98b64cd340b527fd2db4fad3f5b4ebaa9b
  | 5, 12 => 0xff9fb31cfc106384fbcdb597f97af72ff6722d6af4eff3a7f4990dcaf145ba99effa646eee9b564aede4cfe2ed8d9164eae49fa3ea70c77ce92860b3e7fb4921e6a5a94de67e5741e59e8e73e541a629e5216d49e5068094e3e339b9e29bd5ccdf3e2f54de39f0a7dca0a585dc41f4cddc0051badbda7165db9a0ac4db287118dad05673d8d12a01d709fa91d5d9cb53d58d9f71d56905a4d3c25cafd38935b8d3561ba4d3259304d2c6e24cd2ab1cb3
  | 6, 0 => 0x7078c8106f6912806e3302006a3336406914e4a062eeac4062ddef5062560370609205705e78f8405e3f4b205cd459205cb228a05ad69bd05ad12ac05ab386505a6a92d05591ac5055117fa054eb9050547f8750546a8390524f0f50516ed81050f1fe604f2674204d5218f049cbf2104923a1304868c990454e5f2044df8760418dbd10402687303f36f7103ef1f7e03e5a2b903c8dc2903b5e5e903706fa7036e20e2031108be030b487202d33ab302bf7eb402acece402a508ad0275ba3c02714a8b02405ee101fa9aa101e9167001c7544601c6c19b019c3ad5019053f601765f100141b99c01373483012abd690106f93800e2d256007ae5d9000c03b1
  | 6, 1 => 0xf1920d30f1856a80f0fef980efa15560ef2bc500ef03c350eb215a00ea9e4e30e8576690e6aa20b0e661f960e5a00ae0e2f53140de61f830d6c80f20d2907280d0d0cec0cfe2d5a0ce438740c70b07f0c6f88b80c6442c20c5f4e270c5b2abc0c5825150c2763e50c009d6f0bf9a8210bd3283e0bd083430b92fe500b708af40b6453460b56f14f0b4834000b0a0d470aea80a90ac66ea40aa8b4dc0a95a9480a7476620a0a9cd009ec47b309dd977109dbde5109c1998109a6d7ae0984487509779ba6096106ea095f89210956e1df094eef6a09310e230928ea7208f0622408ea5794082c10f8082a76bf07fd1a8807dc0f9b077fc616075c66f7073774d6
  | 6, 2 => 0x153f005b1512d2af1506897114f4da8514c9eb1414accdfe1480a4a1147ffd38146104c314454e15143bf9fb1402f39913c855b413c4b3a81395f3d313956ce5139148db13563d921334392312f33d6d12ded36c12a6b888128ee29c128419db12816d0c1269e6c31252a74212512e02124c7d47122c268711f912c011d7222411c00c5e11a253e511830708116be93b11600bd7115480a6114779611135c0811133ce861133686e11173681111676801110c90610bb6602109d7f541092cfb31075c6b0106286b0101e5c681002e6fb0ffa7feb0fe7e4e10fdacc880fc480530fc44dae0f8bc18a0f766d390f75f1a80f4114950f3e3b1b0f31fd0e0f21bf68
  | 6, 3 => 0x1d01a1981cb848041caefa121c8402f71c754f6c1c72a2611c47f0511c40f2411c3613501c2ad0321c0bc2501b9bbe8b1b82312d1b7476cd1b4440d91afff06b1af01f9f1aad09c21a81b71a1a404ce91a23797e1a17a23d1a15326519fbe32c19e7e8f719d8845c1944d73e192aa2121929336c191152d919068ab618f9dca918bcd4b118980c11188d80e118885d7b18745ce2185ad8a418472636183ea319182837d117ede78017ce93dd17b57ff617a44e301797be3e1793cc2e176f767e174a07b61717040516de645816a25f601675c5e81672e91b166cbcf91666d590165524d6162990ae1608f2b315f9788015f9365b15ab004515817d0e15538b3d
  | 6, 4 => 0x257eb0c8256e45e7256c33882544673c252fb56b251240ee250d82d024c6cb15248b1797247b97d0246dcaf12442449f2427b09b23cc615d23aa56bd238f27d72378e504236db0a52358b0d5232ff032230cb778227c09672249cecd221c849221f554c421ed411821e1ae2b21d4889f21a8f6e8214a018820f25c832096ae6e209059bd20555e162011469a1ffadeb11ff5542b1fb4d6d51faa59dd1f99c42b1f9664851f8b2de01f4297af1f3d0ddf1f38fc161f34a9881ee1a9111e87e9ac1e5417921e48fa021e48b7d71e2248b51e0b75dc1dfbc86f1df6e4fa1df1f33f1dbce6a31d95d35e1d718eed1d65dfe01d61377d1d197de81d1225ba1d0762ec
  | 6, 5 => 0x2f8f29322f3fda462e84b2882e7f49b82e68fded2e3fde392e21d4e02dbbf10a2db911722d75a4bc2d0e05722ced4b822cb60edd2c9918c92c7dccfd2c74ddda2c65c5a42c5b71452c575e252c4504f72c3a9b8b2c19f4872b97ddba2b8ff6062b7ed27e2b6dae482b62a3b82b5891d92b55f7af2b3f102b2b10927c2ad412d02aa565382a9ca23b2a0c203229d4cf5d29aa03b1299a26c22984e25029846500296ca59d295090ee2943e0f628e31e3128c3e9ab289ef640286d092628656f4e282fa2af27e07bc527598e4627586755275468662742694826d95dbf26c3185c26c0626926b7fa8b26810270266b80a726117e5d260f6e3d25aebe3c25a317f4
  | 6, 6 => 0x3868db9b382308a73794aa80377e4b4837657a4837528ecb374bb4ca3712da7f36e88b2336b429c7369908bb364d22af36160fa335ac59143599c8e6358c57e335615de435595093355028483545f85d34edaf9d34e52b0d34d6177a34bf801134b7e5b734b52b0734abe53a34a8d382347a28ff3479c87e3459aff034578658341b17c6340c7ccd34031f4a33f8d5a033e6f46a338b31d03380696e33720f1b3363cfdc334162963301974532f05ed832e0446b328d09d4328b44353287de02322400e03217dc42317c376831589db231430c2d30ead96730b07284309e63f73068c0673065fbb4304ef4653040ff022fe40a7e2faf08c92f9ed8a72f8f7511
  | 6, 7 => 0x430da72643039db142f5735442f132ca428f1aa5427fa411423fd15e417025a0411a626940f1f83f40cb0621405811df404ce245400833023fef88f23fc98de63fb1ed673f6ffc893f559bb83f3f59393f3675c33f360f1a3f11fd153f05d96d3ef4434d3ee689ae3ec17d593e37d6243d62badf3d1c16903d06ba2c3d009e5e3ce3a43b3cac98fc3ca83e843c9ed6ea3c71ffeb3c5ec4613c5b08ad3c2260c03c0b18943bf5c08f3beab4803be97e813bc5734c3bc3a3d33bb03fab3b8c48053b64f31b3b1305bf3aed3f413a331df53a1af7bb3a0c62d739ce456639cd876839c16f5039b21cd839a88661399827f2395badf3390efd9138c4e09438b2ac61
  | 6, 8 => 0x4af830ac4aeb452d4ae8de084ac766d44ab3e80d4aa5e2bd4a9118094a60f0364a5ba75d4a3096964a2f7b1a4a1515604a01b15449ff8d324904eab548f0e1b748e3e2ba48ccce4f48cb8ba948853202488497fe484c9ea9482b45f94809862847f8849f47dcd74c479f329a478e65414713693b46eedbc446ccfb7d467afffc46767127462d8d3b45fb4db545d317b145cfd48945c2882c45b8d22945a9e8d845a50b4d4594e29a458ff3f2458f8164457466f9457123d145570f3b453674cd45257b094501f51444c4ad2d44aea2fc44a7c9c0448ccbfa44460e5c444346c644265af9441764c1440ee24e44099ede43ee50a643ec13cd43e4960e433ec291
  | 6, 9 => 0x54a275ab54a0567854946b435492f4d25490d7a3544d18e25441a5c0543b5dac5421a0ce53d83d4953d5b01c532a9c3653139173529a37fc5289d02751cf3806515c361b515b11a050c0dddd505750c15049aeca5019b79950158e6c4ff1ba344fcf38c44fabff654fa482f14f9952e04f8a1fd64f6def254f6591ec4f33f0ce4f1d21af4f0776204ed689d54ecd458b4ec4511f4eb238e14ea829a04e60c0d64e4c2e494dfb0d224ddc67114dcda6e44db493984d89b8a24d766ac74d74c1dd4d566ba54d456b1a4d3c76bf4d0dd1664cf5759d4cf109934ce4c50b4cafc6704c9490604c8e8f614c3ec78c4c09470e4bff603e4bb825e74b4a3c294b1298c5
  | 6, 10 => 0x5ea560e25e8116495e808d765e62866d5e52d1185e4a318a5e21dcbe5df502ea5dd5dc2b5d92ee595d6f381e5d0e05ab5cd9a9d95cd1aec05ca835075be405725baa24265b8977475b88c69a5b76b8005b4e17775b2ca55b5b22d02b5a875e125a681b715a36b5d35a33ed005a12a580595dcf5f593749b25922aa56591698c3590234f558daf84958cb729158a3843d5888f590586e75c2586b889357a5101957a2c528579e90ae5795e1da57842bf257465f61574216ff5736a2a35703494d56e33db356d4262c56a6bf96569daebd56888b5656848cfb5636ac865631d7bf55d9794755cc70ec55bacd45559928b055985ce55561144c552406c1551a4e9b
  | 6, 11 => 0x68eac4f468ad2aaf6838ba10683282db680672f668051db367f9105867e83eaf67d3d22367d36fa267a2e65c6788a8766711cf2a66a00e7c669a74526692eb0d662809666621603a65ce7f6865ac7140659de61265430de1653e3486653667d8652004106515684f6513c231650bbeb0650808fe65024caf64fabca164f42be764c593d564a95846648c8d7364004f9b63ecaf4e63cb61956391a14e62f8a4c862ef375d62be0cb262bc2c9962a98c3162a5c058625ef248621a1eac61ad5ccc619e0c4a616fb6d6610858a460fb85df602cbd5c6005bb5b5ff845c55feb1bbe5fea92455fc315e75f9562395f8585315f7408825f3815095f0a77245eea21dc
  | 6, 12 => 0x71e73c0e71d8081171cf1c0a715e81e971409811711ba77470c060507085eca77028496d701a11fe6ff6e6066fa8e7b46f8c34cf6f765c076f73486d6f723fe96f496b4e6edfcb0e6ed47dea6ec31fc96ebd57ef6df7c8646dedb3126dcde3076dbcd6be6d69e5cf6d5e26066cf64c956ccab9e86cb430156cad3bea6c5d9d866c55b9546c4c28046c2f9d496c0aab466be58edd6bbf10366b95c28e6b43e6cd6b24caa46b201af36b146f5d6b041d1e6af923606aeccdf66adfe9d76aacdc066aa024d86a9840066a876be46a3065216a1e383269979b57698d4733695f1585694e8838694118a969393e0e6921a5eb691012f5690b0e826903742868f89e63
  | 6, 13 => 0x7b55e1427b2a6cd07b2253927b110f677ace9d2c7a8c63f97a7cad1d7a4fa6eb79cf0a1b79ad3780796f8eca796c6bcd7961ee367912d87e78e479c878d5dad778bcd549788d0285782e51cd781c2e827816a0b577f1352d77e32820779422d4776f1a04773db903772ca78f7726337776d3558a76bd8a8c769833c57650c8ac7623231a75f4f01875ada372753368ee7517cdda74f66e2e74f495aa74e8e1f874b91d2274a3baee747a3f0b747577fd746a97bd741eeda773eddef173bc7e26738ae7aa7352e0c77332181f731e7f04730de49172eb9d2572e50e2a72e27c3a72b1ae6f72a604c0728ff02d728a107c7288d3f17276daf27268d5857236b8c9
  | 6, 14 => 0x89d3a35a89a5ce7a897288e3896938c98913d82b88b9c3c38865eb9488343d62882d0dcb882b52e387c17e8786d81e7786d3ca0786aeded1868d437185f44cc585ea269085e2051f85cd759f8594a311856ec4e7856e9e10852721da8495373c845691e4844b04f983ca7e8583bbbd368379f8b2831b47fa827b89de81b541e481357f028101299680e5914180e31f068087099f807ffab4804c014180352dca7fbf1c007f8ae6a57f6599de7f606b487f27a6f47e70497e7e360ef47e04ab477dfd07d47dfc07137ded2fcd7de4049a7dbd3e257d0b19837cde413c7ccd4eb57c89a2f07c61a92f7c198fe07c02f8777bfb5e1d7bf065337bc7a4607bc15fc6
  | 6, 15 => 0x97237b6b971257e3967956da96639a3e95c6d10f95c0773b9554482e9508321d94de42f894c309e09469b7db945364129444640594027b0093f36aa093a78e1093a2cc3293906f86934496f89322696b92c9522c92bc0a0792b58a0492b18d5a928d270d925a06a5922c566e9138de54907db2ff9038a7a5901c6b0d900e76629003ac318f854ce58f54dadc8f40fac68f01360a8e9c39338e756e3a8e150b9b8d72c5c88d7250948d2925da8d2297208d1690178cff9f0a8cf50b338cd8e3ec8c965a7b8c6f73bd8c588b1c8c4e98658c4362358c38421b8bdc57f78b86f96b8b81b96a8b7f2d768acac1b18a6e833a8a64f2ca8a5697e38a1e1d6c8a047f32
  | 6, 16 => 0xa7a95faca7a4673aa77e39e5a7546644a726e17ea63beb6ea61fecd9a61fb6e2a60c24b1a5e164faa5d6dad3a582f11ba50cae9ea48f7901a48e133ea430c849a41f5e37a3c0589fa39e7dbfa323d1d6a2cd635da2436531a1f3c0a6a1da27b0a1b569bda189c791a106abf2a10508caa0c96075a0c2dd0ca0679c0fa02f7e999fd0cde19f96cf8a9f8c5b059f7059159f4ab4dc9f0141979edbc1f79ec2218f9ea82ca99e77176b9df17adf9dd753109dc571129dc2aba69db77a2e9d7535329d5cdcbf9d0520529cc008899a9ecbe79a272de599688b0c98cbbc4398c55f9498811315983faae898383dbf980a892697e14d9f97b4a2c697986a6597895f56
  | 6, 17 => 0xb9341b68b8f8fc61b8da458cb8553a6cb841e99fb81f8b0ab80e6c0eb7f7d923b7a6f664b7921374b785fd33b775f8e4b76aaa19b7686052b6f43948b6a8623cb69fb3f2b67d9390b67a6c83b641033ab61bbbcbb523afdab479dde1b3059859b2fea175b2f5888bb27ac599b25b149db2515aaab24e1caab1d5506eb1cdb218b16070ffb148f920b1131ba4b107ec5eb0c2feb3b047d624b016595fafff3aceafcf9014afb5e774af781b73ae98a7faae937152ae829618ae2a9f83adcbeecbadc80f66acf55686acade7ceac64c932ac4f3716abb780baab02731baa11d663a9591c09a931a825a924bcaea900d718a87f19a0a862186ca809fdc7a7e202c5
  | 6, 18 => 0xcc5aac27cc380fbbcae8ae21ca96c1fdca64f439ca064381c9f928a4c9a57ac7c98f45acc9629271c94a0ad8c89c762cc887f9e1c87a4a87c83d3a6ec7fd4eafc7de89b6c7097340c57e2f84c552615ac5405e22c4ff5e1bc49f93cdc451c309c412109cc40b0599c3ba366ac3780a13c36b6523c35792acc344b8bcc331b6dec2456a57c1ea0bffc1bebc18c1bbb059c1489750c0e51fdac0a2949ec0866f22bfcef857bfb332bebf2f22e0be0b409fbe04800fbdb63097bd937b42bd3a03f2bd044132bcb8bd20bcad69a7bc0d0b68bbd776b0bbd5b44dbb87dd30bb3ee657bb35fff6ba812fe9ba6c9c66ba48734db9d8ae23b9bca21db94e14d2b938f644
  | 6, 19 => 0xe901e5fee81cf689e7fb4921e702f0b4e6c5136be5f86c53e55af2ade52bfc6fe5112b25e46fae44e45c47f4e44e5c69e33d85c7e3260358e2ecdce2e2e95e6fe2d7d676e28be96ee041d2d1dff5a6efdfd07442df0611b3de4e3a7fde00eed6ddca0a6adcf4ca40dca2c892dbced990dba9ac01dba36c55dade377fda9639bbda83fd7cda254cc4d92069d7d8d4ca31d80b1c2cd7dfd7b4d6db8641d6b36c94d6ae2d59d4c75028d49b026ad477dd1fd4360881d414f4e4d404ae6dd3b21256d3667cc4d363aaddd2f84e60d2a1d1a6d26c8d5bd26527e7d1b60784d19e543cd177c44fd1330e04d09503c6cff7cfbdceeafb6dce2d033ecd694369ccd95a70
  | 6, 20 => 0xfffee542fdbdd7c3fa18ebdbf9eb8545f8a4b593f686fcc4f66afed4f5e2841bf5ab74e9f547dd36f52a7533f4eff3a7f4a4ed55f3b91edef30ea9ddf2ed0811f2b2e1e0f1a4d52cf1462474ef1aafdeee5689a9edb2c75beda6239cebf14dd6eb4fb84eeaadceb4ea893fc4
  | 7, 0 => 0x2dc3c7bc2ce64b1b2ce410e52c10fe662a3149d128f2ca8b289b38b2286d092627770a212673c9ce2548fb58253422e624fe151c23bc3fd22329fa632306141d22f5885f2124bdb421232dd12100ebab202c3c241eb71bda1e68f14e1e4218c01e1e6ccb1be1f9781bb39d141ad67adb19876df1195f74301957d9d618980c111886e889174486b61717584a16da2179152d73481444a9b5124c7d47121598db1201c27a11e7cd94119f7c541075c6b0104f97020bf45c850afefb050a8bed6d0a2114ba091b8bef086f3c19081de5f407b25e6a0569d20e05304ddc044e667703a8090002ee9daa0205d3ff01fcf09001eba07600abb66f00a1405b0091c189
  | 7, 1 => 0x5d490d725d14cb615cb0fdbf5a663c11595dcf5f58c7264158bee1c658b947c5588db3be575860645755de3e56955d3e54dbe82e545cd50b51b16e514fc4bec34e47719d4e0f42f04d8eedbf4c1c455a4b29f2c94a751f1f4a19f4e549445596479898e7473ecbde472a00a445f44f8345ab9a484508b67344d0662e444e756c441a245643fbf3be438ca306437d8b7f42ca8537429514f94149bbcb3d6b66b03cfa3ba43c7605303be43ee63b1a2ded3b0e8a8f3ab958783aa0a12e399ca66b399b0e05393df5b338d1056b37bbfe18358d480d337cde2a327c7d04327939dc3226d5213139f6ef3120cccf30ecac192f9ed8a72f1459e42e496aee2e227874
  | 7, 2 => 0x928b07269138de5490eadd1d90522e0e8f7c96298f6a6b898f59f5068e9142a78d170dcb8cd8e3ec8b7f2d768ab6b04b8a64f2ca8947884588bbe233868dd36a861f6ee983b3fb71831faa8c7f3f611b7f346c797ed29f3b7d41b43c7b13a5737acc46037a1ea62279bff56a799e708676ade485761bee367610a8cf75a6680a758981c77435e8ff7276daf271b915307192843a70235e056fba6cfa6f52180c6e66862c6da1da9f6d7c93306cb46a0c6c6881536b07f9c36ab349886a0f53d06952295a6921a5eb690b0e82690374286877cb86683282db6762bf3a653667d864c593d5643375bc61c1332d60f092d460d834c35ee01e1c5e11b6335de2eadb
  | 7, 3 => 0xf2b528b7ee3f4a8ee81063c6e72101e6e5249f21e2cd9f8adff51e1cdf966d64de4e3a7fd8b6a7a5d857ce59d7f91da1d74161eed614e71ed5b63666d543b5f3d389dde9d1191397d089c182cc47a547c8ec71bfc72d62cfc70fd321c6a98a84c57e2f84c13e1e8cc0c3c02ebeff6a1fbe2129a2bda7e030bcc31c1bbc569538bb4e45bab70e598cb60b817eb4e69fc1b4d3ee5bb42d447bb2ca1feab0b46aecad8e852daaa6de28a6e0c42ea6821376a5e25b97a4b57573a3491945a323d1d6a3098e65a0c6a72aa0771928a05639b79ed5c8239e0ad3b09dbc80f79ad404d699574d2198d9c96598be557697c4fcd69775679496f744c99696e22a94c1b63c
  | 7, 4 => 0xfe0448a3f908b37af8d43880f68c5e80f66afed4f62dadc8f3d1f12d
  | 8, 0 => 0xe335c3d3cc9e836fc50133acc2be4c71938a298166c80b75653667d826460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1802080020480038c0400001a042900800410100e301000080900a6020000000014414002a00405180800540080e301ca082090808020000000000008000000020881654c0048c1401000000000420e0000000000004002a8200318080000014c0204ca1820918080200000001044172a2002420a008000000000003000000000000d95210122150040000000000020000000000005ca990091928039520012205004000a00c05180800411000a301000280301c6020010440038c040000000000038000000000000
  | 1 => 0x208144020000050038804000000c071008000014002201001a0091026020000090008804000000003083800020280e301000000000a2040000006028804000010a6410200145320c4301001880918a60200314c4008c04000018a62100800020488130100000000142080035081200c04000000007082000000000a107000a22801c60200000001044100064192031808000000002104000002081c4020000002018804000301407180800902440230100000080144020000000320410006a82440980800c53100a301
  | 2 => 0x101440200254c4018c04000000407100800c1048c0301001a84080c602000009131080400649a0429808014434402301000004801c40200058d0214c0400000004008380016244c4301000006481c4020004410018c0400001880110080080048813010012a010146020025402038c0400000140710080000324812010010a821926020000051008804000002003100800d134002301000000010820e0005406028c04000a80c07180801500080a301000000010a2080031491310c04000000c011008000004406201
  | 3 => 0x2c2081c6020001812204c04006499001180800d421402301001a84281460200524d0204c04000b1a04098080091304c0301001080910a60200254c0008c04004a9a020980800d504885301000004800c40200254c0038c0400401020318080000340812010000c010146020001802038c040000182601008005524002301002a20101c602000000001441000000a005100800003000e20100282428086020000084038804000100c05180800020180e3010012a6001460200000c83108040048920071808004104840301
  | 4 => 0x1aa030146020035406038c04004a988071808000a048853010002c4281c6020035081028c04000019205100800161000a3010002c2001c6020021484038c04000002464900800c41400e30100000028804020000091300804006a1020118080000000491040002a2801c6020025504324c0400a8990601808004004841301001aa010146020000080008804000b020071808000021402201001a26800c602000008130080400489906018080000204802010002a4801c6020032012324c04000008202100800161040a301
  | 5 => 0xa2020000084018804000019203100800000004010100000680144020000000310404000018a0310080000324c820100000020144020000081028804006a122201808004134040301000000201c402000004110080400001a003100800163000a301000004081c40200000c40288040000122011008005114002301001a84888260200000c8038804000018807100800160400a3010012a680806020000005310804006a10a03180800953000630100000648044020000040038804000a92003180801502040e301
  | 6 => 0x2080440200000c40188040000122201008000000081101000004088040200000c10088040000080011008000034002201000000801c402000001230480400000a2071008000000006101000004290840200000000284040000122031008000021406201000004000c40200000d01048040000008031008000000006104000006418040200000000104040000024021008000000084101000000019220200000c00188040000000640808000034402201000006880c40200000c0008804000018205100800003000a201
  | 7 => 0x908040200001003248040000024621008000030406201000006890a402000000031440400001a242100800004108120100000028084020000012214804000000060080800002000e20100000091024020000100214804000012207100800000440e201000004888240200000c5028804000018a0710080000414c0201000002098840200000c80088040000208609008000020402201000002001440200000c5008804000020a641008000040484201000006890240200000d11048040000190031008000000002101
  | 8 => 0x4288080000000c1101000000010020200000001044040000024629008000020406201000006081c402000010132080400001a0021008000034440201000006808040200000000384040000024209008000021002201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xc0002e0b000580c150a04c1612088401e0b07034180b0500000090401c0c050200c0401
  | 4, 1 => 0x381a048681c1b068682619
  | 5, 0 => 0xd0a8520c058a04e010584c100b058004c2504840482311084401f0f02c240c0e820160b
  | 5, 1 => 0x60c4180815024340800024600005848580b0402c022f000b8182a168041601040b05608
  | 5, 2 => 0x1e02c003b1d02c16390482c1612000cc1808000e06e36058d46833190482c2a000580000
  | 5, 3 => 0x582c1001000207e080009c100c0b0102c15000a0022f1f0306c32048f42416118885a20
  | 5, 4 => 0x2391816082284800442185810080000000390408816360582c160b0b0048441040048001
  | 5, 5 => 0xf8bc160e0487c2a36260f4100c05820002d2582c944305858262d249201628090e81808
  | 5, 6 => 0x168307801000306e040f82ca63e290000051058589a50059340416058049e00271346e4d
  | 5, 7 => 0x131684449001646c0b12960160b2695ca80b111582408040a0100c05954aa54070b01801
  | 5, 8 => 0x30c20b3002c341f0717cb00b2f174020b1417010090596c18080582c1658040308213
  | 5, 9 => 0x2f82cd06730004cc0c00020ca163202c240c058302c280b030c600060300000058000062
  | 5, 10 => 0xa9c400090605800700a9bcdc08129b4006c058581609140dc5a25129ac1649099a85069
  | 5, 11 => 0x1dc2c2f0483072761b85816243a82ce80835004787305848103500800187205888005d
  | 5, 12 => 0x4002cfe4d1c9f802003e82c167c16858f6392d1e816162a8f0100014000f2462b1e05845
  | 5, 13 => 0x1c858005f1b8a104132e858580c058210e57431f4742d04a1508090582cbe83412047215
  | 5, 14 => 0x2a054b8160422d1400042242c2f060b46e0b1422010000902016120b030020c380389a37
  | 5, 15 => 0x488d87a150082c261f0082c12901aa3c1c0b238051c0111848020b4682ca02d0b000248c
  | 5, 16 => 0x2f9741698268042c014b82c160b4b254e23e4a020341217a4c102d05848340c352481228
  | 5, 17 => 0x168bc6a0b478a016280482c4c9d0608824234e02c169b4d0e532901687c101300848000b
  | 5, 18 => 0x58583e0b060201615168e0160b090001616080582c161c0a016084f8313c09008200216
  | 5, 19 => 0x42906a132086858435182c1201510bc163c1697400092b068ba2c00031420b5010cd408
  | 5, 20 => 0x54138100900020183510004246f481b886000429c8e650b024003c53294340c2d82c161f
  | 5, 21 => 0x3516126470a8a8ca0b32000baab05868100b062a8723c06048160b090b55201058205a0c
  | 5, 22 => 0xd2bc081f011801200570041647508b424160597ccead2e82c08020582c1816040b5582c
  | 5, 23 => 0x58b010165a85918b4062302c0b042cd4a090485816b25883016b0358054809260045e0b
  | 5, 24 => 0x4030e8090580416400d02c5a0b5c02d6eb31682c5ab20a82c9a350b0b410b404ad95e2d
  | 5, 25 => 0xd2c8020804824168f00134160b
  | 6, 0 => 0x48057c2d0b2407cbd2b805241f0604818bc5d80474160405802ba05ae5543105824800b
  | 6, 1 => 0x90242a4d4802024b2058582c160b3005a2a5b0206c6857804e65a168f4122d5f9981000
  | 6, 2 => 0x1402d882620059860b610a0800905824184d0600016090b0f01228608305e160e82c020e
  | 6, 3 => 0x65af0102d65021922f4902d900b430242c080910416c742021320b63314a6080005816ba
  | 6, 4 => 0xb020125a5c82c162a060dc2c5f0433810090904810cd0582016090990d98b81302c7a09
  | 6, 5 => 0x15025a23d0404816161b02c120968314620b0587416cf5682c3a16058482441048b40208
  | 6, 6 => 0xb482c0b05849aa0b26824161200859a8090b0204c88698481608690bc581f0b0041036
  | 6, 7 => 0x90b416700b02cbac10982416086cb60944c5c04962d70b098802f48025ac0b0b020920b
  | 6, 8 => 0x1b025bc016e92402dc3694412db178fc50920482c005a00020cc0b6987410cd143684608
  | 6, 9 => 0xe824be2d5c0bcba09090d9b4c3150d80016178f43a080902c5e0b0602418df0595c1008
  | 6, 10 => 0x402054e30482082000b388129204ac9c0e12002c1216678202c092486920e00002c5e09
  | 6, 11 => 0x139742c080b0202c0b048995aba2f82c24d10402cba0b0937cb42d26b79cae404b54da16
  | 6, 12 => 0x2e82c10a21b075a2df6f8041601238587e2f0002c2c09730f57a0b1182c441609058e601
  | 6, 13 => 0x17804122a0b0042c01248b1d2081415dd00804b48da92058b46c4117849b0950b17c16e7
  | 6, 14 => 0x74174120b1e85802d45b360a6010997c240b2e9b5b8c86810c1016043502cc60b2bc1290
  | 6, 15 => 0x2412280082c120b268241231059c016ea0b020820b00848b4a36182c0240150a81209
  | 6, 16 => 0x4025a2365702d46d361b8016ec1eaa424eb048bda408090241001040055a5d3680458aa
  | 6, 17 => 0x58246c5d29b34100904bbc10c6008f00008770042ced0582016097202c6201750241012
  | 6, 18 => 0x5a482cb109031e240049c0343100240163c2d02c16f073058126a26bac1290059c01299
  | 6, 19 => 0x5d97d9e0b04830ba0904874160c06380160b05ae02ce064374000b04848ba5a698b45009
  | 6, 20 => 0x770005eed1107c2ce7152ec1008510a0b4082f9341216059745a2209024121d382c9e486
  | 6, 21 => 0x7c82cbe5a05858baf80602402d314025eef604858161d05bd59a0b04bd1e6bc04b301690
  | 6, 22 => 0x4a88d2f70b34012fc5d0245008090057eba0483016fb483c1a8fa0485812317982d081a
  | 6, 23 => 0x7eb1016d20902d76f92687c0269132483e0b6db4c185f0902c2412590011026738e81001
  | 6, 24 => 0x168e8e02f05935fefe058a824f16396812fd7e858160b150205a3938000104d04b8190ba
  | 6, 25 => 0x4974620914088024104c0016aa18858020b0584810091f02dc05a57025525f753782488
  | 6, 26 => 0x2010122f82e04082e8f1a6490582d8616043fc161605ae5862d8140562080095db05f
  | 6, 27 => 0x4934101f0582c16c5058241231040581703041349a096702cd2a30083016120b2c81616
  | 6, 28 => 0xb02194080585a08092f82c105d058205a0b0fbc478161682000160497c9a5d16ab41609
  | 6, 29 => 0x620f58000340202cb804b5d62b20902c1001483e01212168583af70582dd25f5b2bc2c3e
  | 6, 30 => 0x18bb02c0b20a1164db110582c31269996e0959820440b090042c0b48025e00b62825e036
  | 6, 31 => 0x1417c5016058242c080082c16120582c2cdc0582416122f82c12167e82c9ad20b3f0120b
  | 6, 32 => 0x16825b2f54800416c8058b42c2a7e3c1a61616830100904020102d5882c2cd70582c1208
  | 6, 33 => 0x8305946010b048be08048257c4d59349e22c5702c025d15020020b4538012c8114141209
  | 6, 34 => 0xaec9a26040241612058582609092b4be5d058b4beb22eba5aeba0034c2cfe63b282c0b
  | 6, 35 => 0x6982e0e16058581008048bde2ae05ae05e411f82cbe272e935520b0b254161a09005ac2d
  | 6, 36 => 0x251a52aef5c0fd70276e02584c684000000100264100c5c004164004360101226a5424c1
  | 6, 37 => 0x5b485e085b2bc120b2504994c5751347ed213b809a0b00c25760809134540004b9c5062
  | 6, 38 => 0x4c94c124d7f2e0dabe73c06022d5513002a20905812bb7b02400012682416085f8242c1a
  | 6, 39 => 0x5bdc12287faec12012093417080b265c4b8591a4441604c0c122f132c5650409348e692
  | 6, 40 => 0x2c124d0480012093484816010495c16012682c122d09025702a091341001
  | 7, 0 => 0x6931c12d47d2e812e05d02c10120b42d90e06e34812c80482424c50438178d4643821408
  | 7, 1 => 0x81408160b6931c10e07d02e04fa0580617020b31dc0127ab4a04e086ae98f0c63b819009
  | 7, 2 => 0x6a371c1027d321c10b048242cbc04315b8d286c082cc7092f1a8ba04b2a140104be9a8d2
  | 7, 3 => 0x482d8aba04b4a16e00482c1209092e978f504b218e08700242c0986048120b7d42d8abc
  | 7, 4 => 0x5d380130d62b7010c709428160970025a4ba04349c00904b49b81204b81c00b04b81910a
  | 7, 5 => 0x6900412095e02614c85f824120904af1f502863d5a50a6902df50263b4a04ca6a0481209
  | 7, 6 => 0x63b71750a70371790285315a5028638024e062b15b8090482c241270371f40969429b8ca
  | 7, 7 => 0x48498ed2852e9a50204825a5020434a04bc7ac09a4c56904a04d281314160b810241009
  | 7, 8 => 0x4098ec5690260502
  | 8, 0 => 0x12090482412090482412
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 8 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 3 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 5 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 6 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 7 => checkCutEntry dom_41 roots_41 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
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
private theorem z4 : ∀ i, 0 ≤ i → i < 96 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_896 : ∀ i, 896 ≤ i → i < 902 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 896 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 902 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832)) (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896))))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1054 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1054 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_208 : ∀ i, 208 ≤ i → i < 222 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 222 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (1296775000325423102 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126404__k11_aux

theorem PEqualNP.Outside.V_meta_126404__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296775000325423102 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296775000325423102 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126404__k11_aux.upper, PEqualNP.Outside.V_meta_126404__k11_aux.lower⟩
