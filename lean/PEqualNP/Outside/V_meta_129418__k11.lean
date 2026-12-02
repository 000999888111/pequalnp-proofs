import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129418__k11_aux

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
def goal_41 : Nat := 0xaaffaaffffaaffaaaaffaaffffaaffaaaaffaaffffaaffaaaaffaaffffaaffaa
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf0fff0ffff00ff00f0fff0ffff00ff00f0fff0ffff00ff00f0fff0ffff00ff00
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x22ff22ffff22ff2222ff22ffff22ff2222ff22ffff22ff2222ff22ffff22ff22
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfafffaffffaaffaafafffaffffaaffaafafffaffffaaffaafafffaffffaaffaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x72ff72ffff22ff2272ff72ffff22ff2272ff72ffff22ff2272ff72ffff22ff22
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x727272ff7272ff22727272ff7272ff22727272ff7272ff22727272ff7272ff22
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 32), (40, 8), (40, 32), (40, 41)]
def r1sG : List Nat := [0, 0, 0, 40, 40, 40]
def r2sG : List Nat := [1, 8, 32, 8, 32, 41]
def mpG : Nat := 0x3f
def pool6G : List Nat := [44152935417857]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9a38feac80d00bcb4435cab721b54d72
  | 4, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40400000407030000000000c0000000f0300000202c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x869c20e066883
  | 4, 0, 0 => 0x1083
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
  | 0, 0 => 0xff81f8e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7b4575aa1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 8), (0, 32), (4, 12), (4, 36), (40, 8), (40, 32), (40, 44)]
def r1sG : List Nat := [0, 0, 4, 4, 40, 40, 40]
def r2sG : List Nat := [8, 32, 12, 36, 8, 32, 44]
def mpG : Nat := 0x7f
def pool6G : List Nat := [44152935417864]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2ecd3e785c1e5a4376d40751135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2020000020310000001100800000008004444000000020200000202001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x529a84d466883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39f001c060f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x19d589aa62a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 32), (3, 1), (2, 10), (2, 34), (3, 11), (3, 35), (40, 8), (42, 10), (43, 11), (40, 32), (42, 34), (43, 35), (40, 41), (43, 41)]
def r1sG : List Nat := [0, 0, 0, 3, 2, 2, 3, 3, 40, 42, 43, 40, 42, 43, 40, 43]
def r2sG : List Nat := [1, 8, 32, 1, 10, 34, 11, 35, 8, 10, 11, 32, 34, 35, 41, 41]
def mpG : Nat := 0xffff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc0c1b9e55617cfb5
  | 4, 0 => 0xd27353d9c01780ecba27dbcb6b3b80c84baf04f14b5faed736d2b609
  | 5, 0 => 0xb1a546b788bebc24859934fd54429f0f4d45e4874c77250b36835fef1ecaff54
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050000050500f0000000ff0f00000000a0a00000a0ad0d00000000f0000000f00d0d00000d0d00000000f0f
  | 0, 1 => 0xa0000000a00f0f00000f00f0000000000f0f00000a0aa0a00000000c0c00000c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21332103
  | 4, 0, 0 => 0x5213cb84484604a2894521745876452144
  | 5, 0, 0 => 0x528475c528455284d552846505287452b845058464a52845
  | 6, 0, 0 => 0x52844
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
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
  | 0, 0 => 0x5b3700ffff00a4c8ff00ff00ffff00ff
  | 0, 1 => 0xa400ff00ff00ffc8a400b6f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b3638adf8a4e4c938a4c7523ff6075b
  | 0, 1 => 0xc440fff6c000fcede08036f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 3 => 1
  | 4 => 8
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe73036a5
  | 4, 0 => 0xdff3dcedd27c8c12c9c8bca46e96973d4ebc09e14144b9063869959f2071c0ae
  | 5, 0 => 0xeaf21b61cb178e05c26cf6d0bda03d2abaa424b4b4f5a5f54f517d913869959f126ce0d7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a1000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xa950
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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

theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 0, 1)] (by decide +kernel) (by decide +kernel) low_44

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 32), (3, 1), (2, 10), (2, 34), (3, 11), (3, 35), (4, 5), (4, 12), (4, 36), (7, 5), (6, 14), (6, 38), (7, 15), (7, 39), (40, 8), (42, 10), (43, 11), (47, 15), (40, 32), (42, 34), (43, 35), (47, 39), (40, 41), (40, 44), (43, 41), (42, 46), (47, 45), (47, 46)]
def r1sG : List Nat := [0, 0, 0, 3, 2, 2, 3, 3, 4, 4, 4, 7, 6, 6, 7, 7, 40, 42, 43, 47, 40, 42, 43, 47, 40, 40, 43, 42, 47, 47]
def r2sG : List Nat := [1, 8, 32, 1, 10, 34, 11, 35, 5, 12, 36, 5, 14, 38, 15, 39, 8, 10, 11, 15, 32, 34, 35, 39, 41, 44, 41, 46, 45, 46]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [6799051391276]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 5
  | 4 => 81
  | 5 => 943
  | 6 => 1222
  | 7 => 271
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8a8a6b80895fa77488f3c3b45a53f3e34fee60aa
  | 4, 0 => 0xb4d61475b4673ebbb1fe3cefae8a8252a95be774a8c9cd1aa336aa009f3e2d739f3c109c9ab88b6095ff75bb8b361cf4891920eb7e54a56a70f8ef806ebfd1bc6d6f1fec6d4be9856ba474736b874f146b05840d664e2ee060ccf0c05ed2d85c597d904557c7c117545c25af535196d74f91ccf74dae48e74bf0898c46d9d116469cbaa242d2e78c42502ae740564bed39ee5a4b39ec438039d2ef46388a4ee237a6db6d379922343775266936b0246136a11d5c30392bba260a2e1b25062dc21f53d80a1eb889d61c8394471c21048b1bf3f40c1630ad53161ba2a5150f188114cdf6351480707313c4cba412090bbf0f3d16490d1aee5d0170226501288a2a
  | 4, 1 => 0xfc13243eec845b71eb416869e78ab6b1e3bdd939df5f5ee0d78d7ba1d0a192b1d0327374cc19dd56c9a05024c2e7562fbf0b506abe86f572b9c5092db95999b1b682dbba
  | 5, 0 => 0xb07ba0b0aba712b0a78a5e60a3fe60b0a17185b0985cd82096fefef0943d7c0091261530909eae90830136f0826caee080723c707aedd5107982f4207613b20070ebb2106eaf23b06dffeb606cfb0b9068004b0067ae5440677a300066b3068060f104005b830b005abc54f058d2d53056b8507054a20c904fe1827048a54490483d834044c81c00410b444038582d5033f92d50322a40f031079e702f8e22702f267a402cccc8702a7021d029341d2027d7f9d0261d5e1020b8c0502034d4601d9c42501b21a32018b43c301875ae5013b49ee013807aa011c9b7b0116fa34010f0d2c00f83cf200ef531700e9336f00deb14600d3f5eb00444460003396c2
  | 5, 1 => 0x156f8c22155dd38c1519f23214fa890414f33ed914b5c8ed14a20c0e149a1db61485a1d31414782f1392415f1302aa5412f8586f12f6678712f13c5012bc085112aadbc312a9438c1298b22712808ed6127b13df124e988112349bc51153ea4d1122905710ed789b10e772c910d498b210a7d7ad10a09f69109f08bb103ab46e102acd441001f6ae0ffdec780fa4e1410f912beb0f7c48640efdf7e10e6eb22c0e523bf10e289ea40dff56a70dfdfec50da5ca4e0da56eff0d869ae70d75c6a50d6f869b0d314b4c0d23b8f40d168c860cf7a48f0cf157e90ccc34f20ca9d8200c8a5dfa0c2022520bc317880bacef850b894fe50b8613500b30aa260b1d2be6
  | 5, 2 => 0x1ff8f9501ff3f5e91fdd88dc1fd1fb1f1f9c9feb1f9691bf1f4113551f24119d1eb167371e9dfa931e7a0a021e7292ca1e5ff3d91e5d5a711e1969f51e08c9d51df193591dc51b581db676031d54ea421ccaebfb1c5dbda81c4945351c15cd761bef262d1bef046a1bc878a11b9b8aaf1b8e74b81b89d7b91b5ba35c1b2b5b2f1a32ccf51a1f66f91a000bae19fcdcbd19b9d9c51997e77f190a04e218eeea5618e7ee9e18b6b351189c8d67184c3ccd182e7bb618076a6317fa774117ef172e17e721b417c851ae17ab88b01787de84176aaec41732911e17206782171b2ca317039dcd16a826c31662fa5915ec164f15eac5ed15e562ab159c431415830703
  | 5, 3 => 0x2aa891842a9fdfcc2a98aa272a916f9b2a2958d92a02508029fd0cb629da644229b25a47297a67ca292897d42926e2d328da5bb828c69fc828c4072e28bc154928a97bba289bc9822881d49d285995fd28457c622837be2a27d80e7127c3688c27a68432277eb7aa2750eea82741b372270282e326f47eb626cc64cd26a7fb25266794542660eaf225de69f025c0c59c25a904f72575575b25214b822511afce24e1e76024c4ec7724a791cd2480aeab24752ba22457411d241c32f823de555c23b637a82398b6562350591622f4247022df78bb22b875c0227876fc226a6d25224cd0b3223e2b5e21cebffc2156b495210628d820af5366202407ad1ffa3fc7
  | 5, 4 => 0x35cf688835c3866135a9fed3359c6bfc357e76353575eecb356bf99335418908350fb5ad34a8fa4934a68317349e1330344a4a5034364e0234298d973421d2fb34128f54339f551133794f27336e2a713355990e3347f02232fa4af932f616a9329991773282cf1f31a61a253167b20b3153cec2311e7c8030fde50a30e4443830b74f40303ca4f2301532342fbe3e1c2f347a6b2f32efc82f2513772edbca092ed820f52e7c0cc22d6211132d5d21af2d523e8b2d4357332d3131152d0d630f2cfabd4c2cdedcaf2c96c7252c87aa792c4b1de72c1659ba2bc55ec62bbbe97b2ba5f6b42b9c47322b5d9bb42b4191052b18045b2aef4ab92ac2f55f2abd0d67
  | 5, 5 => 0x401344be3ffb04be3fac78403f8eca543f7af98d3ef3637a3eea7a0b3edf04fa3eb2e9083e5b70ee3e4638303e440b563d4190ce3d3a1c6d3d0fadec3cf2b6033ce6f3663cb93f9c3c604a8f3c57ec4d3c3f2d143c0159a13ba7039a3b8399cb3b79126f3b734f633b66e1033b38d83a3afb54533acf56263ab8dd0c3ab00c163aa5db073aa58fc03a7562253a6de9a73a604a323a5b7fbe3a1409b13a0d956539eabb32399f3ba1396237693943e6063913323a38b2a61b3882886938743bf3385f3e0b38116c9c380e883137fa89c137cfa57d37b7d046377acc0e3779a446370e17a8370a847a370910bf36fe711a36e4258f36a7bc4a360bce7435d894d7
  | 5, 6 => 0x500d447f4ff88c3d4ff70ec34ff3026f4f56f8494ee39bf74eb6746a4e7e3d654e64177b4e1de5924d70eb764d3b867d4cc9c1d54c921bc44c8293554c4b2ef64c2ebe254c081f7f4bf0c8534b89be7a4b70d6e24b6b4d144b5b4a364b108b224aeca9e94a2ebf0f49df523949ccb01149a552dd4994283e48f9531e48ca42b8486cc17847fc25d947c3799b47b5f3f04757306146d394db4659b1d0465417d64640b7824615ee9545f2b44045e0b65945aa913a4561a61f4544dde1450979f244c450b444167faf44044ad64402aee8437f064f4364f677434a85c2433ccf3642edd9a642cfbf764292bb3e41d1fc75417f6c2b4131e2eb40ad79b8401ee69b
  | 5, 7 => 0x5cd4ca3d5cac89715c7707875c56dbd35c2875065c08987c5b29be9e5aaa92445a9b05045a592bf15a4c358d5a4838bf59d615c759c5cc4259b022cc596caa6a592f36995917e32a58d1b14157baf84757b67e1357a796bb578f9802578ccc81576e0a165763cd3b57356377564a2fd8562f720f5617b810560a363c55c1071455c0836455b73c8c5576a821555e512755286d7155239acd55214cef54f4929954e5787c54676dcb546647995463ff0353e0f4095305172652ea7da152dc17e052d5d85b52c744f752be8d2852bdd58552b05ca752a8c4635266575f523ed5f4522572b151e9e088517be457512699d45119d11f50dfec9d5020020f501173d5
  | 5, 8 => 0x6b66c37a6b63f6106a6483c76a5e42376a1066276a03e3ba69434482691d232268c1bfab68abd422686df0ee686ab7a3683ffb3e67a724ca677425ca672f3c1f66e98d07666599296642e90d6604c405657af8e3655b3d69652f3f1464d9641b64a12d16647502c7644396d663e63b936393db276383e38c63418423633cd9d0630ec4ae62f8bb2962ef96d26261d7ac61f2cbb861dde3ce61d2412a61c728a6615c7f9860be64646021cfb4600963995fd49c0c5fc496ca5fbbe17b5f68ccfc5f29d2fb5f162e655efc603c5ee0e14c5e9b634d5e8295c45e7105ce5e6e5ec25e495eb15de6694c5de2f3505d9f98855d8652bf5d59669c5d2a25055d1bf1ea
  | 5, 9 => 0x804b40df7f87adde7f4012d37e3c17a27de550b57d9b50407d0d0c607cfd9eed7cf0d2ad7cee5b907bb7660b7b62d56f7b1b024d7a6686877a5b7f1479dc3836799468d478e73368787268e577cc86e2779fc605778cd88f77866bee7764c7f87758e1097706e0ca76c7ccfa76ae0b0c769f6c767695ad4b7692fdad7648f5f075e7867b75bf89be7545c9b974b310ab7489d136746c4e62745f7e0d745cd4d47459b965732dd1827304514c7300590872bf649672a1b57e7280c9b072239368720a774371dc867471cd5014717a9c0d715fd1207137d46370afb3426fd51f796fd2040a6f8f03926f878b436edabc4e6e948a656da4d87d6cfefc6b6b95306e
  | 5, 10 => 0x923e919b921e65e791f0db6c9175744a90d67f7090605f71903679c68ffd39298fb8caa88fa480ac8f3da3a38f056c9e8ee0e1688edc7e418e351ee78e2645ea8df81aaf8dbb0c5f8d3dd9768cd96a688cabff418c4e67248c391ff78c1586e38bd6185c8ad4f3d08abc1cad8aba8eaf8aa860bd8a9c84958a592c0d89f235da891920eb890a443588d63fab88c4a52f889b9c9f884aa8d4881d00f987edb94c87b16a9c87571850874010af86db470f86b2773f86ad3eb38632d954862de4d385c0165184b26bd5846d022e83fa885f83ad2b2a836439b58338758a8326349482a043018252628f81b7eab9817852b4816e58538142a452813860f680879235
  | 5, 11 => 0xa78c522fa52ade42a4cac60fa46822baa3b50192a3ae2370a389c412a34cbd4da336aa00a1e0d841a1ac6508a1a4b44ba1a2df11a15cba82a0df0c5ea0b23352a0a4915ca04bc603a025cc4b9ffb44ff9ed08dea9ecb2a7a9e0785529d7a08019d7443c09d24afad9ce3bf1f9c7f000b9be306029bcc4e199bc410a89bb6189c9bb0ed5d9ac85ad59a627e489a4c37829a1a3e22995b653b9897df97980bf84a97ba55cc975b50a796f9473b96a29e9c95f4504995e45a7c95b5aa36957f657695375a039529b1179511dbe0950461eb94c8c34f94b9dda394accc5694a5277a949fa599947de280946823429411956c94102a3c93d2f9cd9335ea7e93040a6d
  | 5, 12 => 0xbbe3b852bb61998cbb10f78ebadf1643bace50eeba98f63fba8ea418b8c63622b828fb69b826c896b8103f44b803c7f2b7eb53d6b766b95db70a2e66b7009656b6a589a2b648bbfcb5fc7588b5be9703b573e3b0b54d8de5b5393358b52a537db4f925abb4b79950b4a905ecb403a1b6b3acdac9b37259e7b278e0fbb2473682b232b73ab1ef3dcab1e904ddb192c6ceb15eb976b089803fb054e557b0197097afbd72d4afa56e64af95bf2faed29235aed141b6ae180052adfb2fb5add2219aad6b7f6fad4d0e09ac759520aba4d9f2ab92cfe4ab8006afab3614a2ab31d18daaa7514fa9b2939da9a53a90a9a4525ba94e2350a8415598a811796da7feac01
  | 5, 13 => 0xdcd3ba28dc6f1c38dc595c5fdc537d52db589a81d9be8b32d975ad84d92e2da1d82120f5d7be46dcd6610df5d5dba21bd4e219fdd3569990d32de4d9d2f24b3ad2a59520d2185e98d0a192b1d08fe4e9d0160e99cfc32784cfa3faf3ce7e52a2cdd79f57cd2d1e17cce90f2cccbe7582cc6a28b0cc3bc332cc19dd56cb434be6cb30b2decaeded73caeb70c8ca4c7898ca2a297dc9f69d47c9cfe914c8e1517fc84797e4c82fefd5c7fb12f0c73cfe5ec647458ac5c4c33dc452063ac3fca8fbc3bfa4c3c3137e1cc1eb248ec1bf902fc1a2f660c12c12c1c105e83fc0d31113bfc82a41be776ce1bd1f7124bcc2d896bca2d123bc2688a5bbf56ee7bbf065a0
  | 5, 14 => 0xfed67952fdd37ea2fbe861f3fa680d44f9b3ae9cf97d61cff94ff966f92659b3f8db0830f8726b74f76a8074f6f39cd5f6326582f58c4e4af46e5faff2f48b35f2962a05f1defa1ef0b23562f09ce816ef989d35ef38102aee10724fec9c7c70ec0735e8eb1517f9ea31e5f7e8e05223e88f9754e7ffe450e7b08ef1e75f2c6ae63faf00e5e61735e5dc4954e5756f6ce51e5ba0e438819ae410f34be399abaee23fe04fe14790c3e0f95ba1e0acfb84dfbb7cefdf917adfdf876ded
  | 6, 0 => 0x7f629de07a9937607a08cec07644e8507332a94072d68fc070c9f3706c7cf5b06ace8df06a1f4e506922bef0681b73105ff9bda05eb91c205d34c2c05abfe720574b3cc056b8507056137be05427a1e053fdb7b052001fe048f422a048b9165046b55f7044b1edc0433aeec03c82c0a03a57166038afbb3031928a90317c1290313110c02ccca4002899bcd0284d67c0267dace0261291e025a0a1d02453cdb022a85e8021b8960020b8c05019c759f0162288e014fc6f0014a4a2201487c40012b00940101d65e00ff8a8d00f83cf200edfc5c00d9f5fc00988272008d2738007e1eec0079cdd60072a9db007238fe005fddb9003a0343002ec5c8000c61f2
  | 6, 1 => 0x10927b5d1042f0a0102112421015036d101459470ffda3820fec85670f8615460f780c640f6108aa0f4949640f3319780f31366a0ef839870eefa05b0ee44fe20ee21c980edfcc400ecf7e430eb85bf10e76891a0e523bf10e10540d0df09feb0dbb5ba00d9bc4600d955a9e0d7490d90d560bd60d3ff6870d11beba0cc53ca80ca7ba850ca0a5620c678d7c0c2e373e0c1d021b0c1b28770c054bfc0bdc0e820bd2f9590b31ea9b0b2c56a00b0976900a470ddb0a19af1f0a00665909d1063809ca2f7909c790d609bccdf40985cd820968ea90091e23a408fee58c08f80a7c08ef83cc08ecc81e08bc714b0888f35c082d3bb0081f5db6080edcf4080e9778
  | 6, 2 => 0x170419d616dcb76216d645fe16cdb30516bb06c916aa420d16934367164ec707164444d7160e5ffc1603506515f7a3e415dd75ef15b6647715b2419a1597c8971583070314fd410c14cafaf914c61f7c14abc546149a1db61485a1d3146885d714681f1214523209143f18e6143561611411d724140cbb9b13ee7a0413bdfd7813bb62d013a40e0d13a093cd138ce2621377275b1365a9b11337fc171304ecec12905b9b127edd32126bcac912695a65123fce6e123eef5e1236a64c11f929ee11ddc13111d7edf711c5dbe311b4b5e5119c997211958b27117b9b0a1176efe11155c0941153ddcf114fe565112f477a11271c1c1109b8731108d4d810aeff7d
  | 6, 3 => 0x1fed9efe1fea80871f1afa2d1f1642061eff3c0d1e7858141e027fad1d7bf64c1d43eef41d31ca8b1cfe882a1ce5dd711ce265bc1cd7ff681cd0dba81ca526cc1c99b7aa1c8306d21c774be01c7437ad1c681b641c48d4981c353e581c2407c71bb657f01b6569cf1b62cb2c1b5bec861b130ee71adabcb61ad010b41aae3e671aac3c611a74ad3d1a3969c51a05ec0819fcdcbd19e066be19d207ad19a62aa419a38235197e6ec9196f1ee6195a4f7b19592c1418f440f118efd46d18dd5d5318d472af18ca193a18b25ec7187760011870e8211849264d1845b2d318285c88182849281801c43817da7452176af61b1732911e172f4eda17206782171b592b
  | 6, 4 => 0x28399f8b280acb372802d1d127ff330127fa0d5127db42b227d68dee27a684322758644b27421708273e742e272ff804271899b826fb0a1426ed09f426e2ef9926c1736c26b56b0e269c46d526990491268119bd2665e051263d5ade2620933325de69f025d7dc9125d550ac25914ff9256ed3c32565c5342554b7cc2541f2a8253929ba252878ec25157a3825013f4b24f3264d24f087aa24a6d43024a2698f244a992523e9c98723af131b23a1512423941d5b237b1c762312c33d22f97e82228bf9692278b91d22761c7f226ce6bf225dc80d221f3f7a2208163f21de4b0821cebffc21b05b8f2168edd52156b49520f4c3bf20c8034720ada2c320976a3f
  | 6, 5 => 0x33392e533327d38a32f67c0032f5c2e3329b1889328eb19f32731c7c321321f3320b45b1320acca03169ae3c315cb0ff3128655e30b0a52a30a95f28307a356130748fec306555bd3051f0f930378bb43003566f2ff5e56c2fc6f8942fae4fb12eed2ded2e0bff712dfb9e4b2d8b6c982d3fc5182ce4118c2cde324f2cddf67a2cd3ec302cb9a6c02c62f80d2bf828a82ba742a72b13ed9b2b016ff42ae8c2a42ad6e9632ad312412aceb4f72abcfba12a7de32c2a1704bd2a1652222a0b91be2a044a0f29ce8d8629bd076e2995cecc2988f4a62985826129783d0529636cf128fd051928c5b9af28c2e10028bd821a28bc15492876a68328725cfc28543e85
  | 6, 6 => 0x3e2222b23e084d953dec0ade3d8a30413d62e2613d430b043cf49b233caa2d903ca7f3e73c971ff33c63c1153bfd31913bec054f3bcfeef53b734f633b6df7fb3b43e0af3b3508fd3b26d2b43b133f0539be870839b70d0c39ad88ec399112ed398e77db39677f953953dfe3395285c7393b917b38f6a34138d3f7d838d108ad38bc57a638b920b438b2c7b9380afe1438013ab937e301db37a4360f377e315b3779a446371896cc36e4258f36dcd79e36a852593643ef96360bce7436095fc935c3866135385a85351e7a0c3511a85734cad06c34ab4d63345c71753443f9a434355a5f3434a24b3421f46e33ccde0933b7384933ada9fd335b4c803354ba3c
  | 6, 7 => 0x4abc2d084a9de9164a9409a14a8da9904a584a104a4ec00f49f357ec49b4f63e497f39b54970cc8e493c5e8248dd25c248bdf19b48836b2b4832244b47e8534847c3799b47b283f747afdf30478beee1473cbb6646fe4fe846f6d18e46ea479546d2e74c468c8c23465417d64625a08e4600a70f45c9a95745c70ab445b071044508c8af4457805f44543b6644363c4044141c21438b956f4344c98a430718c442f49d6e4299dca0428fccee42779dc84242f882422e010e421b371641b6074f419d3de4418ef73741792011416ec69c40f974af40ebb18a40cf1e21408255f34078af76400e55bb3f5f5bc93f39e39e3f21fffe3ee302ef3e6ec0e43e26948b
  | 6, 8 => 0x56fea4e5565c683055a2a075556ff8b75532f47f54dfc564544ebf1b544194165407ed0953fe834353f5799353e0f4095355081e5329f937532164365309da0c5300379552f0379e52b15e9c529ced27529ada1452988ba1523ed5f451e1c3e751c9750c51c8754f51c3ce22519e13445142afcd5134d04a51320364511cd19d5119d11f50524d505035399a500e42c14fec73a84fe91c144f9553574f8101e84f45f8dd4ebf8eaf4eb6746a4e7e3d654e67a4954e2b8f8a4d70eb764d6c54754d3c18c74d23812f4d20e28c4d03dbba4cf47dc54cc207954c921bc44c77a0fd4c6898b14c5b16774c13a43c4bc470c14b38b29b4b02de1c4acd791b4ac36010
  | 6, 9 => 0x630cc18962f8bb2962bc853c629aac9e62915d7862657a41624f7c2e61e7607261dde3ce61b81805618ee9e0611226aa60d17c1e60b0b3e260aa20de605ecf5b605650ce5fc496ca5f93bc3f5f8491825f7f8cde5f7a2cb35f5d58e05f3bcd5b5f207ad45e7105ce5e5e49815e495eb15e220fea5e0f9ac35e09a81d5ddc3dc15db8f9c45d97614c5d85d3ad5d5fab175d49bd7d5d2340435cbf74155cbe457c5c73d6645c6f85395c63cc8d5c5bffb65c4b1eb35bf7c0a75bade3035b3ce16f5b29b3015a95b0635a8c2bac5a698a7c5a6795f759a5a379596d4814595ca21b5959fbf958ca0bdb587b05df583b8ff057a8497457a7a92157733f93571c6460
  | 6, 10 => 0x6f577bd06f2f09a96ef6a50c6eef36216ea190fe6e80aac86e4a127d6e111b0c6df6530a6d9cfc3a6d91828a6d53679a6d13ab906cb81a816c51622b6c1616c36bf8d9506bb146436b876c5b6b8547cd6b5ba5a86b0e92386b00bbcb6af061096acfd23f6abdef546ab95a526a9871416a51b0296a011eab69bf521969a63b1a698be1a8695f579669361a1c692d96de692178bd691d232268ef8a2e68c366726886623a68759f9c6861c5a5681479506810cf1c678e6168678dbf6767513ada672990e867243b136718a584663472cc6629bd616568e88e6523195664b442cf647f4e04644396d6641b4c9463fc7efc63edc54f63691bda633e846c633683f2
  | 6, 11 => 0x7ccd03947cb2de357c9b1eef7c4fcf827c1ba1ea7ab2745c7aa183087a79758e7a2360f27a0b477f79dd126c79ba6d77796b07bf79564fa87924cee478c106e578b806f378b5aef67832213a781629a27764c7f877523be4773930c1772f819276e1241876dbe08576ccd83976c17a0076b337ae7679407f7654268e762b546675dc194e75cd8f6675a7813375736e6b75347fec74e6ade174b2041f74a7fbdf74881f927400abab73cc67fa73a625c273a09e0a7372dd2a733a260d7329465972f1ddfa72afd39072a4887b72620acb722cd1ce7228993271cc713371927016714ca2b27147175070ebb9107064e6977050732170006a376fd51f796fad27b8
  | 6, 12 => 0x8928d2178925e04088da7bc088875fbf886df9358864773b8842abe7883135b588256d5b878f4a5787659d58875718508723b39d870a39e186d4e74286257356862489c385dd8c0085c016518564d6d18556609f84646a22844ea7b4841f889084013ee583e9d73483c2805583bfebeb835da4d38338758a83369b41831acfd78303109182fcd50682b1966b8249247e81daba45818a2f988180a3e8814820f18143d521813860f68122d44a80f2c1f080bd0e77800b11c28006dffd7fa6dc4d7f3856a27f353db17f012ae97eee6efd7eec798a7ed408037e92fcda7e5114ff7e35b85d7e0903eb7e07ade57dcffa457dba2d867d7833cc7d472ac47d3d6451
  | 6, 13 => 0x9750f7ba96eaefb596e9dcf096ca129096c0ce07962b144795dc025b95d0b47b95a07ec5955b465395510287953b45e19533a296952673b094dd9d5393a89849937d1429934bd77f9343c7c99323895992f6779692ead23c92e681da92d4c15a927d8a189244fbd892425d35923e919b922389ca921e65e79151d39f910a11bf90d7c11790d1eba090c472b9903fdc74902dcd7c900a2c4e8fcd28168f64d83a8f21860d8edf865c8e4828b88e3be9d98dce9b868dbd94928d87b7a98d73380f8cdc54a18cc457bf8c6ccfb88bead2528be4cc038bacf8b48b0a6e048aceb8458abc1cad8aa10d388a9f430f8a877a328a5cc5678a138ca889f7fbc789c0735d
  | 6, 14 => 0xa64b7abba6257e60a5facd3ba54475bea50d899aa4e38ca9a4d65e63a4c4559aa49f9f11a4718de3a45f851aa3ae2370a32ef5efa2db35a4a2c8285fa2b25658a289c070a2376973a1ae4700a1704155a15cba82a11b12cea025cc4ba00bc0bb9fdff3589fd7adf39faef6e69f24cbf99f0c3b679ee902d19e7e1cc49e7c41ac9e723cc89e01c12e9de6a8149dc749459d888d099d3204329d2d29929d0d29209d05eff19cf79f539cb1171b9c7db00a9c1938909bcc4e199b7fcd1c9b77b64a9b72a5109b5ae3819b4ff8989a40ff0099bdccaf99abb96b995b653b993f93ea990507cd98aced7a98aa4ed798a9a456982961c097ba55cc97b7a722976f46fc
  | 6, 15 => 0xb548be64b50bf282b501b4bbb4883016b47c2ccdb47aa019b432214ab3f37802b3ab3601b37fd439b31a8f04b2daa725b2ca0451b282bf34b245da43b1563b22b0fa6adeaf1d4772af170be7af10de27af054224af02a381aee0ccc2aed2323caec8e120ae0ac472adfa6a99ad9adac9ad675019ad5297d7ad4ada1aacf73a6bacaf3a10ac72b583ac1e24faabf2de7aabe0abb4ab957832ab8713d2ab8006afab4c8ad7aad60166aab48bdeaa652c20a9a53a90a96dafd6a92730e9a8b555d0a81638a2a7fb1289a7e86e84a7e5cfe1a7db0cffa7d353e1a7ab6a4ca78c522fa7164987a6ff5e77a6fdba88a6e2e878a6bae610a6b40f0aa6a73267a693ac6f
  | 6, 16 => 0xc8be01aac7eccc91c791691ac73cfe5ec63a11c1c61d720cc5e40ca4c5d27ceac5c4c33dc559cacbc51f3eaec4f818f7c4d157c7c4c485b8c44398a1c3fca8fbc3bfa4c3c38d12cec35ecf9fc3052696c28be1d3c216282fc1b25c66c1557cc2c120ed84c047d406bfeb2160bfbf85dbbe921818be5c9416be5c4c56be0a35fbbdeb05a6bdd9819cbd7bdb4ebd3900e2bca2d123bc865b24bc24632fbc1dbcecbbf5bbecbbf56ee7bb69a65dbb45b021bb4454a6bb3e6310bace8f4eb9e8d267b9d11321b98a0a69b8fe2555b7fea5c9b7f046b8b7ebf731b7c60a63b7a24459b790b9bbb751b9acb71ff32bb70a2e66b6fe90b7b6d10f40b6d09dd2b5d0bb12
  | 6, 17 => 0xddf3d8bcdddb6fa5dda924badd5423e4dbed0874dbdb78dedba6681bdb414ac4da8bdfaeda87dbb5da270f2ed98186fad975ad84d93ab698d8faa5b2d8c3a632d8aed184d88fb273d7b58aaed79eaacbd775358ad70265dbd689bcd4d57680fad52d886ad463e80bd443cbc0d40006c2d3308068d3199558d2df0f3bd283abc4d27e94d5d1b3c4ffd0515167cff923f1cfd41006cfacfa1acfa8b546cf7af00acf785167cf5877eacf4cbd80cf46a469ce99db76ce7ebe67ce4d370dce09bedccdfbf669cdc2df21cdab16c8cd74a95dcd6970b2cc6a28b0cb983e8fcb716e96cb2974decab60f42caa52767c9a2c3eac96c1e64c932fbcfc8e1bb57c8d7dd18
  | 6, 18 => 0xfb0185acfa3c8bddfa1139a2f9d7bb5df92659b3f8db0830f7d8e8e5f78ba577f76a8074f71d06d6f6f39cd5f5aa9f47f51a4ecaf4070372f3d7f7caf37132a9f2fb56ecf2ef04def2e6fb38f237a8edf0aecf5ff049fedff0408d74efd795b2efc76035efb05c7bef989d35eefd69afee350ef5edba6b0bed738b50ec3aed02eb9f4f6aeb1517f9eb0a930cea66bb71ea55d396ea4fba2ae9475e4de85f04a5e8447054e7b08ef1e7873b77e545faaae532ced6e48203f6e43552a9e418dcaae3f4c537e39f6915e399abaee36264dde270c22be1f8f26de1f189e4e18de4a8e14790c3e0eb83bbe0c81718e00daee3df0f9110dee88f23dee43b32de26f9f0
  | 6, 19 => 0xff6a4dfefd8c1bd4fd51e4bdfd04d013fc8ef934fc6e2d39
  | 7, 0 => 0x29ce8d8629116a5127ff33012616333a254090942512194c242e517f23941d5b2302ae7921de4b082156b4951fab471f1f7033c91d31ca8b1be856001bb2d4161b845cce1b02b49f1af698e819fcdcbd19e066be176629e4175bcd9e16bb06c915d538f715118c4414bc681a14b23fdf14abc54612a2c9fe12550207117b9b0a11722359112d08c510c83845109e83bb0ffda3820f49110e0f4215a10f37dd2f0e5476780d2f80320c3ad85c0b101f8209c790d608f80a7c08e11f6c06779f4706619de20641460f062b20790612cec7058fe465057ad9f9055b765905427a1e053fdb7b0514ee4f049d523e0447b54c0352024a0349ac3002a51099008b727d
  | 7, 1 => 0x638866ec626ee82d60e5074d603106125f8491825f507eba5e850c2e5dd3d9705bb97c525b081aa85ac8c95f5a60222458bf552d573077e954ddcc1a5406ddd2523ed5f4522bbfd45224739151d38155517a5e2a50cb25784f9c2c004f45f8dd4e9c2b0e49b9123c4970cc8e47fb747d47669837462662154617139e45e89c5643aa6ef042c4c11242be05b7413b5f0540f974af407063f93fe1c5723d1f024d3c699caa3c08d0233afeaca0399bc38339974ba338551ee13654b14c3645a90035d42d943587aec6348c761633196ed132dabc31316976a1315a125c312b9b142feb7fd12fddb75e2f41e4922e6961b52d532f8b2d2846762ac37c4c2a9fc29f
  | 7, 2 => 0x96c12d4b96ac9161964cb5f796166340958f6af2955b465392ce85cf9292661f90253ae58f6d2d8d8f21860d8cca83998b778fc189bd03a787659d58870a39e186e3004086d2489f855cdd6b84db3f7784546d548338758a832394b580538a1c804e88cc7fe9b84c7f3856a27ec1478a7d448c217cb1d1a97c8fff5c7c62342f7c1ba1ea7bde9db27a0a1d7d7946e4da78fd1a207764c7f87649e0077620d9db759fbe6d74b7e80b71992480712b0a596f37cccb6eef96c16d13ab906ce020e06b6a5fa76b4aab856affe4996a9a7a28697534116837ce9a67d2fe1a6779fa3d67243b1367219c7066c97f4066782f3e6631b1d6662cdfd1643bcb12638da07f
  | 7, 3 => 0xeb9f369feb07a135ea4fba2ae9f8bff7e9475e4de8d5bbe9e5543860e4e4d186e4de95fbe36264dde2d482e5e14790c3dd60eb97dc9e6a1edbed0874da8bdfaeda270f2ed975ad84d8bda17ad443cbc0cf73437fcea5639bcdb0a6fcccb19334cc33711ecaa52767c970225dc90b51ddc70858adc532dce7c400a038c2ce5cd8c28be1d3c066cd23bfbf85dbbf416c0cb98a0a69b8fe2555b751b9acb73e4428b7009315b4931f91b37fd439b2fcac0fafab1719ae73dcb9ae5961f2ab05233cab028499a96dafd6a91e7c5ba7a8cba9a6c673b7a50cf6aaa3ae2370a38c974ea2db35a49ee902d19da04c4f9b8f49e198fa57c198e7d3eb97945ce79727f459
  | 7, 4 => 0xffba396cff6a4dfefb710033fae6c8c2fa8c0fccf92659b3f7ce6880f72122fdf71d06d6f6a54d38f4d8388befb05c7bef989d35ed329c60eba23452
  | 8, 0 => 0xe9475e4dd975ad84d0d157b6cec1e1d5cb56f506c859f033a2db35a4983672418151f4be7f3856a27bde9db267219c705b081aa8578aea25517a5e2a3f42ac8c3c08d0233b576e7914f99a1c14de6d04058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffa000000fa0088dd000088ddffff000000008d000000dd00ff000000ff008d8d0000dddd8d8d00000000
  | 0, 1 => 0xffff0000ff00ff0000000000faaa0000faaa888800008888aaaa0000aaaa8d8d00008d8d00ff000000ff8ddd00008ddd
  | 0, 2 => 0x88880000ccccafaf0000aaaa222200002222f0ff0000ff00055500000555ff00000000fff000000000f0cccc0000cccc
  | 0, 3 => 0xafaa0000afaa0f0f00000f0ffafa0000f5f5aaaa00005555f0ff0000fff0f00000000000f0000000f00000ff0000ff00
  | 0, 4 => 0x505000005555fafa0000fafa88880000dddd505500005055505000005050f0f00000f5f550ff000050ffdddd0000dddd
  | 0, 5 => 0x50500000fffff0f00000f0f0ccdd0000ccddaa550000aa55ffff0000aaaafafa00000000ffaa0000ffaafa000000aa00
  | 0, 6 => 0x555500005555000000005555faff0000aaaaf0000000f555aaaa00000000f0ff0000fffffaaa0000ffaacdcd0000cdcd
  | 0, 7 => 0x5050000fafafffa0000ffaacc330000cc33f0f000000000f0f00000f0ff00ff0000ffff8d8d0000888805ff000005ff
  | 0, 8 => 0xf0f00000f000f0f00000a0a0aa00000000aaccff0000ffccfafa0000aaaa05050000fffff0ff00000000f0000000ff00
  | 0, 9 => 0xfafa0000faaa333300003333fa050000fa05cdcc0000cdccf000000000ffaaff0000ffaacc00000000ccf0f30000f0f3
  | 0, 10 => 0xf0f00000fff0cccc0000ffcc323200003232050500000505cccc000000cc0505000000000f0f00000505faaa0000aaaa
  | 0, 11 => 0xf0f0000000f0fafa0000ffffaa000000aa00f0f00000fffff0f000005000fafa0000c8c8f0ff0000f0fff0f50000f0f5
  | 0, 12 => 0xffff000000ffaaaa000000aa00ff00000000cccc0000ddddaaaa0000fffff0000000faaaaaff0000aaff00aa000000aa
  | 0, 13 => 0xf0000000fffff0ff0000f0f0f0f00000f3f3f0fa0000f0fac8c80000ccccf0f00000f0c0cc000000ccccf0f00000f0a0
  | 0, 14 => 0xc8c80000c8c8faff0000aaffcccc0000ffff00000000ffcc0000000000ff332200003322aaff0000aaaacc880000cc88
  | 0, 15 => 0xeeee0000eeee55ff00005555f0ff000000ff555000005550333300003232ccff0000cccc0f0000000f00f0f00000a000
  | 1, 0 => 0xf0f00000f3ffffff0000faaa050000000500aaaa0000eeeef8f80000f8f8ffff0000ffccff000000cc00cccc00000000
  | 1, 1 => 0xfa0000000000ffff00000505aa000000aaaaf0f00000f0f588cc00008888ff000000ffff00000000ff00f0a00000f0a0
  | 1, 2 => 0xffcc0000ffcccc000000cc00000000003333f0000000f0f0ccc80000ccc8dddd0000ccccccc00000ccccffff0000fa00
  | 1, 3 => 0xaaff0000aaeef8ff0000f8fffafa0000fbfbf0c00000c0c0005500000055f0ff0000f0fa0f0a00000f00333300002222
  | 1, 4 => 0xaaee0000aaeeddcc0000cccccccc0000cfcc050500005555fffa0000fffa0f0000000a00f0000000f333f0a00000f0f0
  | 1, 5 => 0xfaaa0000fffffffa0000ff00c8cc0000c8cccddd0000cddd555500000000505000000000faff0000faff0f0f00000f00
  | 1, 6 => 0xa0aa0000a0aaaaaa0000a0aacc000000ff000f0f00000c0ccccc0000ddccccff0000ccff00cc000000ccf0000000f0a0
  | 1, 7 => 0xffff0000ffaa055500000fffaaaa0000ffaafff00000fff0322200003222777700007777c8c800008888faff0000fafa
  | 1, 8 => 0xf0f00000000ffff0000f0f00f0f00000a0aafaa00000f00fcff0000fcffc0cc0000c0cc000500000005aa0000000000
  | 1, 9 => 0xcccc000088880f0000000000faff00000000fafa0000eaeaf0f50000fffffaaa00000000fa000000fafafafa0000aafa
  | 1, 10 => 0xf0f000005555faff0000f0ffff000000f000f0f500000000330000003333aaaa0000aa0000000000fafaf0a00000ffff
  | 1, 11 => 0xfaf00000fafaaaaa0000a0a0fafa0000fa00888800000088aaff00000000cccd0000cccdff000000aa00f0c00000ffff
  | 1, 12 => 0xfa000000ffff550000000000af000000aa0000ff000000aa0537000005370fff000000fff0f00000e0e0aaa00000aaaa
  | 1, 13 => 0xcccc0000c8c8faaa0000fa00faaa0000f000f0c00000ffccf0f00000fffcfa000000f000f0ff0000f000ffff0000cccc
  | 1, 14 => 0xcdcd0000ccccffcc0000cccccc0000000000f0f00000c0c0f8f80000fffff0f30000fffffac800000000ccff00000000
  | 1, 15 => 0xf0f00000fcfc22330000223305040000050405ff000055fffcfc0000ffffc0c00000cccc05ff00000000cc880000cccc
  | 2, 0 => 0xaaaa0000afaf8c8c00008888ccff00000033aa880000aaaa332200002222f0f00000fffafaf00000fa00faf000000000
  | 2, 1 => 0xfaf00000faf0faff000000ff0f0000000f0f550000005555f0a00000a0a0f0f50000f0fffaff0000ffff0a0a00000000
  | 2, 2 => 0xf0000000f0fff0f00000aaaaaaaa0000ffee050500000f0ffafa0000fffa88880000ff88c8880000c888ff0f0000ff00
  | 2, 3 => 0xf0ff0f50000f5f500330000003388ff000088880f0000000c0088cc000088ccf0ff0000a0aa0f0a00000f0a
  | 2, 4 => 0xf0aa0000f0aa050f0000fffff0ff0000f0fcf0fc0000f0fc00000000aaaaf0330000f033ffff0000fafaaa000000ff55
  | 2, 5 => 0xaa000000ff00050000000000dddc0000dddcf0000000fa00055500000000f0f00000c0f0d0d00000c0c0faff0000f0f0
  | 2, 6 => 0xfac80000c8c80f0f00000e0ef0f00000f0f3f0ff0000c0ccf0f00000fafa88880000cc88fff00000ffffcccc0000cc00
  | 2, 7 => 0xffff0000faf0faf00000f0f0f0a00000ffaaaabb0000aaaaf0f30000f3f3afaf0000afaaf0f00000f3f0f0f500000055
  | 2, 8 => 0xf0f300000000aaaf0000aaaaf0f00000f5f0cccc0000cc880f0a00000a0adddd0000ddcccccc0000c0cc33330000ff33
  | 2, 9 => 0xfff088aa00008888a0a00000aaaaccdd0000ddddcc88000088880f0f00000f0cf0a000000000afae0000afae
  | 2, 10 => 0xafaa0000aaaa0f0f00000f0a050f00000000f0f70000f0f7880000008888333300000033f0f10000f0f1fac80000aa88
  | 2, 11 => 0xfafa0000faf0fafa0000faff333300003322ffff0000f0ff0f0c00000c0cfafa0000fac80505000005000505000005ff
  | 2, 12 => 0xfaea0000faea000000000f00ffee00000000aaff000000ffcccc0000ccdd05ff0000ffff555500005500ffaa0000aaaa
  | 2, 13 => 0xfcfc0000fcfc005500000000f0c00000f0c0ffff0000fff0fff00000f0f0ffff0000fffaffff0000ccff550000005500
  | 2, 14 => 0xddcc0000ddcc88ff000088fffffa0000fafaff330000ff00ff050000ff0500ff000000ccffff0000aaff333300000000
  | 2, 15 => 0x50f0000050fffff00005500ff000000fa00ffff000000aaffff000000cc00ff00000fffff000000ff55ffaa00000000
  | 3, 0 => 0xcc000000ffffffcc00000000fefe0000fefeffff0000cc0000000000cccc00fa000000fafac80000fac8ffff00003300
  | 3, 1 => 0xf0e00000f0e0fefe0000eeeeeeee0000fffffff00000ccc0330000000000000f0000000fff000000ff33f0000000c000
  | 3, 2 => 0xaabb0000aabbfefe0000cccccccf0000cccff5f00000f5f000ff000033fff0000000a000fafa0000f0f0000f00000f0f
  | 3, 3 => 0x303ffff00008888fffa0000fff0005500005555ffcc0000fcccffee0000ffee0000000055ff333300003300
  | 3, 4 => 0xaaaf0000aaaf003300000000555500005050ffaa0000faaaffcc0000ffffffaa0000eeaaffff0000fcfcffff0000fffc
  | 3, 5 => 0xffff0000ffee000000000055ffff0000000fff000000880000000000000f010100000101ffff0000eeeeffff0000ff88
  | 3, 6 => 0xfff00000faf0ffff0000fefeff000000fc00000000000505ffff0000aa00fffc0000fcfcffee0000ccccfffc0000f0f0
  | 3, 7 => 0x1111ffff00000f00000000000033aaaa0000aaffaaa00000aaa0cccc0000ccffccff000000ffaaff0000ffff
  | 3, 8 => 0xccff0000ffffff8800008888f5f50000f0f0ffee0000eeee007700000077ffcc0000aa88ffaa0000f0a0500000005000
  | 3, 9 => 0xffcc0000ff00fff000000000cfcf0000ccccffaa0000ff00fefe0000000000550000ffff0033000000ff003300003333
  | 3, 10 => 0xfffc0000fffc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x810073010040e60403014c080101980802003
  | 4, 0, 0 => 0x20804209402008401f40802c3c18401074201c40d8401618409068200b40c84016184010342e074020082c1540200810134020302609407050200b4010302607409044200b4078381a0c40202c14094
  | 4, 0, 1 => 0x1904016184010c418074020086016401040381e401064201c402008402f4020b85a2c4158a818094020a4500c4010804e074020084c254020084024409040161e409064200b41008c1207401088201c4
  | 4, 0, 2 => 0x90b820374158081842420900200b401040163f4020f8500c4170f416074010f0201c4090ec200b40a040163a40200816394020403e384170406e1841704038094010a818364020086a0c4010d020334
  | 4, 0, 3 => 0x911c200b402008981f40712c200b41704094184090b8920b41304016184090b8200b4021207a0b41702c18184238401618401118201c407838402341704016184090b82045417110161842183012074
  | 4, 0, 4 => 0x7838a00c400010040130110c2e074090b8164e4078389e0c40113c180740210c1809402008860140110c180741702c9c18409098200b4020a4040a402134200b402018201f4090b8160c40200816014
  | 4, 0, 5 => 0xd04016184
  | 5, 0, 0 => 0x1004102e84d400022e0306e07500010045b080dd400022d0401607500164160c0481d400022382c1807500010042e168dd4002a0802c120750001004350802d4000f07098200b500010b01005825400040115cac0b500010040b2a951400041314c160950001004101b949400020802ca2075
  | 5, 0, 1 => 0x170164e0481d400021104066365000ac32101982540004350401609500008d20b0f01d4002b011a020335000088c0b2701d400040102c183850019c5c103319540002150401636500010042e3218d4000231040160750001020610f1814005f0802c1207500010045e0802d400100588c12075
  | 5, 0, 2 => 0x10042e0581540004010f0167250003880100581d4000f071a8200b5000080c0b0601d400042c8806e095000100447100dd40004010982071500010b41005825400020c9c01607500008de101b81d40067370401665500010046d0802d4000401040cc1e500008d8100581d40002131ac16075
  | 5, 0, 3 => 0x100c0b0602540012070b8200b5000ac20330f025400040c9c01609500008ee0b2a01d4000436040160950003c0802068314000401098c80b50001004100f8cd4000f0711c160c500008d0100581d400043b0401609500010042e080b140002171d416745000108c0b270254000e1304016735
  | 5, 0, 4 => 0x10045e3582d4002e08184c007500209022e4002d40004010ec160c5000b8fe0c0481d400671702c9c655000085c103f01d400043e82c1809500010042e101f1400023802c3c07500100200b0481d40004010b8167b500010dc7a058254000401100164e5000100420059e5400023c04016075
  | 5, 0, 5 => 0x105c0b458254000f071a0200b5000085c103301d400043c04016095000105c0b0b8254008a1702c188950001004320583140002440406e0750001004410802d400040121c200b50021808020683140004010402c52500008b8560581d40004010c016855000105c1042025400830802c12075
  | 5, 0, 6 => 0x8b2101b81d40004010401624500008dc100581d40004010b85a5d5000b8d20b0481d400040124c16545000100419490dd4000417040fc09500008b8910581d400900123c200b500238041005949400040107c160c500010e00b0f02540002172349c07500008b8200581d4000401230200b5
  | 5, 0, 7 => 0x10042e0827d4000401278160c500010049d0802d4000401270203750001078102ea6d4000401268200b500010041005a65400040115c200b5000105c10330254000401170fe0c500008200b1381d400040102d301e5000112e5c4b02d40004440406e09500008da8005a55400024a1a416075
  | 5, 0, 8 => 0x1004430629140067450b8200b5000105c53330254000220840163a500011460605939400042c8406e09500010dc10058254000f07098160c500010041005a89400020d0406e075000103210388254000401284200b500008b8770581d4000401040162f50000940100581d400020802ca8075
  | 5, 0, 9 => 0x10b2ad058254000401035580b500010049205aa9400021702c9c07500010042055aa94000401170d20b5002284c1005a2540004548406e09500010042e38a2d40004010406ea850001004921b879400040116420a7500010045e0583140004010b94c0b500008b8104681d40004010b94a0b5
  | 5, 0, 10 => 0x112e2e5a82d400020802d68075000085c0b4c01d4000f07040165450001020710f02540004010b9660b5000ac045c080cd40004011fc201650001152ad05825400042cac816b150000844101b81d40002580401607500010046d0583140004012bc200b5000b8e00b0481d4000457018200b5
  | 5, 0, 11 => 0x832201b81d400045e018160c500010046e081c5400040103416bb50000820330f0d9400022e02d7407500064160c0481d40067208401609500010040d0818540004012e416a450003c1c1a080dd400022f0a8200b50001004b80802d40004548416e09500010047d080dd400042c8416c095
  | 5, 0, 12 => 0x878690581d400830583012075000085c921b81d400041e040c26050001004101b885400040104016be500010045c3802d4002b010401642500010200b5a025400041702d300950003c1c2e05939400022e0401607500008ae105e81d400bc2004016075000107c280802d4000f070b816155
  | 5, 0, 13 => 0x10044c05a1540002100dc3c07500010b8100582540004010f0206650002c181e0481d40002080dd8e07500318042a05939400040102c9cc550001004106202d4000461b0816095000100c1005b05400040c8806e09500010044105831400040114020c05002fc080213031400430802c12075
  | 5, 0, 14 => 0x854101b81d400040102c9ca45000100458080dd400040102c18ce50001004cd0802d4000e1702c9c735000105c921b82540002660401607500010042e2b02d4002e081c4120750001004cb0802d40004010b8e24e5000ac04ca0802d4000264840160750001190100582540004010dc9c795
  | 5, 0, 15 => 0x105c660602540004011dc1652500011aa590802d4000401350200b500010042e05b4d400040110c20d2500010203763825400020802c8452500010040d0818d400022f04016d150003c1c5c0802d4000401080460750000850100581d40002680401607500008b8cf0581d4000f17040163a5
  | 5, 1, 0 => 0x9b0100581d400040135c200b50000878700581d40004010a8600b500011981005825400022e0dc9c075000100c1005a1540086010342033500008160c2a01d400022382c9c075000100426059ed400046b0401609500010046a080dd4002b1e04066095000105c610a825400040115c160c5
  | 5, 1, 1 => 0x1004106f151400026e84016075000105c666e02540004012b016135000ac042e0836d40004010b9b40b5000b8200b1d1cd400041704016185000b82033048d9400042f8406e09500010501005825400040102c9c385000100447060dd400043702c180950001054101b825400bf6c8b820335
  | 5, 1, 2 => 0x85c565e81d40004011781617500010043c05a614000f0711c164e50000880101b81d400020802dc407500010042608059400000200818a440031804410802d400027084016075000085c107001d4000f070406e23500009be104681d400041e1c01609500010fa1005975400020302c9c075
  | 5, 1, 3 => 0x1004eb0802d40004013a8200b500011d210058254002e100dc12075003a0046d4002d400040113c20d25000100c0b2702540002738401607500010042e103994000403164200b50001004107282d400040104066135000100468080dd4000413040cc095000105c1030b91400040104016e35
  | 5, 1, 4 => 0x9da100581d4002e0802c741850003c1cdd0802d40004013b0200b500010200b710254003b0802c1207500010043b05939400022e02c1807500010fa0b270254000470840160950003c5c10058614000414808540c500010042e1682d400040106420bd500010041005949400020802c84075
  | 5, 1, 5 => 0x1004f20802d40004013c4200b5003a05cf00582540002171906636500010200b210254000f23840163a5000112e594b02d40002171a46e0750001004067782d400320802c12075000100432059394000445100200b500010043c490dd40004010b8406150003c1c19080dd40004013b8200b5
  | 5, 1, 6 => 0x11da100582540004011704037500010040b0604d40004148185c0c50001004471002d400042e02c18095000ac08021503140002173e01607500010042e7b82d4000237840160750019cb21005995400040107c164e50003dec2e7a82d400f40802c120750001004f30802d400026f84016075
  | 5, 1, 7 => 0x87810198d94000437840160950001004101b89d400020802d0a0750000820160581d400040104016fc50003c1c101b8794000f1702c183a500010046e080dd40004013edf40b500000082e080b100002478401607500010781038825400040104016f950001004105e8794000401098207c5
  | 5, 1, 8 => 0x10042e8282d400040802d0a095000085c108201d40004080581609500010042e05c0d4002b0116420335000115277058254000281040160750001005010802d4005e0802c1207500010045e059394000280040160750003c1c2605939400047f84016095000105c0b7f025400040104016fd5
  | 5, 1, 9 => 0x3c4c10058e94000401065240b5000085c105e81d400040106440ab50001004262b02d400020c8306e075000120010058254002e080dc120750001005090802d4000f0723c200b500010046d0593940004010402d085000085c300581d40004010982107500010042e168cd400040105817065
  | 5, 1, 10 => 0x10040b061494000f07220200b500010050e0802d400020802e1a0750000886101b81d40002170421807500010320c1b8254002e5902d620750000a16100581d4000254840160750001004101bad140004010a81655500064164e0481d4000401164e00b500010242e0802d4000401428200b5
  | 5, 1, 11 => 0x2c9c1e0481d40004218406e09500012201005b394000417042180950001004100b1514000401099b40b500011521005825400040104016a85000100492058794000401081561e500010045c080dd40002060dc3c07500010040e1008d400028784016075000ac0422080cd40004170417a095
  | 5, 1, 12 => 0xa26105e81d400020c958160750003c1d0b0802d400040102c9cce50019cbe100599540004010b817125000a40c100581d4000401018200b5000105c101626d40002171906e0750001004ca8882d4000f090b8200b5000121e1005825400022e0410807500010b25305825400040802e1a095
  | 5, 1, 13 => 0x832200581d4000401164207150001005190802d400570802c1207500008200b8c01d400040145c200b50001004570593940004010a0203750001005160802d400042cb3c16095000085c108a81d4000f0743c200b500010047d0802d40002151dc1607500008b80b0b81d400020802e28075
  | 5, 1, 14 => 0x8ac0b0f01d400021724816075000085c205581d4002e4b02e3a0750001004471b939400043702c9c095000485c10059cd40004151dc16095000105c0b8e025400040802e2809500010041005c6d40004011c017185000ac041019b1d40004110401609500008164e2a01d400045482e34095
  | 5, 1, 15 => 0x886102e81d40010059e412075000b818370481d40004013742037500008400b0f01d40004148980c0c50001004267b82d4000e0d0401673500010040b0a9e5400024402c1807500010051e0802d400040c880160950001004581682d4000414808860c500010200b8c025400670c84016655
  | 5, 2, 0 => 0x1005220802d40002071bc200b5000a4b8102e81d400044402c18095004845410058254000002008160a40000854100581d4002b02008860c50001004580802d40002172f41807500010042e0848140004172481609500010043c082f540004170815609500008541005c7d400020c8411a075
  | 5, 2, 1 => 0x3c1c1005b1d400041504016095000085c0b2a81d400027a0406e0750001004101b909400022e02c9c075000100c103082d4000237840172350001086102e825400022e040c7235000ac8c1019825400022e02c2a0750019c200b0f195400040802d8e09500008be100581d400040c9e816095
  | 5, 2, 2 => 0x11e8101b825400042e02c9c0950003c1c2a0802d40026080dc12075000124a100582540002130c01607500118200b0481d400045482c1809500010040b062a14000401188200b500010be10058254000206c441607500010045c060dd40002082343c0750000864410802d401240802c12075
  | 5, 2, 3 => 0x10041005c994002e1002c120750003c1c1a05831400040123c2037500010522e080b140004011f4160c50003c5c0b270e9400022004016075000101c400802d400040111816985000101b11058254002e2b02c1207500010042e1bbf94008a170417a895000084c105e81d4000f0704016235
  | 5, 2, 4 => 0x10320b8d025400040110c180750001146064982d40004518401638500008160c6381d400020c8dc9c075000b8ee0b0481d40002171a416075000a404260601d40004940401609500010045c2b02d40004010f1240b500010043c102ad400042004016095000124e100582540004010402c375
  | 5, 2, 5 => 0x10160c63825400040c8dc9c095000088c10198d94000e0c8401673500010522e169754000401160160c5000085c930581d40004171a41609500010522606025400040110c20ab500010045c4882d400024a0411a075000b8208d0481d4000f0720c200b500010045c1002d4000f070b8fe0c5
  | 5, 2, 6 => 0x10041005cad400041724c1609500010171a0f0254000401170ee0b5000086e4e0f01d40004011655a0b50001004f70595140004010401654500012541005825400040142c2037500010fa1005995400040124a523750001004201bb1d4000401064c80b500010040b2714940004012a420375
  | 5, 2, 7 => 0x19c78100599540004080dc4809500008800b0601d40002080dc5e07500010042e968dd4002b0104066c55003a0b280058254000401190161e500008ae101b81d4000296040160750001004a9082dd400040116420b6500038200b0f1cd400042f82c18095000b816ba0481d4000401170208d5
  | 5, 2, 8 => 0x108610058254013120040160750003c1c1905831400021e0411a075002081c2e9802d40000010804607400010045c0802d4002e05c6812075000084c0b2a81d40029170425e07500008600b2a01d400040117016ba500010041005cb940004010406f1850000886100581d4000f070b8e00b5
  | 5, 2, 9 => 0x5c10058610000f0710c200b50001004c90802d4000f0720c160c50001004d60802d40002172f49c07500010042e30855401330802c12075000085c640581d40004010406ec75003185410058254002e1b938120750001004dd3b82d40002172f66407500008200b5201d40121010a820375
  | 5, 2, 10 => 0x10045c1b939400470802c120750001005370802d400040104017365000089e100581d40004011dc16425000105c640582540004014d4200b500010045f080dd4000f0702c181e50001004280802d400040802d480950001004d00802d400041491c205d5000081a102e81d400049a04016095
  | 5, 2, 11 => 0xb8160c0481d4000401374200b500010042e1e82d4000401098603750001005390802d400263b82c120750001005380802d40002171586e075002285c6905a25400022e0417a07500011520b27025400040102c9ca85000101a102e8254000401360200b50017020370481d400040109818365
  | 5, 2, 12 => 0x100440080dd400040104016e250000876100581d400041e14c160950003c1c1a05939400040123cee0b500010042e084f14007d0802c1207500010053b0802d4000f0713c200b500010047d059394000401042740b5000084c930581d4000421840c20950003c08021008d40004013a4200b5
  | 5, 2, 13 => 0x10042e058294000f070b840375000100443060254000221840c60750003c1d3e0802d4000401170160c5000104c9305825400020c82c2e07500010041005909400022182c180750000864100581d40067170406e65500010042e2b2f54000015808540c40000a7a100581d4000401038860c5
  | 5, 2, 14 => 0x1004a93b82d40004059398e09500010048f0802d4000f073d0200b5000100458059394000f070c8200b500010042e05bf940004010306ec7500010043c3202d400021702e800750003c1c3b0802d4013f01400200b500010860b06025400260802c1207500008164e6381d4000f0d040163a5
  | 5, 2, 15 => 0x10042e1802d400020c82c2a07500010be0b27025400045e04016385000106a100582540002170406e07500008da100581d4000e1d8401673500000242e0802d000044f04016095000105c0ba002540004012205a0b50003c1c500802d40004010402c0b500010042805831400040103420ab5
  | 5, 3, 0 => 0x10041005c3540004010b8210c50001004929482d4002e08210120750000816150f01d4000f070b820375000105cad0582540004010ba8437500008b81005b45400040c82c2a09500010042e082f5400022002c9c075000105d41058254000401374160c500010da100582540004010a9de0b5
  | 5, 3, 1 => 0x8b87f0601d400260583012075000385c101b9cd4000401514200b500010045905c6940121010a8ee0b500008200b6701d4000217510160750001004100b0cd40004010401743500010040d03031400c6010a8203750003c1c19059394000401038a00c5000b8200b32a2540004010c06e545
  | 5, 3, 2 => 0x85d4b0581d400040123c160c500010041005d294000f0c840163a50000a92100581d40002238406e0750003c1c0b270794000401042900b5000ac0410199e5400040144c20bd50001004192b02d400020802c5e07500010042e9682d400040151c200b5000084c106f01d40004010b821465
  | 5, 3, 3 => 0x105c0ba70254000401098160a50001004560587940004010899e0b5000b816150481d40002130429a07500010044314031400040113c203750004016540481d4000f0704016ce500010042ea602d400044f02c180950003c1c2ea202d40004170f4171d500010041005c614000413041bc095
  | 5, 3, 4 => 0x10045c0593940004010c82037500010045c05855400022182c9c0750003c1c2e060dd40004010ec203750001170100582540067171e81665500010042e5e8314000f070ba960b50003c1c47080dd4000401064f40b5000b8164e0481d4000f0802c3c3a500484042a0802d400022e040174f5
  | 5, 3, 5 => 0x3c1c26080dd400021702ea4075000119a100582540004171581609500010044f08175400022333c160750001005510802d400044b8b87a0b5000085c0b6981d40000020b87a0b40031805000802d4000401098600b500010860b270254000217158160750001005500802d4005c0802c12075
  | 5, 3, 6 => 0x1004dd0593940121010a8160c5000000843060250000f070b8400b500010041005d554000401550200b500010046d080dd400042333c16095000085c0ba981d400040102c191850001005280802d400021e040c72350019c5c1005995400101b88c120750000004430601d00004010a0164e5
  | 5, 3, 7 => 0x10041005d6d40004010406ece500010055a0802d400260593812075000105c2030825400101b87812075000085c100581d400c6010a8ee0b500010041005d65400040102c1454500010041005d614000f070b8ee0b50001004940823540019080dc12075000100410ab82d400040104017565
  | 5, 3, 8 => 0x3c0802278314000f19040163a50001005540583140004010f0208d5000084c560581d4015c01104200b50001004921baa9400023682c9c0750001004300595140004010b94c3750003c1c2e0802d40004010ba840b500010048f0593940002080dca807500008bc1031c8d4000f070b816ba5
  | 5, 3, 9 => 0x3c5c101b8e940002af8401607500010042e2b0dd4000f07270200b5000385c1005861400021702c180750043c200b0481d40004148081854500008200b5401d4000f070b86e4e5000088e100581d4000401578200b50000938100581d408021702d743a600010042e05d754000e1704016735
  | 5, 3, 10 => 0x4010bac60b5000385c0b061cd4000401040176250003c1d5f0802d40004b00084c0c500010042e105854000e2384016735000084c100581d40004010c8200b5002fc1c2e083494000f070b8160c500010043b0802d4000fb00b820c050003c1c263b82d4000f0704016a85
  | 6, 0, 0 => 0x2e0b8200b0481d80965010b8200b602008200b6381d8000f07098200b502008b82e0593980004010a8164e502580050b0802d80426170406e076020081c101b879808190802c6e096020085c0b060e997e04010b820d260222804190802d85604010659e0b60781004060802d8080217042c80b6
  | 6, 0, 1 => 0x20081c2605939ad20417040160960200a1e060802d80829010642033607810055f0802d80004010b8416850104016370f01d80802408b8160c6023d85c10058258096001068200b600010045e0802d4080224040171d602008781005b498080223840167360225c05670802d808021704017666
  | 6, 0, 2 => 0x7bd81c2e0802d80004011b4200b50200820370f0258042e3a84016076148085c100581d808020802c46076b601004260802d808bc01170200b6020084c2e1802dad60217040160760200854100581d8086e0802c12656b501004260802d8082e080dd5609602008fe1005b1d808021e040169b6
  | 6, 0, 3 => 0x20084c0b27025808020723c200b602008b80b2701d80802b784016546020084c590802d856040106420336000100419058554088a01040161e698808b8100581d856040133c161e6020085c1005db99d004011b4200b60001052190817540802b6840171d6020085c0b061cd8045c0818c16076
  | 6, 0, 4 => 0x20b8ea100582580829170401609602228042e3482d800043604016095010b8164eb801d800190802c12075000085c104201d41e0401098200b60200952260802d8082901040661e64101004470802d808021704016d16020085c400802d91402170411a076338105c0b06025808020cac8200b6
  | 6, 0, 5 => 0x20088c10058d98082e0802c137260001052102e87941e04170401665607dac1c2e0802dade2e0802c1207602164200b04ac5ae20417040160960200902260802d8040e170406e076020b8164e04995800021702c2e075020a4041905831808022b84016896020084c10058e9800045e018200b5
  | 6, 0, 6 => 0x20a404261703180802200401607607810046a0802d808a3010a8200b6020096410058798000401104200b5003a05c80058254082e0593ae0096020b8164e04c758080207220200b615810041019879800040102c2a1e501064200b2e81d90404010b8160c6078a41c2e0802d809730104016546
  | 6, 0, 7 => 0x200906100581d8082e0802eec09663010042e1b9398042e080dc12076020085c7f0601d808026c8b8200b602008b81005d35800100587812075025d404260802d808021304016736000084c0b0601d40974010b8164e602008b8107d02d80897172581607615810041905831808290110c200b6
  | 6, 0, 8 => 0x2064200b2e8258080207164200b6020084c2a3b82d9d00401034200b6338104c100582585c10058dc12076450085c100581d80979010b8200b6158085ccf0581d80829bc0b8205d60225c040d0802d80004010baee375020a44c060802d81e040111c160c6020085c1005b99808290102c181e6
  | 6, 0, 9 => 0xbf010042e0802d80802150b8160c6148085c101981d856040110c200b60200afa2e0802d808f6010f0200b60200ade5c0802d8042e082f41607690810042605831808024404016096020b820db058258082901220164e6be0105c1005825af604170401609600010041005b394080217040177a6
  | 6, 0, 10 => 0x8200b2a01d456040104016c56020084c0b27151808021e0406eab6020085c103082d800040115c200b5000105c10330254080215018200b60780832100581d808020742c200b617041000b0481d80978010b8164e60228c0c2e0802d81e0407064200b600010041005dfd40410059743c076
  | 6, 0, 11 => 0x63010b210058258082e0802c1383601170200b03a259040401098200b602008b21005825808260802c138260200b022e0802d808021724816ab60222804940802d8082e0802c74896022285c1005825808020743c200b6158105ccf0582580802170414e096c0010042e0802d80802171a416076
  | 6, 0, 12 => 0x908084c2a0802da4204010401654602008b810058dd80802548401609602008201f059e585602170406607602040165d0f025800021702c2a075020a45c101982581e04011a0200b6020a45c1030825808026c8b99e0b600010b2101b825400040111c2037500010dc10058254002917040ba075
  | 6, 0, 13 => 0x2008200b2a21581e0407040161e60200b0a060802d85604010b8c80b6000085c0b2701d408021704016956020085c1005d3d98c0401098ee0b60001004435c82d4ce04010b820376020085c101ba6d81ee8010b9000b6020b9640b04ac5b08021704016076078103210058258000217040c7235
  | 6, 0, 14 => 0x225c0410059e58560417040c2096000100406080dd40986010b8164e6020085c7a0599598c0401018200b674009022e4002d8096001064200b6020085c6105c698042e3a82c18076148085c0b0601d808022e041000b6740085c0b2701d80802878401609607808200b0f01d92e021702c9c076
  | 6, 0, 15 => 0x2624042e0802d808291702c180960781004260583185604011182037600010040d080cd40802171c016076078081c1a0802db0804170401609690810042e0593980802130a8200b6740100410059e58080240e20200b6022f004260593980802170430e0b6158105c101982590404011a8200b6
  | 6, 1, 0 => 0x2580041005879808021702c9d8b6014cc5c100581d9d0022e0401607602008320b0601d808024a040160764b808b8100581d8082e0802c120760003c1c2e0593940802130b816556020085c101be29800022e04016075020081c3c080dd80802170c016546024c4042e0802d8082e0802c131f6
  | 6, 1, 1 => 0x1178b8100581d81e0e170401607602630042e0802d97802170406e07601098ea100581d8520213040160760228c042e4982d808020704016c765f81004880802d808c3170401609602008321005aad800040110c164e5020085c10058d9804d517040160760225d022e0802d85c100597412076
  | 6, 1, 2 => 0x10040d05831408024182c1807602164200b1982580802238401633602164200b060258082e05dd8180960001004100584d408026c8b8160c600010b81005825408021e0406e096020a404f40802d80802c710c200b6020085d8d0802dad804010b8164e6078100410059518045c0802c9c076
  | 6, 1, 3 => 0x20084c1005b45808a90818416096023545c100582580802170401665607810042e05855946021704016076020081c2a0802d80004010b8ac0b5020f0200b1b82581e0e171fc200b602228043c0802d904e8010b9000b615810043c6782d80802218401607607810522e08175ab80401164200b6
  | 6, 1, 4 => 0x20085c10058e181e04010b8164e6023d8042e080dd80002080dc46075022f05c101b825808020802d8e096020a44c100582580829010f0203360228c042e3802d80802058303c076020081c100588d8045c170406e0760003c5c10058e940802c884016096020085c1005e41808290163c200b6
  | 6, 1, 5 => 0x20085c1005e4d8080215040160960228c5c10058258080207068160c6022f004590802d85c10058e812076020085ccf058d980426171dc16076020085c0b270e98080217040ba9b6020085c6105831808026ce48200b61581004f40802d808020802d561e602008b8100597581e2e0802c12076
  | 6, 1, 6 => 0x170401609039cd8096b010b8203760200b282e0802d808021702c9c736020085c0b06255808020802cf2ce6022f0050f0802d808026c898200b60200878b20802d85604010f02033600000080221831004061704016076b00085c100581d808020802d8f08600010523c08175408022c82c18096
  | 6, 1, 7 => 0x10b820690581d80802be898200b64b8085c960581d80802cb0a8200b60225c1c2e4b02d808020c84017236338105c0b2702580806170401609600010040b061e54082e3f840c2096010b821300581d80802171d42037607810045c0802d800020c8406e075020085d950802d8560401118205d6
  | 6, 1, 8 => 0x1004ea0802d400040c8406e095450081c2e0802d81f60070b8200b6010b8200b5581d8082901064164e6020084c103082d808f6010b9000b6020081c830802d8043c0802cba07602008762e0802d80802170432e0b6020081c2e3f8318056f170406e076740085c960581d80802130a8160c6
  | 6, 1, 9 => 0x20f0200b2e82580802170806e076020081a100584d81e0207064200b6020b8160c0481d9d004172581609641010042e0593980897172581609600008b80b0601d40002080dc3c07500010042e1682d40002171d417835020085c1005e618080213604200b60001004100594940802190b8200b6
  | 6, 1, 10 => 0x266804880802d98c0401098160c61704016095881d808290102c9c1e6020085c1005e65808021702c18366000084c0b2701d4080213040169560200854100595181e04010406e236158100419059398082e0802d56096078385c109802d808020802c3d236020085c10309818ce2e0802c12656
  | 6, 1, 11 => 0x20085c0b0619580802150b8164e602009e8100581d8045c0825816076022f005910802d8042e082f40e89690810042605939800027f84016075020085c10318d9b0802070b8200b602164200b0498180802080ded01e6158081c2e080cd8099b010b8200b600008de100581d41e040111c164e6
  | 6, 1, 12 => 0x1004101b951408260802c12076630084c2a0802d98c040104016546010385c100581d808020304016386158085c101982581e040106420376020084c300595181e0401374200b60200b0a1005951808022f0b8200b6020085c1005e7180829010b821686025e004880802d81e0e130b8200b6
  | 6, 1, 13 => 0x20085c10059d1808a301099260b60206420610582580002440401607563010042e0585585604010b821686020084c10058d998c04148b8205d6740085c750581d80802368b8200b64b8085c750581d808022c841000b6020f804430802d808022e04016c76020081c2e3802d81e0e17041ea0b6
  | 6, 1, 14 => 0x85c105e81d408290104016796020084c1005995946021304016076cf0085c100581d80802171c01609600010042ebb82d41e04010406e1e60001004063b82d57e0401064200b6000b820370481d58c2e0802c12076020081c19058318042e3a82c9c076148085c0b2701d8099d01644200b6
  | 6, 1, 15 => 0x2040c20b0f025808020710c200b6d0010042e0802d808021e04016ab6020081c8305831808291702c9c096740085c8005a558080213040163860781004260593980802170406e07602008780b0601d800021720016955000111010058254042e082d416076020b8200b04c8d8080217040179f6
  | 6, 2, 0 => 0x10980c100581d8045c3a8401607614808b8100581db420401098200b65f810041005879808020c82c9c0760000a1e100581d404261702c18076020081c0b060798560401040167960228c4c1005825b3c041704016096020b82037b40258002b010a8200b50106420630581d80802170b4169b6
  | 6, 2, 1 => 0x121e100582540802b78a8200b6020a404460802d808022e100200b641010042e4b02d809a3010b8200b602009aa2e080dd80802218401609633810042e0802d809a2010b8200b600011521005825400040104016a850216420c20582580829408b8200b600010045c080dd4080217040172f6
  | 6, 2, 2 => 0x22b8042a0802d8089701018200b6010b8200b2a01d80802170406fa565f8ac042e080cd808020802c6ec760001004060802d52004010b8200b615808b8100581d808022b8b8200b6020980c100582581e02170406e076078101c2e080dd809a4010b8200b602008b210059758080217040177f6
  | 6, 2, 3 => 0x20085c10d382d8080207068164e617040160c0481d85c103082c12076020085c6105939808021704017a66021b85c10058258000f07068200b50781004880802d8080287c00200b60228c042e080dd80004011f4200b57401004060802d80802059383c076020085c103882580004010b816725
  | 6, 2, 4 => 0xd4010042e0802d80802b684016076ae0105c1005825808190802c12606020085c0b2725580802030b82037602008781005c8d914022e0401607602580042e080dd97e04010b8e00b602008ae100581d8080254964200b65f8085c100581d808190802c126560799c042e0802d8040e1702c18076
  | 6, 2, 5 => 0x20084c2a059398080217040669b60266804190802db3c021702c18076020083410058e980859208401609602008b810058318042e0818c0f2360200878101bda1800040102c9c79507810050f0802d80802070b8403761581004466782d804190802c0e896020081d3e0802d800020802d8e075
  | 6, 2, 6 => 0x200b582e0802d800040802d8e095020085c0c1b81d808f6010b8200b6020085c1005ead97e0f070b8200b600008200b1181d408021704017aa6020088e1005b4980002150401607515de0042e0802d8000401160200b5d481004e10802d808100587812656010b8200b6f01d8ce021704016736
  | 6, 2, 7 => 0x21705c1005825800041504016095d6810042e0802d81ebc070b8200b6020b8200b6f0258082e059381207602008548f0802db3c041702c1809600008b80b2701d64204010a8200b6020081cf40802d8000417040ba9b502040161e049818097801064200b6010384c100581d80802070c8200b6
  | 6, 2, 8 => 0x4b80832100581d80802171d4200b6025e0041005879808021704017ae6010b8200ba681d8ce04010b8160c6b6011aa2e0802d8080206818200b674010045a0802d800042f84016095020085c0b270d9808020802cbac76026680410058798000401168200b5158100446080cd8080207140200b6
  | 6, 2, 9 => 0x7811aa2e0802d808022c84016b16b8810042e0802d808590825816096020084c101b81d8000220040160750261804190802d85c1005824ca076020085c0b271959d004010b8177060001004060583175e04010b8200b60225c042e05dc19d0020c8401607602008b8103182d8045c3f84016076
  | 6, 2, 10 => 0x10047705951408970c84016096020085c560581d85c1005824c0076026c8042e0802d81e040104016c761581004460583180802170c0200b60000906100581d40960010b8205d602164200b3c825809b1010b8200b6000085c7f0601d4088a010b8208d602170200b0481d809b0010b8200b6
  | 6, 2, 11 => 0x261804100587981e0401040162363381004260802d808f601270200b6cd0085c100581d8080217080160760003c1c190802d76604011e0200b674008200b0f01d8080217040177664b808200b0f01d808021702c198a6020081c2e080dd81c2e0802c0e89602580042ea582d9d0040c84016096
  | 6, 2, 12 => 0x2009d42e0802d8080217258169560200b221005c51804260802ca8076338105c1005995808022c040169b6bc0085c100581d9200401098200b6d4010042e0583181e0eb78b8200b65e0085c0b0601d8080207064164e6000100488080dd452024404016076000085c690581d40802218a0200b6
  | 6, 2, 13 => 0x20085c104681da422b010b820336023d8042e05831808bc1702c18096020a4042e0818580802170417a0b60003c1c10058794045c1702c18076020a510100582580802da8b8200b6020085c770581d808a3010982037602008780b2701d808021704017b46020085c10059498099a1704016096
  | 6, 2, 14 => 0x2008b81005a2580002171c01607533810be100582580897010401654600010041005951408020c840163a6db010042e0802d808021702c9d986020084c1005e29804261702c9c076020081c0b2707981e0e1704016376020085cb205ac580802d60b8160c6025e05c1005825808bc010b840376
  | 6, 2, 15 => 0x4b8b8200b0481d808020c8401673600008320b0601d4096b010b8160c6000b8200b0481d409b7010b8200b60781004830802d97802130401607607810042e3f831b0c02170401607615810042e08185808020704016ce6078385c104002d8080213018203760200902190802d808290111c200b6
  | 6, 3, 0 => 0x20085c100581d808f601098200b6022f04c10058258ce040c84016096020084c1005ea980829010b816726026185c1005825808a3010b8ee0b601098b8100581d8082901018200b6020bb7210058258080217043700b602008200b0f0e9808021702d74076020085c750583180004171c016095
  | 6, 3, 1 => 0x8160c0f01d6d80217040160761581004060802d80802171d416956000100419100dd4082e081846e096010385c0b2701d8083c0802c1260602009862e0802d80002218401607500010320b06025400024182c1807574010041005ad180802070ba960b617040164e0481d800040104016b45
  | 6, 3, 2 => 0x20085dba0802d8096b01098200b6000108610058254080254840c20b633810200b0f0258099a010f0200b674010045c0802d9040401064200b6020080c2e3b82d8089701170200b65f810042e080dd808021702eec0c6020085c9605c758000401170200b5020081c2e060dd808020802c3c736
  | 6, 3, 3 => 0x10b8ac100581d8056f130401607601038b8100581d81e04010b8e00b6010b8200b1d01d808021704017a560001004201b87945602150b8200b6078385c100597580978010f0200b6078085c100581d80004010406ec7502008b8100593981e04070b8200b6020084c750802d808a3010b821bb6
  | 6, 3, 4 => 0x20a45c102ea6d808020709820376078100419058318042e080dc0e366022a45c100582590404010ba600b60200a66100581dad80f070b8200b60001004280802d40802130c0200b602008b82e080dd9040401040161e663010042a0802d8082901160200b6020085c372701d8050f1704016076
  | 6, 3, 5 => 0x20088e100581d8080223040160960781004830583181e0e17040163a65f810042ea202d8ce2e0802c1207633810042e0593980802171fc2061602580042e0802d8080292040160960243c5c10058258080217043780b6010b8200b039cd8045c0802c1207600010040b061514080e1704016736
  | 6, 3, 6 => 0x20084c770581d808021704017bd60225c0419080dd808021304017b46000085c201b81d4080213040165260230cb2100582581e040102c181e6020b8200b04b91804193a840160761480832100581d8002e0583012075020081c2e1002d8000401374200b502008b8101b81d81e040110c200b6
  | 6, 3, 7 => 0x2704042e0802d856020c84016076db01004260802d808290c8401609602008200b19b1d8ce021704016656020a404680802d80802080ded1c06078385c10059cd808021702c18076020085c1005efd904021704016076df0100410059e597e04010b8205d6020b82037049959d0040106420376
  | 6, 3, 8 => 0x158103210058258042e0802d1a0765e0085c0b2701d80004013b4200b502008b2100598180897010406e1e600010045c058315d0027a04016076078088e100581d804750802c3c07614808200b0f01d81e040711c200b600009e8100581d400040104016425020085c0b2762980802070b8ee0b6
  | 6, 3, 9 => 0x630ac042e080cd808a301098ee0b6025e0042e080dd9d0047a04016096078085c0b0601d808290802c3c096078101c2e058319040f070b8200b6022f0042e060dd808021704017c3600011e8100582541e040113c200b602708042e0802d800260802c1207502009aa2e05831808022c0b8200b6
  | 6, 3, 10 => 0x2710042e0802d808020d04016c060200832103082d8058517040160760001004100b02d40802070b816ba600010048f0802d408f6010b8164e60228c042e05831808bc1702c9c096020085c101bd8580802170417a896011705c0b2701d8080213040160764500832100581d80802130406e546
  | 6, 3, 11 => 0x10b880100581d80986010b82037602718042e0802d80960010b8160c602009aa260802d81e04010ec200b674010042e3a82d9d002170406e0760200b8a2e080dd80897010b8ea0b64b8085c101b81d80002170406e075020a404100595180802070b8200b607810042e100dd8082e0859016096
  | 6, 3, 12 => 0x200820610587981e04013d0200b6171d4200b0481d8522e0802c12076450085c690581d8080219040163a6020085c750593980004010b8600b5078084c100581d800020c82c9c07502008601005951808020c84016956078101c260802d8096b010b8164e6010b8200b03b45808bc0109820376
  | 6, 3, 13 => 0x200832103182d804193f840160765fde0042e0802d808bc010b8400b602668056d0802d808a9130401609600010320b270254000f070b820375020087610059cd8080240bd0200b60206564100582580802170416a0b600010042e082f5408a301098200b6020085c7705951800040106418375
  | 6, 3, 14 => 0x2064fe100582580004010306e1e5b6010042e080dd808021771c200b602008b8750802d8082901170200b602064200b0481d8096001098200b6020085c0b8d0258045c0802e9a0760200b2c2e0802d80802070b86e4e600008164e0f01d400040110c2037502008200b0f2558080217190200b6
  | 6, 3, 15 => 0x2040161e0481d808021302c180760200832100599580802170406e3a6020085c1005f25808020711c200b6020085d771bda18040e0d0401607615810045c0802d81e04010b820376020085c0b0670d8047f0802c3c076010b820610581d808021704017c86020081c9c0802d8056f2e04016076
  | 6, 4, 0 => 0x85c0c1b81d57e04010b8200b6020081c2e058318042e0802c0e956010b8200b03d3d800040102c9c54502580042e083018000401064400b502008321005c758082e0818416096020081c263b82d80004010401718502008200b0f0d981e0401064164e601170200b1b81d90404013d0200b6
  | 6, 4, 1 => 0x20085c0b0a81d808020c84016896000ac0446080cd41e040102c9c1e6000b8164e0481d4082e0802c12956338105c101b825809c6010b8160c647010042e0802d80121010a8200b502008200b0f195808020802ca8076010b8ac0b03a258088a01170200b6078385c100583180802170406e736
  | 6, 4, 2 => 0x10045c059394042ec684016076000084c101b81d456040106420376020081c260802d85c7f0802c12076010b8200b038d990404010b820376016144c100581d808023e8401609607810042ea202d808021702c9c076020085c1005f29808290106420376020b8c20b8d0258000401080161e5
  | 6, 4, 3 => 0x85c200581d41e021702c9c076078101c2e059398000401098600b5020b8200b048d98042e0802cca07602009aa2e05939808022e040171f6000085c560581d5d004013d020376078100447080dd8099d010b8200b600010042e0595540829010406e1e60001004f4080dd4005c0802c12075
  | 6, 4, 4 => 0x103832100581d80802e58b8200b60200b2c260802d8082e3082c18096020b8200bb802580067170401665502008200bb4701b420217040160765f81004470802d808021702c18546020b8200b0499581e04010b818376d981004190802d808022e1fc200b6010b8200bb801d80802131dc16546
  | 6, 4, 5 => 0x23d8041a0802d80004148084c0c507811022e0802db42041704016096d981004100587997e04010b8160c602580042e059398042e3a8406e076148085c101b81d80802080dc4607602009ba2e0802d81e022e04016076020385c1005a2581e0417040163a6022f0b2100582580002171dc16075
  | 6, 4, 6 => 0x20081c260583181e04010b8400b6000085c0b5d01d409cc01064200b6020087810058d980826081841609602008b82e05831808021704017616078385c1005b018040e0802c3c076020084c100595180829170406e096078100426080dd80004010646e4e501064200b0481d8080e0c84016096
  | 6, 4, 7 => 0xbf010042e080dd81e04010b8ee0b60200b9a1005b1d80802478b8200b602618042e0802d81f78010b8200b64701004260802d80802170406ee66740085c100581db660217040160764b8085c100581d80004010dc9c1e5000085c100581d57e0401098200b6130b8200b0481d808bc0109821bb6
  | 6, 4, 8 => 0xb5010042e0802d81c2e0802c120760001004300595140802070b8164e6020088e10058dd81e97070b8200b6020085c1005e2d80802070b8161560003c1c2e0802d408020802da41e6020b8160c04995808020706820376d98105c1005825808020704016546020085c10308dd90404408b8200b6
  | 6, 4, 9 => 0x10b8200b6901d800022384016075020085c560802d808021302c1854602098200b049958080217040163a607810042e0802d809cc070b8200b65f81004680802d8000e170401673507810042e05ae9800000200840234078385c1005939800040109816555000085c372701d40802170406e956
  | 6, 4, 10 => 0x20081c101b88d808f601040161e60003c1c470802d40802170406e656740085c0b0601d92e021702c180760200986590802d808021704016e46025d4042e0802d808021704016736000085c0b0601d4080213374200b602008b2100581d80002131dc160750200b96260802d8000401034205d5
  | 6, 4, 11 => 0xb6010042e058319d00213040160765f810042e0593992e021304016076000084c100581d40004010c8200b5020b8c20b27025b4204010b8203760003c1c2e0583150404010b8200b600010043b0802d41e8a1704016076020085c0b2715181e04010b86e4e602164200b2e82581e0e1704016d26
  | 6, 4, 12 => 0x7810042e0583181e0401098ee0b60200878101b81d808021323c200b6023d8042e7a82d81e040104016a86
  | 7, 0, 0 => 0x105202171c016c000225c042e080ddb52e8020085c1005bb180897010b8200b7000000802170406ea0f020085c104b02dc000002008780b062800042e3a84016076000a4042e0802c0ec00d4810042e0802d80802130b8200b04b810045c17040160770001005851704016c04010385c107a82dc08bc010b8fe1005b81178021704016077
  | 7, 0, 1 => 0x20084c2e0802ca8e0074010042e4002d800044b8085c8005b000000401034200b50001004d91704016c0000010040b2707940802070b8200b04b810056f17040160770001004193f84016d2115810042e0802dc000401064200b03b01146bc010b8200b700010522e0802c12c000781004260802d8000002008320b272b19d004010b8200b7
  | 7, 0, 2 => 0x31808021702c18c00020a4043c0802d9d004010b8200b4ab80000021702c9c07500010042e0802d2ac000225c056d0802d8080217041000b03b80008022c8401609600010040e0d04016c0f020a4042e0802dc0004011fc200b0f3010042e0802c6e07700010042e0818416c0002008200b0f01d80002170401607c1b00114021704016076
  | 7, 0, 3 => 0x3c08021702c9cc045e0085c1005825c0004010b8200b32b010042e0802cba077000000802130406ea006301004260802d808bc010385c1005b800080217040163660001005851304016c00020b8200b0481d8000001170200b03a8005604010f0200b6000085c7f0802c0ec00020084c2a0802d8000002008200b3ca8000004010b818375
  | 7, 0, 4 => 0x630ac08021704016fa915810042e0802dc0004e78085c1005b00008021e04016076020081d6f1704016e045e738042e0802dc0004148085c101bb3180829010b8200b7000000802171dc16a00020081c190802d81e04010b8fe1005be85d004010b8200b70068408021704016c0f020085c100581dc0004010b8200bb830000004010b8400b5
  | 7, 0, 5 => 0x85c100581e46c0000010042e6782d40004148085c102eb03c080217042600b7000081c2e0802c0ec2b02009b22e0802dc080217041000b04bba00897010b8200b7006cc08021704016c000225c042e0802d80802070b8208005bc840802130b8200b70000008021702d74a04010385c10058ddc0002130b8200b03b000080207040161e6
  | 7, 0, 6 => 0x8020304016a000225c042e05831808bc010b8200b1bb810040e17040163a70000008021702c18a0f020081c2e0802dc0000020084c7705a800ce04010b8200b6020085c100597412e04010385c1005975c0004010b8203703b318080217040171f7000ac080217040bac0f020084c2e0802dc0000020085c372728018c04010b8164e6
  | 7, 0, 7 => 0x22f0042e0802cbae00020084c2e080dd80004010b8203755b0100585130b8200b700011ec021704016c00022f05c1005825800022e0b8200b03b00008020c84016376000112e021304016c000001004260802d400bc010b8200b03b0100426150b8200b7020085c10058300ee00020085c1005e298002b020088c1005b0ac08021704016367
  | 7, 0, 8 => 0x1d0021720016a00020085c0b275c18000002064200b04a83c08bc010b8200b70000ade2e0802c0ece8020a4042e0802dc0897148085c1005bafc1e04010b8200b700010042e3a84016c00020a4042e0802d8080217040160958b80000020c84016075b601178021704016e00025ac042e0802d800040104016370f3010042e0818c16077
  | 7, 0, 9 => 0x5c10058240ea0000010042e0593940000020085c0b0aa83c0802b78b8200b700000082917040baa00000100410059514000f02008321005b000082e0820016096000100410059743cc04010b8200b03a25c000217041000b03b000000401098160c50001004190802cbac00010b8200b1b81d80004010385c101bb00000020802c3c075
  | 7, 0, 10 => 0x117802170406ec00020a404260802d80004013545c1005b000082e0802cba096022f0042e0802f76e0000010045c0802d4080217040164e03b800042e0802cba07674010042e0802c0ee044b8085c100581dc0004010b8200b03b03c080217040163770001052021702c18c0007810041005879800044b8085c0b273010040e17040160c7
  | 7, 0, 11 => 0x20081c2e0802d80e00020085c1005aad808bc010b8200b19b80008021e040165d600010056f170406ec00020085c0b0601dad80f020085c1005b8000004010642037507810042e0802cbae00020080c2e0802d80004b00085c1005b0000802130b8ee0b6000000802080dc46a000228c042e0802d8000f010b8200b03b0001e04070b8200b6
  | 7, 0, 12 => 0x20a4042e0802c0ee000228c04260802d8019e020085c1005b0000829010b8164e6020081c2e0802c9ce8207810042e0802dc0000010b8203703a8112e02070b8200b700010040e1704016c00020084c100581d81e04010b8200b39b800000401098164e5000000802080dc3ca044b8084c2e0802dc5604148085c1005b810042e0802c12607
  | 7, 0, 13 => 0x10040e1304016c0002008b82e0802d80004010b8164e03b0033c04010b8160c6002fc08021704016c00020081c2e058318000417040c20b04b011140217040160770274178021704016e00020085c10059518000f020085c101bb000042e0802c1807615810042e0802c0ee0000010050f0802d40004010985c0b063010042e3a84016077
  | 7, 0, 14 => 0x25c042e0802c0ec00000085c100581d40004010985c0b27300008021304016546000112e020802c3cc04148081c2e0802dc096b010385c1005b80000040120c200b5000000802171fc18a00020b8200b04995800e802008321005b000089701064200b6023d8040e1704016e04010b8fe100581dc0829010985c1005b83c080217040160c7
  | 7, 0, 15 => 0x20085c10058240ee000200ade260802d80004010b8200b1d303c0897010b8200b70003c08021704016c04010385c7f0802dd7e04148085c1005b80000040102c181e5005b008021704016c00020081c2e059398000002009060b062800000f070b8200b5000085c10059380ec044be18042e0802dc0004c30085c1005b001d0021704016076
  | 7, 1, 0 => 0x4010384c2e0802dc000f020085c0b06303c08021704016d270003c08022384016c00020a40410058798000001098200b03aa080897010b8200b7020a4056f1704016e0041010042e0802d80960010385c1005b8000004010b84037500010042e0802ce6c00000085c0b0601d41e04010b8200b2738000802878b8200b6
  | 8, 0, 0 => 0x20081c2e0802d80802130b8200b6020085c7f0802d80802170401607600010042e0593940829010b8200b60001004260802d40802170412c0b600010042e058314080217040164e60225c042e0802d80004010b8200b5020085c10058cd8080217040160c600010042e080dd58c04010b8200b6
  | 8, 0, 1 => 0x7810042e0802d800021704016075020085c10058dd8000401040161e50200ade2e0802d8000401064200b5
  | 9, 0, 0 => 0x4010b8200b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffff4cc0000d333fffffff0000fffc0003fff0000fffffffffff0000
  | 0, 1 => 0xfffc0003fff0000d33323234ccc8c8d3332323fffc8ff0003fffffffffff
  | 0, 2 => 0xd333e3e3fffc8c80000000308800002cccdcdffffffffc223fc03ceef8f8
  | 0, 3 => 0xffff2320f7700ffd333fcdf4cc3737c223fc030880000c22000000000000
  | 0, 4 => 0xdcdf4ccffc8d333fffc00037370000dc03088ff370003fffffffffff
  | 0, 5 => 0x3ffff088ff00f3bbffff4cc3737ffff23234cc0000ffff23234cc0000
  | 0, 6 => 0x2cccdcdc0003737d33323230883737d3300003088ffffd3332323ffff8ff
  | 0, 7 => 0x2ccfff23fffc8c8f3b81c1f0880000c223fffc000ffffffff2320b33ffff
  | 0, 8 => 0xc2200003088c800d3332323ceef8f8d3332320b33ffffc22000030880000
  | 0, 9 => 0xd33323203110707d33000dfffff8f8c223ffff4ccc8c8f3bbe3e3088ff07
  | 0, 10 => 0xc223fc03ceef8f800001c00b330037f3bbe3e0b3300003ddc00df4ccc8c8
  | 0, 11 => 0xc223fc034ccffffd3300003088ffffc22000034ccf8c8c223ffff088ff37
  | 0, 12 => 0xffffffff4ccc8c800000003ceeffffd333ffff088c8c8d333fffc000c8c8
  | 0, 13 => 0xc223ffff088ff00c223fc1f088ffc8d333e3e3088f800f3bbe3e3088c800
  | 0, 14 => 0xd333e3234ccfffff3bbfffc000f8f80003fffc3110000d3332323ceec8c8
  | 0, 15 => 0xf3bbe3e0b333737c223fffcb3337000c441c03ceef8f83ddc00030880000
  | 1, 0 => 0xc223fffffffc8c82ccc00034ccf8f8d333ff23ffff8f8fffc0003cee0000
  | 1, 1 => 0xd3300003fff0037d3332323088ff37d3332323fffffff00000003088c800
  | 1, 2 => 0xffffe3e3cee000000001c1f088ff00f3bbe323ffff8f8f3bbe3e3fff0000
  | 1, 3 => 0xd333e3e34ccffffd333ff3f088f8000000dcdf088ffc83ddc00003110000
  | 1, 4 => 0xd333e3e3ffff8f8f3bbe3e0b333737ffffff20f770000c2201c1f088ff00
  | 1, 5 => 0xd333fffffff0000d333e3e3fffffff2ccc00000000000d333fffcf770000
  | 1, 6 => 0xc22323234ccc8c8f3b80000f7700f8f3bbe3e3ceeffff0003e3e3088c800
  | 1, 7 => 0xffff2320b33ffffd3332323fffff0000000000b333737d33323234ccffc8
  | 1, 8 => 0x3ddc0003fffff003ddc0323fff0000f3bbffff088f8f8000000df4cc0000
  | 1, 9 => 0xf3bb2320f770000d33000034ccf8c8c223ffff4cc0000d333ff234ccffc8
  | 1, 10 => 0xc220dcdf4ccfffffffc000308800000c441c1f4cc00000003ff23088ffff
  | 1, 11 => 0xd333ff234ccc800d33000034ccc8c8d3300003ceef8fffffc0003088ffff
  | 1, 12 => 0xd333fffcb330000fffc0000000c8c82ccc1cdcf77ffffc223e0034ccc8c8
  | 1, 13 => 0xf3bbe3234cc0000d3300003088f8f8c223ffe34cc0000c2200003ffff8f8
  | 1, 14 => 0xffffe3e3ffff8f8f3b80003088f800d333ffff088ffffd3300003cee0000
  | 1, 15 => 0xc223ffe000007072ccc00c0b33fffff3bbffff088f8f82ccc0003ceef8f8
  | 2, 0 => 0xd33323ffceec8c8f3b81c1f4ccc8c80c440003088ffc8d33000034cc0000
  | 2, 1 => 0xd333fc034ccffff3ddc03fcb333737c2232003088ffffd333fffc4440000
  | 2, 2 => 0xc223ffff088c8c8d333e3e0b3300ffd333ff234ccc8c8d3332323fff0000
  | 2, 3 => 0x3ff088ff3700001c1f4ccc8c83ddc00034ccf8f8c2232320f7700c8
  | 2, 4 => 0xc2232320b33ffffc223ffe3088fff8000323230880707ffffff234cc3737
  | 2, 5 => 0xd3300000b330000ffffffe308800002ccc0003088ff00c223e0034ccff00
  | 2, 6 => 0xd333e320f7700f8c223fc1f088f8f8c223ff234ccc8c8ffffffffcee0000
  | 2, 7 => 0xfffffc034ccff00c22323234ccc8c8c223fc1ffffc8c8c223fc030883737
  | 2, 8 => 0xc22000034ccc8c8c223fc03ceec8c83ddc0323ffff8f8f3bbe3e03110707
  | 2, 9 => 0x3fc034ccc8c8c2232323ceefffff3bb2320f7700f8c2200003fffc8f8
  | 2, 10 => 0xffff2320f7700c82ccc0003088ff37d33323203110707c223fc1f4ccc8c8
  | 2, 11 => 0xd333fc034ccffff0c440003fffffff3ddc03e34ccf8c82ccc0000b33ffff
  | 2, 12 => 0xd333e3200000000fffc00034ccfffff3bbfffcb33ffff2ccc0003fffc8c8
  | 2, 13 => 0xf3bbffe00000000c223e003fffff00fffffc03fffffc8fffffffcb330000
  | 2, 14 => 0xffffe3e34ccffffffffff23fff0000fffc00dc000f8f8fffffffc3110000
  | 2, 15 => 0x2ccc03fffff0000fffc0003fffc8c8ffffe3e0000fffffffcdcdffff0000
  | 3, 0 => 0xf3bbfffffff0000f3bbffe3fff00000003e3e0000ffc8d333e323fff0000
  | 3, 1 => 0xc223e003ceef8f8f3bbffffffff8000c44000000000fffffc1c1f0880000
  | 3, 2 => 0xd3333f3fceef8f8f3bbe3ffbbbff000003ffff0880000d333fc0000000ff
  | 3, 3 => 0x1ffffc8c8fffffc000003737ffffe3e3ffff8f80003fffc3110000
  | 3, 4 => 0xd33323fc00000002cccdc03fffc8c8fffffffffffc8c8ffffffe3ffffff8
  | 3, 5 => 0xffffe3e00003737fffc03fffff0000000003fc3110007ffffe3e3fffc8c8
  | 3, 6 => 0xfffffc03ffffff8fffc00000000037fffc0003ffffff8ffffe3e3fffff00
  | 3, 7 => 0x1c1ffff000000001c1f4ccffffd3332003ceefffff3bbffff4ccffff
  | 3, 8 => 0xf3bbfffffffc8c8eeeffc03ffff8f80000dcdffffc8c8ffff20000000000
  | 3, 9 => 0xfffc0003fff0000ffffe3e3fff0000f3b80000000ffff0003fffc0000707
  | 3, 10 => 0x3ffffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d6d6ff0c524003f39393ff0a4a4003d494bf0f525203ff4bd80f080a4
  | 0, 1 => 0xffffdbdbf000000ff336f240ccc0c0573327240ffc0f603c2b6b40ffe4f6
  | 0, 2 => 0x33b43415fcc9ed54002427afff6f600cc90dbf000909e80024028eef0f0
  | 0, 3 => 0x573f276c57700ffff2ffe495c39292ebffffdba000000e82148000fff6f6
  | 0, 4 => 0xa80cd84bfccffc9033f4b4aa303624a800d803a8bff12abc2feb6afff6f6
  | 0, 5 => 0xa83dfd6fa88ff00a3fbd3d153c6464fff3b7b7fc0a480ff3f6f6ff0c4040
  | 0, 6 => 0xa8ccd8d80031212fff3b7b7a0b521257020203affffffff3f6f6e8fff0f6
  | 0, 7 => 0xf16db7fcfffdba0797577a80a400ea23fc240ffffff03f303900f3adbf
  | 0, 8 => 0xea23d803a88ed00540024268fff6f6ff33b72403f5b7febc29293a0f5252
  | 0, 9 => 0xff33ff257110f0ffcf149928eff0f2e80024255ffffffa0000003a98ff0d
  | 0, 10 => 0xea3ffd4a8eff2f25c003c240330036a3828280030002415cc02dbfccc9c9
  | 0, 11 => 0xea02b403fcfffdb54310103a8fff5bea02d803fccf4c0ebe3feb7ab8ff24
  | 0, 12 => 0xffc2b6b55c0898903c292928eff2f2573f6f6fa0c5b4957f3b7b40c08989
  | 0, 13 => 0xe83d6d6faf8ffa4ea27fc2fac8ff89a33bc343a88f600a0394143a88ff00
  | 0, 14 => 0xa333c303ffcededa3bfefec00f5252000024257010b0b57f3b7b68ced0d0
  | 0, 15 => 0xf7bbe7e6af3b6b6ebc2b6b6a0336125c403c368fef4f4141c014ba88e400
  | 1, 0 => 0xea27fc2fffcffed000c00495ced9d9eb33ff03ffff6f6fc3941428e0a0a0
  | 1, 1 => 0xfc000003ff3a4b654312527a88ff0003b38383f0f5b5b003d494ba88db00
  | 1, 2 => 0xffbfcbca80e505000042c2fa085b00a33bc342afef4f4a23bc143ffcf6e4
  | 1, 3 => 0x57f3b7b7afcffedff37ff2fa88f00000c09093af8ffad151c03497100d0d
  | 1, 4 => 0x57b3a7a6aeef0f0a3bfc3c80331236ff3fff6c5040040e8256c2fa88db00
  | 1, 5 => 0xff3f6f6ffcff6d2a3b3c3828fff4f6a8c09092a002400fff3ffb457700f6
  | 1, 6 => 0x432326255c8c989a03d494857600f4a3bfcbca8fefdfd03828283a085b00
  | 1, 7 => 0xfffffffc0372d7f573f6f6ff8fff525c002c27f333f3fa3338303ffcffed
  | 1, 8 => 0x15c00293ff8ffa415d003b55c780d2ebfbfff68e8f0a000c000915000000
  | 1, 9 => 0xa3b383805000000ffc29293fccfdc9eafffdfffc08080fc316d27fccedc9
  | 1, 10 => 0xea0ed84bff8ffadfc214803ab0a4245c042c2d5ccc0c000316d27a8fdb5b
  | 1, 11 => 0xfe33fd255c8c980ff33db000c0808057c292928fef0f4fc310103a8ffb5b
  | 1, 12 => 0xfc3d6d6ea000000543101000f0adad00cc34fc5f0adadea23f40158cc949
  | 1, 13 => 0xa3b3c383fccd2c0ff234a03a8ff252ea3ffd4bf085200ebe3da93ffef4f4
  | 1, 14 => 0xa3fbc3d3feef0f0a0000003a88f400eb3fff6fa9fff5fff0282028f0a4a4
  | 1, 15 => 0xea3bfd415100d0d008c00c80f3bfbfebbfffee88ef05003c292928ced0d0
  | 2, 0 => 0x573f276c0ecc0e0a3c2b6b55ccc9c95c002427a8fff5bfe33d903f80a400
  | 2, 1 => 0xfe33fd03ff0adad141c016ea031212ea232403ab8ff2dfffffffc5400080
  | 2, 2 => 0xe8216c27a8ced49573f6f6c037007fff3fff6c0cfd2d2a3334303f7f52f6
  | 2, 3 => 0x1c016fabbff36004034340fce4e4141801400ece0e0ebe3b6b454700db
  | 2, 4 => 0xeb236e2407f5bffebe3fe93ae8ffa000312527a185f0dfff3ffb550f5252
  | 2, 5 => 0x543d49480000000abbfdbcba0c524000c09093a88fd00aa23d003ff8ffa4
  | 2, 6 => 0xff33c30057600fdea23fc27af8f4a4ea33fd240ced0d0fe3ffd6e8eef0f0
  | 2, 7 => 0xfff3ff93f88ff00ea3f6d6d5dccdcdea67fc3d5ffc9ffea27fc0bab0a424
  | 2, 8 => 0xea4290115fcc9edea2ffc4a8eef0f015100326afff6f6a3a3c28171f5f5f
  | 2, 9 => 0x3d6d480ccc0c0423325268fff6f6a333030057700f6ea0200015efc9fb
  | 2, 10 => 0x5733272457700ff01c00293ab8ff2d003101017100d0dea63fc13fcce0c0
  | 2, 11 => 0xff33ff03fccffc95c443c3fff8ffad159803c3fccf6c000cc00d8033093f
  | 2, 12 => 0xff33ef240070052ff8282815f0adada3bbc3c00ffffffa8ccd8dbfccc9c9
  | 2, 13 => 0xebbbffc00302424ea23c803ffffff6fe23fc03ffffffffffbf7f6a031212
  | 2, 14 => 0xabbfcbc80fcededff33ff27f1f5656fcfd49d80f0a4a4fff3b7b57100404
  | 2, 15 => 0x1cc02ffff3b6b6fc314903ff0adadffc292900f7adfffc3d494bfc08080
  | 3, 0 => 0xa03d6d6ffe0a0a0ffbbffe7ffef4f4003941400c0ad89ff33cb03ff1a6a6
  | 3, 1 => 0xea23ec03feefdf9f7bfefeff8ef4505c00000007000adfc3d6d6fa085000
  | 3, 2 => 0x57733737feef4f0a3fbc3f7a8bff1203c6bebfa084000ff23fe0007700ff
  | 3, 3 => 0x4002fffce4e4ff3fff480333636ffbbcbc3feffbfb000c6c6d7110606
  | 3, 4 => 0x57f327b40100404a8c0d893fccdbc9ffbfefeffced9d9fffbffd3ffffff6
  | 3, 5 => 0xfffffffc0000000ffc292b7f0c4040000000240110006fffbf7f7ffff6f6
  | 3, 6 => 0xfe33fd03ffefffdfc3949400030012fff39393feefff0ffbbc3c3fe8ffa0
  | 3, 7 => 0x4080bff7a4f6000024255ccc9c9563325028eef9f9a3c2b6b55ffffff
  | 3, 8 => 0xa3fffffffccc0c0eae3fc93feef9f900c0b4b7fece0e0ff236e02a001200
  | 3, 9 => 0xffbfcbcbf80a400b7fbc3d3fcfd2d2ff82928003f7f7f004034340110f0f
  | 3, 10 => 0x3feffff2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 465 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 465 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 465 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 465 then wireAt i else 0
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
  | 4 => 46
  | 5 => 886
  | 6 => 1635
  | 7 => 334
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9089be04
  | 4, 0 => 0xfbd209a8e545faaad2ce9493cbf2de12c4c866f4b8be802ab4592b2ab436cacfaf887ef6a5cbad85a38d4996a1dd21ef95e45a7c926865c17ecd67697e0147f57c110804784978d3772c9a4772a4e4ec6511838562328a3a610aab435c82f5e85b9a63315532718f4c9c4594496c77a646943927396f3c9638b0500e347e33b03319f09932f616a92dfb9e4b2b582cfd28df1df528bb0bb024f274121ee341441b130422190a9dd618ea38d108c4963e07ad6e7a0121ba8d
  | 5, 0 => 0x9484d34091e23a408fee58c08f0ca5c08eeb34808e95e6c08e11f6c08c8e99108c4bd0d08bcc40808b5cb4208aa392c0890203c086b690e07ad6e7a0790d9fe077b194d07684ec1074e8f17073c405a0724aadd070c9f3706e2a37c06cd74d106b6c46006a82eea065910130643a66805ff9bda05a5c9fe059dd3db058fe465055b765905329513051b61a704d83d2004cac7da04b8a1b804350ead04048be203e5fed803d00cb70362dc1a02c8305402b48aff0261291e025ddcb30243d8e00224d1a90178754e0147fa0e0132b46c01154d8a010ccc2b0109f1d500f3c3f500e591e500d9f5fc0098e8780093ac4c00702f1a0055aae10052281c00338a3f
  | 5, 1 => 0x142de1b614025d0113e6eaa9137fdc2e137f62aa132d131913159bae12b4a65d1236a64c122dc39a12124ae211fb318c11be4563112f477a112b6fc1110b5d3810e3b3d2109e83bb107597a3101e58740fc6b1370fb248890fa22c4c0f92a2800f9074930f8615460f4949640f49110e0f0c6b6d0ede60e50ec0f3260e8ad53b0e7a7e3d0e56ce0d0e44e3c10e13303b0e10540d0df4397b0d7490d90d47efd80cec75d20cea849c0caa205f0c9a770f0c661d1c0c5bfe770bbfa0060bbea6410b995d940b43189c0b3efbdc0b19c5670b0976900add6f310ab5e73c0a393dcb0a2589360a1dcd140a0306a009ebccc409d1063809b0a43c09879ef30951d5d6
  | 5, 2 => 0x2069408f204f3c8420267d321fa8bd331f9a38f11f5ed49f1f15fa291eff3c0d1e3f81531e32c8581e221ad31e18f9721d424ff81d23ec1f1d16a8981d09dcd41c7ab7341c774be01c50a1dd1c3786351c228b8b1c062a561be856001bd5492b1bb2d4161b9d63541b951b0b1b5e28e01b52470b1b2a690c1b2038b91afb2cd11aea62181a720e0c1a299be11a2859421a28332a19ec1b0719893b27193dc3ec18fcf02218de22f218dd5d5318b3915118a906a318874a9718295ec018285c88180bd65417f15dff17933e431755a4a5172f4eda171b592b16cd1ee716ca91b016b4c83a16a4c96a16a1871a16188bc4157e5991153b540814b43bdc14654930
  | 5, 3 => 0x2f004d042eb5d9502eacfff52ea643532e1892d92dfb9e4b2de775952dc1003c2da191c62d7894562d755fbf2d4ceb4d2d439c022d3e48dc2d3632422cc21c3b2cbf20b32c06208e2b10ca352ad72b8d2a9fc29f2a83ffcc2a7d91a12a1169b52995cecc290b237928bff20528bcc5ee28ba3aa6289564bf2869132a2840cc6b283b23ce28043a8727e90d6f271084052708324e26c1736c269f4763268914da25dcfae225cef41f25c51bfd25bca91c2540909424af74b5246b0ba32444d815241bb48823a15124239a9c012355a89922ba7db322b0f8f5228a7d2d2278a65f22561ac82252490421ccd0ef217b96e32176ef0020daedd020cc4fb420bfcd92
  | 5, 4 => 0x3a5df91f3a48635e39f4cdd139ad88ec39974ba3396cea8939070ce538debdc538c18f44388e0982387c151338459780383a59333837f6c63809944f37f9315137d908b737b0ce5c372dadf4371896cc36dcd79e36cc055a369a61c0365374ac36314f3c35fd61a435f67b0935ab24eb35385a8535222bbe3508482b34b05588348ed3e93489c8be3482e618342d4f33340960f933c6c974336e0655335ca4c5335509e43327125532a04834329f1b43329a3b91323458a0320b45b131fb312531d2679131b80abc31abddbb30e73dea30e5920a30b0a52a3094fdbd308ecb703071bbbd30630e60304f458e300213632feb7fd12fb9604c2f2ab0c82f11d075
  | 5, 5 => 0x48bdf19b48b3626d48428def48410dbe481e20d647f1d8304775da3d47624177472985db46f6d18e46d2e74c46c8488f469f3af64686cb134617139e457e6ed2455f6c5944f10c2744dbc61344c05acd4492ea2a44363c404301220042ee24e242c4c11242b3ffe6429882df4262935f42620123419d3de4418aea4641883cec413bae62410aa2b040b5977740b174e940a4f94540903425405cbf73401db6793fb8be7d3f96ef743f6bed2a3f2d74713f28cce03ee1685c3ec6a6583e7d55563e46cf5b3e1154b13dff14823d407f9e3d03ca6e3cbe12fb3caa2d903c4bedfe3c2e994f3bfaeb6e3bcd04c63b576e793b4e0f833af6c58b3aea6ade3a92ae98
  | 5, 6 => 0x568680a656485ad65602523b55ba140d553b6b1554fb504c54e1d12954decc0754d6e15954d2498b5477eafa5475a93d54642b87545a73e15441941653e0838653dea01a539db72853636f4f534446f55309da0c52cd1d41527030b5526e9da252328b3251fecb4b51d7ea7451d3d98151abdd54517a5e2a515ca51f507eb31e5012a9a84fa0dd334f9c2c004f3357864e442f624dfaa5094dd87d5d4dd6e1df4d91733e4d072c984cf6d8ee4ceebcb54cd0d7a14c9c45944c8824704c8377704c6fb0d74c2bc6824bfb472e4be676124bce149c4b36b6184b2b37dc4b02de1c4ad17e074ac213184a71265f498614c5496709794930df7948e2539348dd25c2
  | 5, 7 => 0x64b80c6864964bf4648c7242647974ec639db20263731e9563691bda632192726319c89f62fdbc5662b50b756292a088621f127e6212ad52617432386125cdcd611226aa60e502c960df8e6f60d3644660cb61d460478614603cdaef5fc1087d5f98c7475f93f5f15f866b465f63e3975f5d58e05eb962285e99dd175e918ebb5e2e01855d8419315d4be3e75cfe7b195c6f85395c1c4a445b59a9df5b4e0f6d5b3ce16f5b34a03f5b2353a85b0c40965b081aa85af93d455a44fde05a32c9ba59ac288d597db1b859648c8c5963966e5948695658d5fb1458bb729058b0fe06583bcb2357fd2d3257dcd3de57c02d9557a28864579db1bb56bd4f73568d83cd
  | 5, 8 => 0x73d3d0257341886772ba863b7282605e71d21db371c4c81b7187f134715c689b713c73b1712b0a5970ad210b7072cc597063a8ee6fc95e496f907e1a6f6c567c6f4004196f39579c6ed80c5c6ece96f96ebc18fa6eadf5e76e4a127d6dec33566ddc32ae6d84d8de6d7dd16b6d7b1e896d6561886cfeecdb6ce020e06ca970576c93ca6d6c1afec06bf8d9506bbe051d6b6a5fa76b29f5e46b1ffe0a6affe4996af9d10a6af5393c6ae0a6816acfd23f6a34639f6a1cfe056a11d464693fc1c36924ceb3690faf6968d81277688dd1f16861c5a567ec44fd67d23bde677f94d0673cc0d066fe6eb066b9fe1566a77dbd6699168566782f3e65602458652153ca
  | 5, 9 => 0x8ac0deea8a37c76b89fe46fc89ca9d2d8956b5a489335cc88842abe7883157a08770a1d2868e04348597f89d852898e08303109182fdaa4e82ed4ea9824b0184823dee7182246d1d81daba458122d44a8100328d80f2c1f080e91f9280c2d2d9805e46808034c4157fc24cd47fa6dc4d7f9150147ef64ec17e7b85237e0a18037d3d64517d09ca1c7cdcedc67cbbc0487cadf6e07c9b1eef7c4141777c23ad047c1ba1ea7bde9db27adddda27a0a1d7d798c0b8b793c73ac791c8de678fd1a2078b5aef678ac52a57889e7b877aa50b9777e04097735165b7729a53877027e20764ab59a75a4a522758048917505944a74fc8a7474b2041f749dc94673ebe5b6
  | 5, 10 => 0x9f7fe6c09efdb3469de003349d99c5f29d555c7f9cc5f8c49cb1171b9c9aebfd9c81a2d49c6958e89bd459339bca12009bc2ac2d9b8f49e199bac9ac99a69f429968b29c98fa57c198d59dd998adc64f984234c8982961c0973a34eb9675cd979601674695c9cbfe94702cee941383fd9405a18b933eada092f677969292661f9220d89091e3d45891de917491a10058917d68a390f27f9d90f184f890d24349908cc9bc9058cb5d900f5423900072748fb6a8ec8fb5de368f7dec308f453bcc8f09cdb38eacd7698dacc0f98d87b7a98d7e08278d56dc198d194afd8cf6e0108c8352068ba987f28b8a0d558b819e218b814dea8b778fc18b4942518adaa213
  | 5, 11 => 0xb7ebf731b7a24459b61776fcb433a045b38becc7b3348f9bb3258a1cb2e8e875b2d406ccb2d27ae7b2a723c5b24d1035b063eeb1afde852dafabeaeaaf803ad2af406b75aeba79e2ae73dcb9ae5171ccae4c5171ae2453f0ad854fcead686a27ad675019acce6adeac914ef6abf1bdf3abe36b13aba838e5ab8713d2ab570178aad1ab8caac41488aac404bdaa99039da9ede3b0a8e2204ca8018125a77e3186a7412d4ea6ff5e77a67a8be9a5e60bcba589cc51a56cad19a56ca09ca565a4e8a45a6af1a4079c1ba38f7d09a379cbcaa307ee11a2e58324a2aea1d3a222caeda1ee009aa19955e3a17ac769a166bda8a079b4eea027f0f89fe488199f833293
  | 5, 12 => 0xd7b58aaed7ad06c5d7038ce4d6a05dc2d653f1dcd5ef7b0cd5b596c2d58f97c7d4b2eca3d428b4dad39ecaffd2eee1cbd2627611d1451523cf10b30cccb19334cc4fc135cc33711ecc2c23ebcc162494cb9a1da1cb117d54c9470dfdc8be01aac859f033c7c0195cc67a15b8c5e7cf93c5a03213c4d157c7c496cc6ac474617dc408ba09c3758788c35ecf9fc2f15a8fc251c5e0c1f16c3cc1b10279c19da270c13f19d5c0f24c12c0e70439c092914ec07082afc0122416be3b0f71be0a35fbbd343934bd294d1ebd1b1417bcee018bbcdffdbbbc4b0027bb285772ba1d4415b9fb990bb9d11321b9d0b278b9b35a16b9195ecbb91116f1b8310683b7f2e0f7
  | 5, 13 => 0xfce2ab37fbfaacd9fbb2bcc7f8578e8cf7c80cbef76636ddf6431952f4d8388bf42a1bd8f2e6fb38f26ef951f2276a11f0fae957ef15a53deefb0bf2eed8a105ee8dc036ee7e32e6edba6b0bedad1d06ed559a17ed0420d0eceb9fe4ecbfb75dec3aed02eb4fa59feb151dbdea1a61d8e86eadd9e75cb888e5d7bd28e550de42e4e4d186e48203f6e43552a9e408a122e3e0a439e3dd81ade32ff43be2d482e5e2bfc083e260d274e1feb8d9debd14b1ddd2db93dd4d27fddd384654dce4e563dc33a778da2b39c8da166bd4d981bf50d8b090f9d7c09221
  | 6, 0 => 0x60cd80305ebaddc05c60ffd05c2e5b805a428b6058fe465058bb9c8058847cc057b9d400577dcef05616d1d055d327e055b8cbf055b7659055822f20514ee4f050d3e68050397dc04e60a0004d83d200441ee4204407216043f57a20426c12a04048be203cfc18f03c824f603c3920803b7a8a903a14a47038ce3d203235b95030151790301141702f700fd02b747d702a410a6024cf25e022d1ca7020b6cf9020a4ccb0209b1ed01f3239a01ede92d01e5f74001e1643001c5240301a2b91601994d21018b3ef6017d83020171f03a01675cc80161a7b5013944b6012a90e600e448e400d0f13400a6f93600844ac60072984b006e62e8005e6a2300326c1b
  | 6, 1 => 0xbcc18e10bc014940bbbcef60bb393cd0b52e0810b49232f0b432dcd0b3075940b0c4c850b0a30620b00a9aa0af7dd4a0af3f7930aec0c210aba589b0a95e4cb0a5d26990a5ae0680a5425c50a36f6260a3016980a1b0f030a11b0e409f7519609f60a7909bd602109928116098dab74098b4d37097b22780975abfc09727e5c0961e184093cbb2d0931a3dd092d16930923517c08fca0ad08ea8dc808e11f6c08d851ad08c94a7908bc0d8108950e49088e27220865146d083745070815841d07d883a007baffa207a136580731d38a070ff61306a4f39606a212960671a883066da5f006619de2065d7da3064d4d080641460f063c2be60628cfec06180ec0
  | 6, 2 => 0x11fb318c11f2c8e1118e27c9118dabdf116b98a71165a455115fceec115be935115886ef1144449011427655112d08c51120911c110ad0fb110a812c1103d87f1101e1dc10e3b3d210cf763410ca8a8210c83845109e83bb10858ef41053ce3c1047ecf1102e12660ffd50880ffa72b80fcd6dd40fc5616c0f9401e00f883ef40f8406ba0f49110e0f2a314a0ebfe8580ea9e18e0ea203b30e9f36a90e9eb0dc0e88dd680e4075420e3b6a980e28fd9a0dee37fb0de2e4dc0dbaa2400d97daad0d8a78630d6b13860d38c26d0d15dc7d0cfd36fe0cf59a650cdeb1350ccebfb60ccaab9c0cc243de0ca690260c8240e80c5bfe770c41349c0c3ad85c0bde1139
  | 6, 3 => 0x18874a97184a1d88183d1b921808e6f117d08f5317cafa6417b9864b1796bfd1176629e41755a4a5173d961e1736ec311720d1bf1700d79216bf856116b4c83a16afde9316a08a2a1673e0431650005c161cc14315f4eb3915da11fe15d538f7157e5991156609b41559d55f151b9c0414f99a1c14ef6d5d14de6d0414c2563414b43bdc14b0c0ec14a9ede914960e581489c1ce1488e4ba146cc86a145aa1f01458fb21144d16c714313dd813e581fa1375a6a1135d8c071348d9f813397746133196e9131e4a2e130e81c813003ada12e1a01512d47e7812ac197912a2c9fe1266245d125f5f2512550207124deffe12483c3f123608d9120d8634120c14fd
  | 6, 4 => 0x1ee177821ee02dd91ead37b71e78d96c1e5d74471e42a4901e24a8541e1cfc8a1e175a4f1e0a5f821dc24d771d92e6271d564c401d3667181d2777031d244a2a1c9da1521c9a01b21c6faf471c66ecb51c6435c01c4bbf9d1c2daf401c1f2c001c139a9b1c0fb4e41bf470101bf181331be856001bd883b61bb76bd81bb31a601bb2d4161baf32671bab377d1b951b0b1b8af34b1b845cce1b7de1f21b7b12a31b77164e1b6caeea1b37de001b283f851b1be4471b02b49f1afb959e1ae6a9b31ad032d31ab851c91a720e0c1a58787e1a5847001a4d739c1a134b721a0df80019e2eba319e18aba19d4a1ec19cd055319a50bc11974f1fb1924412a18c750c7
  | 6, 5 => 0x24c565e9249d33dc24776629246b0ba32454bb41243386d523e4002023cd840723c08c09239b06bd231d206c231143b0230353b72302ae792301f35422f5e20822d7a0e922bc7a4a22b8a04022b1fda822a4b1e5229797a22291ecac22745243224a02d2223f8f2f221b0c022213291f220100ea21f5701421e5d39421de019b21dabeaf21c873e221c3601121ba231321a79a222185dc3220faef9920ec007520e7fa1520a26682207423b8206ac5ad205e97e6204df0eb204879842038078e2034f6f52002da7e1fd394131fc401311fab471f1f8c9b4b1f7033c91f6d56951f5faade1f4b77d61f46d8371f17085a1f15fa291f0b0e131eeef0571ee40ef5
  | 6, 6 => 0x2afe007f2adf57cb2ac37c4c2ac1145c2abca6ed2ab5dd1b2a9fc29f2a451c982a1e13e32a14fa352a0b15632a09aaba2a01f20a29c39fc329bf584329a2cbdf299096fc2985a5202976bc8a297347f9296e0c502947dff9293e57a3292bcea729232a8b291d92942914a83028f9de4e28c866bf28c37e7828a780d1289564bf2877f1b8286372ba28436f922842b0512827061b2817db2b27f6552627b91a1227ac4ee92796f78e27816527276b1910274709eb26e19bf926cd203e26c9fd0f26b5e28d267dd77926124a1125f1f23e25d97c1b25813dcd257a3caf25631d91255da87e254090942538f3fb251e7d0d251cb638251c6d4d24d7fee224c59a7e
  | 6, 7 => 0x314741ec31402d1a311dcebd3109331e30f2740130e710b830ddb4f430ccd85e309ce17b307c86203078e47430730705305d61bf3050d727303c473e303af158301552d12ffc32442ff352832fddb75e2fd7bf452fa48da72f7931982f64f1df2f5ce82a2f3d66202f3058612f15db7c2eea24e32ece6e812eca6a882eb71a152e9caf902e9663b42e7a69912e0a8cdc2de775952ddc104b2dd0ec1b2db5bf032d532f8b2d08502e2cdde00d2cd1ff672cced7b12cb6807d2cac332f2c999f432c5399fb2c3f8a0e2c36b9672c29638b2c06f89e2be101972bd85e3c2bd5ac642bd1d9282bc5d47f2bbcac362bbb15d22b8ed06e2b85c7ea2b4d31872b1c89cd
  | 6, 8 => 0x39c7661539b8682739974ba339854a67397042b7393df59a39259e2a3921ccae38e54dd938821eb73857e68f381bd1ac37f21e4437d13c0137ca89d3377673b33763c8813751393f374878f837397a4e36ea1f843654b14c364bd8133645a900363545e4363058693620fe15361783c235a2d593359b38fa3593237a3585e6253583217135745e4b353688363527df7d3521824334a85e03348f1933348c761634676999343a4a0033fab3ad33d430da33d0313433ad40563385269b332042ca331e190f33196ed1331424d1330fa25c32cef65d3258a176325106553205e4bd3205ae3631fb312531d28e0831b06e233165f221315a125c31568d0c31531556
  | 6, 9 => 0x41740c4040e66bfd40e4040d40a3c11f40a1732b40594fc7401bafd94000f4103fff2dc93ff925b33fd834593fb386ad3f63e6a53f4a0a253f42ac8c3f3809863f20dff83ec6a6583e7d55563e7363463e6f38e83e50f8593e23f2c13e1de0663e098afa3de21dbd3dc55f833db719733d9e1bd63d6ff7753d2120be3cef0daf3cc4f7dc3c88efb73c699caa3c19bdd03c08d0233c032a9c3bf267513bd19a6c3bae09813ba884183ba6b5dd3b892fe53b71d4df3b6bce423b6818073b6380453b5be3ac3b576e793b502d9f3b2eca0a3b1e114d3ae9ce7c3ac4186f3ab80dc43aa47c063a9251ee3a8dfb543a547f923a48ad4d39fa7f0039e4241039d79fc6
  | 6, 10 => 0x48b95524489628e548410dbe4801b42c47fd92ed47dfeb0f47960377477d020d4766983746c87548469753b5467dcc6d4674e8c846671f6b464c7b3d4620bd9f4617139e460f770545e89c5645cfb2b645c2652e45bf42a2457f48174576a3ab456055d1453ec91f450e77d2450c8b4a44f063d14486e3244474a3974456d0ca44429369443e8d71443af6d043f29ca543edc5f643daf33c43d9318343cb5b0943aa6ef04393c53f4386f196437622bc43761f3c434e45bc432df373431fd29c42ec918342da53d042c4c11242be05b742bac10b42b3ffe6429235b04288a1e2426e1a3a426d267942620123425c78674259a918424fa5db41c3d54e4195a14b
  | 6, 11 => 0x51b73c5351947390517a5e2a515ca51f511a7acd510abe8b50ebc68350e9abd850e21701509b90c75097bce7504d8daa503fa742502d5b734ff25d8b4f9c2c004f8eddfb4f7eb5964f7c86524f3abcab4f13b5634eee124f4edba5b14ec413624ea178524e7f1ab04e615d3f4e4caadf4ded688c4da83a984d868cf94d81105f4d75b8bb4d694edd4d5c69ff4d1c2d964cfe9fe14cf6d8ee4cef03354cb46cdf4c8824704c7768a74c6fb0d74c43edc64bfc22cd4ba6bac14b5f42a74ac213184aaf65c74aa2e8724a8c00084a74287b4a71c08b4a506ece4a37336b4a24966349c3ea664995e5154965b331494433b6493063fe491e25a448f62b1e48d60bdc
  | 6, 12 => 0x58771c2f58763dbf58118ce657efe34557b66df357a8c74d57a065a557945add578aea255760c4575702f98556f5181f56f48d2756ea267d56d3635a56c9ebf156b903125669f096565a8670562a14075619e38e5601bdda55ccb00055a686c455a5bbbc5551b95155439753552f4e64552096315512884754f3f7a354ddcc1a549948dd5483fc3e5474e47a54706193545da673543d2245543aa4ea54333d825410bea254070b6753f0c1b153d1407f538c3adb538ac9a45389d78b53841f38537675045345d52b52dcaa4c52dc314052abdf6852928e3352916c03528c8c5b527c02115272d749523e28e6522bbfd4520e06c9520b274251e2937551dc96f4
  | 6, 13 => 0x60843101604ed92c602b94e95ff763025fcffbbf5f9de47a5f7583615f507eba5f361adc5f32d0da5f10b2e15ef358bb5ebef83d5e850c2e5e81c4ba5e63fd6f5e37eae75e2afcce5dee83095dd3d9705dca3ab45dbd96515d8d95d95d8987e85d854b205d83e51d5d6620b95cff948a5cc93f5b5cb119c15cae4a125c79cf6f5c6be1a35c625a425c54592b5c4161a05c1a48d95c14adab5bf3f2be5be879b25bb97c525bb5adc85b883f5c5b69a3745b38b71b5b081aa85ad564ce5ac8c95f5a78b0445a617d2259cd5ea159b1a38c598e4c1a598508f1597a62735966bcbc5947f7d25935f2d85916ad9958fc99d558e0f56858d42df758d025a958b3d624
  | 6, 14 => 0x694cb0af692a549a6906b5d568e1102d6833f4b16799f1a5677f94d0676b5fbf67542b2d674c6b7c6741099567219c706717446666d1237866c4266566c37efb66b9fe1566782f3e664ca8b2664153766637ed61662cdfd165fe5af165c7bfcd65c3bc5865c0233465b1cdac657ecc5b656e6e646561799a652c7bf364f23adc64d50a3064964bf46471d853643bcb12643589ab64279ec063ffc1c263ef39a063b5d13463a400106389ddb2635b1b1f634917dd634254ed6319c89f631475616311f2e662fe4fc862eda31e62c2dbfd62756d41626eb1e6622b7c7161d226a76199633c6190f0196161de6e615f549860e5074d60e1a5e860df8e6f609c853e
  | 6, 15 => 0x7322843b7281564c7266b21e7247d0be71e1419571e117b571dc6c037199248071933fa4712b0a5970cb5ef370be075c708ba283706c963070565af1703596b67026a4b67021fbd9701159286fc4a5d16fc495596f4cd47b6eef96c16eec62926eeb22ac6ee832b76e01e3476ddefcc36dda5ec46dd56f086d7b1e896d7544b46d36cfc46d31bc8e6d3130ea6cfeecdb6cf46a376ce311c76ce020e06cd9f4b06c97a8316c8bb5206c512b576c2814d66c1bc1516c1afec06c1964aa6bfccff86bf35fce6b6a5fa76b4aab856b4843956b246ed96affe4996aa67e026a96f6786a636d516a11d4646a0c89e869d8b9f969c7776269b4314e69762b5069753411
  | 6, 16 => 0x7ddba8fd7d448c217d3521fb7d26d3167cf0cbe37ce858337cdcedc67cb1d1a97c8fff5c7bf4fdf17bde9db27b6659f77b5e3e907b50060b7b0653337b03a3597ad7fe397abfe3e77abb7f277a8610fd7a703e117a5ebac37a134c4a7a0f48517a0a1d7d79ae7bca796f9388794e7baa78fd1a2078ac52a578a4b60c78940b287891d7de7889e7b878824b1f784e6c227849095777d9f84377c0a98777bc52ed773b96547707f6fe76e5e8d476cf8619767fc3f97649e0077620d9db75898213757fea12756d0a947513a54f74ff939a7447e5527446ee657439b3117436c2fc73f6c92173e32aa373a8733e73a54848738f6fcc7386190873805da67356f247
  | 6, 17 => 0x892c0b62892a7a66892337c588ebe56b88d6629e88bd4e9f886db9d28868ebfc8858f61787fadb4487f06ab187edc77087d8705787a2f95b877ec667877e1b0086e3004086d2489f86ae923486409fd985f1ffa585ec4934856f6557855cdd6b855abc7c85128672850246bf84db3f7784d7bf1884c5bcaa84b477f384a9b3668464301083f5ce2183b53491834534f082f0bcc782ed9a3b82bcaec5823124e4821bf4bb81cf6596819839db816e44d58151f4be812df40481205ee98095b37c8092d7c880538a1c7feb15de7fe6bc2b7fb108cb7fa40e6c7f9823c27f0ca7ae7ef8698d7edfe7cc7ecb957d7e2076297e1bcae37e1781107e050aab7df55b90
  | 6, 18 => 0x957ac23e953d8d48952150029517d3d994649014942e04ef934b6f3193412b5492f15f339292661f92842c0c9209cee691e3d45891cbeb60916febaf916dcdb6915af28d9146b2d491356300909c2ce9907824a990548404904fc08c900b01e58fc620c68fa50b7d8f716b5b8f6d2d8d8f62cdd48f2009d18f17f3378efd80aa8ed5ab748ea53ad08ea042f08e78881a8e083f988dd75d228d7e08278d40dfab8d2cfeff8cca83998c28f16b8c2210848c06b7dd8bd521648bc2ae1e8bad7c278b8ffa458b778fc18b6d45d08b1b0bd68afb57b48a37eba78a343b478a2530878a23defe89f7fe8389bd03a789b67c0989b25f7d899e08708979e1f8893dff18
  | 6, 19 => 0xa11cf321a102a0eda05adb58a0482038a020cbe8a004364b9faf69ae9f54ba9b9f399f979e62079f9e5b08a99e112c7e9e105a449e0de6089da607bf9d4d8f379d3835f49d27d37d9cf538509ce595d49ccc3c139cc5f8c49c8bb0799c40ab8b9bdd201e9bc5e5059b8f49e19b784f9e9b1999889afe2f289abbed729abbc7df99f4f26699bac9ac99a54ddc99897723993dc5af9901af0398ff27d998fa57c198c5d9dc98adc64f98a08e68986b3908983672419807e41597572b6497348d9e97233ca896ea092096dc081a96bfe1db96bc75a696ac916196a5a0ef967da4329677379a967679cd96764f6b96644a719630702895c6fe1d9599b780958f6af2
  | 6, 20 => 0xaee8c98daed0c42aae966fb7ae73dcb9ae5961f2ae5171ccae11f6baae09cb05ad54fc4fad0cf8d1acff09e8accf8112acce6adeacb4845aac3952f1ac054cbfabe2af93ab786a16aac41488aa9ae63eaa2d4474aa0e7879a9fc634aa9f67914a9e897d6a9d5dcb6a9c5ffcaa96e5ee2a91e7c5ba8db2695a8c1fab7a8aa0984a86c0463a82e3c32a7fe29d8a7db9f2ca7ba3eb9a7a8cba9a7996183a7602fc7a75e5985a75afa38a750faada74d65bfa7412d4ea7402bfda717040ea688bd8aa63891bfa5d44b74a4ead9a6a4c2fa4ba4a16e8fa48beba6a4786ee9a3e855aea3a686d7a314574ea2f61766a19a7f72a183bb70a171ee6fa16c3686a15056b7
  | 6, 21 => 0xbd4c104fbcee018bbcbc36e3bca12076bc3fe7dabb9986d2bb77394abb769134bab7bc09ba8ff7d3ba830677ba55b145ba37939ab9f6c2c1b9d5aae3b9c97688b95bb19fb9097a58b8e06c4ab8b4edc8b876860bb86b8877b83c4765b7ee3b80b7c5fe06b77c6053b741bdb8b6d03a33b66bc655b65d3d90b6522288b626eda6b5fb4cdfb5daaa3eb5da73f7b5b83f51b5401721b4e52d70b4505e97b4399b8eb40bccfcb3cfa1f8b35b25a5b2fcac0fb2fc1b60b25f1accb23cafdfb21ea795b20bdbfeb1e8d4b6b1e05bb8b13e9bacb13c8939b11e79e5b112d1bcb10b9ebcafc5fafaafba07ecaf8a0ee3af76c5faaf4c5047af253e63af2020e7af02d376
  | 6, 22 => 0xcb5f2527cb56f506caf1705ecabf1ae0caac5fc0ca7890c5c9bf24a8c97314a4c970225dc90b51ddc8cf288ac8bc95dac8a5e75ac881a544c859f033c83a2353c80b7e56c7dee861c7b015cec75977d8c70e3ce8c6fe11eec6d76fccc699cd5dc5d05ce5c5710380c565690ec5626eb0c4f3b3dbc4eb5f49c4e010bdc49b647ac496cc6ac474617dc41a36d8c3d08adcc39901ddc3573306c355f32dc2aff8f4c2a7d97cc2125477c19da270c145a48cc13f19d5c12f82bbc0ef088fc0dab955c0bda2e7c066cd23c031682ac019abdcbf67b4dfbf416c0cbf0911debe512be3be3372d8be2defa8be211989bde62241bdc11962bdb0e0cfbd880497bd5f4e3d
  | 6, 23 => 0xdae8380eda3e0ab0da3d2689da1b9fc3d9f4505dd9f37a8dd9df6eb4d97019c9d94d0915d942fb9dd926e324d91337d5d8bda17ad88cec64d852b0e2d7ecf394d7e95d1fd7942afed70e1a5bd6e92145d6c891d9d69d9279d628af5ad6169a2bd602ceb7d5710815d55f4066d557b959d3e40913d3d29e6ad2ef5d91d2ad583ed2ad1fe8d29fc851d218f2b8d13f8310d0ff53e2d0d157b6d09cd147d098c201cfc44df7cfc0bdb8cf73437fcf1134e0cf054fc3ced7dd79cec1e1d5ce68187cce5f3716ce3dc540ce2a47f9cdfcb439cdc57779cdbdb488cd8a7836cd62f4decd5ba52bcd0c5e05cd062fcecd01beffccb19334cc876befcc452e46cbfebefa
  | 6, 24 => 0xf14d1ceff105962af08203e5f081d349ef74fa26eefb0bf2eef2025feed8a105ed3b2465ec4b9f0beba23452eb7fc965ea95a7b2ea67dacaea4c8164ea3b506ae9fcc277e9a8a9b5e86d4209e8569389e7146a29e6f44767e6b5e2ece6995140e645f105e610f9a2e5a9c9c7e5963330e516153de4e4d186e4de95fbe48e8760e40ae089e3dbdd98e385e48fe35abf3ee30a93e1e2d482e5e2cf7141e22676d4e1ccd6d3e1731109e0adbdf4dff5af2ddf9bb28ddef4de06dee69d30dee40a45dec8d70bde348b6fddcab0f8dda32940dd8f6551dd60eb97dd56c01add38b0c6dd38391bdd091a9bdcf65f7bdc86426fdc4d143edc2188fcdbeb5971db8c6b62
  | 6, 25 => 0xffaf8485ff72f83bff371d74fe73fc25fd59b9f1fc33e752fb388d94fb1f86a4fae6c8c2fa8c0fccfa55ba7ffa23f5bdf997532df975dc0cf87bc12bf8578e8cf8035d11f7e613a2f79a094ef6eef669f6dc9948f6bec68af67e0070f5d95b89f5899a35f4d8388bf4d7421df49a530af44bf811f40876f6f4078e9ef3f81f52f383db48f1e63184f1532c50
  | 7, 0 => 0x21c3601121bbc3782194e8c9212ac2e42002da7e1f337dd01f1124c81bd883b61bb76bd81bab377d1b8d7e7219898e1c19756bba18e4d82f18c9ab1717fa5bd417e3da931720d1bf16cbddfb16b4c83a167dd838160fcc4615aafbc6158fceae14f99a1c14de6d04140214ae137fdc2e131e4a2e13003ada12a80b88115886ef11517b4b0fdb77810f1082c50dff79080d8a78630ca19b180bf0396e0bde243f0bca58cb0b6c025409dfeacd09bd6021097b2278097385df094cab30093cbb2d08df91c3084d284806fa6a96069e79f60639a9760628cfec060909e405eddccc058847cc05616d1d04c33b8503eda5ec03015179023c9c4d01e5f7400144182d
  | 7, 1 => 0x47e3055c460f770544ecac6d443e8d7142b403ca428384d841596a6a40a89afb3ff40e363f84ea353f42ac8c3f144ed93eeadb903e8882fa3d6e2c573c4a71d63b576e793b24bc92384fac783815205b380f406737ba67653752c90a37397a4e369b906335fb0843348f1933342dd78033e95c013321440532b0e355321432e1315275c3312d15c83111e8b030e710b83059e93d2ffa94c52f9f757d2f60ded22f3d66202ece6e812eaeba5f2db05b7e2ca0dbd52c267a9e2ba0e59d2b1c89cd2ac1145c28b930c1287d5e912835f8ce282fd1562823b51a27f7ce2326e19bf926cd203e2538f3fb246b0ba3243e54b4241a32262318160b22bc7a4a2213291f
  | 7, 2 => 0x7234d19e71bd70cc70aa25dc708ba2837047c66a6f4cd47b6dadd9d66d6cc8776d0c0ef76ccdcd166bfccff86b2fc32c6b0cda836a6fe81768f4ceb268cf3d3667cd6ed166e558d166b9fe15637a6c0262674b946199633c60d0de435ef358bb5ec168625e2afcce5cee5e055c83587a5b7628385ad8f3495929e4ca58a11c4f585976c0583c4bcf578aea2556b9031255e94f9355d9e04755659c3d5551b95154bf0167539d73c7532edde45303909051eabfb3515ca51f50d3c35450ae33c7502e92735014fdb04fd121974d81105f4cf6d8ee4caa10e14c7768a74b8a6aaa4b82ce114ae581bd49ad0c0e49692ff5494c888f48f8b064489c088c489a59ed
  | 7, 3 => 0xa530e5ada4ddf391a3a686d7a1e0eebea16a22aba145a79aa102a0ed9d84e4199c21b0549befbffb9bc5e5059b0231099a099c709929642998c5d9dc983672419774e46f97097d92963188df9587ce5994891ce493e75aab935188d7934b6f3192f78934928010ea915af28d907824a98f977ff88eb098a68db76d598d9cd6c78d4355498bf6bb2a8a37eba78a25308789202c7387fdaa9c875bfda486db63a786b488f8853d32d1837dbab682a57ae6820e193782035668819395d98151f4be7ffebd7f7fa40e6c7df55b907d912c127c3a39737c1933297b86ccb6794e7baa78824b1f77af344e773b9654752a9aed7436c2fc74126c66737400997353b39b
  | 7, 4 => 0xeb7fc965ea312f18e6f44767e645f105e57737f9e412e5d9e366e958e1ccd6d3e179e4b7df3c9290df1b7ab2df16e2f0de30f886dbe19e49db51547ddb303c9fd6825908d628af5ad4fed372d4bc95c9d4ab1eebd42991b3d3975d0cd344bad9d2ad1fe8d182b960d0d157b6cfc0bdb8cf423319cec1e1d5cc452e46cc0856b0cb56f506c8a5e75ac859f033c70e3ce8c660f9f5c6174aa0c5a0ab27c1d923f7c13f19d5c019abdcbd52b618bbd776b4bbbc499cb9e02942b8b5244fb83c4765b7e37ecfb6522288b4b73b2ab37837a0b2ce1606ae5171ccadb9fa1cad1d1118ad1c22b5ac6dc0fdaa585641aa0e7879a848e060a82e3c32a63891bfa568b28b
  | 7, 5 => 0xfe6d716efcfb5a7dfb1f86a4fae0e8cef7ccf55ef3adac55f34f8eabf1532c50f08203e5f004eaafefae6121ee03d179eccb0e46ec19ac9c
  | 8, 0 => 0xec19ac9cdb303c9f0bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1826010100002028808000881440400204802020008005101000c5038808000101c404000004010100000000010000002840c00000000065132402302000004008085006038c0800000142005132002302000a20110115402028c0800000082035110002302000080110100040038808aa0101c60400000021010a00c0118100000008400000001420200000061010000000000d4404008c08000000c2000000000000
  | 1 => 0x19202101000060088080003014404003040a2020018a0110100004038808006081c40400204402020002007101000c83248080000008204003240e202001820110100000300408000100c40400404842030019201101000000084080046918404000008c102000000508100010018808000501c40400324c82020000007081000c80088080000100204000380a202000800110100006038808000001c206003140a202
  | 2 => 0x1a00310100000314408000908040400000061030000020081000c8100808000008220600320062020011820101000800108080040014404002000e2020019002101000c9018808a248004604001040e20200118011010008d320808006801440400300402020012207101000d000880800028044040032440202000080510100104304808004080c404003200e2020020262101800810288080020902406002040e202
  | 3 => 0x42081000000144080000082200000440e202001a205101000c5018808006088040400000c11030020840901000c5100808000018820600214842020012001101000c40288080028014404003100e2020000040881800510288080000182204001044020200000468810000021040c000010220400000c9102000004288100000104408006298840400000c810200020051010000001840800000042060034440202
  | 4 => 0xc4102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x41301120111100f0e0901010d00000004030c0b0a0509080700060504030201
  | 4, 1 => 0xc090515060105111409010f1304
  | 5, 0 => 0x1b18041913041a150511130f190318010013030a051101000813170516000416
  | 5, 1 => 0xb2405230305220d2120030515170f1115181f1e0818050f04151c1d1c160a19
  | 5, 2 => 0x2305220016000816030528030327181305260503210f211a1b03131125131300
  | 5, 3 => 0x2d010317181305042c042b152a03031824170803040f17031829052222182021
  | 5, 4 => 0x162b1513001821031f05050003150305180528172f050f051708080013132e13
  | 5, 5 => 0x343315041f0315323111180f03301113031816171813170803151e1804030f0a
  | 5, 6 => 0x3613350003181305170500000305171801130000010308150818130328050013
  | 5, 7 => 0x524000339001504133813230f0519181816042303170308191f370508171303
  | 5, 8 => 0xf3d060a172b050331083c18181800031823031808191b1711233b223a151300
  | 5, 9 => 0x132b0105150f083e0305190308030804051317192105153b081803131e180503
  | 5, 10 => 0x161700180f0b01130513290018180315050018001e00111305050317030f0505
  | 5, 11 => 0x421504170317041f030318050118030522410f041140130515031704152e3f03
  | 5, 12 => 0x1303031c1800380f00011708160f172f4400001843000513031705211c132921
  | 5, 13 => 0x1190f2f3e1c0308130003080018280f0f130003032113212a11172a030a1718
  | 5, 14 => 0x346001800310f0b2703083a173d033318130513130500132a13450805051505
  | 5, 15 => 0x114a0f18174913014819050a23033a130400170100231c041847180519001122
  | 5, 16 => 0x15170803154c1129430015054b0517011821180518000f1b041917030f291300
  | 5, 17 => 0x174e0303040f03001703180029171317082e01084d0336134315010313172401
  | 5, 18 => 0x160023002a0a2b0f292204151317150305034f2817041300180805031e280017
  | 5, 19 => 0xf05005104050817170500130a1816170008181b18210f041e00170050080404
  | 5, 20 => 0x243d0104210018181f182a181311111303230408521105223e00131700190000
  | 5, 21 => 0x1100130f0927201301110f18000303082a191603051a08191100031601180519
  | 5, 22 => 0x172b2a00130401293e221703002a110005011311035303210504010003050516
  | 5, 23 => 0x81808551313030a0119052e181854050403031711181808221700001c003d21
  | 5, 24 => 0x3b1305003a011b1717031b092e181e08050a155611290013420503192a310f05
  | 5, 25 => 0x21080505080504281718130f1318191508151817180f00051713081815030357
  | 5, 26 => 0xb1225180319050317030a0305150a1908150305181700220105032a05051100
  | 5, 27 => 0x130017172805000303280f031929035817280511002a
  | 6, 0 => 0x2525175c5b01180303032b150315035a042e593b2b0000030304153503033503
  | 6, 1 => 0x11155f270303175e15172e005b18031511032703033c0315035d032e001501
  | 6, 2 => 0x131715312e030362172e18082717001500610060130303000303031303031503
  | 6, 3 => 0x21081627036665172203161827271715640303185d0a11000461000301616335
  | 6, 4 => 0x3626200271800034d000303040515250321152b034608002e23180327212700
  | 6, 5 => 0x1516031703030827030003150367035b172b130a151715163100170013273d08
  | 6, 6 => 0x2e62685e18030303032b672e034605032b150859032e152727642115032e0513
  | 6, 7 => 0x150303030400030367172e04171769173127212e03050364002e052503031503
  | 6, 8 => 0x30f5b2e035b6a6a2e17032b0369162e032b2b54172e032c2a04033527030364
  | 6, 9 => 0x355036c6a0803110027052b271569155b6a250303156b150527292517626218
  | 6, 10 => 0x3261170001351c030303626e001715355b00176d0305155b000568155b1700
  | 6, 11 => 0x5c2e1817183562451f03082715035c6f2503150301032e0f0400085b00175c2b
  | 6, 12 => 0x210334002e0003032e0315170303152500000303030011030303171703001503
  | 6, 13 => 0x18081503031803030070011501151c5b032e686b03030303592b132e002b0017
  | 6, 14 => 0x72210315156b05215e6229180503182104031303581800273318715003151503
  | 6, 15 => 0x36708032e2e0303150303012b670368287315642e1721050803000017150300
  | 6, 16 => 0x3000303152e591515002746055b130316270803590403060503275b08030415
  | 6, 17 => 0x317156118640303030304001503000315151717272717642321001703650517
  | 6, 18 => 0x1500030515650305150003622b2962035b17002227152e160300000415152103
  | 6, 19 => 0x315030304040303111708032169150f05031503031703152b74031869030364
  | 6, 20 => 0x3032a6d0315032e0513191500251c69031515032e0317271803157575045b2e
  | 6, 21 => 0x317692e3225030303035900112915036262055b2e0305031803032b011521
  | 6, 22 => 0x5b27761808170529176227002e080317152a05030303032e621c275b15001508
  | 6, 23 => 0x313151703030801001503035e03170300040503040318252a5969252b000003
  | 6, 24 => 0x151711192f030303186200270513050803031721000003032e5e621567052e13
  | 6, 25 => 0x1513042e15042b0015270303031727172e030518271113032e0308250300036d
  | 6, 26 => 0x31500680362032b0303036927171527080305033221660003001701036f7761
  | 6, 27 => 0x31332055b00032b251503595b2700000578032e151515036403000003150365
  | 6, 28 => 0x152e322e27000303180303050303005b21190300030303031700350303001703
  | 6, 29 => 0x1300460303005b6717650403035b1915172717155b6403031762001711030500
  | 6, 30 => 0x15035e1708032703150317621517185b15151503212b151511171c6a03040327
  | 6, 31 => 0x81e27036803212e031121171516006217030303150503015b0019005b0313
  | 6, 32 => 0x32e170368627a795903662b156816212e03150f271917151818621603172703
  | 6, 33 => 0x303056903035b68150315031708182c15030359770803030303222703032513
  | 6, 34 => 0x216625035b2e1505066d0308150328035b05212b0303112500002e5e59036915
  | 6, 35 => 0x182e62166f13182e03031703006903002e035b32034217641805030403031715
  | 6, 36 => 0x85b05000315002b033503050062085b032e1703032762170313691703440303
  | 6, 37 => 0x27000317031503002e6928622728051503626215662e1703030a2503032e59
  | 6, 38 => 0x130315050503272e27032e271717660364031518660300181505036c5903002e
  | 6, 39 => 0x3030a486a050303032e180403170324000803086c2719030315030321041503
  | 6, 40 => 0x42b110515030503152769156217035c150300080004151727040303157b0315
  | 6, 41 => 0xa1500035b17010362032e03176613612b282b271727110327175d15152e1803
  | 6, 42 => 0x3030326036d1503006a0021030300276615283521056259252e030513037c67
  | 6, 43 => 0x15350313181703030303035e5c22220a646264032725030f0018030325032e08
  | 6, 44 => 0x35b1515172735670817171517276a055e270a0327150f1b2b00112e00150308
  | 6, 45 => 0x4171522520f27165e6703032e031703032b0003030305006d0f03041521192b
  | 6, 46 => 0x6215272715031515352e6703050317170364157d152703150503150015186203
  | 6, 47 => 0x150315692715205d22276415621835036600150318132e032e27151a00150805
  | 6, 48 => 0x3151508641564176266352e0308030323032b05682161031527171315171505
  | 6, 49 => 0x561036f350321620323251722035b031705032e21036c0815316600035b6b03
  | 6, 50 => 0x352e2e0f2e68692a036403031703037e031559682e03030515662e500a21155b
  | 6, 51 => 0x17030f
  | 7, 0 => 0x3626903036717001700000303620017037f695e6715325b17171703035b0303
  | 7, 1 => 0x37f006600032762625b17171503150069170317030303150315151715030303
  | 7, 2 => 0x690315030327175b031515036203170303030317037f0303151717038025035b
  | 7, 3 => 0x62150364001503151515031727031517175e6817691717036d031515171566
  | 7, 4 => 0x171515036617150315640364661715170317270317176203660317270317177f
  | 7, 5 => 0x3032e172715151764175b170317031700001715171703031703031715151515
  | 7, 6 => 0x17172717680300171715031525032e0315030303171717271703030315036480
  | 7, 7 => 0x151527002e1503000317152e6803271703150017152e00152503151515031717
  | 7, 8 => 0x172e170303175b031703000303681703002e5b682517170303030327002b152e
  | 7, 9 => 0x171503155b0315150062620303671717152e0303031766250003032e15170000
  | 7, 10 => 0x171503170017155b036215036717
  | 8, 0 => 0x17171717
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_80 : ∀ i, 80 ≤ i → i < 81 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 81 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_928 : ∀ i, 928 ≤ i → i < 943 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 928 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 943 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448))))) (range_split (range_split (range_split (range_split z5_464 (range_split z5_480 z5_496)) (range_split (range_split z5_512 z5_528) (range_split z5_544 z5_560))) (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 z5_688)))) (range_split (range_split (range_split z5_704 (range_split z5_720 z5_736)) (range_split (range_split z5_752 z5_768) (range_split z5_784 z5_800))) (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 z5_864)) (range_split (range_split z5_880 z5_896) (range_split z5_912 z5_928))))))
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
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1222 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1222 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976))) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136))) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216)))))))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 271 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 271 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 4, 20)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (8246780309131165474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129418__k11_aux

theorem PEqualNP.Outside.V_meta_129418__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246780309131165474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246780309131165474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129418__k11_aux.upper, PEqualNP.Outside.V_meta_129418__k11_aux.lower⟩
