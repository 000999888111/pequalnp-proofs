import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129542__k11_aux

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

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xf0f0f0fa0a0a0a00f0f0f0fa0a0a0a00f0f0f0fa0a0a0a00f0f0f0fa0a0a0a0
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xcfcfcfcfc0c0c0c0cfcfcfcfc0c0c0c0cfcfcfcfc0c0c0c0cfcfcfcfc0c0c0c0
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaaffaaffaa00aa00aaffaaffaa00aa00aaffaaffaa00aa00aaffaaffaa00aa00
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccffccffcc00cc00ccffccffcc00cc00ccffccffcc00cc00ccffccffcc00cc00
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x4f4f4f4fe0e0e0e04f4f4f4fe0e0e0e04f4f4f4fe0e0e0e04f4f4f4fe0e0e0e0
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xeeffeeffee00ee00eeffeeffee00ee00eeffeeffee00ee00eeffeeffee00ee00
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa0f0a0faaa0aaa00a0f0a0faaa0aaa00a0f0a0faaa0aaa00a0f0a0faaa0aaa0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcccfcccfccc0ccc0cccfcccfccc0ccc0cccfcccfccc0ccc0cccfcccfccc0ccc0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x4e4f4e4feee0eee04e4f4e4feee0eee04e4f4e4feee0eee04e4f4e4feee0eee0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x4e4f4e4feeeeeee04e4f4e4feeeeeee04e4f4e4feeeeeee04e4f4e4feeeeeee0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_37
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 33), (4, 5), (37, 5), (36, 32), (37, 33)]
def r1sG : List Nat := [0, 1, 1, 4, 37, 36, 37]
def r2sG : List Nat := [32, 5, 33, 5, 5, 32, 33]
def mpG : Nat := 0x7f
def pool6G : List Nat := [40841466880032]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9f62d3a3
  | 3, 0 => 0xc26029fab305bd34959c853c8df49ac66d69e3502efdd135
  | 4, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80000000833000000224400000044000000033c0000000c2200000022cc00000003000000020
  | 0, 1 => 0x300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x128313736133135332431323
  | 4, 0, 0 => 0x1323
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa1d948ff15b870
  | 0, 1 => 0x7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35fd09a357b29a
  | 0, 1 => 0x65
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 5 := S_37.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(0, 32), (2, 6), (2, 34), (4, 6), (36, 32), (36, 38)]
def r1sG : List Nat := [0, 2, 2, 4, 36, 36]
def r2sG : List Nat := [32, 6, 34, 6, 32, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39737643507744]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000000028000000284400000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 4 := S_38.noCircuit

def isoMv_41 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_41 : Lower dom_41 roots_41 goal_41 4 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38

def isoMv_42 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 33), (2, 6), (2, 34), (3, 7), (3, 35), (4, 5), (4, 6), (37, 5), (39, 7), (36, 32), (37, 33), (39, 35), (36, 38), (39, 38)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 3, 3, 4, 4, 37, 39, 36, 37, 39, 36, 39]
def r2sG : List Nat := [32, 5, 33, 6, 34, 7, 35, 5, 6, 5, 7, 32, 33, 35, 38, 38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [43049113624608]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 15
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9393048f30447dfdb6b3943d8a9a924bd01684ab9298a1eaa1ca37582eb26087ea6ce1f7aa5cb2f747bd7cc6a0cfd4b630cbc9348b049ae44a2eb9a
  | 5, 0 => 0xb6f5a4a5b2f4a1b5a77179049b5b931992bf07eb8fe2317a7cf1c220708f56693e9727f52b6625b42b3eec7d
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc5500000055ff00000000e0000000e0f0000000f0ee000000eeaa000000aa00000000ff
  | 0, 1 => 0xff000000f0f000000000cf000000cf50000000500f0000000fa0000000a01100000011af000000af
  | 0, 2 => 0xfa000000faff000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2b42b429d4b429ccb47b8e142882b428da1429d0b428cec438560419d40428c29428ce8419cc0428c814188204
  | 5, 0, 0 => 0xa70ad00519d4851b8e15014673214670ad4b119c2a028c414794670a806708120519c2a519c205
  | 6, 0, 0 => 0x28ce14
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xa4784999fe00b600ff80b67eb66601ff
  | 0, 1 => 0xff80fe00a47f4980007fb6004981b67f
  | 0, 2 => 0xffe6fe66
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe578c919f855c7aac7aaf7fe36e607aa
  | 0, 1 => 0xffffc000fd7dc108385506a208013ef7
  | 0, 2 => 0xf7eefef7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 20
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf027716ee7213d63e3203a73cd4b4082cc1a8f43cb872bd7bd03a96db900655aa16756be7f93c88b76e5fe7b756fea8574c845666ec2c0b345a9bd3241a8ba423694e4722a0faba6222e0d121671b397
  | 5, 0 => 0xc4a547d2ba6e77cea7119739a58940fea25e47988ac538fc76e5fe7b661cc8035e2627a43bfcf2ea385d57c4195b4b5b059a1708
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8a1010c20300404108080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd406806d11a040
  | 5, 0 => 0x5b68168b6d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_42

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 9), (1, 33), (4, 5), (37, 5), (8, 9), (12, 13), (45, 13), (36, 32), (40, 32), (37, 33), (40, 41), (45, 41)]
def r1sG : List Nat := [0, 1, 1, 1, 4, 37, 8, 12, 45, 36, 40, 37, 40, 45]
def r2sG : List Nat := [32, 5, 9, 33, 5, 5, 9, 13, 13, 32, 32, 33, 41, 41]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [49672053858336]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 9
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7240facdcfd7d0fdcaa443a95b0734f8325b32f66aef32f5d674b9b5c81ec14400b2c14
  | 5, 0 => 0xddb0cf78b77acba7a8aa46bba69388dd9877aea97fefc1c26f5bcf956d6501a250ee41a247453ff3
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000888a22200000000cc000000cc0030300000303ccc00000ccc30300000303088880000888800000003333
  | 0, 1 => 0x323200003232cccc0000c0c222000002220cc880000cc0000300000003cccc0000000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x932c49b214921a4528049584493284752645140432104
  | 5, 0, 0 => 0x95e215d95215952185095284795215052104952105095144093214952165
  | 6, 0, 0 => 0x95214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcba920d70144fffc2bb0a4b80df
  | 0, 1 => 0x2bbefec2920f78000ffc816d1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff808c713e4dc7d81b2e7f81f6
  | 0, 1 => 0x39fefeef1f6e730e09f824601
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5d6afa0bbebc898b1f91fd696742cca90f4249c90d2d7506fd065af5d45a58f3ad8a3a4313ff8a02d806bf417fe20a2
  | 5, 0 => 0xda2fe0cab229b2e990d2d7508c23bb3080b37b3d8009a0d86be951bd5044673d376cf2bb1ab71f56111e74520d5ee7a6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a100610000010000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x44c21a248
  | 5, 0 => 0x49
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050, 2, 6)] (by decide +kernel) (by decide +kernel) low_42

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 9), (1, 33), (2, 6), (2, 10), (2, 34), (3, 7), (3, 11), (3, 35), (4, 5), (4, 6), (37, 5), (39, 7), (8, 9), (8, 10), (12, 13), (12, 14), (45, 13), (47, 15), (36, 32), (40, 32), (37, 33), (39, 35), (36, 38), (39, 38), (40, 41), (40, 42), (45, 41), (47, 43), (44, 46), (47, 46)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 37, 39, 8, 8, 12, 12, 45, 47, 36, 40, 37, 39, 36, 39, 40, 40, 45, 47, 44, 47]
def r2sG : List Nat := [32, 5, 9, 33, 6, 10, 34, 7, 11, 35, 5, 6, 5, 7, 9, 10, 13, 14, 13, 15, 32, 32, 33, 35, 38, 38, 41, 42, 41, 43, 46, 46]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [51879700602912]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 112
  | 5 => 1055
  | 6 => 1646
  | 7 => 411
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe4cdaef5
  | 3, 0 => 0xbd313980af870bd864fd26a95e7bdc4f4a0cf96d370b1871
  | 4, 0 => 0x86646fc7809bcd937ecf90797ce441957b3fcbb77b373f0379a1dc90794bf01f788c91c37302581b7182d48f6f5c639d6eefe60e6b885ab86a6830b36a60a03666cd1f5564a61540647e08d561a11767604693175e08c5f15b29fb4a5a86d82e56ee86b84f91ccf74baae61d4a7049464a3245104754520b458d460443c5d22140f99ed340564bed3e936b0b3c85c5423bbb4a7b33b07c8532f026f42f824ffc2a3084b129353932291504d325ff2c6d25499a88235af62b235040dd227083f820ea5d5c1d15f5001709355e15c5b94c1428c8f50cd120e10b26b4d00ad4c0f00a7647ec08db73c1073c6f7a058d65ab0589eb520419683a0299a0b901c47554
  | 4, 1 => 0xfd289ce0fb2c7c60f83207bef810889cf4194bfaf2de1b88f26fa792ed7307caea994dfee0d8fdace0757d65dff9230fdec6028ad4a82544d362abf9cd6a1badcceb4ef1c49379d1c3ad9b73c382d85cc02d1787be7f927dbaa7b0acb8f76991b6eea8ceb20a03c8acebd891ab07586fa76f06f9a67048aea541d611a4fcd459a1a9849b9cb3584d9c4a62e997e29a26978b53539604141593aafad792b7f553911c56cf90f6c59b909551af8e4582498d8ec4668cb154a089c5990787ea9663
  | 5, 0 => 0xe44e3c10dff4b8e0dd8d2d50db1c4f50d9a7b0e0d93d11d0d627fae0d12d1a70ce919640c8971860c6e736c0be5b7580bb180bd0b891a6d0b6c5aff0b638f590b151dae0ae13ef50a78a5e60a40815f0a289a0109c6e8fd097d5ea10974aac808da23e308d8136d08d6b98108badadc08a93d05088a6ed707f2183807d1a39f078be3c50779e1440776fb62075de1a1073f22250723970607081e4506b6bed5064fb2ab06106da905c44d8205b5cc500593c5bf05031bba04ac080a047dcff4045f545b0439522903dea9ec03c5902b033072250325072602aeb3ff02a14a29028068ea025f05f80212c997019d657801710e110165a3a200b12ff50036422f
  | 5, 1 => 0x1d9c159d1d7ec17b1d426f5d1cfb5a661c82e6021c81800d1c0da7df1bf45a231b93f3c91b7027141b0170fd1ab433ce1a5a30dc1a4225c61a1d410a1a1cede81970141219428bd118dd5d5318c10cb218838b7517c5efe117457dad172b2b7716f3e65916b87e2416654c6c16151793159da6fa157d082d155eac37155b6951153025fa1522100314b9d511147170a3146274e513e1a99e13a19e5a139e5533132aebbb130173af12eb57ac12e3e02612dc87d712cf11b312cc991c12a5e3e71195753a114b5f97104da54e10094ce41006c4e2100603bd0fc62a140fc331420fc10c250f6fe1d30f36c03d0f216be30ec8a3fa0ea65c550e67b0f80e53a8ff
  | 5, 2 => 0x2cf998b82cb253822cb22bbf2c3ccca82c19d5202c1477fc2c0ca3602bf1ae512b8dcb5d2aa11ccc29ed7b1f29db709f29946e142983f992294a899128db9eb528c222d428bcc5ee28b565e8288244cf2868bd0b28595cdb282a9e2727f63b0c26805bfd26449adb2616d806258dd10225302c33251d147224d7809224d00ea724c088cf24bc72d424b889372472512423faa9d423cb30f5239babf923922236236e97932335426622fdb30c2207e4b421ff0d85213ff04120dac0d31fde7ea11fac17e91fa98f8f1f9c9feb1f85a5921f68b0521f5c702f1f0377bc1ef97c851ee8f0751e66bc0f1e5f9d811e5c7ea61e3f81531e05277c1dd59e821db53f5e
  | 5, 3 => 0x3acaa5ce3aa109013a7a8d7239f309b639a4c515398628fe390dfb5438bc47ff37f84af937e75f9337957beb377eb0a5377dc63a37693c4737661f313765cc1c37390c913733157d3725be52371896cc370a847a3671769d360b563335824bb5355b21ea352b095834f6ea213439838e33eec6a033cd5f3b338434453378188233757f7632cff2283282cf1f3270c3703201f2cb31eabb6431a61a253195fab8318e750d30dc702e30bcb79330a37fc430a13218309806d5302e43bd2ffcde9c2fd45cf92f6376102f550c8a2f32efc82f09e51e2ed820f52eb5d9502e9788342dfd36662decc5572de90e152d8b1d092d7fda832d2a76952d25acbb2d1a42ee
  | 5, 4 => 0x4cc464204c88d84e4c525b0f4c4ce7ab4c4b0abd4c23408e4b92d6e24a6f713a497deb374969286e491effb1491d565248ba099948787f2c475cff4e472b32e146fce4a145d0d6f84590edf345316d72451522e544e8f5f744cb22ed44bd950c44044ad643c56efd43c45cd343ad15d743a2152e4392e16b4374ebd443502924434f61d8432d96ca4250fb9a41fb921b41a0512e415165a64150a4814130e5d541130d1a40d17bc240bb84824089c0f4407fc5fa3ff29cbf3fb97b553f6e317d3f6bed2a3f612fa63f3c34dc3ee948943ec01ac83e9390e63e46cf5b3db914303d999ae83d66a2f43d5bd9db3d5b27233c4d7da93c49c6673bbe5c993b8cd333
  | 5, 5 => 0x5aa1d88d5a82c6ca5a733c5e59c233e859648c8c58a7194c5886caf85874949e586869ee580be53257bcfe5057b80f7857a8023e576ab183574e5848572297e056d580b456485ad65646a291562a342a5601a0d955bdb7a055bb01d255a765ef555ce8f6553d1fa35506476c54cce00f54cb01d0547ef5ea545829085453871454272795541ba02053e0b493537fbcd65323cb9e5306430252d7231052c7e18352ae81af52a1bc8051a1965d5174548b50ca018d50542bf350402a28503f735b50382722500d447f4fe76b604fe539214fe4cb1e4fbb92044f39a6814f348e6b4e6f5a124e34e7384e321d3e4e239c0c4e01957b4d168a5e4d0b8c394cc4de37
  | 5, 6 => 0x6af288a36ad86a696ad315d36ac575626a6cdd416a6c2fcc6a5881326a5077936a4a8d0569e9d40d69d966c669adbffd697cc72a6948908f692da67e6925fc78683ead7467f33cbf67e6584866fe6eb066a3fa426675250166436e3e66230f1a65e475b465a812456597fa0765692a2264f9805d64bae476646229df645f12486454d227642e6d0d63f5c6cc62c8009862c69e656292445761612ee760f3f61560c781f760b28a69606bc6d86069bf1d6053ba6f5ff0eb525fc7dd0e5f80abbe5ef8a0b75e91e29e5e0b76b65dc9390d5d998bd05d7bad325cfd1d7d5c9a66725c7410035c5bd3925c3e0c325b7f5c445b6f436b5b51afe25b4eae925b4053b4
  | 5, 7 => 0x79805c3f7930738e782d4be277e203ae77a1aea3779fc60577898712773395ef7683297c7648cbc075cba43d75937c77754511c2753d43ad751ffb7b74ee3f9074c8440674c7ab3c74b0d2a87487a4dc745f7e0d738295e4736ed26e733e865672ff5f7472f2792372e53f4f72b07a4a72023dd071e035187182d48f716ce94c713fc2c9712ff2907119425771192d5070f0148b7063a8ee6fec35d16feaa5496fba93ca6f5a27ad6f4440a36eaa28536e978a136e6b67496dfb30466dbfd50d6d9dfbef6d45504e6d44d3196d0420fa6cb681e56cb064fe6c3900b16c2303796c14fa966bbcb1c26b9004686b836d7f6b81df806b4f9ea46b1b7fde6b03f3ee
  | 5, 8 => 0x8a3bdef589d7fc0189b8f8cf89ab87ce89a628fd8995e41389815a20897d0d65894d3640890831cf88b5524787ceff6287a54cde879f5eae8781f71f871fdc23871d84b886e6e73686db470f868e0434861d57ea86176c7885702530854fe4cc85314374851e2e9684d1a47f8412d60e83d6911183b3331a83968c1583057dc482e85d2e82de147282671e798261932c8260d972824642a4821294d181ed294181d7d3ba81b7935681a805b180f8018980d3b98a805e46808023c9f180034ba77fde72a87eeed9f97ed973697e1b4c1c7df01b717d8460ef7c69b9097c54df1e7c277b607bf38e787b56bd4d7b51d5077a82c1717a588b207a1b7af279a7b0d6
  | 5, 9 => 0x985308dd9834b618982f317797a25e27974925c296dd29ce966a071c9612152395e016359581cf1795689a1f9547dd5f9532adf39528877394fcdbee94c02acb93f6513d93cb200d93af956d93a91978933be82292e41cb992dd40f69283b43292235da6921c8cb191b6679c914dc18a9113b73e9107ddc890734d239070e8458fcacf0a8fa4a7428f99029d8ec44bad8e93ecb48e8645458e3841ea8dd373c98d9f3d2e8d704d778d6f8c528d43c3f38d3584be8d155edb8cd96a688ccb85148cc60c2f8ca064ff8c8352068c70ce078c333eb98c322c8f8c0fe4ea8c0e15308c0b22338bbd31948b9ae29f8b955cf78b298d008b2612a78b16ea558a49103f
  | 5, 10 => 0xa76f06f9a73695a5a708c88fa6f7a4ffa69c3c92a658ce12a61eee7da6050efea603d35fa5f9d865a58500a3a532ca88a51cc206a4e64181a4b5d2f3a4156048a3707719a331d414a3215ac5a2f45384a2d837ffa2a7483da2869d07a27de15aa26232bfa22a1164a214fcdea1c8b62da18ff3f0a18773cfa0cf6af9a0ba12b7a079b4eea04a3b17a03d42ac9fe6dccf9fd8813f9f99829e9f0ef6c79eca30d29eaa1cec9e2b875c9dfb05c29df62bff9d97e8689cd9f52a9cd238e79cc5f8c49c66a2a79c412cdd9c3f70309c1cb0d99c09c0969bc782ed9b73d4be9b5dd0839b266b5d9ad534559a1a47bc9a15672799f6107d99556c6b98d82cb298716f20
  | 5, 11 => 0xb67040e6b6273fffb60a8e88b5ab5276b571f0b6b560fbd0b53801e1b519468ab4a096e9b490d335b480f6bfb452637fb433569eb427f557b41cdbefb3f153fdb3efaf3cb28eee89b263efe1b2473682b231431db1f9ed7bb1ea96e6b18a5c11b0f7a18fb0eecf36b0ac7d30b0138939b00a7878aff0ac42afeb4ecfaf781b3baefcd19caef261b4aedc7064aeda9a70aeb12c28ae85cd19ae2442c8ae15e201ada98dc2ad511126acebd891ac8ed93dac520a3bac47d0afabaab52eab9b53c2ab781aefab648026ab606d51ab07586faa93ff2aaa8f3550aa8779f4aa63214daa0775dba9205a25a8dea596a8a5d84ba886ee21a859e0b9a847715ba770f42e
  | 5, 12 => 0xc40df320c408c3d7c3ee2ebbc3e71becc382d85cc343b101c3139e3bc2f5bf9dc2cde96cc272dce2c204a8e8c1dbe4a7c1d2ac47c17a44a0c1626cb3c1538171c084b64ac055dd45bfafeb47bf84487cbf5d6e27bf1b3da5bf09d9c3bef83eb9be36c392be161b7abdeaca41bdac190abdab1369bd9eb01abd8986b0bd611d39bd568359bd357af8bd0be05bbcfdb54bbce50eccbce36aa2bc689923bc100038bbf065a0bbc5ddd6bb8ce488bb8351b9bb6048dfbb2835ecbad90938ba5278cbb9af0e37b9a0fbe5b98e661fb95cd687b94ca3dab92f95bcb8f7f6f5b8bb2bd1b87aa250b877aec2b841f3eeb838e85fb7c737d0b79561c3b6d90aefb6c955b5
  | 5, 13 => 0xd59757c0d5832e97d5515488d5509363d54e9e0bd4e3ad35d4d43a18d491bae6d47e8181d4151646d349742ad30f2f6dd3025758d2aa8cdfd2a9aeb1d2a6a838d2650a57d1d14aaad1b5fb90d1569283d1007862d0e4829dd0959249d08f027bd06f8d97d0533cf6d0336499d0131c9acfbd9a91ce9cdcbece38f934cdf77cb0cdf6bb8bcdbdb488cd81b51bcd315f99ccb95bc8cca32f16cc971423cc819da1cc49f1a8cc4460cdcb0f6773cae97b7acacf62e8ca5f2b3aca38142bc992aa21c9418946c8ea8f41c8dd8fdbc8d54373c895a87bc8718c29c77f6d62c7585a58c7041029c69fc2b5c69290f5c6891bd8c5e5d943c5db36ccc42f9260c4272aef
  | 5, 14 => 0xe6825d42e65e4218e5e2ba6ce5a89d00e57b3e59e55e5433e4f55ecfe49d5e92e3e16eb1e3cefcece3ce3bc7e3c92293e3ba55d4e3af565de34f3e7ae34eeb58e3430411e254607ee24176e0e1e2ece3e197f5a2e16da0e3e16c08d7e0b1516ee08d960ce043ce32e036ab76e03026fae022ff83dffaed4fdfb6f57edf6ee38cdf30dddddec6028ade7fe4dfddd6cb1fddd54f6ddd5e9908dd5a73e7dd4d27fddd40369ddc8f94fedc0e8547db83d583dae4e31adac772aada504fc1da3e79a9d9e71d3bd9be8b32d975ad84d8e8e4d9d8b898c1d7f36061d74fafc2d701bc70d6f31808d6b9d534d6b2fd9fd6a6993ad690e73cd67f60b1d6414385d5f0538d
  | 5, 15 => 0xf7307a07f6acffcdf6524b0cf5fad040f5c64149f4f7626ef4ebb413f3b25455f3234330f28abf84f25c95cbf210bb7ef20a7107f1c6d018f124820df0a789e1f048bfbef01ac404f01a02dfef7f2cdbef76984bef6574bbef4b8ea3ef1b4494ef0ff67eeefb6c8beeaac710eea21733ee67a821ee03a6e1ee02b707eda70d7fed6ee1d4ed6db852ed3628f8ec82728eec1fd486ebd2189ceb5f8f7feb4a0651eb2282d4eb166489eb12759aeaeb2594ea1a61d8ea19ed93e9ef7f6be9ba7c00e994230fe9615cc0e9384a69e932ca57e931f271e8d7f0a5e835b008e82a3719e7d6f3d5e7c07401e7919af1e7668d3de6f589b3e6e73ccee6c5200ce6bee2d3
  | 5, 16 => 0xff679a0cff3cbe1cfec4c3c0fde34e2efdd7509dfd3f9178fd0845bffd082c52fcebb6f8fca9395cfc16d3aafbc86c84fb56d0befb3e177dfacec120fa27d84bf99bebfcf98dc25ff95b98d3f92c4e73f8e674bcf8cff2a3f8591e8bf8301b0ef8218401f7cc9d3bf7c985a4f7ac76f9f7aaf88bf74a4020f7474a13
  | 6, 0 => 0xa21bb6609fc14c309e86dfb09cc2b7309ca2f79097977ab092d16930914ccbb08fd207308ea898408950e49088e27220800af7207e269f907956c2106e1bf7806c8d93e06c8027606c7cf5b06922bef062f2ed10621caaa05ebaddc05c6ca1505ae6512058fe4650583c26a057f9cb5057b9d4005616d1d0527f84a0514dc930513950904d61479048b9165048909320443f3b4043f57a20437e06e03c41f95038afbb30384051e0371b4e5031c9aee02e92d5f02d4e187025a0a1d022e789f022e5955022639e501cece0d01c9dccc0180eee401675cc8012b00940102fcd20101d65e00edfc5c008d2738008bdde10087ed440072984b007238fe006513f2
  | 6, 1 => 0x13cc57db139e5533137fdc2e1375a6a11348d9f8130939c912e1a01512a2c9fe1289e95a123d8e2f121a8d4711ec396d11d26d3711958b271176efe11165a455115be935114b5f971140a461111deae510de929110dac40710634feb105e9732104de4c4102f865f10211242100603bd0fe6b86b0f9401e00f8b4eb70f8615460f73c17c0f71a9780ef6904d0ec2a82d0ea9e18e0e90d5290e3b6a980de2e4dc0da611a90d955a9e0d7f6d130d12f9990d104d6f0ce919640cd226d50cb8ef060cac5d0c0c6ffc5e0c693ae90c537b120c3b59820c1b28770bb393cd0b87a9d70b2b17dc0b1190180b0c4c850aec0c210ac10e280aabf9a20a7be7f80a736337
  | 6, 2 => 0x1d6ea57d1d523f4a1d43eef41d4209d41d3db5091d2777031d09f6e11cd0dba81c3a42fc1c0fb4e41bf470101bcf0c0e1b90cf2c1b89a3391b7027141b6257e41b5c51471b1c3c631b15d9161ae2a4991ad010b41a62c4691a4eb5801a4d739c1a3f1a661a1aa95419f5401e19ec0d2519dc7b7719d207ad19a8f8c519a563931952ed11194308cc18fb930018dd5d5318be188018ab16aa18773791186912ff184a1d881849264d1825e25d180900f417e779f217d08f5317aaf0541711bd22170c9fe71700d79216fb077f16f9767916afde9316a8010416173c7215da11fe158916991573b32514ef6d5d14960e581445b0d61435616114313dd813d85c94
  | 6, 3 => 0x274709eb2723b5532723449527175e8c2714ac3726e3e54726a0d28e2681c70526449adb2616239325efb41525cfefb025c9a4c5256ed3c32565c534255da87e2544b847251cb63825157a3825013f4b24f6b28424d7809224a6d4302477df1224725124246658272406b8c023d6678823941d5b238fdf00237005fc236e9793236c3230235c5f3423354266231d206c22fc448722fa2c5b22e9758f22761c7f21b8d82e2168edd52107645520d9ffae20ada2c320976a3f2072e5d82049fd761fed9efe1fcf4c921fcc8b361fca55971fc4cee31fb93f411facb8561f9e13ee1f2a5c971f17085a1f073daa1ef97c851eb66b571df1c12d1dc24d771d6f12df
  | 6, 4 => 0x32596b613258a1763215e6e93205e4bd31f4d5ad31e100f631d28e0831bd1786315cb0ff312ca53f30e0abee30b5a7a730a95f2830a37fc430698f8d305d61bf3050d7273042cb2d30378bb4302b5ca52fdb399b2fd93da52fa39d302f9f757d2f64f1df2f6376102ecb2d4e2e3f1a9a2e1ffddf2de90e152dd0ec1b2dbd3bfb2d74010d2d485a782cbccb312ca4efe42c3f8a0e2c304d382c19d5202bf6e8582bd5ac642bbb15d22b907ffc2b8dcb5d2aef8c432acc50362a9dd8ee2a515a202a1d76b42a1704bd29e43aaa2986f6c129612e57293952a5291d929428f9de4e28cdfb6928bd821a288e6e1b28436f9227db42b227d53def27c638b927b12433
  | 6, 5 => 0x3b6bce423b6818073b64af123b5f7c263b133f053afd23253ad429363acaa5ce3ac4186f3aa47c063a8f054a3a82d3e93a7f7b433a79f63a39ffa4e039e6ae3539d79fc639cf7df339c54d58397b7f61395285c738d6105238840a553847be1038355f58382c1e1237ebb3b637e606c437cf744d3764ef8c3748cd9b374878f8372fd58737268366371896cc36f6b3d436ea1f8436ca86e63654b14c36164ba436093fc73602a4dc35ae50923583a61d354c94b1352b351f34f9426a34cad06c3498f8f1348c4dd4344401ed3421f46e33b30b9f33ada9fd3374502b3365ad37334b0f243332f695332042ca3319a7ee33008e2d32acd2313270c370326b51e3
  | 6, 6 => 0x45b0bde1457f48174576a3ab45499d9d4530ff6f44e8f5f7441f0b1543fc5ec743f29ca543aa6ef0438880b24386f1964380ce22434f61d842fd448e42f49d6e42dfa5f242d8c2874299dca04288a1e24277320a4220badd420694b94204c07841c74fdc41c612a041ad424c41abc7764197614e417aee894150a481414f33eb414a6bd040b08a024075308d40616ecc405c819d3fbbd1853fb88c143f8a14cc3f6310d93f4a0a253f3d95fe3f3c34dc3f39e39e3ef7cd9c3e71be3f3e1731423e084d953dd50fb43dbabede3db7a39a3d95d1eb3d7aa9f93ca7f3e73c9c72053c2081d43bd8fcb73bc928833ba9716e3ba6b5dd3ba04c273b7855da3b71d4df
  | 6, 7 => 0x5051bced503fa7425020efa14fea1e0b4fe91c144fe4cb1e4fe477fc4f49d7664f17e9ed4f11441f4ef7528f4ed2d6c44e6d14504e4b4d864e3ec1a54e3499d14e120b6b4e11a79c4e01957b4dfb35b74da1ba114d42742e4d219b364d1b94b74d0443c94cf47dc54cb46cdf4ca6f20b4c7d6d5f4c31ef514bfc22cd4b13b3664b0a01de4ae53c1e4ad873a44ad75bbe4a9409a14a6f9d344a1770fd498a56104970cc8e4957ebea49484e32491dd72148d74aa848c8fdc348a411eb489628e54829ebc547e853484793ef18475cff4e4744dd5446ea479546e7d85b46a0b1c8468e4a1446824c83465417d6462ad9ff4625a08e46238a3945ff15d745c70ab4
  | 6, 8 => 0x579264aa578c603c57798af657739fe05760c4575745e5dc573913f75731390e56feb58f56fea4e556aa4774565a8670564576f45619e38e5601bdda55bdcd8d55bb59ff5594154a55435388551a2cc855196f525505042554baa6c0546c807954581274541756e554070b6753f5799353d1407f53a8910d5398e798538c3adb5389d78b537cc972535a8c1f5332f5d5532df5325329f93752b15e9c529ced27529ada1452941b58526e8b6a523f566b52305a74520b27425209baea5202ca4351fc84f951e3dba651b99edb51a34a12519e134451851fc951829c775158594051356abd51307d8e5113558c508c8805505e10bd5059568c50580a205051de6e
  | 6, 9 => 0x618f9636617a81b060e5074d60cfa8bd6070ebc7606399ff6033e78f601235f45fdc301a5fb911925fb67be75f7f8cde5f5337265f3bcd5b5f3afbed5f286b485ee5b1e95e850c2e5e220fea5e09a81d5e0857475df55e6a5def90a85db115b95dae100b5daa2d795d2257195d07e83c5cdee8a05cbe457c5cbd86995cabef005c8f3f5d5c4e24c35c42c08f5c16ee815c0c24ef5be879b25be4493d5be1f0cf5b5de0ff5b4053b45b3d59c85b11dc6c5aab5deb5a8973355a7fd48a5a2de23b5a0344f659d4cdae59ab4699598e37ee59884ee0597a6273595fc0a658cca8a658c1b66f58b1c0c8582439a5581fa44157efe34557c562db57a8497457a8023e
  | 6, 10 => 0x6d91828a6d676eba6d45504e6d2b11b26cf412326ce020e06c2814d66bca2ef06b849b0a6b6d096e6b4bdbc06b12047d6aaa096b6a9871416a6cdd416a4e235569b3649469833f92696cfaad6958bc57693fa296692fc8ab68c40ae868babba368987fca6846c7fd6840413268329e9f681479506809c50f67fe96d067d2b18067a88b0a67750d6667341cf76718a5846711b7f566c4266566a93c2b66a11d8766843fa9663472cc6629bd61652c7bf36467c4b1646229df645f1248641b4c946410fab964096d5563edc54f63e38e6d634e7a3b63476497630cc18963047d266304566562fe4fc862bc853c6277460362657a4162630fda61aa0c7461a0a8bd
  | 6, 11 => 0x773843f9770e328a76dbe08576cc11be769b9606769648527689d415765e1212763177d275e12d5a75cd8f667599fbc275835f4f75801628755d27a575583a767523b3c6751ffb7b751b543074d7e50c74b0d2a87487a4dc745020e77446ee657430c31173e3945a73a8733e73805da67372dd2a733a260d72cddf6d728b4670727e08657246d3e6723fd76f72145b6572055ae071f5857771f0356e71e885d771e1419571cc7133719e929f716e3ff1716d1eba711c3aad71032cd870d4b590702733177026a4b66ffab5876fd61ee96fd5d1c06fba93ca6f8276fc6ef4929c6eef96c16ea190fe6e6b327b6e07024e6df6530a6df3a8266dec07e46db82214
  | 6, 12 => 0x821bf4bb82174d90821294d182096fa681f16fa481d6632481cb19b7818c9f24818b5084817b0ff2816493d98154b56e80db3d7a80da3ed280aa1ada7f9700537f68890b7f62b4217f5194f97eab8df77e7efc1a7e770f837e6341027e5db2f97e1781107e050aab7df175d97dce9c877dba646d7d504f137d31d4147d2287377d086d677ce371687c8a493b7bff01ff7bd08ab77ba0c6517b87e5ad7b6395e07b5e3e907aed0da57ae1eb097adafec67a8eefff7a4ed0b27a3e8e0a7a2ae74279fcd36279c81edb79b37e417967b379794e7baa78d5a74e78cea3c0786b49b57849095778470d6177f8fd6777f5079b77cfa8317751b61f77406d2c773930c1
  | 6, 13 => 0x8bac94fe8b9397de8b5de6898b40626c8b23584a8a9f430f8a9726dd8a877a328a3a39708a0c5f1c8a05310a89f7fbc789d7fc01893c8dfa891e59be8905058a88d7bd7a88c5a63c889245b98864773b88265bd08815823788036d4d87fe801e87f7e48887d8f18987d652e687c5951387ab65ba87a2f95b876f91f7876a4443872c134d8728a108870573c3868500fe867ce0f08654121986257356862489c38606d5c18602c54d85e879b5855058888536bb2184de057c84d8e571843e708684319e2983e0ce7a83c2805583984dc9838f031d837afb38833d8da88332cd6e831acfd782fcd50682ed4aff82c17d0182bc81c882582df88249247e823124e4
  | 6, 14 => 0x94bd933894649014944eefff9449320794455f0394246b8d94121275939b72e393989ec4934bd77f934643609336a26392d72e8d928540b9928514f29238cf4292235da6921e0ff291de789591cbeb6091b93f7291b61dee916c85bd91591f989136cd7f9107ddc891069ac190e10134909c2ce9907c30b490794929904fd1be904ad1e1900b45318fdc96b18fcacf0a8fbdd8338f6cddfe8f13462d8f00b60a8e9e98308e85be7c8e764b388e3be9d98e20edfc8e1e8d9d8e083f988dd36f468db76d598d704d778d6f8c528d5785938ceadf398c7ee5668c492f988c322c8f8c2210848c12e91f8c0fe4ea8bfa6e688befe0908bead2528bd7cfe68bbd3194
  | 6, 15 => 0x9cc5f8c49c8bb0799c82c9f69c76de299c70c63f9bea992e9be412859bb13ee89b9f5d679b8e9b8f9b86f57b9b67e9f39b5ae3819b4ff8989b0498569b01eb149aff8a6a9abbc7df9a8045109a65cb4a9a52c89f9a1089eb9a0e13d59a0c505d99c9208899abb96b9974fd739947e02699454893993dc5af98ff27d998fa57c198d935ee98cbe07998c5d9dc98bfae2a98bf8ca998aced7a98aa4ed7987f61ab986b390897e5644e97dff3c697b7a722975c5d2a96bc75a696b134fb96ac9161969d675796589cda9653a0bb961b448396165399960f4703960c1e0c95ee77e795849b02957ac23e95510287953b45e195394169951f73b694d2f80994c02acb
  | 6, 16 => 0xa8054b2ea7e86e84a7e0e916a7bae2b5a7963b04a77c1896a75864a0a75381a5a7428cbfa73cde84a723a7c0a6f535a7a6cab6eca6a73267a62a94c6a5f7f6b0a5f2d69fa5be277ea556acc9a4e60e66a4d65e63a4c4559aa4c2fa4ba49f9f11a491db94a474c273a45f851aa44d6ddca432bc8fa3f9aa78a3ae2370a37fac28a3332d5aa333269ba2f61766a2ce4bcba2a9d070a2432fc1a22d1b89a1f50e6fa1da96b2a1ae742fa1704155a16c3686a14a441fa120bfada11f9084a11365d4a0ecf4e0a02712c2a015ad699ffdcb3b9fbc9ef99faef6e69f6ab3669f0c3b679e9525af9e723cc89e2b875c9e25bdfa9d52e1579d4d8f379d41fe409cf2ee63
  | 6, 17 => 0xb317d927b3172bb2b2f51681b2dcbe3db2daa725b2d94298b2c6044db2bbf311b2b38523b2b25d85b294cff3b278f906b277edbdb235ece8b2213450b21e4010b1ef0574b1df2a41b1d211c9b1d0f85eb1c6fa16b1c68c13b19d52f9b14dfdf1b112d1bcb0f29158b0e8a138b091542eb046bd60afe9a6f6afb903a3af7a2840af76c5faaf2020e7af170be7aef84b53aef7fda2aeaf371aae93060fae518d3dae341c04adfa6a99ad675019ad55f269ad4ada1aacffce0dacf73a6bace0e738ac939bd2ac8e6261ac7eca75ac773d11aba8b76eab4ae963aa8f3550aa771343aa5cb024aa0e7879a9dd8156a94c0af5a916c2bea90cf3d6a84b4d93a82fba43
  | 6, 18 => 0xbd15f2aebd0703b0bcf39d61bcd533e6bcd4aa62bcd20bbfbca71e93bca4ed06bca2d123bc865b24bc6487bfbba77d88bb94fd01bb84c236bae4328ebab2167bbaae69eeba88da41ba822b21ba565593ba0c625bb9e8d267b9def063b9daee76b9d5aae3b98aedf5b960fe51b95c0d10b942854cb939ba49b932b118b8eb28b7b8e1de6fb8b80b67b8991c47b843eea5b7f046b8b7dd3665b78fb9d5b7781d6ab7625c80b72a9c62b71c3f82b70e08b5b6fe90b7b6c6d290b674d20ab625d094b5c27588b5617dcbb548be64b5234b8ab4efe2ccb4e52d70b4d4a315b4b25630b4995e1cb43b004eb3fe7b55b3fa0296b3e48b38b3dad92ab3a247bcb3995dbb
  | 6, 19 => 0xc6d5c3bfc6b58280c640e65bc640d33dc63a11c1c5d27ceac5d05ce5c5763d23c4ffdb04c4f818f7c4d7508bc4c485b8c4bc25a3c4856fe9c4152159c3e5ab56c38d12cec2f80130c2ee6deac2a942ecc2a3c05cc2a02c0dc279db95c252acbcc231ddbcc216282fc1d2ac47c1b25c66c1a99e03c19ed1e3c17a9e3fc16fcc02c1626cb3c1557cc2c0ed1acdc0de7469c0da61acc0bda2e7c0abea64c066cd23c03d8f81c02b3da5c001c384bfc88279bfaeb643bf5d6e27becbe1cebeaa22a9bea00671be78a512be66b88fbe5d603ebe56136bbe3d9487be3846d3be0f1d3fbdfb267dbde24cc9bdd37653bdcaf761bd733fecbd72de12bd3900e2bd2214a9
  | 6, 20 => 0xd18f0d01d1729702d1694e2fd16437f1d150747bd13f8310d13793d7d104c6bfd088ee0dd05048c4d04d283ecff923f1cf99e309cf7af00acf785167cf4d643bcf054fc3cec1e1d5ce46da03ce3e9c92ce04df4bcdf6bb8bcde71818cdc2df21cdbdb488cd8a7836cd64d060ccffffe0cca73657cc9456b5cc4e9e36cc4e985ecc2d8c50cc0743f9cbd69ce5cb716e96cb5e881fcb2a5184cb120c72cab2ec54ca851d4cca530197ca4432e0ca34fa42c9bf24a8c96d1838c93e3c83c9372933c93140b1c917ea96c90dcb4ec8eab733c83a2353c804d00fc7fe9853c7eccc91c7d658c7c7bf64b5c7ac6d22c778e8afc76a2f79c7570567c6f234e7c6db4152
  | 6, 21 => 0xda5f1659d9f8bd70d9f4505dd9ee6d5ed9df6eb4d9c6ef54d9c3c4a3d98186fad9530fb2d94d0915d91be42bd8fb1e19d8faa5b2d8e8e4d9d8a89942d83fd307d82a8cb5d784c043d78115e9d775fe43d76e85c6d75bfec9d73ee89ad73d7763d733c09ad714e24cd702640dd701bc70d6aa04fbd66628e2d64335e3d62a2680d5f1038ad5de1d33d5c7386bd5c5554fd57e704ed57680fad5710815d566b803d557b959d5367c11d5199fced4fbed3fd4d5cdd6d4d43a18d4b9a747d4b91116d4af6e71d47be4ecd4683e24d45db04cd420e3e7d41c835ad3d10e8dd3cbb645d3abb733d36a1297d336aa2bd2ab751bd294e4e3d24569e3d1c19b09d1b99176
  | 6, 22 => 0xe5a9c9c7e594f40fe5734da4e5681f65e4e73eb9e4e55fcfe4779052e448df6ee43552a9e4260da1e41ed0a4e418dcaae406db61e3f4c537e3f455c6e37b7eb8e369e45ce2bec3ebe2a11c56e26c0241e2394c8ae2103758e1e36640e1d244c6e1c9ec8be1b5c0e2e160bdcae157dfcde14705aae128b85ee11b8399e0b88755e0adfb07e0a6e0ede053340ae03dffe2e030e0aedf9e5fa7df6d72f6df4cd23ddef4de06ded435eedebb1409de8b121bde36a013de069c6dddd54f6dddb8521add8f6551dd5f40cadd5822a9dd387e42dcf7f578dcf4c96cdcdb3feadcbcbfbbdca7aa7cdc390474dbfd3be7dbe6e408dbd52180dbb410f6db264d9fda672925
  | 6, 23 => 0xee82b5e5ee750a47ee66bb09ee60a65bee333cbbee305f10ee109c96ee075b1fede6e190edcc9347ed94d520ed54e805ed41d519ed2f832aecf8ab4aecca3402ecc9bbcdecc53d31eca9d2d2ec47563dec26553bec16c0f4ec0bab7cec06e3c7eb9f4f6aeb8d48c3eb8a179deb60b339eb2ef735eae9f2c4eadd3f68eaab9f15eaaaf0bbea95a7b2ea704a4cea63e63cea4e901aea3f0275ea19ed93e9ee8048e9e52e42e9ca9462e9bab27ee9a8a9b5e9a8172de96edfb8e8ff45ade8ec42a0e8eb3cb1e8bd0804e8ba681ce88e90bce8837d25e83b8f6ce7bd8ce9e751e625e731a5c1e7130469e6995140e6843cbae6506356e6135f1ee5efe1c4e5d14ade
  | 6, 24 => 0xf7e59e44f7c11258f7b81deaf79a094ef78ba577f7534d6af74a5b14f6de9ce3f6b393b4f6a1ebc0f67e0070f5f3d36af5f2c7b9f5dac0b7f5d4d24af5aa9f47f5a7743cf54eb6f4f5304c1af51b50c5f51a4ecaf51252b7f4e82afcf4b68045f44f7aa9f449411bf4464fa8f4078e9ef4070372f4051e9bf3fe4da6f3b25455f39f0860f354282df32219eef2fd050cf29851f1f292f63ff252a93af1ef7f8af1860e2cf17ac392f14d1ceff1380869f0f26d41f0a01b43f09d89fff09a04dcf095f3bcf09360d7f0684096f01a02dff0037016ef90db47ef7de3faef76984bef520e6cef4c642bef45b81cef1d5d0deef71fd0eedaa93ceea7cd24ee986c29
  | 6, 25 => 0xffe5ed26ffd7ecf4ffb7a247ff79a95dff72f83bff484914ff34a24cff1b3cccff034658fecc9ae3feb21955fe617804fe52269afe4d396bfe0ccc02fdeb818bfda943e2fd91461bfd838510fd7acc9afcdfa76dfcc15eadfbfc08b1fbe4f315fbddde87fbd7d172fb3c9f34fb372d60fb1ab0f6fb12fe66fa8eae6ffa4cf9fdfa34c9d2fa1139a2f9cfa82cf9c9b485f9a97421f99a293cf95670f4f93f7290f92461a7f89ba828f88f43f9f826bdbbf7f87894f7f587ae
  | 7, 0 => 0x23f7e92423941d5b235c5f3422c0355e21de4b08212ac2e4204879842037d4601facb8561f7033c91f5500e11f1124c81eb3ccb41e8492181d26e0d21bb76bd81af698e81acce9ac19fcdcbd19e066be19ba1ec419898e1c16cbddfb167dd838160fcc4615aafbc614f99a1c14bc681a14b23fdf137fdc2e12a2c9fe119ac498117b9b0a115886ef10334e320f49110e0f37dd2f0ec2a82d0e7023560d8a78630d2f80320d066b980ca19b180bf0396e0ba2fd160b101f8209e86dfb06a6168f06779f470641460f062b20790612cec7058fe46505616d1d05427a1e053fdb7b0514ee4f0447b54c0352024a0301517902a5109901cece0d0144182d008b727d
  | 7, 1 => 0x4eccc6904ded6c714d81105f4caa10e14c7768a74b8a6aaa4b5bf3624b50a0ad4b0f74944a9c29114970cc8e494c888f4942554647fb747d46595147462662154617139e45e89c56456c5a9343aa6ef0414f33eb3f4101bf3e8882fa3c62f9e53afda5203adc66a7399bc3833940efa238e42502384fac783815205b37bfde2837ba67653752c90a374878f837397a4e36ca86e63654b14c3602a4dc35d42d9435ad773a3587aec6349424f73370cdf6334b0f2433214405316976a1315a125c312b9b1430e710b82f9f757d2f41e4922e6961b52d7d106b2d532f8b2d2846762d183feb2c66de412c267a9e2ba0e59d29ce8d862835f8ce27f7ce2326e19bf9
  | 7, 2 => 0x73774c1c735d5bff726164867167d63b708ba2837047c66a6eef96c16e9aaffb6dfce96c6cee0d7a6ce0611a6ce020e06ccdcd166c7b909a6bddd5b86bca2ef06a6fe817697534116837ce9a67cd6ed167a88b0a6779fa3d67243b136631b1d66619a163643bcb12638da07f626ee82d624070e56199633c60e5074d60d0de436093da4a604338f9603106125fee8cf75ec168625e850c2e5dc6b40a5cd99eb85c83587a5c0c24ef5af420615ac8c95f5a7d691d58da824558310c38573077e955e94f935594154a5580c9555406ddd25367cf21532edde45319c95e5224739151eabfb35158594050ae33c75014fdb04ff25d8b4fd121974fc8a2854f36a8fa
  | 7, 3 => 0x9da04c4f9c70c63f9adb565a994ca46b9929642998fa57c198e7d3eb98cbe07998c5d9dc9836724197945ce79790118796ac9161967ab9e6964cb5f7958f6af29560f3aa935188d792ce85cf92c26ce3928540b9920c23b39107ddc89001bed48fcacf0a8fb2ad108e86b0d98db76d598d9cd6c78d6f8c528d4355498b68b7b68aafbc5e8a25308789f567b689bd03a789202c73886387fa88265bd087f7e48887ab65ba87659d5886e3004086b488f88654121985e879b584546d5482e9254a80db3d7a804e88cc7fe9b84c7fa40e6c7f3856a27f1f75fe7ec1478a7df175d97dd631057cb1d1a97c1ba1ea7a2ae742794e7baa7946e4da75801628752a9aed
  | 7, 4 => 0xc066cd23bfeb6912bfd1519dbfbf85dbbf04180ebe9f478ebdede5e4bdcaf761bdc60a32bdc0bc7ebd52b618bd2214a9bcf39d61ba9381bdba05fa9ab9e02942b98a0a69b942854cb912fa03b83c4765b7e37ecfb79f8e82b73e4428b7009315b587319eb56b9880b55e8a67b4931f91b37fd439b3515cf1b317d927b1c68c13b1c4b535b0b497b9b0165ac6afab1719aefd55acaee8949faed579faae962dd4adb9fa1cad1c22b5ac515e29ab6c1705ab05233cab028499aa0e7879a8640d78a835d8cba8076183a7a8cba9a6cab6eca6c6be5fa58c2fe5a568b28ba53a3b43a50cf6aaa4f920a9a3e855aea3ae2370a37fac28a0d98e919fb6d0a99fa9b175
  | 7, 5 => 0xefb05c7bef520e6cee60a65bee03d179ed3fa77eed1d4acbea5d9077e9fccae0e9b813dbe96d180ee69c076fe5543860e5148e63e4de95fbe412e5d9e3f90e85e35cd0e7e34654cedf321008df139509df0398c0de30f886dcbcbfbbdc466ec9dc175a6adbe19e49db303c9fda8bdfaeda56ce15da270f2ed975ad84d8bda17ad88393c4d7c2ee4fd721471ed70574bbd628af5ad5fa3812d5c5554fd4683e24d3ae3228d3975d0cd1e789e0d182b960d0d157b6d08351f3cfd813ffcf99e309cf73437fcf0cd2a7cec1e1d5cc8bca60cc4e9e36cae5c4f2ca851d4cc8a932b8c8a5e75ac70e3ce8c640d33dc5acfdc7c532dce7c400a038c38269b2c2e989f0
  | 7, 6 => 0xff34a24cfe6d716efd811e5cfd31b98dfc4d7feafbc9b57dfb710033fb1f86a4fae0e8cefaa79ad1fa8c0fccfa4cf9fdf93e1e1ff8333900f7665bf7f75d2e2ff72122fdf71d06d6f6af1dfef6a1ebc0f69f542df670dce5f4051e9bf3ffd0e7f3adac55f39b0067f2e99ebd
  | 8, 0 => 0xf2e99ebde9475e4dddfd62dfdb303c9fd975ad84d0d157b6cec1e1d5cb56f506bdede5e4bcaa8a54983672418151f4be7f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e792c66de4114f99a1c0bf0396e058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000005f5000005f50eeee0000eeee000f0000000ff0f00000f0f0aaaf00000000eee00000eee0a0af00000000
  | 0, 1 => 0xfff000000000a0a00000a0a0ff000000ff00afaf00000000111100001111a0af0000a0affff00000fff0b1b100001111
  | 0, 2 => 0xffff0e0e00000e0ee1e10000e1e1aaaa0000aaaa5f5f00005f5fb1b10000b1b15f5f00000000ffff0000fff0
  | 0, 3 => 0xeeef0000eeeff0f000000f0f00ff000000ffa5a50000a5a5333300003333f0f000000000cccc0000cccc555000005550
  | 0, 4 => 0xfff00000ff00f0f00000ffffaaaa00000000333000003330eeee0000ccccaaaa00005555f0f00000000f11110000eeee
  | 0, 5 => 0x5a5a00005a5a111000001110f0ff0000000f000f000000000f0f00000f0ffffc0000fffc555500005555f5f00000fff0
  | 0, 6 => 0xa0a00000ffff000f0000fff050500000ffffffff0000eeeeeeee00000000cccf0000cccfa0a000000000aaa00000aaa0
  | 0, 7 => 0x111f0000111ffffa0000fffafffe0000fffe111500001115eeec0000eeecaaaf0000aaaffff00000000ffff00000eee0
  | 0, 8 => 0xf0ff00000000eeee0000eee0eeea0000eeeaaaaf0000000fa0a00000aaaa0f0f0000fff055550000aaaa4e4e00004e4e
  | 0, 9 => 0xffff0000cccc0f0f0000f0f0ffaa0000ff00a0a00000f0f0aaa50000aaa5111300001113fffe0000fff0eeee00001111
  | 0, 10 => 0xaaa80000aaa8ccc00000ccc0ffa00000ffa000ff0000000f0000000055550003000000ffffff0000ff000f0000000f00
  | 0, 11 => 0xffe00000ffe000cf000000cf0f0f00000f00ffff00005550555500000000ffc00000fff0cccc0000ccc0aaaf0000aaaa
  | 0, 12 => 0xffee0000ff00aaaa0000aa00000a0000000aaaaa0000ffffffff0000f0f0000f000000ffffee0000ffeeeeee0000ee00
  | 0, 13 => 0x555f0000555fffcc0000ffcc0f0f0000ffff000000000f0fffff0000aaaa000500000005ffff0000a0a0313100003131
  | 0, 14 => 0xeee00000ccc0fff00000fef00f0f00000e0e0f0f00000000555400005554fafa0000fafaffaa00000000ff500000ff50
  | 0, 15 => 0x444400004444cccc0000eeeeaaaa0000a0a00f000000ff00ff000000ff11444000004440ff000000ee00f5f50000f5f5
  | 1, 0 => 0xaaaa0000aaa055550000ffff1111000033335f0000005f0000000000aaaaaaab0000aaab0000000000ffffaa0000ffa0
  | 1, 1 => 0xecec0000ecec00ff000000ee00000000f0f0f5f50000f0f0aeae0000aeae00af000000afcccc0000cccfbbba0000bbba
  | 1, 2 => 0x333300000000000fe0e00000e0e0ffaa0000ffaaaaaa0000fafaffff00005050ff000000fff0cc440000cc44
  | 1, 3 => 0xbbbb00001111afaf0000afaffffe0000ff00505000005050f0ff0000f0f0afaf0000aaaaffff00005555ccc80000ccc8
  | 1, 4 => 0xf0000000f0f0111100001313f0f00000e0e0aaa00000aaaa331100003311333300003330cc400000cc40cccd0000cccd
  | 1, 5 => 0xfffa0000fff0ff0000000f00a8a80000a8a8ff000000ffff5555000055500055000000ff0f0f00000c0cf1f10000f1f1
  | 1, 6 => 0xccc80000ccc0ffee0000ffe0005f0000005f555500005050ffee00000000bbbb0000aaaaeeee0000eeea101000001010
  | 1, 7 => 0x44440000eeeecccf0000ccccc4c40000c4c4eeea0000ccc0f0f00000c0c0aaaa0000aafffffa0000ff00aa880000aaaa
  | 1, 8 => 0x11000000ff0a0a00000a0afff00000ccc0cf000000cf000f000000fff0cccc0000ecececec0000eeee00050000000f
  | 1, 9 => 0xccce0000cccef0f00000fff0333300001111555500004444f0f00000f1f1ffff00001010ffa00000ff0000000000afaf
  | 1, 10 => 0xf5f00000f5f000000000fff0eecc0000eeee88880000aaaaf0f00000f5f555000000ff00001f0000001feeee0000ecec
  | 1, 11 => 0xccc00000ccccff000000ff0faaaa0000888813130000131300000000eeeef0f00000a0a0baba0000babaff100000ff10
  | 1, 12 => 0x4c4c00004c4c555500005500050500000505aaaa0000eeeeeeee0000ffffcece0000ceceaf000000af00eeee0000eecc
  | 1, 13 => 0xfffc0000ff000f0f00000a0aecec0000cccccccc00004444ffff0000000f333200003332000f0000003ffff00000ffff
  | 1, 14 => 0xf0f00000f0fffff00000ffc0aaaa0000afaf000000001111f0f00000f000f5f500000000f0f00000fafafffa00000000
  | 1, 15 => 0xf0f00000f3f3fcfc0000fcfcf0fa0000f0fa000f0000fffffff00000ffa044440000cccc010100000101aaaa0000aaaf
  | 2, 0 => 0xf0000005ffefe0000fefeffa00000fff0cccc0000fffffffc0000000011110000113311110000ffffffff00000f0f
  | 2, 1 => 0xfefe0000f0f0ff000000ffa00005000000ffffff00001111111100000000aaaa0000bbbbf0a00000f0a0fff00000aaa0
  | 2, 2 => 0x5500000000fcfc00000000fafa00000000ffff0000fcfccfcf0000cfcfffff0000fffcffff0000ffaafefe0000eeee
  | 2, 3 => 0xffee0000ffcc545400005454ff000000ff55fefe0000aaaa000000005f5ffffc0000ffccff0f0000ff0f005500000055
  | 2, 4 => 0xff000000ff33ffff0000fafaffec0000ffecffff0000ececff550000ff55ff550000ff00ff0f00000000ffff00000a0a
  | 2, 5 => 0xfafa0000f0f0ffff0000e0e0cfcf00000000030300000000eeee0000e0e0ffaa0000ffffff5500000000ff110000ff11
  | 2, 6 => 0x303fffc0000ccccff0f0000ff00dddd0000ddddfafa0000ffff000300000003030300000303fefe0000fcfc
  | 2, 7 => 0xdddd00000000cfcf0000ccccfffa0000ffaafcfc0000fffffefe00000000fffa0000aaaaffcc0000ffffdddd0000cccc
  | 2, 8 => 0xffff0000ffa0000000000505050500000000ffff0000aaa0ffee0000ccccffff0000ffee000000000055fafa0000aaaa
  | 2, 9 => 0xfcfc0f0a00000f0acccc0000ccffffff0000f0a0001100000011fcfc0000ccccffff0000ffccffff0000fefe
  | 2, 10 => 0xcccc0000dddd00000000fafaffff0000fffaaa000000aaaa00000000ffaaffff0000a8a800000000003300000000a0a0
  | 2, 11 => 0xc0c00000f0f0cccc0000fcfcff0a0000ff0acccc0000cfcfdcdc0000dcdcff000000ffaafffa0000f0f0fefe0000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0xe010518240a003038241060700818c0a0002180c02023
  | 4, 0, 0 => 0x387c1c04406884321440680c282040187c040440f064281d403834381b4080683218404814261740681418164038342a144038142604403824240b4038240a1140803c0a0e40680c180b40480c0a024
  | 4, 0, 1 => 0x16864282c406864442b403824260b4038a8020e40687832294038240a12414064281740680c0a2241387832144038240a0640487832144048980a25408068282440680c4622403824021340381414044
  | 4, 0, 2 => 0x2830561d40680c0a3540480c32224048041c1741a024660e4038041c04408068641440481462174038146204401864441d403864600a4068645e1740680c0a024038241c2e402838081740380c0a0a4
  | 4, 0, 3 => 0x38243e0e4038241c3c4048ec1c17404838161740480c3e024038ec1c04408068323a403838160441c80c3214403824023140687832144038e00a0e403864381d4048146e17406864381740186428364
  | 4, 0, 4 => 0x39141c0440380c0a44401814040440481486174048642842406830162b40680c821b40c85000044038240a404038241c3f4038f8020e403824620b403824240e40380c02184038f4020e4038240a0a4
  | 4, 0, 5 => 0x38241c4a4039240a0e40680c3e02403824020e4080240a3140680c90144238642804403824241440383c020e406878281b40680c32224048141c174038141c04403814140e4049141c174038248c0e4
  | 4, 0, 6 => 0x14064521740380c023a40486428004068146a2b4068780a1440c8509c1d42680c322240680c441b4038340608404814981740380c324b40686428424038241c0b4048843214401814181d4038240a374
  | 5, 0, 0 => 0x380c325802281c06192b81140e031185008a070d158280450395406300da81c12450a0ad40e190a0aca8a0d0188c4a5350680c1c0b0ba81c0a251587540e030c850a4a070680c522452881c06190c2850362b2805d40e09018041ca4f0480c66145
  | 5, 0, 1 => 0x31868321431281cc2033005141203118502ea090d15828175038a812050728000e092283900e030702c3aa5f018642817503864282b2f281c12190a17540e090195874a5c0480c321850382406052da81c12260c8a54b4030c8502ea0d0196428175
  | 5, 0, 2 => 0x6864286d3628340605320954d619128ac3aa0701914280450380c32303528241e260c85140e09028041ca073380c322953481c120507284012190a0c540e0d01850d0a073380c0a6650380c323a32a8340a641585d40e0d0085056a0901864ae175
  | 5, 0, 3 => 0x69c81c1b0ba93c0e090283941203228502ea103880c3214503824dc0507281c120323051406190a1502ea03028943a1750001c12050721c006191485d40e03028c008a070480cde1b503834601b15a81c3419148114a26e018144aa0d018c828175
  | 5, 0, 4 => 0x3824062905a8d01a031985140e790c85056a073c064520450480c0a300ba81c06050a01140e0d019dc28a07018c874045039d806050a281c1a050a1d540e190a1d008a090d064521750680c0a2529a83434050a1b140e0901864e6a070680c0a3a5
  | 5, 0, 5 => 0x1a19c06330a28401e032c85144e03028502ea0704958600e50c850567c0ba81c1a031882d412780c8a42ea09018142817503834061207281c1256148ad40e7b0186428a070480c307a527834063314a82432143a05d40e720706c3aa0d0180428175
  | 5, 0, 6 => 0x4898281b0ba80c32144205d41a030c99106a070680c328253880c321440a80c0a640e85d40e0d0f06428a100380c282454000c32140ba81c1a030290141a031806c2ea0704864283750382406183fa834fc141585d41a03029f42ea070480c301b5
  | 5, 0, 7 => 0x680c0a332da83406052185d40e19180ac08a070480d1014503834065943a83406054305d40619060503aa070480c1c0b52881c061412281c1a030a2154f2030c8502ea072a80c280b503824065918298c1a190a13941a03118a42ea070195852045
  | 5, 0, 8 => 0x1a034063312a954068f0a05d41a19128aca6a070780c021450380c0a144728344c050a23540e094606452a4d0186428175038340a8b15a81c06051281140e030c8a514a07018e8360453183434290da8401a1a2c85140e0901a2428a090195852175
  | 5, 0, 9 => 0x38240a0e05a83406054985d4067e0a0742ea090c850561754900c32290ea97012030c85140e090d11428a1015068321454880c32140ba81c1a14058ad41a03480502ea07190501c0450480c0a250ba81c1203190c141219180ac2ea070680cb60b5
  | 5, 0, 10 => 0x38240a0e022a641a030c991412054a8502ea070480c023050383434010a281c06980a01141a8f0a0ac2ea030c8c0081753580c322502283406051485d41a03198512ea270c850561750486832144b281c0a950a01140e09018c828a074a00ccc1b5
  | 5, 0, 11 => 0x3a7406050a281d1e141587541203029902ea0d018ec601750382406010a281c1a784e06d40e094d86428a0901a60281750186428040ba8401e030a06d4206e0d06428a0d018647417508024321436a82432142605d40e0d02a6856a6b0680c4a0b5
  | 5, 0, 12 => 0x680c76140ba81c06190a18941a560a0ac2ea070680d401452883c06140da80c32250e94d434190a074d8a55018645217528824321436a81c1a034f85141a030a02c2ea0d3906426175038a4362b28281c920302851420090d01428a070680d3c0b5
  | 5, 0, 13 => 0x3834061453281c5a1a0c85141aa50c8502ea0701850161d50383406870da81c12031812941a030ca902ea0706894162b52882434050a281c1a0314a8d4000d018141880d018141c175038501c1b02281c1a032c8a540e0d0185144a070680d42295
  | 5, 0, 14 => 0x3824321454a81c12260c8c140e092b050e8a0d0c8a45617503a9432140ea9701a030c8a540e095405016a070480c284a501864740202298c32143687540e0d02a782ca090a0383617504a9c32140ba81c1a03180914200d0d05036a0704868ac295
  | 5, 0, 15 => 0x38244c190a2ab832141585d40e09018044aa070480c8a2950480cfc140ba83406055685d412ac0d06428a630d014281d503824f05614aa5006191805d40e090186556a07048641c18503834063214a81c1a030f8514068f0a0742ea070185036aa5
  | 5, 1, 0 => 0x13064281d46a81c12030f8e940e670186428a07048645274503834060114a81c1a030905141a030ca18a6a070d064600450383406b205a81c1203588514d607048141ca0706aa028b0503834069f12a83406250585d40eaf0185036a630687832145
  | 5, 1, 1 => 0x382406191d281c9a035b8514e0030c8502ea070680c283f503ad806050a282434191805d40e1a0c85008a07048052a1450380c281b5aa81c06250587541a190a0d456a1a0c850082c503864740e02281cc2030085140e0d0181568a515980c32145
  | 5, 1, 2 => 0x680cc80b0ba81cf0190a01140e0d0181574a0704958602b508068321402282434190a05d40eb90185036a270d064286c50680c32b80ba81c12031802d412030c894a6a09078642874504868321436281c06194381140a14159402ea072680cac145
  | 5, 1, 3 => 0x803c321407293cce031985141203478502ea0701958600450680cfc290ba81d76190a01140e0d2285056a090186404145288683214022824f0190a05d40e0d018041ca070680cfa0b50380d1e1402281c4e030a02d40e090185016a09018650e175
  | 5, 1, 4 => 0x343214272050362b0e85d40e190a04c08a0901958601750680c46140ba82576190a05d40e09028502ca070480d7c14535824065612a81c12190a04540e0d0195874a5c0680c321850383406052da83406bd1485d42007018c828a070480d78145
  | 5, 1, 5 => 0x380c321445281c1a0302afd41a0302a702ea090c8502617500034061920a01c1a03028dd46879018cc28a071905056045038340619112944e2030a06d40e090a03848a510380c64145038240a0e0ba834e4050705d40e0d01a1816a0d01864ae175
  | 5, 1, 6 => 0x3834061939a8343419149b141a03228502ea0d01b08281750383406460a281c12031282d41a03608502ea070186428c05038e006190a281cce050a0ad420940d06428a0726850362b50382518190a281c7a0902839412260c8511aa070680cde1b5
  | 5, 1, 7 => 0x3824281b6328f806191805d4d64d0189436a9201864281d50680cc81b41a954e4190705d40e795281428a0d01814601750380c0a9c0ea81c12034c0a540ec50186460a0362064281750380c322902281c12030286140e3e01a6060a070486428c35
  | 5, 1, 8 => 0x680d1e290baab01a030289540e0d01860fea070680c301b5038b4321402280c64140205d41a190a0ad90a070186428c75038252a1405a89c06191485d40e940195860a09130142817503834ac2915a81c1a030c1e940e3e048141ca090186452175
  | 5, 1, 9 => 0x3834060566281c12a802851522030a06c2ea070680cb23050383596050a28343c1a0c85140e140d8ac08a072680c288552a80c32300ba840121a0ca1d40e03028e808aca0680c280b5038241c290da99c06050a05d592030c8502ea4d0185036175
  | 5, 1, 10 => 0x3824321815a98c1a1a0a02d4a20d0289456a0d13064528d503834061451a83406052605d40e0d01a2428a0d01958521750380c326f02281c121a2b0c14c61a0c85008a070680d1014504850362b0ba83c06190a25940e0d0183816a550186428175
  | 5, 1, 11 => 0x186452d20ba81c06190a34540e050c83808a0d01b40281750680c0a250ba81c1a05320ad4680d528cc28a0701b3c2804504b3832140ba81c1a05060ad40e0901864b0a070680c643050480c326f0ba83432301585d41a030a3342ea0d018144a6c5
  | 5, 1, 12 => 0x686832144b281c1a031905140e0d01ab416a1004868ac1450001c120509a0401e03028514b80d0186428a070480c8a3050185036040ba81c1a0302ac941a0302b502ea100380c323a503824065643aa444c190a05d40e190a02808a0704b4c32145
  | 5, 1, 13 => 0x3864742b02281c1a050701140e090c8c0e8a510780c0a1450383406011829c8320e0e85d4a2070186474a0701850366250382406450a281c06190c01140e030c850a8a0913064282550680daa140ba8240a190705d406140d9402ea07049e0ac145
  | 5, 1, 14 => 0x48340a0e0ba840121a0c8a540e090c850e8a070680c021450680d30140ba8244c190a35944c190a0102ea070d0c828045039b806600a282406190c05d40e030c850bca07028501c04508034321436a81c12190a0194000d0f0642885104868ac145
  | 5, 1, 15 => 0x680c32646da944121a0c8a541a030c85044a0d149fc56175080f834190a2834521b1585d41a030c8a46aa070a02c5650503b6832140228240a140705d40e0d01b6416a10068680a14503b60061405a81c1203190e941a03029902ea0704b5c32295
  | 5, 2, 0 => 0x380c28dc0ea81c5a030c85140e3e0195860a070480c8a2550383406142528401e190a0ad40e293f8ac3aa0d01815ba175038a4362b0ea80c323a0205d41a030a3702ea0704898281b503834069f05a81c1a0318129412da0c8502ea0701814c81d5
  | 5, 2, 1 => 0x3834060112a83406bd0a05d528030c9982ea0704850482b503834064514a81c12051983941a033f0502ea5107864282b503868281b02281ce4190701140e09078141ca030c850f81750480dbe140ba98c3419148755bc0d0d06428a070680c32ab5
  | 5, 2, 2 => 0x18a4fe1d0ba81c12010c839406290d8742ea0d0186444255039c006190c28244c1a0c8514121a0a06c2ea09390641c17506b88282b0ba81caa032b0c140e0922a5428a07069c81c0b503824063a0da865c2141585d4d60d0186482a0d01b8028175
  | 5, 2, 3 => 0x3824069818281c06191801140ee20a0ac3aa0d3c065381750380c323a18281c06321481140e030f85008a0701850480452f80c0a140ba834e48f0705d40e090d06430a070680c3e3a508024060512a81c1a034e02d40e09190501ca0d01b8c28db5
  | 5, 2, 4 => 0x68153c2b0ba81c12d70c86140e0d0706dcaa0701864280a503834063005a83406191294d41a1a0c850d8a510480c0a2550399c060514a81c1a030c8e940e4d018a436a0d01815c817503834061205a81c1a030284543229159402ea070c85056aa5
  | 5, 2, 5 => 0x3834061405aba006190a35941a030ca1c2ea0704804280e503824060532283406147385d43214070102ea070480cac6f503834ac3015a82406191805d40e030c85008a0704834020e503824f0190c282406141205d40e0d0c850eaa070680c0ae65
  | 5, 2, 6 => 0x3864282b5aa834061914b2140e670185016a070186428e953180c0a250ea81cf2050a0ad41a030c80828a07048c01c1b51380c32140ba814282b0e85d40e1a0c8e808a0702a78561d503824521b15a82406190a05d41a033f0942ea0d0181426175
  | 5, 2, 7 => 0x680cac300babac06190a0b140e031486c08a070680d7c1450382406560c29ac1a032b09540e67018141ca070480c28ea50383406054d281cf6030285149a03118502ea070680c52cd50383406bc0a283406191114d406190a2a82ea0d01a3c28175
  | 5, 2, 8 => 0x83c006190a281c1a14340ad40eef0181428a070486428ee50480c527f0ba82406290d85d41a030299106a0913158281750680cfc640ba82406191d00941a03768502ea07018a4365050680dd8290baabc06190a05d40e7001a8452a07018a4fe045
  | 5, 2, 9 => 0x3834069814a81c06561d0114200f018650ea513080c0a2550383406050c281c32141881140ef30c85008a0704bc8322950186428b50ba81c1a031282d4200f0d06428a0d0ca798c1753c80c0a140ba825e2190a05d40e030c8511ca0d13064288d5
  | 5, 2, 10 => 0x3814282b02282432141885d412260c8a42ea0d01814cc175038243414122825e6190a05d40e950c85008a070ca798c1d55c80c32140ba81c12190702d40e09308141ca072f80c021452680c0a140ba83406330a3d14a2f00186428a030c851a4175
  | 5, 2, 11 => 0x1c0a0e0222b806190a05d412050a0ac2ea1004868323050680c0a333229441a031282d412950c8502ea91018142817504868321416281c12191d0394a2710c85056a070780cac305038a806010a295406140d85d4680d1985056a07048ec320e5
  | 5, 2, 12 => 0x39b806010a281d1e14070114a2090d06460a00048141c1740392406190a2840121a0c8515ec030c8502ea074e80c3214503824280e05a8401a1a0ca1d40e0d0199016a070680c0a9f5038241a0e05a9ac1a250d8ad40e0d01815eaa070680c52dc5
  | 5, 2, 13 => 0x4a3c280e0ba81ce0031486d40e0901865f0a07068510a2b50680c3c190a281c12f70c851406050a0102ea0706868ac30506850fe2b0ba83406190a0d54000d01864448100780cac1450001c1a1917a034326415a0d420270d06428a0d1300c0a255
  | 5, 2, 14 => 0x3834065643a81cac140701149a190a0ac2ea070680c3258503850fe2b0ea81c06050a18941a030c9bc2ea0704868521b52883c06560a281c1a950a3e540e0d0c86056a070680dba0b50181428500ba93406051285d40e09018505ca1906050561d5
  | 5, 2, 15 => 0x801c1205072824ac140705d40e093c0a436a073380c461450803434560a282434190a20540e090a06ce8a0d52814281750386428c602281c1a03228c14d60d018950aa100780c322950486428370ba83406297d05d41a1e0c850d8a34018cc281d5
  | 5, 3, 0 => 0x6814522b0ba81d4a050a07541a030a2142ea074000c281b503834060509281c12031489140efd0c85008a510780c322950800c32147e281c06590a01140e091905056a090c8518c1757780c32140ba9ac06250d875522190a0ac2eafb0186428175
  | 5, 3, 1 => 0x8003432142ea8401a1a0c8a540e5f0185016a0704bfc3214501850fe1d0ba94406190a3f140007048146280901964281750689832146b281c0632180114aa03028382ea030c9903a8350680c32180ba835fc950a05d4a207048141ca070c83852045
  | 5, 3, 2 => 0x38353c0b15a81c32143681140efe4a8503aa0704804282b50380c641402281c1a030a40940eb60186428a190a0ac0817503814522b0ea81c06144287541219070a42ea075780cac1450383406321d28d01a030a40540eaf01adc28a07048980a145
  | 5, 3, 3 => 0x68141c2b0ba84206030c851412190a1b42ea070d014280450001c120107201c12300d8ad40e091686428a09018c82817503864282b31298c1a031282d4a2b30181428a920680c521b50399c06050a2834067e3220d40e4d0185036a0d0a02c56175
  | 5, 3, 4 => 0x680dbe140ba80c0a290e85d46809018cc28a0d01c1028db5038141c2b0ea94606030c8514121a028502ea070480cee1453583406860da81c06010a01140e9b0c85008a070680c8a2550382406051d281c280b1587540e0d0184c16a0006814182b4
  | 5, 3, 5 => 0x380c281b022834e4190705d406190a1882ea0748898321450680c4a1b29a81c12190a05941a1a0a06cd8a6b0480c4a1b50001c1a190e201c1a031d06d40e0d018519aaeb0380c6414503834282415a81c06300d81141203008502ea0d0186428c85
  | 5, 3, 6 => 0x38248a1407282406143f85d49a030c894a6a073c80c280b50395406290da81c120d2283940e090c85014a030a02c3a1750480c326441a81c12030ca0940e67018144aa100680c0a2550680dd8140bac0032143a07540e030a1fc08a09018c036175
  | 5, 3, 7 => 0x802434590a283406141205d412260c8c02ea07130642804503934061405a81c13060283940e090186430a0704bc8321458280c32140ba81c12032ca1d40605070742ea070680c5268503824061442a89c06140d85d40e0d01a6060a0733864282b5
  | 5, 3, 8 => 0x380c3e3a022864522b0e85d41a030c8502ea0913064281750382434320a281c7003028515221a0c8502ea070680c0a6453181c120507281c12191d0ad40e0d0199816a34038240a0e503a5006010a281c1a030283140e0d01958dea073ca9432145
  | 5, 3, 9 => 0x380c0a1463a8000e090702d00e0d01851d4a0901814521750380c323a0229ac1a030c8894ce030c8502ea0d13050368d50380c321483a81c12560a31949e0d1985056a340680c662950680c0a2540a81c1214058ad40e94018c036a070181452045
  | 5, 3, 10 => 0x680c323a012ab006190a35940e092b03852a0701850160450382550190a282406191d05d40e0d0296c56a0003824760e40486428430baa641a032d86d40e031d8c008a0706b2c321450680c0a310ba81c121a0085140e0d0195830a1a0c85008175
  | 5, 3, 11 => 0x803c0619182ba0121a0c8514680d018cc1ca070680c528550480c280b0ba81c061922051406190105008a07018141c04503bbc061914a824063b1805d40e031d85008a0701850165050382434300da81c9a031282d41a230a0ac2ea072b05056045
  | 5, 3, 12 => 0x382406870dabac0e030c8e9412030ca902ea070480c283c52680c32290ba81c1aa50a02d41203028382ea070480cb22950388c282b0ea81c12030a28940e190a0ad14a09018ec281752a80c0a140ba824ac141585d40e0901a8028a9113064288d5
  | 5, 3, 13 => 0x380c0a1468a81c1a29058ad41a03480a42ea070c8c01c0450680c0a5b0ba81c12780a06d40e09018c048a4f018cc281d562064282b0ba840121a0a06d40e19148ac08a510780c32305068641ce50ba8401e030c85141a030a3e82ea0701af828045
  | 5, 3, 14 => 0x1865c2140ba82432300705d40e190a03808a5104868281b506814282b0ba8401a1a0c8c140e550183816a070c850140e503824063214a81c12030f85141219148ac2ea070c839ca1d503834323a07297012030c8a5406560a0102ea910186452175
  | 5, 3, 15 => 0x382434191d298c34140d87540e090180452a0706864284e50186452040ba93c1a030a40541e030c85102a090c8501c17506c192a140ba80c46140e85d40e3d0180428b00068983214503c2006560a283406e20a05d41a03028dc2ea0701814b61d5
  | 5, 4, 0 => 0x86034061485a81c06191498940e09018507ea0d018153c175038f806010a281c1a030c90540e0d0181614a070680c282e503c24321402283406290585d40e0d0702c56a550c850561750186452500ba81e0c950a07540e0d01865f0a070481428745
  | 5, 4, 1 => 0x1c1b0f02839412260c85106a071380c521b50380c0a9e0ea8340a251585d40e091315828a100380c3218503834067e32281c7c031806d40e031482c3aa0d01814c8db504c2432140bac3806190a05d40e090d05016a0701864290d5
  | 6, 0, 0 => 0x38249a030c851a24070480c321460383406050a05d8c6070680c323063481c1a030c8a580efe0c850561d61300c32140e85d80e09018645217603acc1a030c85180e0d1300c281b6069c806191485d800070186428b550383406050a1b180e0d01850fa1b68881c1a030c99980e0d8800c0a146
  | 6, 0, 1 => 0x1c12190a0c5400070680c0a665038241a260c8518000704bcc321450001d72030c85140e036d064281d62a80c32140705d80e3e0480cac1460380c32292d8758a20704864280e60001c9a030285140e0901814322960380e26190a0758a20d01864288d60686428291585d80e0f0186428046
  | 6, 0, 2 => 0x382406190a461800072a80c281b503ab01a190a0ad80e0d01864291760383406190a36d80e0d018144625606c5806190a05d8120f0186428176288362a030c851800070680c32295038f41a030285180e097f00c0a1468a18c1a1a0c8518c6070680c321460383406330a02d80e7201864521d6
  | 6, 0, 3 => 0x395406190a05d8a20d01814281763583406190a05d80f1a0680c321460380e08190a07580e090680c0a2960383406294e06d80e09018ec323060399c1a030c8518000704814282b50383446190a0ada320d0c850561760001c12950c85140e0d01814660e60383406144306d80e190a0a4561d6
  | 6, 0, 4 => 0x3824063b0c8518d60704b68321460001dec030c85140e3e0680c0a1460395406050c8519fc030c8503a17606898061a0c85180e3e0480c322960382406191801180e0d0d064280460680c34140d85d81a72018641c1760382406190a02d80e093080c0a14603abc9a030c85180f1601864281d6
  | 6, 0, 5 => 0x39c806190707580e090680c763060383406190a46d80e0901864280460483434190a05d80e0901864741463583406230c89581a030c8a42e83603834061405c2d8d607068644a2b62781dec030c85180e09018504a1b6038241a030c8e980000038240a0e400034320c0a0ad41a190a03856176
  | 6, 0, 6 => 0x38343214159b1800340680c6614503864280e1587580e090680c280b60001c128f0a03940e4d7f00c321463181c1a03149fd80e0d8e00c32146038340a14159d180e0d018144a1763181c1a031486d8000701814280450801c1a032c85180e030d050361d60001c1a143f8ad400190a0ac3a175
  | 6, 0, 7 => 0x1c1a030c9bd4000901814281750018c1a1a0c851468070680c322560680c46190a05d80e090680c7614603834061914c7980e0d0c85056176038241a560a0ad80e093900cac14600144e2030c8514000701814285050001c9a0302895406190a0a43a17603c741a030c85180e0d01814325b6
  | 6, 0, 8 => 0x383406e20c8518c60706bcc321460001c1aa50285140f2106864282b60383406290d8ada400706864282b60489806190a05d80f1f0680c321462881d28030c8a5820071500c32146001ac1a031286d4c64f06868321460001c9a190a0ad40e710680c281b6319b81a1a0c85180e090680c0a0e6
  | 6, 0, 9 => 0x38360c050a0ad80e0d01814285b69201c1a03478518000d01864c88350803406190a095800077d80c321450382406191496d80e0d832543214603c8c1a031486d8d60d018644a17603835fc03028a58000704958280e50383406050a3d180e0311864281d603c881a030c85180e090186428966
  | 6, 0, 10 => 0x680c0a140ba3580e094a00c323061a01c1a050a0ad80e0d01814c81762883432141585d8d60d01814322567581c12030c85180e0906864522b60003406143f85d400070486428c6503bc012030c8518006b2680c322552881c54030c85180e0d0186428d660001dde030c85140e0d0195828046
  | 6, 0, 11 => 0x1caa030283940e610680c0a2969301c1a030a06d800070680c321850483406560a05d80e3e06864282b60001c1afe4a8514d607018644a1d603c941a030c85181a030c8502e6c601864280e0e85d820073700c321460001c1a05148ad40e0907868321460001c1a030a2154c60706814282b6
  | 6, 0, 12 => 0x3c9c1a030c85180e274a00c321460001c1219070a540e0d7f00c280b63581c12030c8c180e0d01894521b6038340619320518c60704864280e60383406190605180e0d0c850565d60801c1203028518004d01864281750382407040c851800070480cb21454c83406191485d80efe0186428046
  | 6, 0, 13 => 0x39541a190a0ad8d6070480c321460001c1a14058ad40e0d028644a2b63583406193205d80f290680c322960380c32141481181af101864281760383406190a3b980e0d018645204604bf806190a05d800070c8505604503ba01a030c85180e030c8503a6c60380c34190a18980f280680c280b6
  | 6, 0, 14 => 0x383406141482d8d6070680c327d603b141a030c8518120d0186452176039841a030a02d800070480c64145038f81a034c0518d6071380c321460002432141585d40e0d7900c3229606c1806050a05d89e070c850565060383406190a14d81a030c8504a8162881c120302851800910186428175
  | 6, 0, 15 => 0x3834072b0c85180e0d0188c661469503406190a05d924070680c322963581c1a034785181a03028502edb6039b806190a205812030c850521760003406051485d4c60d01814281760001c1a05070ad4000704864286d51a03406050a05d80e0d01b8c321460801c1a030a06d868070680c32dd6
  | 6, 1, 0 => 0x38241e032b05180e0d0c850b62b60383406190a4b181a03118504a1760001c121a0285140e09138683214603c6406190a01180e0d7f064522b60680c32141885d81a26018645217603c1806050a07581a0379864281761f03406190a05d80e0d019f8281760383406190702d80e610680c0a0e6
  | 6, 1, 1 => 0xc32142805d40e030c8501c0460382406230c85181a0302850561763581c1a030ca1981a190a0ac2e8d60001c12030085140100068642874506864282b3a05d81a034a864281763481c1a720c839800030c850081750382558030c8518000701814521d53181c06050a0758680701814281d6
  | 6, 1, 2 => 0x39b81a720c83980e034a864281d60383406140da058200d01868321460801c12190a0ad800070480c601b50383406140702d80007069c8320e50680c32861485d8000701864286252881c9a030c8518d6070680cac1462a83406190a05d8000d01850161750680c0a191285d80e0d96864282b6
  | 6, 1, 3 => 0x397c1a030c85180e03028644a1d6038a81a030c8c180e0d8b00c322960383406191294d80e090780c322960383434190a1b18d6070480c322560383407040c8a580e0302850561d60480c32140705d89e07069c8320e60383406320c8518000d018141c1753181c1a032c85180e190a0ace81d6
  | 6, 1, 4 => 0x680d1e140705d800071380c281b52881c12190a0ad80e0d7b80c321460001c12030a1fd41afe0186452176038241a030c95d8a20701864291860383406051985180e09018646017603834e4034c05180e090680c46146038241a1a2b05180e0f0680c0a1460001c06140587540e030c850082c6
  | 6, 1, 5 => 0x399c06051985180e0d01868521b60003432291585d4200701864280463183432141585d80e090186428176069c806190a05d8a2070680c0a2960382406190a3f18d6070680c322960680c0a141285d80e0901864286c60382406050c8c180007018141c1d59701c1a030c85181a030c850b6176
  | 6, 1, 6 => 0x383660030c85181a030c8506e176038365e030a06d80e090680c8a1460380c32142d87589e070680c323060680c0a193205d8c60706864286d603bf806191487580e700680c322960383406010c85180e2701864281765603406190a20d800070680c282452881cc203028518d2070680c32146
  | 6, 1, 7 => 0x1864281d0ba3580e0d390501c1b63583406330c8518a207018642804603a501a140d8ad81a030d064288160383406140d9d1800070489832145038241a1a0c8a580e0d01814327d60802406190a05d80e0d01a3c28176038f412030c85180e0d01814293160389c06050c851a18070680c280b6
  | 6, 1, 8 => 0x38362a030a06d81a030c8518c1762881c1a030a02d80e3e0480c3230603ab01a030c8a580e098300c0a1460383406193214d80e0d018151e1468881c1a03028518c607068680a1460383406050a42d80e090680c0a30603834f0031486d800070c8a4561d5288340605198518c6070c850561d6
  | 6, 1, 9 => 0x3181c1a03029f580e09018c8280462881c1a030283981a0302990281760389c1a03028518d60706850362b60001c1203028a54c6070480c0a1460383406230c8a58c69406868321461a01c120302851800073380c321450383666030c8518a2090186428176038241a190a1d180e090186429326
  | 6, 1, 10 => 0x3181d00030c85180f350680c3214603835fe030c85180e0d13064288d60383407340a02d80e0d7f00c325760680c329e0a05d800070680c0a3150383406050ca1980e0d7f00c461460383406560a05d80e0d018146625603c0c12030c85180e0d01866141460001c34190a01140e3e0480c32146
  | 6, 1, 11 => 0x1c12031d8c1532070680c325b60680cfc190a05d80e090c850567460001c1a230a0ad400090d064281750383466190a0ad80e092a80c32306319ac1a1a0c85181a030c8502e8360383406141806d81a030c838521760383c1a190a0ad800070480c323a5038344c030285189e0d01c1028176
  | 6, 1, 12 => 0x38340619149b180e0d018642937603824aa030c851800070480c280b50382406050c8958a20706864522b60801d28030c851868073c80c321460380c329e0a07581a190a094561760000c32290e85d4c6070680c287f63180c32140e85d81a03718142817603cd81a030c8519280d0185036176
  | 6, 1, 13 => 0x38642825158758c6072680c321460382406560a0a58006b0680c462558901c1a030c8518d60d01850361760001c12030283941a030c850da1760383406191485d80e090680cac2960001c12031d8514d6077d80c321460001caa03028514000704958282b50013c1a031985140e0d01ce032296
  | 6, 1, 14 => 0x380c32143687580f230680c281b60001c1a030296d40e0902a5432146038241a03028958c607068983214603825fc030c8a581a030d014281760001d88190a0ad6220706864282b601864282b0e85d81a1a0c8502e8d6038241a19180ad80e3e0680cac1460001c1a1907395400072680c32295
  | 6, 1, 15 => 0x3ce812030c85180e0d0c85056a96038360c03028a580e2a04864280e603ce41a030c8518000d0188c281750001c06560a01140e0901850360460001c1a03480a540e910680c321463581c06140d87581a03198642817603ca01a030285180e030c850e85060382406190a16d81e0d0186428176
  | 6, 2, 0 => 0x1c121918039468070680c0a29603a5006190a20580e030d014281d62883406191485d8d20704864280e603834063b0c8c18000706814282b506864c8141585d80e2706864282b606cf006190a05d8000704864522b53181c12190a0ad80e0d9d80c0a1460480c32140ba35820070486832146
  | 6, 2, 1 => 0x4c83406190a05d8000901958281750380c66190a0758d6070c8505650603cf44e030c85180e0d0a06c561760680c32147285d80e0d0186452b46889ac1a030c895820070480c328762781c1a050a0ad80e0d01864281663181c1a03028a581a030c8942e836039b81a050a0ad9580d0185036176
  | 6, 2, 2 => 0x358241a030c8958000704864280e50383406230a21580e0d018ec321460380c3214180118000706c192a1452881c121a0c851800070188c281d5038241a054a8518a26e01864282560018c1a1a0a06d40e3e0680c32296038344c190a0ad800070680dc41450383406191801181a030c99028256
  | 6, 2, 3 => 0x318340605198518a2075600c321463181c06190a01181a030c8504a5363183434190a05d8680d01814661460380c3214728758120d0186460176001ac1a030289540e0d01864741462781c12190a03981a039a0645217603824dc190a0398c60d0d064286c60680c32149885d806190a0943a176
  | 6, 2, 4 => 0x1c1a031482d4c6070680c280b60001caa190a0ad4000701864525051a01c1a030a02d8c60d0d014321463181c06190a14180f19068642874603ca41a030c851812030c850601760680d1e190a05d8a3000680c32146038343229159d180e0d8300c280b68883406190a05d800070186452045
  | 6, 2, 5 => 0x3181c1a030283980e0d7f00c0a2561a01c1a030283980e0d01cfc322960003406050a05d4c6070d064281d61383406190a05d80e0d01cf83214603c7c9a030c8518000901864521750001c1a0302a794c609018642817603834e4032b05180e030c852621d6038360c030283980e0d7900c32146
  | 6, 2, 6 => 0x801c12032b05181a2601864281761a01c1aa50c85181a030c850fa1760380c32141581180eac01864288160686832141585da48070680c321462883406141286d8000704c24321452783406050a05d80e0d01864290164901c1a030c85181a030c9902e8363703406050a05d80e0347864281d6
  | 6, 2, 7 => 0x383406191282d80e610680c0a2560383406191496d80e0da000c281b601864c8140e85d80e0d01850162b60383406640a06d8d607069c8320e6038241a140706d80007068144a2b52881c1a031185180e0d01864289669301c1a030285180e0d0186428f960382528030a06d80e090186474046
  | 6, 2, 8 => 0x38241e030c8c180e2a0480c32576039841a190a0ad8d6070480c281b62881c12032b051800070a06c565050389806190a07580e0d7f0152a1463181c1a19148ad81a030c8a42e8d67581c1a030c85180e1a0c850561d60380c281b0e85d80ef00680c321462781c06050a075812030c85056176
  | 6, 2, 9 => 0x38241e030c851820070680c0a1460383550030c85180e7106864282b60380c32141281181a030c8a5381760801c12030c8a580e190a0aca017603834061405ac180e0d01864294160680c32142185d81a030c8510c17635835fc030c895800070680c1c0b50015406190a05d40e0d0185036536
  | 6, 2, 10 => 0x1c12030c95d420071f00c321460383406141282d800070480c461450001c121a2b05140e0d02850162b60389c1e030c85180e050c850565060001cbe030c85140e09018cc32146038340a14158598d6070680c32306a101c1a030c851a18070680c0a146038361e03028518006b068644a2b5
  | 6, 2, 11 => 0x3703432141585d81a030ca4c281760001c1a03190514061a0c8503a176038241a1a0c8c18000d0c8505617503834e4140d8ad8d6070680c32146289b8061a0c851820090780c321460380c32294e0758a2070480c322960480c32141285d80f430680c321460003406051285d40e090186452186
  | 6, 2, 12 => 0x9301c1a190a0ad80007069c81c1b5288362c030c85180e2a0480c0a146288241e030c851800070480c8a1450480c32140bb5980007018144a1d50680c32141485d8c20d01864281760001ce0030c8a5688070480c323062783432141585d80e700680c321462881c7c030c8518c60d0186452176
  | 6, 2, 13 => 0x2781c32141587580e0d01814288163181c06191487580e09018140214603b781a030c85180e0d0ca68282b63181c4e1a0c851800070480c0a30503a501a031486d8e20d0186428176a201c12030c85180e0d3c00c281b603824321407011a22070480c321460001c121a0c8a54c6070486832146
  | 6, 2, 14 => 0x8c83406190a05d8000d01814c817528834061a0a06da8e072a80c321460001c12190a1d1400070680c02145080241a1a0c85181a030c8a4561762881caa030c85181a03028501617603834281b15b1980e0d390641c1760383406190a51980e0d0186429456038241a030ca1d80e0f0680cac146
  | 6, 2, 15 => 0x3834061914b318006b018644a1d5069c806140d85d8d6070680c527f60001c4e030285149e070480c0a1463581c1a031486d9d009018642817603824dc0302851a460d0186452176931ac1a030c89580e0d39014320e60001c12780c8a5400070480c0a1450480c32640a05d80e091380c32146
  | 6, 3, 0 => 0x38369403028518c60d018504a1b6a481c1a03028518000d01864181450680c32140705d800074000c321450380c32291587580e0302850161d60801c1a190a0ad800070680c601b5038244c030c85180e090680d1e1463481c1a030a06d80e0901850361760001c1a03029f5690070680c32146
  | 6, 3, 1 => 0x382406560a0c180e0d018142874603abc12030c851800070680c462953181c1a031185180e0d0186460176038241a032b0c180e7201850361d6038241abb0c85180e0d018cc32296a601c1a030c851a4c0d01864281760383406050a52d80e0f0680c322962881c1a03028958d6070680c32256
  | 6, 3, 2 => 0x3181c12032b051a4c0701864281d603825fc030c8c180e0913064281760380c34190a01180e0d0186428fc60001c1a0302a1940e0d01ce0321460383407340c96d80e3e069c8320e60383406190a1b180e0d8800c321460383406050c8c181a030c894521762780c32140e85d80e9406814282b6
  | 6, 3, 3 => 0x3834061914cc5812030d0642817600034067e0a05d40e0d01814c01462781c9a030c85180e3e0480c281b63581c1a050a0ad80e6e2680c321460001caa03478516000d0c850561760680e12190a05d800920680c322950001c9a030c85140e0d01868280b6038a812190a0ad800070480cac295
  | 6, 3, 4 => 0x680c281b0ba0d800070480c0a2558881c1a030c8a580eb30680c0a14603c841a030c8518c60706868322969001c1a030c85184e030d0642817603834321415a058200d0186428176038f41a030c85180e0319064280460001c1219180ad4a26b0680c322560383407040a25d81a030c8515a176
  | 6, 3, 5 => 0x3181c12030c8a58c607068642874603824dc190a0ad80e0d0186429326001ac1a030ca194000704864282b5038f81a030c8c180e0d01d34321463581c12190a039a00070c850561d6038360c0302851800074880c321450399c06050c8518d6070680c326460689806190a20d80e0d01a3c32296
  | 6, 3, 6 => 0x39b81a03028a580e0d0181428db60680c32140bd3d80e0d0186428b460001c1a03028a540e093080c321460680c32641485d80e270680c322963181c1a030285181a0302c10281764a03406050a05d80e2a01864280461a01c1a030285180e0d0c850574e60001c4e190a0ad49e0704864282b6
  | 6, 3, 7 => 0x383406190a17580e670680c0a1461502406190a05d80e093880c32146039341a030a06d80e0d1300c322960001c12054a8516920706864282b60383406293f85d8000706a3c282b503c0c1a030c85180e0d018a4361760001c06191801149e070680c0a2960383406320a01180f2a0680c32146
  | 6, 3, 8 => 0x38343214159d18000901864601750001c06190a01140e0901814280b65603406190a2358d60d018142817603c7c1a03118518000d018644a5350680e68190a05d8d6070680c32dd60003434190a1b14006b0480c32255318241e030c85181a030c8a42e5362881d28030a06d800070680c323a5
  | 6, 3, 9 => 0x3181caa030c85180e0d01b40321460801c1e030c851800070680c280b50383406140dc6180007069c8321350382406190a1a980e0901958282562783406051985189e0701864280463481c1a030283980e0d0186574146039b806190a011800070680c763050383406143306d800070480d30145
  | 6, 3, 10 => 0x9c06190a05d49e09018642817603834073f0c85181b130c85056176049b806190a05d800070680c761450680c32140bd4180e0901814280460001c1a560a0ad4000901864281753581c06050a07589e070680c280b6038241a140d8ad80e6e0680c280b60001caa030c8a540e093900c281b6
  | 6, 3, 11 => 0x680c34191485d8000706a94321459301c12030c85180e0d8300c0a2562881c1e030c85181a030c8502f5365603406050a05d89e070680c0a0e6a901c1a030c85180e0d01864295160383406560a0a580e6e0680c0a0e62881c1a0370051800070680c0a0e50018c1a190a1b54a2074a00c32666
  | 6, 3, 12 => 0x28a50061a0c8518c6070680c0a25603c4c32141587580007048501c1b50018c1a1a0285164c070680c327d61a01c1a03028958c627068683214606d2806190a05d89e0706a94321460383406190a3d1a920d0186428176038340a141585d80e090680c326f6318241a1a0c8518000d01a3c28175
  | 6, 3, 13 => 0x801c12030c8c18c60706864282b60680c32140ba3582007068683214603ce81a030c85181b040c850561764a03432141585d8680706864282b60680c32143a05d80e0901864282c62883406050c89580e0d018503604606cbc06190a05d80e0d83064282b63181c1a036805180e0d01864285b6
  | 6, 3, 14 => 0x38360c054a85180e610680c3229603cf41a030c85180e0d018143264603834072d0c85189e0706864522b6038241a050c83980f4a01864281d60001d28030c8c140e6e06864522b60382432140705d8000701a3c281d50380c34191487581a780186452176069c832140705d8000706864522b5
  | 6, 3, 15 => 0x344c190a23541a030c851381760001d5c190a0ad40e0d01814289760801c12030c8518000d019582817503cbc06190a07580e0d018642837606c5406190a05d80e0902864280e6aa81c12030c851800070680c0aad50680c3214aa05d8120d01850361760393406141286d820070680c32876
  | 6, 4, 0 => 0x81441a1a0c85180f1501864281d60382406190a06180e0d01814520b6002641a030c96d40e0d0186452e662881c1a030ca1d81a260185036176038241a030c8618c66b0680c322560001c1a031282d4686b0680c322563583432141585d80e030c8503a8d62881c12030c8c180e030c850e81d6
  | 6, 4, 1 => 0x1a03406190a05d80007048683230503834e4031486d8a2073700c0a146048344c190a05d80e0d01814c8146038243214158118a2071380c321463581c32141587580e0d018a4b67f606c1806190a05d80e0d018a4b61b60382528030285180e2a04868321460680c32141805d80e030c851381d6
  | 6, 4, 2 => 0x3581c12030285180e0906b68321460001c0a14159415580d0c850561762781c1a038205189e0d01864521760383428290d8ad80e0d4600c322962881c1a034785180e03028503a1763703406191485d81a030c8502edb60001ce0030c85140e3e04864280e60003406191485d4c60d0186428176
  | 6, 4, 3 => 0x383406e302851807040c8503a1762781c121a0c8518680701864281d60383406191d01180e09370683214603834067e0c851820070680cac1460382406190a2059580d018642825603c94aa030c851a4c070680c322960001c121a0c85141a030c8502f5660383406050a14d80f0601864281d6
  | 6, 4, 4 => 0x3581c1a030a1fd8d6030c8503a1760383c1a030c8c180e2a0680c325769183406190a05d80007049e03214500040121a0c85140e0d71064282b60383406050702d81a030c850561760383406059585189e0701864521d60380c323a0a011800070480c328750383406e00c85180e090780c281b6
  | 6, 4, 5 => 0x680c28290d85d81a030c850981760801c1a030c8a5800070680d7a29500144121a0c851692070480c321460397c06050c85181a0302a54281760001c12034785140e0dac00c3214600034281b1585d4d6073c80c3214603834321415a5d80e0d0186428cc60383407570c851812030c85008176
  | 6, 4, 6 => 0x1c281b1587540e0901864287460389c06190a18981a030c8504a6c60001c12032b0c1400070680c461450001c12bb0c8514d6072680c32146038241a1a0a06d80e09069c8320e60382610030c8518a20d0c8504a2b603836600311851a28070680c0a1460680c28293f85d81a190a0ac2e6c6
  | 6, 4, 7 => 0x680c32141285d80e0d0c990282b60383678030c85189e070680c461460681432141585d80e0302a54281d62881c1a030299980e0d01864521862781c12bb0c8518d6070680c3266603834320c0a0ad8a20704bcc32146039b81a031185180007069c80a0e50001c1a030c95d40e094a064282b6
  | 6, 4, 8 => 0x1c1a0302a7140007048642813503864282b0e85d80e0d0c85056ee60397c1a0302851a4c6306868321467581c06190a0118a2073080c321460399c06330c85181a030c851a81760380c28290d8758c60d018143225603ab01a030a06d8200f0680c321462881cdc190a0ad8a20d01864286d6
  | 6, 4, 9 => 0x2883406330c85180e090680c282463581c1a03028a580e2a0680c0a1460680c32140bb598a2073880c321469701c1a030285180e2a0480c32296038143214158758a20d018680a146002481a030c851468070680c661460383432141594d8d60704864282b6a201c1a030c8c1800630d064281d5
  | 6, 4, 10 => 0x393406230c851800072a9c8320e503834060500851800070680c0a305a201c1a030c85180e0d01864528163481c1a030285180e0d0c8501c0460680c280e0d85d81a0353864281760382406050a05d8c6070480c323063181c1a1a0c85180e9401864280460383406190a42d81a720181428176
  | 6, 4, 11 => 0x38f41203028518206306868321463181c12030c85180e0d0186428a960480e08190a05d8129401864281761a01c12030c8518d60d018644a5360000c281b0e85d40e030c8503a9760001c7c030c8c140e0d5400c280b603a501a030a02d8c6070680c32876038260c030c8518d6070680c4a1b6
  | 6, 4, 12 => 0x383406193220d80e0d01850366c606d0006190a05d80e030a038361d6289b806190a05d800071380c322952781c12030c8a58c6071380c32146358340605198518d607018642804603824dc030c8a581a030c990281760483432140705d80e7201814281d62881c1a140d8ad800070480c32295
  | 6, 4, 13 => 0x1c9a030a06d692070680c3229603d641a030c851800190a0aca01750001c1a03478a56280706864282b63181c1a034785180e0d1300c321463581c1a030a02d932070680c521b60383406143f85d8d60701864285063581c9a030c89580007018c8280457403406190a05d9580d0186832146
  | 6, 4, 14 => 0x680dc6190a05d8d6070680c0a0e603d0006190a075800072a80c323050382434190a011ab40d018642817603c684e030c85180e030c990281d63481caa030c851806050c8503a1760001cce030285141a030c8502e5360001d92030c85140e0da500c322963582406190a05d8a2630686832146
  | 6, 4, 15 => 0x393406050c85180e0d028cc282b60680c0a140ba0d800072a80c321450380c32140e94d80e0d13064286c69301c1ada0c85180e0d01958283060680c32146e85d80eaf0680c321463581c1aa50c85180e9406864522b60393406190a05d80e0d01864527463181c1abb0c85180e3e0480c0a146
  | 6, 5, 0 => 0x3a4406190a05d80e2a06864282b604ab006190a05d80e0901850521b60383406050c999800070680cac2952883434190a0ad8a20d01850361763181c1a032b05180e0d7f00c32306038241a03149fd820070480cb2146038241a031486d89e072a80c32146039b8aa030c8518000704850362b5
  | 6, 5, 1 => 0x18c4e1a0c85140e0d018145217603ca01a030c851a280d01864281760001c12030c9bd4000706864602b50018c121a0c8514d20706864282b60680c34190a05d80e0907864280e6038f81a030a06d80e090c85056176069c832141585d8d60706864522b60680c34190a1b1868073c80c0a146
  | 6, 5, 2 => 0x69e006190a05d8000706864282b5039c832141587580e0d0a06c5674603ae41a030c8518000701850360452881d28030285180e0d9d80c3214600034e4190705d40e0d8300c322962781c1a030289580e6e0680c0a2560001c1a036805140e0d01d6c322960001c1a030289540e0902864282b6
  | 6, 5, 3 => 0x2406140d85d40e0901864289760680c0a330a05d80e090186428d660380c32140205d81a190a0ad8c1760382406560a011a4c07069c8320e6039541a030a06d8200901864282560001c12050c8396280701864281d63181c1a030c8a581a0382064521764a03406191485d868070680c32296
  | 6, 5, 4 => 0x1a03406330c851800510680c0a255001ac1a030c8954c60f0680c321463583406191485d80e030c850086560383406190a0458540d01864281760383406140585d80e0302864280460380c32142805d80e0906814282b603825281a0c85180007390641c1d5038241a950c851a00070686428746
  | 6, 5, 5 => 0x380c0a330a0758000d018646017503864282b6307580e0d01814280b6279ac1a030c89580e0d0186428e66068653c141585d8d20d01864281760680d76190a05d80e4d0181432256359b81a030c8958c60d018cc321460383406050a059800070480c32185038f812190a0ad8a2090186428256
  | 6, 5, 6 => 0x1c12050a03940f250680d1e1460383406190a1a980e0d01850b67f60383406560a09580e0d01d7032146038240619320518d60704868321460383406142d86d81a190a0ac2e8360480c0a190a05d800070680c0a6450001c120d0283940e0d018141c17603cd41a190a0ad80ef60680c32146
  | 6, 5, 7 => 0x38354a050c85180e194f050561d60689806190a2358d20701864281d60380d76190a07580e0d01814280460001c1a293f8ad40007068a4362b53181c1a140d8ad81a030a06c2e8d60680c32140985d80e0901864520463900c32140e85d8000913064281753581c06191487580ee80480c32146
  | 6, 5, 8 => 0x2881c1a720c8398120d018142817606ccc06190a05d800070680c28dc50801c12030a06d81a190a1b4561760383432291585da4c070680c32146038258a030c85180e3e0480d301460001c12da0c8514c6030c8504a1d6038f806190a0119580d01864521760382406190a14d80e0d4600c32146
  | 6, 5, 9 => 0x3d741a190a0ad81a260c8502e8d60383406190a0b180e0d0185036c663583406141286d80e0d01814290161f02406190a05d89e070680c0add6038340a19148ad80e0d01864288562881d28190a0ad80e0d01865341460001c1a0302b7540e4d06864282b60001c06191d011400630686832295
  | 6, 5, 10 => 0x3bbc1a030c851922030c8502e8d603834321415c6180efb0680c321463581c1a031185180e0d01a54280b603c881a030c8a580e0d0181428f96038241a560a03980e190a0ace85062881c12030a06d80e0d7f014282b60801c1a030c8c180e094a00cac1460689806050a05d8680706a940a146
  | 6, 5, 11 => 0x3834321415859800070cb84282b58601c1a030c85180e0d8780c321460001c1a0370051628070480c321460003406293f85d400074a00c326650003406290d85d40e0d018144a0b60680c32640a20d80e0d01864529763183406140d85daaa070680c321460001c1a033f05140e0d01814525b6
  | 6, 5, 12 => 0x383428250d8ad80007018a4361d52683406190a05d8c60701850361d60383406190a06180e09018c83214608024061a0c8518000704868281b50001c12720c8394000706b88282b5038343214058ad80e6106814282b601864281d0ba0d80e0d018503683603834060e1486d8d6070480cac146
  | 6, 5, 13 => 0xa101c1a030285181a030a06c561762881cdc030c8a580e0d8b00c0a146039c806190a01180e090780c0a146000401e030c85168e070680c32146038340619320a580e0d5400c0a1460383406058205181a030286452176038a812030c8c18a29401864281760001c06293f87540e094a00c32296
  | 6, 5, 14 => 0x8003406190a1b180e090d0143214603834e4030a02d81a033f0502e83628824061a0c85180e030c8a43a17606bf806050a05da280706aec321460680c32143305d80007069e0329c528c001a190a0ad8c60d13064281760001cbe030285140007069c91e0e50382406051985180e090d06428176
  | 6, 5, 15 => 0x1441e030c8514c60706b68321462781c1a03198518d6070680c0a1460483432141585d80e0302864521d68003406190a05da720d0186428176049c806190a05d80e0d01864525363581c12030c8a581a030c852301762889c061a0c8519220d01864281760001c3229159414c6070c85056506
  | 6, 6, 0 => 0x18c1a030289540efe01814281d62781c12030c8c1800070c8501c04503824dc030c8c180e0906864286d60382406010c8518000d02850561750001c12030c8c140e0d9f064282b60680ebc190a05d80e030a06c561d60001c12030a0914d2070480c321460001c1a054f0ad40e090680c64146
  | 6, 6, 1 => 0x680c28250d85d8c6030d064281d6038241a1a028518001006868321458001c06190a0758d2070680d1e1460001c1a030284d41a260c850561760680c0a141485d800070680c328750680c32140585d8c20d01814281760383406197a85180e0d6980c321460383c1a030a06d8d6070680c46256
  | 6, 6, 2 => 0x383406230a05d81a030c85008176038f8121a0c85189e071380c321460383406140db9580e0d018504a8560680c335f0a05d80e273700c321460383432292d8ad8a2070680c527f60689806190a09581a03028641c1762881c1a031486d800071380c321450001c0a1415875400090c8501c175
  | 6, 6, 3 => 0x4c83406190a14d80e0d01814461462781c1a034785180e0d831c8320e68a01c1a030c8a580e6e0680d1e1460001c9a0311851400070186428aa53581caa030c851800070680d1e1450801c1af30c85180eac0680c0a1464c81c1a030a06d80e090680c021460380c3214058758a2ac0186428176
  | 6, 6, 4 => 0x383608190a0ad80e0d01864287460001c1a032b0c1622070680c281b6a401c1a03028518c60706868281b63181c1a720c83980e090680c601b603c201a030c85180e0901958281760383406190a18989a030c8504a1760380c0a190707580e030a094361d60383406190a52d8c6710680c32146
  | 6, 6, 5 => 0x1864282b2805d800070480c527f50001c12031486d40f360480c32146038340605198a58c6070480c281b606bf832141585d8d6070680c0a2560001c1a037685141a03028501c1763581c1a030c96d800070680dd82950480c32140ba0d800075780c321450382406141806d80e0907864282b6
  | 6, 6, 6 => 0x38a81a030c8a580007068653cc650680db4190a05d800073c80c0a1450383406600c8518a20706814282b63581c1a190a0ad8200704864280e60680c32292d85d8a20d01868322960000c0a140e85d41a0389864281760680cc8140d85d80e270680c281b6
  | 7, 0, 0 => 0x3193c0e0d0186428e00039b81a030c8a58684f0383406190a398c0e6e0680c32147000000e0d0186452a003181c1a030c8518000d01c1032140bb001280d0186428176000d00e0d0186428c070689806190a05dc000706c1806190a30000e0d0186428306038241a030286428e000383406050a05d8d6070680c321414b81c120d0186428177
  | 7, 0, 1 => 0x2b01a030c8502ec000383406141486d800070680c0a950a3000000706850362b503835fc030c8502ee000382406190a0118006b0380c32140eb0000f230680c32146931ac0e0d0186428e4f0383406190a0adc0e6e0680c321415b8000e0d01864282b63581c1a030c8501ce071f0241a030c851c006b0680c32140bb0009e070680c32296
  | 7, 0, 2 => 0x2781c1a030c8512ee0003834e40302851800000680c281b0ba8000e0d0186428976289ac0e0d0186428e0704834e4030c851c0e0d01814321414b81cc20d01814321472781c1a030c8504ae073703406190a095c00070680c321412b0000e0d02864282b60383406190a0a42ee000018c1a1a0c8514000706864282b0bb0000e0d01850527f6
  | 7, 0, 3 => 0x1c06050c8503ac000383406190a14d8006b0382406190a300000070c850565050001c06190a0742ec070680c0a190a039c000706d0006190a3000a2073700c321460001c1a030c99028c000680c0a190a05d8000704834321407301c1a030c8501c1770001c12940186428c000001c06140d875400510680c321412b0000e0d018501c1b6
  | 7, 0, 4 => 0x3181d280d0186428e0003834f0030c8518000003834e4190729440e0d01814321478a13c0e0d0186428e4f03834061a0c851c01140383406190a31440e0d0186428177039b81a030d06428e0003834061a0c85180e0d0186428292db8000e0d39064282b6001440e0d0185036c0706bf8e4030c851c9e070680c32146eb8000e0d0186428dd6
  | 7, 0, 5 => 0x3a501a030c85056e0003834329e0a0ad800690383406190a30000e0d01aec321460001c12030c8502ec00069c806190a05d8006b03834061914b18cd6070680c321470001c540d0186428c343581c1a030c851c00510680c34190a300000070480c281b50001c1a03028cc28c0003834321415b1980e090783406190a38000e940680c32296
  | 7, 0, 6 => 0xe0d018a436a003181c1a030a06d8d6070680c321412b8001a030c8502e8360001c7c090186428c00038241a030285180e0d01864281746b9ac0e0d01864282b70001c1a030c85026c00039c806190a075a4c07069c806190a3800c60d01864282560001c12030286428c4f0383406bb0c851ca2070680de6190a380000070680c32305
  | 7, 0, 7 => 0x383406230c8504ae0003835fc0302851800070680c321433301c120d7f00c321470001c1a030a06c56c000383406050c8a58c6070680c0a190a3800a2074a00c321461a01c1a030286428e00039341a030c851800070680c32290bb01c1b0601814321473181c1a030c8502ee630383406190a1b1c00000383406293fa9440e0d3900c32147
  | 7, 0, 8 => 0x1c1a03028641cc000001c12190a039400070680c28250db1ac0e0d01864285370001c1a030285052c000383406190a02d800073083406050a301c120d01864282970383406050c85056e000001c1a050a0ad400630680c34190a30000e0906864282b6004000e0d0186428c070680c32141585dc0007049c806190a30000e0d0186429186
  | 7, 0, 9 => 0xe03028503aa000383407130c85180e0d831c806190a38000e030c850565060001c1afe0c85056c000689806190a05d800070680c0a140731ac0e0d0186832147038241a030c8501ce000003406050a05d40e0d01814321412b800120d01864281760001c9a030c8504ac070680c32141285dc0e940680c34190a38000e0d0186428046
  | 7, 0, 10 => 0x1e320d0c85056c0006bf806190a05d89e074a03406190a38000e0d8b00c321460001c120f0186428d112881c1a030c851c00070680e08190a30400e090680c321470001caa030c8501cc00038343214148ad80e0d01864c8140bb8000e0d3900c322963181c1a720186428e000383406da0c851800070680c32292db01c1afe0186428297
  | 7, 0, 11 => 0x1c06190a0a43ac0003ab01a030c85180e0d018680a190a380000070c850561d50001c120d0d06428c070680c34190a05dc000d0186428290bb0000e0d0c8501c2b60001dfc030c8503ac0003834061a0a06d89e6b0383406190a3800000d0c850561750001c1a72018641cc6b039b81a030c851c00510383406050a3000d6070680c32146
  | 7, 0, 12 => 0xe4d0186428a4f0383406190a05dc0e6e0680c32140bb80132070680c322960001c1a030c8502ec00038241a032b0518a2070680c321414b8000e0d01864286c60001c06190a0383ac002881c1a190a0ad8000001864281d0ba800d6070680c322560003406190a0382ec5103835fc030c851c00000382406050a28000e0d0188c32146
  | 7, 0, 13 => 0x1c1a030c85062c000383406f30c8518c6070680c32143eb8000e3e0680c321462881c1a030c8501ce000382406190a0a58000003834060514a800c6070680c0a146000d00e0d0181428c002883406190a05d8000704834061914b18c0e090680c32147000000e090c85056a00038360c030285180e090680c32141838000e097f00c32146
  | 7, 0, 14 => 0x3181c1afe0186428e0706c19fc030c851c20510383406190a38000e0901864280e6000000e0d018141ca6b0383406da0c851c00000480c32140ba8000e550680c32146000000e0d0185016a000383406050c895800070680c0a1415b0000e0d0c850567460001c1a034a86428c000001c06190a01140e090680c321415b8000e0d0188c28256
  | 7, 0, 15 => 0x2881c1a030c85102e000801c12030c8518c6070680c321414b93c0e0d3900c321470383406050c85016e000001c1a19148ad40e6e069c806190a3800c60706864282b60003406190a05d1ac0003834e4030c8518d6074a03406190a38000e0d01814282560001c1a030c850b6c0003834068f0a03980e090680c321412b8000e0d7f00c32296
  | 7, 1, 0 => 0xe030c8a43aa003181c06190a075800074a03406140db000000704868321459318c0e0d0186428e000383406190a20d800070680c320e14b18c0e0d01864280e7a49440e0d0186428e0706bf806190a095c00070680c329e0a3000000d01864521750018c1a030c8502ec002881c12030c851800070680c3214633000d60d0186428256
  | 7, 1, 1 => 0x3581c1a030286428e000383406330c851800070783406190a31ac0e0d01864281770001c1a030d01428c103181c1a030c851c0e270680c34190a38000e030c850561d6038241a030d06428e074a03406050c851c006b0383406140db0000e0d01864286d60383407040c8502ee074a03406190a05dc000d01864282b0bb0000e0d0c8504a2b6
  | 7, 1, 2 => 0x4440e0d0186428c003181c1a1a0c851800070483406191830000e0d01cd0322960001c1a030c85262c000380c32141287580eac0680c32140bb81c54090680c32147038f9280d0186428e004c81c1a030c851800000382406560a28000e0d0186428e56001440e0d0186452c513181c1a030c851c000d0186428250bb00000070680c46145
  | 7, 1, 3 => 0x1c1a260186428c000383406190a1f58000706868321415b0000e0d01850361760013c0e0d0181428c00039b81a0302851800000383406050a28001a030c990281760001c4e0d0186428c4f038241a030c851e280706bf806190a380000070480c322950018c0e090186428c000382406190a0c1800070680d1e190a31440e0d01864282b7
  | 7, 1, 4 => 0x1cdc0d0c85056c000380c34190a0758000003834321415a8000e090186428256000000e0d018144aa070680c3214159d1c000d0186832140bb1ac0e0d3900c321470001c1a030c8a538c000383406190a219800000395406190a281c540d7f00c321470383406050c8502ee074a034e4030c851c00070480c321415b1440e0d0186428257
  | 7, 1, 5 => 0x38241a030c85008e0003c8c1a030c8a58d2070680c32140738000f190680c321460001c1a030c8a456c630383406190a0adc00070680c0a1405b000006b0680c322550001ce20d0186428c070680c0a950c851c9e070680c321414b81cdc0d01864282970001c1a030c85052c00039841a030c8518004f03834321415b000c6070680c32296
  | 7, 1, 6 => 0x4000e0d0c85056c000383407090c851800070680c322514b0009e0701864281d63181c1a030c8504ae07069c806050c851c01260383406190a313c0e0d01864280e703834e4030c8502ee073703406190a039c00070680c32140730009e0d01864281762881c1a030d06428e003703406190a05d800000680c32140ba8000e0d3900c281b6
  | 7, 1, 7 => 0x1c1a030c85102c000001c12030c8c14006b0383406050a30000e0d01cd0321460001c54090186428c6b038241a030c851ca24f0383406190a3c44d6070680c321470001d280d0181428c070680c32140ba0dc0e3e069c806190a3c440e940680c321470001c4e030d06428c000801c1a030c851800070680c321456b0000e090186832146
  | 7, 1, 8 => 0x1c1a030c850e8c00038365e030c851a924f0383406190a38000e0da500c321468a18c0e0d0186428e074a035fc030c851c01490383406190a301c1a03028cc32147000000e0d01a3c28a0003834061a0c8a58c6070680c34190a380000071380c321450013c0e090186428c000383626190a0ad80007049b806190a300000070480c32145
  | 7, 1, 9 => 0x3581c1a190a0ad800070680c32144e30000e0d8a80c321460001c120d0185036c0730a501a030c851cd60706bf806190a39440e0d01864286670001c1a780186452c0003834e4190a039800070680c321446b0000e9406864282b6
  | 8, 0, 0 => 0x1c1a030285140e090680c3214603834e4030c85180e0d01814321460383406190a05d800070680c281b53581c1a030c85180e940680c321462781c1a030c85180e6e0680c321460001c1a030c85140e0d01868321460383406190a09580e0d01864282b60001c1a030c8a54c6070680c32146
  | 8, 0, 1 => 0x1c12030c8514a2070680c321460001c06190a07540e0d01864280e60003406190a05d40e0d01864282960001c1a190a0ad40e0d7f00c32146
  | 9, 0, 0 => 0x70680c32145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 49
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
  | 0, 0 => 0xfffc30004d33cc00b2cc33fe000003fff3df3c00b2cc3000b2cc3000b2cc3000
  | 0, 1 => 0xfffc3000b2cc3000fc2fc000beec30004d33cc01b2cc33fffffffc00fffffc01
  | 0, 2 => 0x3cfff000003febeecf001b2cc338e4d33cffffffffc014d300000fffffc00
  | 0, 3 => 0xb2cc33fff3dcf3ff03d03fffbeecf0715d77dc0ff3dc3000a28823f04d33cc00
  | 0, 4 => 0xfffff000f3dfffffb2cc30005d77dc00b2cc33f0b2cffc71f3dc33ff4d3003fe
  | 0, 5 => 0x41130f8e4d33cc00f3dc33ff000000000c20c3fffffffff04d33cc71fffffc00
  | 0, 6 => 0xb2cfffff0003cc004113cffffffc33feb2cc3000a28823ffb2cc3000b2cc3000
  | 0, 7 => 0x4d33cfffffffff8efffffffe4d33cc71b2cc33f0b2cc33fffffc33fffffc3000
  | 0, 8 => 0xf3dc3000b2cc3000b2cc338eb2cc33ffb2cc338e0c23cc004d30038e000003fe
  | 0, 9 => 0xfffc33f00c230c00feeff000b2cf3c00b2cc30714d33cc0ffffffc00b2cffc01
  | 0, 10 => 0xb2cc3380a2882000feeff00003d033ff0003cc7100000ffffffff0000c20c000
  | 0, 11 => 0xfeeff000028023ff0c20c000fffffc004d300000feafec00a2882000b2cc338e
  | 0, 12 => 0xfeeff000b2cc30000000038eb2cfffffffff3c0000000ffffeeff3feb2cc3000
  | 0, 13 => 0x4d33cffffeafe3f00c23cfff0000c3fffffc338e00000071fffc30005d77dc01
  | 0, 14 => 0xb2cc3000ffff3c000c2003fe0c2000004d33cc70f3df3f8efeec3000fd3fcc00
  | 0, 15 => 0x70a28823feb2cc30000c23c000fc2fcc0100000000fc2c0000fffffc71
  | 1, 0 => 0xb2cc30004d33cfff4d33cc0f4c23c0000000038eb2cc338f00000ffffeeff000
  | 1, 1 => 0xb2cc33f003d033fe00030c00ffff3c00b2cc33fe02c033ffa28823ffffffff8e
  | 1, 2 => 0x3cc0f000003ffb2cc3000feeff38eb2cf3f8effff3c00fc2fcc00a0080070
  | 1, 3 => 0xfffffc01beecf3fffffff00041130c00f3df3c00beec338efffffc71a2882380
  | 1, 4 => 0xf00f0c004d33cc0ff3dc3000b2cc338e5d37cc015d77dc00a0080000a28823f1
  | 1, 5 => 0xfffffc00fc2cc000b2cc3380fc2fcfff4d33cc0001100fff0c2003f0fffffc01
  | 1, 6 => 0xa2882000feeff00001100fff4d330c00feec3000fffc338eb2cc338e41130c00
  | 1, 7 => 0x3fea28823f0a2882070b2cc3000f3dc3000b2cc3ffffffff000b28c238e
  | 1, 8 => 0x1100fff0000038efffc3000ac28c0000c23cc00a28823f0b2cc33fe000003ff
  | 1, 9 => 0xa28823fef3dffc005d77dc014d300070f3dffc01ffff3c00feeff0000000c3ff
  | 1, 10 => 0xfffffc000003cc00b28c23fea288238ef3dffc714c23c00001100fffb2cc33f0
  | 1, 11 => 0xa28823f0fc2fc3ffb2cc33804d33cc0f000003fef3dc3000f3df3f8efd3fcc00
  | 1, 12 => 0x3f04d33c0000c20c071b2cc33feb2cfffffa28823febc2cc000b2cc33f0
  | 1, 13 => 0xfffff0000c20038eb2cc33f0a2882070fffc33ff5d77dc0e00000fffffffffff
  | 1, 14 => 0xf3df3ffffffff000b2ccf3ff0003cc01f3df3000fffc3000f3df3f8efffc3000
  | 1, 15 => 0xf3dffc0ff3df3ff0f3df3f8e0003cffffffff000000003f00c20c001b2cc33ff
  | 2, 0 => 0xffff3df3ffefeeffc00a28beffffffc30004d33cc0f4d33cffffffcf3ff
  | 2, 1 => 0xf3df3c00fc2fc00000000ffffffffc014d300000b2cfff8ff2cf3000fffc3000
  | 2, 2 => 0x1100000f3dc3000f3dc3000ffff3ff0aea8e3fffffffff0fffff38ef3dc33fe
  | 2, 3 => 0xfeeff3f041130c70fc2fcc71f3dc338e0003cffffffff3f0fc2fc3ff01100c71
  | 2, 4 => 0xfc2fcc0fffff3f8efeeff3f0fffc33f0fd3fcc71fd3fc000fc2c0000fffc338e
  | 2, 5 => 0xf3df3c00fffc3000aea820000c200000b2cc3000feeffffffd3c0000fd3fcc01
  | 2, 6 => 0xc00ffffc33f0fc2fc000efbbeff1f3dfffff0000000f0c20c00ff3df3ff0
  | 2, 7 => 0xefb82000aea823f0fffff38ef3dffffff3dc3000fffc338efeafefffefb823f0
  | 2, 8 => 0xfffff0000000c0710c200000fffc3000feec33f0fffff3fe00000c71f3dc338e
  | 2, 9 => 0x30ff00c20c38ea2882fffffff300001100c01f3dc33f0fffff3f0ffff3ffe
  | 2, 10 => 0xa28beff100030f8effffff8eb00c038e0003c38efffc338000000c0f00000000
  | 2, 11 => 0xa28b2c00a28b2ff0fc2fc38ea288e3ffe39b2ff0fc2fc38effff3c00f3dc33f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00249ff02c934ffcffffe00f00249c30f3c9234f00249ff0ffdb600f00249
  | 0, 1 => 0xff000000000d3482fc0fc1243cf002490030000100fd36cbff0ffdb600300001
  | 0, 2 => 0xffdb63cc0c36cc33f3c9334cd778efff2cb7d003d3483fff00249ffffffff
  | 0, 3 => 0xffffffffc300c12403f03edb083db4e31475540fc3000000eb8aabf0cb028830
  | 0, 4 => 0xff0fc124c30ffdb634c0020814055406ffcaabf834c28a38c3000000003ffdb7
  | 0, 5 => 0xf7c24b1c00000000c3f0024900f002493cf0c36dff8ffff6cb328871cb0ffdb6
  | 0, 6 => 0xffdb600ffffffc30ffdb6ffffffffffc00248ebfaabf900000000340d7586
  | 0, 7 => 0xf00249ffcfffbeffcffffe00300041ff8ffff634fd77cfff000000ff0ffdb6
  | 0, 8 => 0xc3f00249ffcffffeffcfffbe34f00249000d75863cffffffcb3d75c7ffc2cb7c
  | 0, 9 => 0xfffaabf93cff3edbfccfc32c000f3c92343d75c700700009ffcffffeffc00248
  | 0, 10 => 0x348d7786eb0aa9b0fc0ff5a603f002490002883000703c9bffffc36d3c00c124
  | 0, 11 => 0xff0ffdb603f02ad93cf0c36dfff28a79cb300041ff0ffdb6eb8aabf034fd77cf
  | 0, 12 => 0xffcfc36c34cd430c00c0020834cfffbeffff3edb00f03edbffcffffeffcfc36c
  | 0, 13 => 0xcbf28a79ff8febf43cffffff0000c124fffd77cf00300041fffd36cb00351403
  | 0, 14 => 0xff0aa9b0ff0ffdb63cf0c36d3cf00249cb028870f7cf7f9efcc00208ff0fc934
  | 0, 15 => 0xcb028870eb8ffff634cd368a3c0fc124fc0fc124cb028830fc0fc124cb3fbcf3
  | 1, 0 => 0x34cd778ecb3ffdf700355407fc02c124000d758634fd778f00003c92fccff7ae
  | 1, 1 => 0xeb8fbff203f03edb000f3c92cb3f3cd33ccdf7ee00f036cbeb8aabf034cd778e
  | 1, 2 => 0x5540600000000c30f3c92fccff7ae34cf7f9efff20a59fc0ffdb6eb0a8970
  | 1, 3 => 0x34f002093cfdf7efffcfc36cc3020810c3ff3edb3cfd77cffff28a79eb8aabb0
  | 1, 4 => 0xc00f3c9200304005c30f3c92340d7586143540051475540feb0a8930ebbaabf1
  | 1, 5 => 0xffcfffbefc00c124208d3782fc0ffdb6cb32887103303cd33cf08369c33f3c93
  | 1, 6 => 0xeb8aabb0ffcffffe03f00a59cb320851ffc0024834fd778fffcffffe00000000
  | 1, 7 => 0xcb0ffdf6ebfaabf9cb0aa8f0ffcaabb8c30a289034cd7f9effcfc32c348d7786
  | 1, 8 => 0x303c9334c0430cff0aa9b0fc0ac1243c0ffdb6eb8fbff2eb8ffff600300041
  | 1, 9 => 0xebcaabf8c30ffdb614700009cb328871c30f3c92fff00249fc0fc124000df5a6
  | 1, 10 => 0xcb0fbcb2000ffdb6ff8ffff6208d7786c30fbcb2c80fc12400f00249ffcfbffa
  | 1, 11 => 0xeb0aa9b0fc0fc12434c823881470400d000ffdb6c30d348234cd778efc0fc124
  | 1, 12 => 0xeb828b70cb3280610830806134cfffbeffcffffeffcaebfc3c0dc124ffcfebfc
  | 1, 13 => 0xff8fc3643cf0434deb8aabf0eb828a70fff002491445540e00f0164bff0ffdb6
  | 1, 14 => 0xc30f3c92ff0fe9b434cdf7ae00000000c30f0000cb300041c30f7d96ffc00208
  | 1, 15 => 0xc30f7c96eb8fbff2c3cf3e9a00ffffffff0ff5a6cb0aa9f00030000134cd778e
  | 2, 0 => 0xf00a59ffcffffefc0ffdb6eb8ffff6ff80024000301403003ffdb7fff0c36d
  | 2, 1 => 0xffcf3edafc0ff5a600303cd3fff002490030000134cd778ec00f3482ff0d7586
  | 2, 2 => 0x3300041eb800240f7c00208ffffbffbfffaebfdfffffffffffff7efffcffffe
  | 2, 3 => 0xffcfebfccb028870fc0fc934ffcd77ce0002c934ff8febf4fcffc36d03300851
  | 2, 4 => 0xfc0fd526ffff7fdfff8ffff6ffffbffbff3fc975ff3fc165fcf00249fff0434d
  | 2, 5 => 0xf7cf3e9affff3edbfff0024914700009ffcf3edafccfffbeff300041fc3fc125
  | 2, 6 => 0x4004ff8aabf0fcffc36debbaabf1f7cfffbe007000091470400dffcfbffa
  | 2, 7 => 0xebb00241fffaabf9ffcff7aeeb8ffff6ffc00248ffcd778eff8ffff6ebbaabf1
  | 2, 8 => 0xfffff7ef0000802008300041fffd77cfffcaabf8ffffffff00000810f7cd778e
  | 2, 9 => 0xfbdb23cc0c32ceb8abff2ffff36cb00300001eb8aabf0ffffebfdffffffff
  | 2, 10 => 0xeb8aabf0000f7d96ffffffff340d7586000ff5a6fffd37cb00001402000d3482
  | 2, 11 => 0xc30f3c92eb8fbff2fccfc32ceb8aebf4eb8aabf0fc0ff5a6ffcf3e9affcaabf8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 352 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 352 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 352 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 352 then wireAt i else 0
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
  | 4 => 43
  | 5 => 1543
  | 6 => 2480
  | 7 => 393
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfecd7db4f9c45b1bf767a960f5c9c004ed6c4860ecf588ececd93974e9143a7ce84ee7d7e68e3efae0b1516ee0afeea9d4cfa630d2ce9e8dcc49f1a8c495dfd9c4272aefbc689923b6a316c5ac520a3ba78853fea72a0f6190bf565b9030d12d6cb681e566f0ff875fe559475323cb9e503827224ef7fea14ac8073145d3c84842babea1407eb9ef30bcb7932021c3171a709d0e18257e781296fa840d36a69f0ce919640ab5fbe207239706
  | 5, 0 => 0xcd226d50cb4bb890c99820d0c9734690c8f500b0c693ae90c401aaa0bf153960bb76a630b993bab0b3ac1510ab94ae50aaae0880a060962099680aa09310e03091c2f500918569a0913585b08fee58c08ea898408e9c98a08e805ae08b1a39508ac7209087fe3c50828c76e0800af7207e6cff307d58f44074aeb6b0746a01406dd331c06c8027606aa1a310631958a058fe465057adf5e0552f9330513950904d614790489093204691f210443f3b40401e11b038e53110371b4e502eae68202a9962802698c020243d8e00230cd3c0202742d01e9e24401d5a5d701aa0a15017c04b801154d8a00f178e100afc3aa008bdde1006f560600698fa50004961b
  | 5, 1 => 0x18290f88180900f417c851ae174b41d6173cb9b5173014be172d994216fb077f16da7dbb16aaff2e168319031680bf89164c431c15f4019d15db8ef51599cb2f1531ab06151b8c5d1513865914f5c3e014ef6d5d14bf28ca149a1db614979c611445b0d61401b57d13cc57db1380c41e137fdc2e13159bae130fc09412cf8a0c12c33734124a8070121a8d47120999d21203556911ec396d11d26d3711cdb45e11b7401f11959c5b11459d501114168310e3503410de929110d457770feb44b40fe84bdd0f8b4eb70f8615460f69755b0f49110e0f3a5aaa0ee011f10e9ec15d0e90e5d30e3500980dda61af0da8f6dc0d4702400d40dbbf0d2901d20cf7a48f
  | 5, 2 => 0x1fcc8b361f90ead11f64ff9a1f64e1c41f3d7a111f28a50d1f27a4f01f1941611f0efe4c1eebc63d1edc29771ec9d1421ec6cfc11ea4f6651e9dc39e1e9755b41e8492181e81befc1e7dfab01e4b8ef71e01368d1df1c12d1de106f91ddfa9071dc192ce1da8ffe61d947cc31d6ea57d1d4209d41d39d4861d1863461c846b201c7997f91c5f97f31c10c2381bc7e2321b90cf2c1b79eb6c1b2b013d1b168ac81b03a2cb1aed01c71a9759071a72cf311a720e0c1a5642c21a3f1a661a2d2e2d1a2a027d1a1aa95419ffb3ed19fcdcbd19ec0d2519e7544c19e6619219a8f8c51907f26118fcf02218e8cc4718bacbe418ab16aa187931e71871beb31859193e
  | 5, 3 => 0x2bf6e8582ba36b412b8df3852b234a3b2b0d6b742acc50362ac9e6fc2a766a6d2a21f50b299c5efa29612e57295d5f3b295aea8f2922d556291c95102911035428c3759c28ba3aa6288137f3286691ad28588dba283febe22837be2a27e2a36527b8d4fa2790036d276b8b3226fe86c026cc7d2126c933fa26808425261c234825efb41525cfefb025c99e0625b428272580b64c255bbfd1254092b92520914a245b42ba24180fc923e3bc8523ad2f0422c0355e22aa718f229b51c0227cff972253166422385f5f21e3e06d21bd379421a404a8218900f921676805213de2a22109356820da27d620d9ffae20c261c120af5366204cf1bf202dc909201f1923
  | 5, 4 => 0x35baf154354d569d3547afe0353bd36b352b351f3504006b34d5c0ba34b7abbb348c4dd4345c12543433ca6433f5bacc33dcc1e533c27d9533b30b9f339132433370cdf6336e0655332712553313f50432d0f5b6326bcbe8324bcc6b321f87873212d26431cfd2f531bf366231abe26231a4431a319f5b8631874691317acda031253fe530f9e3bd30f944cb30f91b8230c48203301c17fc301b7b4e301a90bf3015a8e02fd93da52fb142f32f9f757d2f816ca92ef8fc672eed941a2ed29d702ed25d4f2e6e6c192e6325fa2e5a267a2e167e1a2e08feac2de160ce2dc2182c2d755fbf2d74010d2d3393e42d16db662d0d630f2cb812242c28503e2c1eccfc
  | 5, 5 => 0x405f1c2d4012a5463ffb7b8f3fdb86973fb88c143f97a8c93f02d2163efaff2a3eea7a0b3ec97bd03e908d943e87fe9e3e7649443e0f11343e0dde593de831f43d8a1a553d1f51ac3d0a99143cff04f93cf373de3c7c2c173c7767323c2e994f3ba04c273b576e793b369dbe3b1157f23af787553aec18fd3a9d67d23a5f605a3a479dec3a08d9843a0768f739e087ec39dd31c839b2b6ed3997171e393170b738e6e5b238b3475b38b0729d3875630338312f9e37f7f53637c1e6a937bfde2837a6b991379d2feb377c073f3764ef8c3725415736fe929336dcd79e36d0080f36b2b83d3685274c36776d7c3631cc8b3619c2bd36174446360f759035f57146
  | 5, 6 => 0x4a86b2de4a666b984a59e37a4a4b08324a32072e4a1770fd4a17453649e4d7764967097949484e32492ce8e449195dd248dd25c248d74aa848c8fdc348a411eb4887deab48125bea47e21913478c8412478a40ea4778799a4729214f471ba7de46ff0e4246595147465417d6464e8181462aaf8e461d649c4617139e45e4249145b0bde145a7a635459ac442458ba7ac4585a2c0453fba574530ff6f4510386b450303284501e4be447d75bf4451ee9f4440156e43a02965439f8a73434f549e4333583d432302e54317b17b430e1d3a42a620ad42826b20427265a5426f57014262beaf4262935f4204c07841b48775419e8f60416a546d40d40bf240b64eaa
  | 5, 7 => 0x5594154a5514115f5505042554dbe14e54cf9cc954c728b654b3505154b11b52546c8079546896d9545a6782544949105444d50854070b6753a8910d538405f2537cc97252fa1a3752d5860352d3268c524d35ca522a80b351fc84f951d43abb51a807e351a5e67b519e3fb9515859405138f4f5512587d550fe150350de7b3d50dd6fe9508c88054fe477fc4fcefb1b4faf74a34faf0d5b4f88ce744f68dae14f4a45354ec403bb4e7f6caa4df4ff8a4dcbe45e4dc146234dc0c8ef4da883dd4d59560e4cf06a224ceebcb54cd207c04c5fefe14bfc22cd4bf6c0584bc3c6704bc014ee4b3b13fa4b32f0db4b32c5144b1a0b5e4b13b3664ad75bbe4ab75b45
  | 5, 8 => 0x60d01c4460a53bd06095f8186093da4a604ec985604243916011a9b35fb911925fb266ab5f7ee22d5f7c40b65f51a2e85f2e81b25ec8fb7b5e9d06005e93b3525e918ebb5e5f5ee75e4ec6bf5e48c2075e079aeb5de1a3ed5daa2d795cfc49f95cee0c055cbd8ade5c59b22a5c4167495c1222845c0c24ef5bee93da5b41f66a5b3d59c85af93d455ac7ce965ab8d3675a5d08b45a3027fe5a21c95e5a162b135a129d285a0344f659ab4699598e37ee593245e35903ab2f586109d95824409357b9b02157b6ae5d57a9068457a82a6657a28864578dd96c574ecf3d573802fa571cd5e256feb58f5673e09d56652b1b5613b6485610fdaf5602b7e555a28a88
  | 5, 9 => 0x6d4dba7d6ce020e06cbcb05f6c7e17916c6537896c22bfce6b6a5fa76b4edc846ae0a6816ad7d1276aadae6e6aaac4756a9080256a72158c6a6467636a526c766a47065c6a300c656a2b075069d8fef369b3649469abb25e6958bc57693fa29668da229568cce61368987fca6857b36f682b6b7a6821e306681289f967d2cf5667d2b180677e2fb7675219cc66df56d966bb3fe2668a7b9766571ee9664d78c3664c15fe65dcb20865c468b065c12c066598222f656c9f1665229d056500ef79647e91f4642821096389a240638056126365bc77634a8f5f63476497624c11bf6229d6256215343361e6571061d6bbd2619369bf60eff79b60e701a360d07a5e
  | 5, 10 => 0x77406d2c7732fceb7721d952771c6f4d770e328a76d2a594769b96067698ba78761f6d2975d59a3b75d3578875cda36375835f4f758016287530fd247520501c750e0b9274ef650e74daa42974d87b5f74b7c69a74961ffa746ce08f74123ea374113afd7341886773086fb5723ec0807234f35f72106c0271e885d771b7adca71a64afa71a1136f7198c54f7167d63b71032cd870f39fb570da04b770abfb1270a2f19e70546a7d70459fee7026a4b6700b6d6e6ffdd3296fded4da6f8f22b56f4d2abd6f13b1766ef4929c6eb7c1c06eb061d16eae6fc66e9c5eaa6e6b327b6e5b62dc6e2755e96e0073d96df8b9b26dd045ea6d7023f06d6bb1976d54a5cc
  | 5, 11 => 0x809c37ba7ff53be17fec80617fe244387fcf25d67fcca7fd7fc364157fbd01b07f99f3b77f9700537f6b92497f6082707f3fa04e7f3901117f02bc107e996a917e6341027df3c0337deb0a977dcda4cb7da9a3277d43ad297d3c0dfe7d3262577d03d0b57caba4fa7c6428567c4141777c25715f7c20db5b7c1ba1ea7bff01ff7bf9a18a7bf4230e7befd01e7bd5c8e57b647c167b4018707b258ef67b1b024d7a1d572e7a1212d679ee079e7975144e7967b37979671487794ff961791561cb7904442878ebf3f878df504178d5a74e78841199786c91f07851b21578470d61783a54967823ef9f77f4913c77ef3c6577d6697577b352ca775ec922775b63d6
  | 5, 12 => 0x8b65ba878b4677748b42e9748aee03458ad761038ab4ce708aabc59c8a9726dd8a4461ab8a0c5f1c89eef9c889d8242989860d7088b5bee78873e90b88265bd087d5cca087aa0c74878d331f878b39c987888f79876f91f7871f809d86ff968c86da6b1f869a4a2c869087b8867ce0f086541219862984ba861847c585c2898485bd1c9685a7067885505888851e314684fc4e5884f4877984e536ee84e1214084df740184b47400849d25588469a5098462784d8439669b8400671883e0ce7a83a3fd9e8336213e8322554c830b378e82cd301682bc81c88291145b828e177e8246157681e1180081de2d1281b7bb7e8154b56e8137096580dc947980db3d7a
  | 5, 13 => 0x94649014944a51ef9447fd0b9430b0689420b7f893d438e59387db1a92d2cdf492c213e8928540b9928514f292228fc291f6e8e991b61dee91980aa79197e0d89186d5f7917484d39155f4e79123ffb3910bedda91082d0390bfe0a0908cc9bc90794929905b2abf8fef6c8e8fdd365e8fbe925c8fb2bb6b8fa5d1258f9ed7f28f6cddfe8f689e408f667c0d8f55c2028f4f16de8f4244ce8f07a66c8effb2548efe04e78ee131bb8ebc513d8ea1a0bc8e333d298e1e8d9d8dd8afae8dd36f468d8fe72a8d8b73028d86f81c8d6fb47a8d15ee468cfc918a8cc3cc0f8c7dc9bc8c2e5d1d8bfa6e688bf3afb68be213ef8bdd20488bb2a6bb8b97a5858b7e7d19
  | 5, 14 => 0x9ce89ff19cdabe389cb120bf9c920e0a9c8284909c7c43df9c796efd9c52790a9bcd4d7b9b933aca9b86860a9b67e9f39b418e159b08a3cf9a8a83b09a57a4d09a4249c69a3275d299d7e84a99b1d096997fe2b5994d9ec89947e026992f52f898fa57c198f7df2f98dcb217987f6e6a98710172984087d5983321d997f7a56697f5cac597e649f897ae6710976ae5dc96f6b2d796f4ae1396dfac4396dc28419666023c9662cf46965d822c964ce4bd964a4346961b448396165399960ac4c696048c0695ef71ee95d0879595c8d05795a7733b95a2f97295898f89954a825e94f89da094f82d5a94f5afb194caae8694bc512994b104b2949cc1ab9491ad9e
  | 5, 15 => 0xa7ac5b4ba77c08dfa736cb37a71f4c34a6cab6eca67a8be9a66ad149a6470679a639fd68a635b1d3a5e60bcba556acc9a53ce093a52b3d24a5183a01a50c9060a4f61575a4e89339a4cfa40ca4be9108a4b010aca4770beba45bded3a432bc8fa42db614a3e95c40a3bc7e4ea3ae2370a33fbf13a333269ba2de21c7a2aa9688a27c2308a26d8649a26302a1a24a854da221d2f9a19955e3a17ac769a0e63eb3a0a0d6eda05b3eeaa0580a39a016d6409ffba9289fd3ae459fbc9ef99f76cdc09f100f649eb5bc9f9ea1fd179e7dc5d89e7227919e6940f29e315cb29e2464b49e105a449e0239bc9dd47dbb9db2fc309dad02339d5006fc9d0885779cefdafe
  | 5, 16 => 0xb1e904ddb1da024cb1cc99bab1c9ed7ab1c6fa16b1c68c13b1bbe655b19d52f9b15e3bb8b15c3489b15a8279b14b7a55b12c062ab0ee2ea8b0d918d9b08059b5b06d3874afe4e142afd4d8c7afcd69fbaf424680af349f5daf1fb4a5af18458faef7fda2aeb8c28bae9d27efae8d5fc3ae6c1e93ae341c04ae2efbc2ae2ccbb2ae05c2a8adc3d6efad7808ebad675019ad568081ad136c21ac4c56e3ac158a06abf840e2abf2c4bfabc98b4eab7ada60ab4d236cab4ae963ab48c437aacebbd4aac636c3aab5c9a4aa9c8bb3aa85cc87aa723d05aa3a93cda9e4d97ea9a6916ba91faf03a90cf3d6a890552da866671ba85b346ea835d8cba8282400a7b35912
  | 5, 17 => 0xbee1304fbe3d9487be2ca850bdede5e4bde7d055bd827d80bd5c0f4cbd2214a9bcdbbf5fbcb4dec8bc9f50efbc6844bdbc6487bfbc4b0027bc37aebabc067a01bbdfd1d9bbd65b28bbd10509bb13298bbaadf395ba88da41ba565593b9eee2b2b9a93256b999d06db97e998eb91c56dab912fdc8b8c843f6b8904d17b8286386b71c3f82b7009fb3b6d26279b67a0a45b6724c41b6670347b64ccc31b625d094b60b6c3eb5d9ae06b5c27588b5676d21b5617dcbb55e8a67b5586a44b5559ffcb53bf80db5393358b4e58fd4b4bea601b4be1141b41c40d2b3b7651bb39c3803b38f92edb38e38f5b36a01b6b324dd4ab2b85cc1b26072b6b24c1a2bb2213450
  | 5, 18 => 0xca759b1cca474afac9f7dc5bc9c8d690c9b5e9b7c9b21f49c9a33147c90d48efc8e6edccc8b6d775c8a646c7c856f002c856e5f6c8274392c8111928c7f6c130c7f1465ac78880b3c77a7c21c74e600bc742a618c71d7efbc6fdf4dcc6db4152c6a4ba91c68a5354c640d33dc6347e9dc5d787c1c5b82f41c5ae28e6c5a03213c56fa34cc48869bbc4778142c45f5642c3e71003c391ce9fc3801c3cc34b2cb9c2a942ecc21e2250c1cbeaa9c1a99e03c182d100c167ec9cc13761f4c11712cfc10a9bb7c0de7469c0da61acc0814ec2c05e1250c04ccfaec0121409bffd9952bfe7fe3abfc6520abfbaf7b2bfb7e063bf85a710bf5f5862bf5e3455bef866e1
  | 5, 19 => 0xd2f3837bd2db0f41d2b33f9bd24569e3d239255ed1d2d95cd18f0d01d1808546d142b60bd1373c05d1104c56d0ce4ebad0642e86d051e392d04d283ed0183781cff40d37cfe2f5f3cfdcf13bcfce671fcfc1c100cf9abb34cf819e62cf5c4606cf4ebd9ccf4c0af5cf39bc4bcee7d4e9cede2693ceca5975cec1e1d5cec17f1ece9fb6c6ce929a38ce8d37c3ce7c69a0ce33e7ebcdaa2ad1cd9eea8fcd71c55dcd707ab1ccf08f10ccee253cccbb0dcecca73657cc7fb658cc7575cbcc5debf8cc5ddb21cc4e9e36cc2d8c50cc2c4dfacc146ed1cc11cd5acc0332e4cc00aff1cbb66c26cb5e881fcb2a5184cb120c72cad9863dcac453cdcaaf682dca894606
  | 5, 20 => 0xde0ab2a5ddb8521addabcc26dd892c59dd81e459dd387e42dd0a9167dd09f92fdce6f9b6dcb821abdcb2c18edc530333dc47991edc41be04dc24af59dbfd3be7db821a69db17087dda9394abda3ca1d3da0ae3f2da05b094d9c3c4a3d9b4aee6d991b12ad982cc04d98186fad91b313dd90c1015d86c581ad865ab96d848c9f9d82a8cb5d8090fbad719f2b7d70a9cc1d6e58791d6dda81ad6d45ab4d6ac259ed6aa04fbd6a1b0d5d69dcb99d64acfecd5f4c7d8d5de1d33d5a3547ad58f97c7d56f33d4d50e34bbd4ebbf4dd49c2725d492fc64d47be4ecd469b566d4683e24d45f8108d4110432d3c9b679d3c640ccd37a8644d35a1276d322ff70d30c442b
  | 5, 21 => 0xe9620339e91ceb9ae8ff45ade87a197be869da7ee8653708e844db5ae842d56ee7fa08bae7b08ef1e7a44a79e79766e4e79423cee751e625e750d932e748569de7426ccde7130469e6f05935e6dff74de68b4507e6839442e67017efe5c529dee581809ce574dce5e5352108e4e73eb9e4bfd567e4b9ebc8e4aab4dee4aa83f8e491d97fe47cce7be4779052e4531f40e43552a9e3f455c6e3dd81ade389189ce32023c9e2e38c96e2b57a7fe2825d49e2646bbde25bd20ae2428f7ce1fb19cee1b04427e14d533ee14790c3e1337d6be0860bdbe07f4b2ce040a4e4e0367e78df87d253df0bcd87deda9a0dde868e92de7e26c2de68610dde41cf1ade36a013
  | 5, 22 => 0xf5ea0083f5e8ad04f5c66971f5247a5cf4d3e4e5f47c9a06f420c66df4051e9bf3fe4da6f3a56a3bf399a443f3239960f30a5b6ff2fd050cf2e99ebdf2a86389f2550e18f252a93af250928df2248232f2146127f1bdde53f1b33563f17ac392f15d0044f104ef62f095f3bcf07de5d3f06d8e4af0334fe4f027cffdf008659cef9dceceef520e6ceef71fd0eea7cd24eea4e4f5ee82b5e5ee7e32e6ee6f07e2ed7d5024ed771deced6201eaed3505d7ed0e4614ecf8ab4aecb7fd60ec49dbffec497391ec0735e8eb9fddf1eb926254eb831a28eb74420eeb4bf183eb2ef735eb21e223eb129dc2eb070934eae9f2c4eaa62548ea6928ebea2638f4e97422d7
  | 5, 23 => 0xfeeb0791feb21955fe35fddbfdf8892cfdeb818bfdcc5a23fdbc2385fda9c7c9fda943e2fd5172e6fd296661fd1dd7f0fcfe7337fcf9184dfcf44d90fcebfe8afcc32fb3fcbd1584fca003c5fc6c44a5fc670112fc45966cfc0908a1fc02f326fbfe2ae4fbfc08b1fb7a4df6fb6c1eb9fb372d60fb31bab7fb10097afa5efad5fa4e1eccf9ca0445f9b7d079f9ac2fb7f9a4a9f5f996f0bcf991d610f98faf87f974826ff95958b3f8e2fcedf8d4b454f899ed39f88d9b1df8726b74f819d6baf7a36ebbf79f9d0ff7752513f755f82af7487b8af7377af0f729d90df6de9ce3f6d9ee4ff6b5e64ef6a1ebc0f6739264f65b3e11f653c46bf64e8573f62f5e44
  | 5, 24 => 0xfffe2e43ff79a95dff744957ff535631ff3065b5ff070169fef54622
  | 6, 0 => 0x840640b082d3bb00828c76e07f354d607baffa207b89eda07a6a24307a4266d07a1365807848dcf06d7d66a06a6168f0692cc3b066da5f00656536d0641460f0628cfec0623577b05e5b50005c2e5b8058bc77a058847cc057e6b8d0577dcef0568cf52056137be05427a1e053fdb7b05361b0c05353e5e0514ee4f051340a3050397dc044072160435f964040998eb03d375ba03a9bab40379658e0352024a0301517902f700fd02ea018702ccca40029bd3ac029534ea028297e2028140a0025be0c9023cffdf023a85d7021a9763020b6cf901f0b77b018b3ef60171f03a01487c40011ed9f800e448e4007e1eec006ca870005880d60038407200326c1b
  | 6, 1 => 0xed102960ec2d0550ebd3c3e0ea58fdb0e9f36a90e8d32950e88dd680e83ca1e0e7023560e4e7e170e28fd9a0e10540d0df09feb0dee37fb0dbb5ba00dbaa2400da38d240d8a78630d7b7fd70d6c108b0d4633c90d2ee4610d15dc7d0cce63120cbeea360cbba7f20ca0a5620c920be90c8240e80c678d7c0c41349c0c2d0c9d0c21f7b80c2061e80c0820c50bf0396e0bdc0e820b858a180b7550170b432dcd0b31ea9b0b2c56a00af9ff650adf02e80aba589b0a5425c50a11b0e409dfeacd09bd602109a0b14c098b4d37097b22780975abfc096f543c0968ea90095be3e90941a120092674080923517c0918569a08fca0ad0888f35c0858a91d084b46be
  | 6, 2 => 0x14f99a1c14de6d0414d49efd14bc681a14abc546144f80bd143f18e61411d72413e581fa13cfa52613bdfd781377275b136930db134886d6133196e9130e81c812ef325112d5676c1298363f127bf8c712550207123608d91210df181203a4f811ba513a119ac498117b9b0a116209cb115fceec115886ef1156186d114710111146dcb31143d8321133ccda110a812c1108d4d81101ebe81101e1dc1100b5f310f2313210cd377610bc150e10a8dddd109c4240108a2a9a107ee8e4105f43381047ecf110389a4710334e321015036d101459470ffda3820ffd50880ffa72b80feda1fe0feba7040fa4accf0f7c6e260f49110e0f354f3a0f2a314a0ef83987
  | 6, 3 => 0x1bf181331beb6c4a1bcdfb561bbd70901bb76bd81ba6ec1b1b8af34b1b8932931b6caeea1b130ee71b0ac53d1ae6a9b31ad032d31acce9ac1aae3e671a74ad3d1a720e0c1a6a4a2b1a5963931a58787e1a2ad3771a159e291a1222ad1a01187119fcdcbd19a50bc1196f1ee6196b3a75195a4f7b19530258194a533e19320129192b938018feb47618c750c718bb7a53188c5b3117fa5bd417d5693d17b9864b178ca3f4176b1a41173d961e1720d1bf171b592b16f21c3c16e0d84c16df5f7816dcb76216c52f60169a0e6716934367165526b7165398a6161cc1431618cf0f1603506515f1ee1115e1e69c159921221569adc7156609b4155ab9b11558e44e
  | 6, 4 => 0x21de4b0821cebffc21cb8d4021c873e221c56a6421c3601121ba23132185dc3221641eaa214af3d721074a2320da27d620b9b2bf20b40ba020aee545209b4ff62091f6302049d2cc2048798420125633200036d91ffb7cea1fc4ee9d1fa7c8631f9f0b141f9ac4421f7033c91f612e861f5f9f151f57c60f1f5500e11f48c77f1f23b52b1eeef0571ee177821ed7c4f81ed32b121ec6cfc11ea168a21e9406841e78d96c1e7789151e2d6c101e2cc11c1e1cfc8a1e1b95bf1e1a2fba1e0a5f821dc192ce1dbf10151db345ac1da25f031d92e6271d91f21a1d8fa3e31d6753d01d3df84a1d27567b1d26e0d21cf431111ce251921c713cb21c5df2c01c139a9b
  | 6, 5 => 0x28b930c12846b1d62842b0512822a75028184a5d27ff330127ff29f627f6552627ee460627b91a12279f0646276b191027421708272ff80426efd9e426e19bf926b5e28d26ab7371267ecd192642544b263cfe42262ce03f25aaceb9259bbd9c2593034e2571ad0f25631d912542f1e2252878ec251e7d0d24c565e924b5df0924a5dbd4249a15122481ed0224803dbe245ffd5a23e9c98723e4002023cd840723c08c092385a21d237b1c762371970823625ab6234f2385231fd7052301f35422fc8feb22e99db722dcdbc922d7a0e922c0355e22a4b1e52284c746226c19b7224d4814224a02d2224028e0222a145e221b0c0222186b342202185b21e5d394
  | 6, 6 => 0x2e8b00b22e61774d2e2c7c822e0eac1c2e028e702dc6d6b72dc49a682db5bf032d9ef3c52d8debc42d8b6c982d55b0c42d532f8b2d4c41cd2d4882a02d31eeb12d08502e2cdeb0ac2cdde00d2cced7b12ccb24ed2ca3b1702c999f432c66de412c62f80d2c5399fb2c2ba6c32c06f89e2bd624bd2bd1d9282bc8f3402bbc17cf2ba742a72ba0e59d2b8df3852b7765592b6770802b505de72b4d31872b2935a02b13ed9b2afa84e32adf57cb2ad312412ac37c4c2ac1145c2aa8b7b52a7baee52a54c5e12a2702e32a14fa352a10cb2f2a0b91be29e52d4229c39fc32988f4a62976bc8a297347f92952bec5292da1fe292b54c4291274e628cf4df028bba05c
  | 6, 7 => 0x34cc12b634bcd03634a85e03349424f734870020344d68ea3434db8e34222fa03400e6f333d2656133cc69b733b54008338ab3903377306f3370cdf633392e53332144053318fcfa33143040331424d132f67c0032c6f39132acd74432a7b33a32731c7c32510655323d745e321f1ebd319f5b86319d7b9d318135703169ae3c3165f221315a125c314741ec3130f11e31307e91311dcebd30fe814d30e710b830d6ffe230748fec307307053052174f304f465f303c473e3015a8e0301552d12ffc32442ff352832fe3fa612fb357da2fa48da72f7931982f64e3912f45ac242f3d66202f3640ed2f1b13d52f0438682eea24e32ea931d62e9caf902e8e04be
  | 6, 8 => 0x3ad2bed03a3605ed3a1ad8d53a07fc2a39e8311739cc30af39b8682739afeb4839a8bd6d399a9c3e399695c539631d513940efa23920ae4c390e61663904469838f6a34138e899f338e4250238d325e738bfefaa38b57e3338901a7f38713fd23848cab438020feb37ed8b3037e5ba6037bfde2837a4360f3790edc33784b6ba376aacd63768c10f3763c881375b24703752c90a37397a4e37363eb0372996fc3716503c3710fa3336dcd79e36cdc4ca36ca3d7936c63be936b08dcd36a8aba2364b765b3645a900362be7c535ad773a35a2d5933593237a35878bd43585e6253583217135745e4b3544dd9d353bd36b353688363527df7d351e7a0c34f4d7e5
  | 6, 9 => 0x423b7844420f682e41ca1beb41b760cb41909a5e417deef640f974af40cf1e2140c4d2a0408d0d2d40594fc7401bafd94000f4103fd834593fb0ef7b3f84ea353f444ae63f4101bf3f36de503ef4a0a73eee2de83eed0b6d3ee302ef3ed68a613ec1ed203e8750fd3e72efb63e6f38e83e646b4b3e31ca753e26948b3de4bb3e3d8289b63d7d5a823d745f833d6e2c573d63db5e3d45b1d63d3a40dc3d29f9283cef0daf3c6da0a33c699caa3c5d3d903c44a0293c19bdd03c08d0233c032a9c3bfd31913bec054f3be8f3863bd19a6c3bab1c3b3b5fa44e3b576e793b502d9f3b2eca0a3b28c1d23b26d2b43afda5203afcc8723af535513af491993adc66a7
  | 6, 10 => 0x480ea6f147fd92ed47abffde47960377476f837147407550472d45c84729b03c470ab2f146ff5dd146c8754846b0fd4046a41d8946a385124672af5f46671f6b465951474642c8ea461ef91d4618e11d4617139e46157bbd45fa39a545e89c5645dc8d8145d2da7a45cfb2b645c9a95745bf42a2459c1d884599c0a74590cb5a456d3939455e10f4452f070b450c8b4a4508c8af4501e4be44ef5f5e44e5385d44a46b4c44a084e0446ab86343daf33c43d9318343c6e0684391b9cc4388eb6e43816087435d6c80434aad8243477edc4316dbd0430718c442fb0f2d42fae7fa42d2e0a9429692e54281e07d4267c90842610c21425cc50f424fa5db4241eca2
  | 6, 11 => 0x4e7f7dd24e53e5454e3453454e2917324e25db444e0cea2a4dfdf5194dccdb544daafabb4da893844d868cf94d81105f4d706df64d6c54754d4387ab4d3b9ed24d3139814d10ee294cef03354c9a35324c7d19274c7768a74c3112344bd2f1294bd140604ba6bac14b8a6aaa4b7266994b5456964b4df22b4b4c3c1b4b3c5ec54b3137db4b0c16cd4afbabf04aeed4c64add9f754abc2d084a9c29114a8c00084a4ec00f4a37336b4a3719424a2496634a2491104a21e74b49f61f1b49f357ec49ea030f49bc95e449a4b4534995e51548ed22d148e7540e48dd25c248d60bdc48adc20b48a92a29489f355b48836b2b484382db483786244832244b482dd17c
  | 6, 12 => 0x55a12da2558daf095580c955556ff8b755458ba555439753553a4bf15537588d55362e3c5528f85954f7397e54eae4f154e8324a54aad06a549adc595483fc3e547061935460e8b7545da67354295f1853f359d45380ef88537675045367cf215355dc6e5319c95e52ee6b0a52bc4f2c52928e33528cb66552573523522a80b351e2937551be5441519f5a39518bb6585188f9895174086f5166051e5142afcd513b30f051377e205127791151129c7f50e4226350d3c35450ae33c75097bce75084eb6c5084d2bb5014fdb04ffd802d4ff25d8b4fefb5604fc8a2854f9553574f64fde54f4a8af24f45f8dd4f4222d84f2241cb4f0714b34eb8e0a84e8a6355
  | 6, 13 => 0x5b5b18b55b38b71b5ae23bcb5ac8c95f5aae514f5aad36c45a8c2bac5a7d691d5a78b0445a6d65e85a6795f75a623c055a5965ba5a3a34c05a384e7a5a1b908959fba85d59a5a379599bec26598e4c1a598508f1597f535d5965ddce596000ee5929e4ca592498da5916ad9958f816ee58e90e9258c5430658bf26c558b3d62458a468ab58272b3458118ce658056ca557e5053057d54cb357a8c74d57a82a6657a065a557945add578cf50f5779b31e57733f93574900ed573be1b957127deb57063b5156f5181f56f48d2756f311d856d5d59756d3635a56c9ebf15644a99356430671564059ca562f31165625c89f56115ce055e94f9355d9e04755a2a075
  | 6, 14 => 0x6117e7fb611226aa60f0bfb460e1a5e860d17c1e60bf039960b3507460b32fd2609c853e6093da4a60913a9b60786d46606bfe98604338f96024ee79601f0c935ff763025ff63dbc5fee8cf75fdb10a45f9de47a5f7a2cb35f63c78a5f4ea8085f32d0da5f10b2e15ef73f025ecbf8cd5ec168625e837fdf5e81c4ba5e644a395e5e49815e48c2075e44c7155e25b2eb5e0f9ac35e087f6f5dee83095de64cd55ddc3dc15dc6b40a5d854b205d83e51d5d6620b95d498c765d1e60295cfae2cf5cb61a0c5c79cf6f5c54592b5c3c66ff5c2ffecf5c105ab65be894ac5be70a635bd5a6225bbabc7a5bba8fe25bb8ee695b9368795b88e5c65b7a85f25b69a374
  | 6, 15 => 0x66f68add66e558d166d9f4a866ac327366a95d44668f85f0665f90e9665516f5664ca8b26643b58d662cdfd16620c88a6619a16366018b0365f3485265e3a21065dccc3965c3bc58657ecc5b656e6e6465231956650a93d964cbc27c647f185d64721532643bcb12643589ab641f28df6419c7276407f6756404886263fff14163f7f19063de082e63d3333063bc1913638bcb0a638a0c1f634917dd6347f37b634254ed632b3114631e0bae6308cbbd62fe474962d9a46a62d82a1362b74a7562aaafd362915d786288ca3662821112626ee82d625fb24961e6571061d226a761c8877361ad5a5b61a27af76199633c6174691e6173da80615f549861453bf4
  | 6, 16 => 0x6e1640d06de452cc6ddefcc36dda5ec46da7de546d8bd4ec6d828dc86d1eafd56d13ab906cfdc8c46cf46a376cee0d7a6ced00876cd9f4b06ccdcd166c8bb5206c84a0df6c605f256c512b576c276c5c6c254fd56c0c3f446bf35fce6bddd5b86b9e281b6b8547cd6b7cec296b2d61ab6b27fb7d6afe124a6af061096af01f846acb8a7f6a8edc536a6fe8176a51b0296a0c89e869ef469569e2276169c7776269b4314e698be1a8697534116951cd956935906969253ff168c3667268bd3f066833f4b16813567f67cd6ed167c775f567ab05ce679741236768cb326762ccde67542b2d674c6b7c6748bf84674109956728f69667243b1367219c706711e01d
  | 6, 17 => 0x748264ae74661b6e744e6727744e2b7e74410c4a7439b3117436c2fc7400abab73b21e7a73a5484873774c1c735d5bff73505271732c7ace7329465972f1ddfa729c83647281564c725c5a2d72237f3e721937e57217232d7206e5e271f6c46271f00e4971eaad4271c790f671c4bba571b5907d71b07d9a7199248071982ade7173289e7167d63b715e2f1b7147175070fb903f70cb5ef3709a48e4708ba28370824077705edff670475493701687186fefd4bc6fce77a96fc4a5d16fc495596fc353656fc260496fad3bb96f93bac36f75af136f577bd06f1798606ed965846ebbc7d96eb8c4956eb024076e9aaffb6e7499ec6e5ed62a6e2fb9926e20cb9a
  | 6, 18 => 0x7c5490267c3a39737c20db5b7c1ba1ea7bf765667bde9db27bd4958a7bbfbdee7baff10b7b84d4597b506fd77b461abc7b244cc67b03a3597ad601e67aca836d7abdbfc77aa096967a68e2b57a4229387a3242777a2360f27a134c4a7a0b477f79ab6921796b543b795943e07935cb987926846278c2994178b8e939787f01bf783fa09b77d9f84377c0a987777d9956777d593577748f8c776381e1772f81927703116076ccd83976c17a0076b0c82a767fc3f976575b6b7654268e764423c07634a67375ebfb7975e6061675dcd57775b0765075a48cf1759fbe6d75630e0a7553144e7540f246753efa3075374a2f752b08f0752a9aed750bd4fa74b2041f
  | 6, 19 => 0x82cc691e82a1718f82953fa2825f57088204658181d8046e81bcd756818a2f988180a3e8816e44d5815e43418151f4be814a0f6b812df40481205ee98116754b810732008103e8d9810252a1806ce28f80538a1c8051b5778038179e801795c78006dffd7ffebd7f7feb15de7fe6bc2b7fa40e6c7f9f39267f8f63ba7f8cc0867f84bef57f841ff87f3856a27f3023327f2269627f17c1d87ef7c3627eea3cc17ecb957d7ec4bea37ea06d2c7e7f24427e01af837df9641c7dd631057dbf60807db5fe0f7da97ae47d7760397d62a7a17d3e123c7d370d857d3521fb7d2b4a777d114c687d10dc597ce331f27cd23d057ccd03947cb1d1a97ca0b6b27c788754
  | 6, 20 => 0x8a343b478a2530878a23defe8a0aa9428a09c78989bd03a7899e0870897f07d889745b70893dff18892a7a668926020a89139c8c88bf475788870dd7886387fa88384c20883135b58820074f881ebf3787ffd5a087d1552287a5fb1087848a618775856887659d588762c3e28752edfc871f978e86e3004086ba020786b8da3f86ab2acd86a7af5186a1724d86876f318663bcba85f7555c85ec493485ca4d9285b73f748597c8e4857e0638855cdd6b8556609f852a7c4784df740184cbf7a984c67b8d84c5bcaa8472cb398457dd748449c5d88404a52883ff3c1183c5a16283b534918394b081839484ba8383750b835abc04834534f082ed9a3b82e9254a
  | 6, 21 => 0x906bf42c904fc08c9020efce900b01e5900a2c4e900723ac9001bed48fb2ad108f6d2d8d8f55c2028f551e938f2adc928f21860d8ed5ab748ec562bc8e97a4ff8e89fa008e86b0d98e52a21b8e120e2d8deab63d8dce9b868dcbe0b08dbadf9e8d9cd6c78d73380f8d6fb47a8d40dfab8d2b3d198cf5ae908cc1c2728ca8917b8c6a2e838c5e08418c5613e28c53d78c8c2895978c1bd4fd8c14c4578c1199e38bf6bb2a8be914818be4cc038bd521648bbbc1f78bacf8b48b84ab8c8b6a899a8b68dee98b68b7b68b511c938b4d8a9e8b2d67068b0d15b98ae68cea8ad2158a8ad0cf538aceb8458aafbc5e8a9f60008a408c358a3f502c8a37eba78a354ddc
  | 6, 22 => 0x979011879750f7ba97348d9e97233ca896d99e3296c4404c96b781af96a91334969ffb70967f7789967ab9e69676e04496707ecc966bc4d5963d6fc2962feb0495f5831195f0f0f495ec788d95c6ffa795a07ec5958f6af2954fc74a95215002951aef4894f31bdb94eb797294dd9d5394ca695f94c489d294a75683949ee1f0942e04ef93ddecc193b60d1d9395fe6c937f38b893451e3193412b5493086b1f9304df6092e0424292dd031492c26ce392941aed927d8a18925650e1924eedca92335bbe922b7760920177c291d7e4ca91b665f191b409b191b391d491a64293916dcdb6915aca659146b2d49135630090eb91b890a9c5df90798cc49071ac90
  | 6, 23 => 0x9fb6d0a99fae21f39fa9b1759f9cd4459f5d63209f48979b9f43a5539f399f979f1c01d19f14aea99eadb3cb9e9917779e105a449e0de6089de6a8149dc57b0a9db35b619da528499d86dd349d7fc8589d69bf6e9d50b9939d3b71db9d3204329d27d37d9d0eb9269d0d29209ce7692b9ce595d49ccc3c139c888f039c51ac3e9c4036bc9c1938909c0b81f49c06557a9bdd201e9bc529e79bb01c539ba5161d9b87d2599b77b64a9af495219aef012b9ae2fb339ad8851299e3f0db99c77b5599c2fb3c99a54ddc999ddcd2999343489989772399630dda995f0717992db4d99910a1f198f2bb2898a08e689864ec5d983672419813d6c7979f7eae9799b0bb
  | 6, 24 => 0xa5ac83baa5a745dfa59601bda58c2fe5a568b28ba54723e5a541ae18a525a723a50537f4a5010919a4fac473a4ec632fa4c75cbea4b97d01a4b1836da4977c21a487ed92a459d77ca4470ef7a437aad2a42d7987a426be25a4135139a3f0b114a3eb63f2a3e855aea3b47d6ea3abdce0a3a686d7a39dc18ea37f62bba36816dea345273ba338550fa3346496a31b0680a314574ea311f9a9a2def0efa2db35a4a2d5fbdba2b25658a2878dc5a2869209a2209275a1eb784ca1dd3c84a1c4a38da19aaeeda145a79aa13deaa7a0f4ebbfa0ca6832a09c8d1ca0977373a075bc30a064ac07a0580a39a048818fa0144c8f9fe2fee09fd7adf39fc7d1c89fbd583d
  | 6, 25 => 0xac9aae15ac6dc0fdac635487ac515e29ac2116deac1ee57fac1e24faac054cbfabfe4ab6abf98d2dabb3858daba3532aab8006afab6c1705ab518f67ab4fa82cab3fdc99ab1cdda1aaf71750aae1beefaab5f4ffaa8b451baa848fd7aa652c20aa3e65a5a9fc634aa9cabb5ba9a307fea9781364a96fda97a95037b6a9495659a91e7c5ba90e732da8f9c56ba8e73a75a8db2695a8cec452a8c52d0da892be35a8640d78a8549e0aa848e060a835d8cba823e441a8076183a7e5cfe1a7db9f2ca7b173aba7ab6a4ca7996183a7897a99a76429e3a750faada74d65bfa7402bfda6b296d1a6a0d09ca66dfa2fa64b7abba6257e60a5d59cc1a5bf7563a5b3f8fd
  | 6, 26 => 0xb2fcac0fb2f1a31eb2c03c32b2c03144b2bfbbebb2b1b6e8b27df39bb2731912b248a6f9b239cb15b20bdbfeb1e05bb8b1d3dd8bb1717a88b12c062ab11db908b11c7d80b104dc88b102af55b0d04e63b0b497b9b05ee0eeb0306cc9b0165ac6b0140c19afb49328afb00d3caf8a52bfaf654f1caf55dfa6af4d044faf4b47d0af42f712af21df34aefd55acaef88c3baef711e4aed0c42aaeb8bc65ae966fb7ae962dd4ae88b300ae8418a5ae4e019eae4b5bc5ae375d08ae318471ae1be28dae1b8f93ae09cb05adef3cafaddd1872adc1195badb9769bad9adac9ad9546d3ad7ecabaad54fc4fad4d82f6ad3b5974ad24af6cad1f364ead07b287aca56b71
  | 6, 27 => 0xb9cff1b9b999d06db9902437b98a0a69b985009db9844959b982e7bfb9470538b939e271b91ddd06b912fa03b912a5cbb907033cb8dc206bb85dcfd3b855a192b843a17cb83c4765b83a1e9bb8128e84b807f33db7fea5c9b79f8e82b7965c42b75b5db7b7504305b6cca5e6b6b996e1b674bc91b65ac316b656a56fb6522288b62b6615b626eda6b60fec11b5ffa1b2b5b83f51b5b7bb70b5b6b814b5b1ca26b56b9880b55e8a67b5434eafb52dd36db5134ea0b4faf66db4c7c63eb4931f91b4418c82b440b8feb4218f70b40686c5b3f089c7b3ece837b3d2fd2bb3cc1514b3b2ece0b37fd439b37d8823b3719ddcb36d774db358aa54b33b7c0bb2fd685c
  | 6, 28 => 0xbf79591dbf67b4dfbf677cd8bf60178bbf3be04cbef7a065beecd4c9bee2be15bec0f321be921818be7e781cbe6e3ba0be4f6eb0be3b731fbe35f7eebdffd634bdfb91c2bdf8ab5dbdede5e4bde62241bde274f1bdc60a32bdbf393dbdbb0030bdb0e0cfbda274f2bd9a60f4bd98df36bd98d8acbd941c8bbd880497bd5e0dfebd42e0e6bd2a4df6bd17dc75bcde0249bcc168acbcbc36e3bcaa8a54bc4edf92bc26c126bc24632fbc15134cbbf5bbecbbdfd1d9bbd7670dbbd0492fbbcdf3e0bbb36b9bbb9986d2bb1feff9bb14cdefbae9bc66bae3ac5abadde818babb67e8ba9381bdba5db8c6ba4c0f55ba3dfd29ba37939aba05fa9ab9f6c2c1b9e94075
  | 6, 29 => 0xc53d8c08c51ca8a7c5195ebac4eb5f49c4e010bdc49ef96bc49de990c49b647ac46f53dbc4518414c4421a51c441733ec41a1855c4146661c3da31d1c3d08adcc3cd08a0c3cc50d2c3a8371ac396190ec38fec1ac38269b2c376940bc3705483c320f7ddc31f4212c31a444ac2fe3298c2ddb837c2a7d97cc29b2c4ec2990384c2894c86c238e1ddc21b61a0c2125477c1faf547c1c05db1c196efdec14f9065c10d52bcc10b46abc0f80170c0e5507cc0dab955c0d2c513c09f887ac093aeaac0734fb0c06d7b4ec05efdb5c0492408c03495ddc01c0cb1bfeb6912bfeb065ebfead961bfe19f1cbfd1519dbfccd538bfbf85dbbfaf4f20bfa500d9bf9efc0a
  | 6, 30 => 0xcc438379cc25c419cc11cd5acbfdeb76cba9b110cb8cd648cb7f9debcb56f506cb36eb97cb196045caafa204caac5fc0caa3edaaca8c13e6ca4cc978ca3be544ca2c1150c9e7324bc9d3856bc987905fc97b9dc5c93a94f4c92cf4dcc908b568c8f43a0fc8f05981c8e1bb57c8d94055c8d90cf7c8bf3909c8bc95dac8ac770cc8a5e75ac87304ecc84e35cbc849636fc80b7e56c7ea7446c7c57e76c7c2ec79c7be72fdc7b99448c791691ac78fd3c6c762af4ec756fa31c7502f59c74e600bc73ab6b5c70e3ce8c6d504dcc6d3811ac66da397c62d303cc61d720cc6174aa0c5e709e4c5e6a6bcc5e40ca4c5aecc9bc5a3ae04c577adecc55acfaac5547d22
  | 6, 31 => 0xd192e7add1920613d17462e7d1509ca3d0fd9281d0ec86b7d0d157b6d0cb164fd0b7e329d0b02532d0a61bdcd092f33bd08351f3d080c886d070b7e9d06145d8d0515167d0441763d039dc49d0338b5fd028ea4bd01787cad00292edcffd0b6dcff45cc6cfe35524cfdcf13bcfd813ffcfc0bdb8cfb36c8bcf990264cf8ec9accf8c8c18cf8a4c08cf73437fcf4cbd80cf492fafcf3b839ecf0cd2a7cef85a28cef53eedceeb454aced480a0ce6d856ace68187cce652518ce51b5a5ce49f4c9ce46f87ece240600cdfa07bfcda74a3ecd8c1d26cd5ba52bcd39c765cd32a07ccd28ab67cd14a0efccab62fecc9b3597cc8bca60cc7481eccc709d48cc5cbf43
  | 6, 32 => 0xd94700ddd9043403d8f629a6d8bda17ad87057b2d865d07ed8537c37d8536ba0d7e95d1fd7daa9c8d7c2ee4fd7a900cdd7a6bacdd798ac4ed78c2da1d7880ecfd7706210d73a195dd70574bbd6927b3bd67d5215d679973ed66be8aad658d7d4d6413f02d62ed7edd628af5ad6287913d6169a2bd5dc1de8d586210ed55f4066d552cbaad5504847d52d49c6d4e8ad65d4d95903d463e80bd442a16bd41b93ffd40006c2d3e9b7d1d3e2f7bed3d71f83d3ae3228d38d051ed3827381d37ae575d37a8644d36ab3fad36a3abfd3680bb3d3499c1cd344ab32d2ef5d91d2e23556d2d94231d2ad1fe8d288d4f6d25f19f0d257008bd21458ffd20ac5e0d1cd2065
  | 6, 33 => 0xe061b3a0e0617e34e020d30adf321008df16e2f0df0dcb2cdeb5c0acde9ee2e2de9dbac0de9ad4b5de971f2bde859aedde73cc3dde5f5082de5a4849de348b6fde26f9f0de1cd909ddfd62dfddba4142ddb0b581dda39986dda32940dd90ba0add60eb97dd5423e4dd3ca984dd38391bdd13e088dd091a9bdd03dd53dcf54dd5dccb243fdcb207f4dc9f80bcdc8d77f3dbdb78dedbc05c35dbad2504db9358cedb7f85fddb763adbdb6d0fcedb657eb1db51547ddb414ac4db303c9fda9f7e28da8bdfaeda6bc41eda65d28eda548d51da4f77a6da4eaa8eda36196eda270f2eda09dab5da05b094d9d45671d9b2ee06d979ea61d975ad84d95dbd84d9559055
  | 6, 34 => 0xe6bd360de689c3dae66c4399e6676291e6609ec5e6321f6de610f9a2e608eb82e5de6ae6e5d8611de5afcdfce5939bd7e54bdee2e52d8076e5148e63e5055f98e4de95fbe4caa907e4c48b40e4bfd567e4ae2a13e4784961e46f84e7e432f9a3e42fdaa7e42db610e418a723e412e5d9e40ae089e3f90e85e3dbdd98e3db94ebe3be9f8ae3acf8bce35cd0e7e34654cee33315e1e32707bae323f937e2d9c27ee2d9b064e2cf7141e2850462e2744ee9e25dc2ede25ccc7ce2354b11e22ade9be2206845e1f89aaee1e8a0f2e1e6f625e1dd8e9ee190cff6e155d007e0fba812e0eb83bbe0de1dbfe0dc44c2e0d2b457e0cc0659e0c3450be0a36057e06e05bb
  | 6, 35 => 0xed421d77ed3fa77eed372ddfed2207d1ed06dab9ed065f82ecf4f036ecbd7b82ec945826ec8120f5ec677a34ec19ac9cebf3463eeba23452eb8fab93eb8a9380eb7fc965eb7eb719eb55926eeb0dfe87eaf55d81ead43313eacccedfeab37449ea9aeb45ea80ef70ea7406aeea4eb842ea3f0788ea211487e9b813dbe9913a99e98d76cde97bd03ce95c2b17e953c2efe9475e4de94453a3e926e1aae919ed6ee8b018cee8821c4be88219e2e87940fce8693026e85f04a5e8457dafe81543c6e80aa401e7fa08bae7ea8010e7e5fc7be7cb9172e7cb4b19e7b2acc4e7b15b88e7b08ef1e79795afe7827e65e75f56bee74d932fe72f9114e6d2427de6cf9664
  | 6, 36 => 0xf4f98a48f4f3537df4dfd459f4c6adedf4ab0cc4f48d3bcdf47d9263f461457cf43885fff42f9bebf42ca7bff40a6cf1f3ffd0e7f3f81f52f3b52432f3adac55f3ad101bf37132a9f365579cf34f8eabf34e46b2f33d4c7ff2e99ebdf2e25de3f2baf216f28fd564f258d7b4f23ab475f20b0134f2015edef1ec306ef1e63184f1dc9d60f1c92560f1c58627f1766fedf13bc6f2f1312766f11a11e5f105962af0d31fe6f0b9db06f0b03193f09bb9d0f068063af02704c5f00e3ce1eff74a55efaa22fbef706c1bef644481ef1b184aeee4f94eeedbc9ebeecbaa92ee9fcee0ee89e944ee5a5dc3ee03d179ede7dc79edd7d944edd570abedb78c46ed698cee
  | 6, 37 => 0xfa40e678fa2bc86ffa0907e4f9d66c4ff9d04ed0f99d597df98414bff975dc0cf95958b3f93e1e1ff923c680f906e46df905b447f8c3769ef8b75146f88ba4f3f885d502f87fd4adf870e739f86aae08f83635d8f82262e4f820df10f818cc2df7fd9f15f7f05caef7e6a937f7e613a2f7d8e8e5f7cc09e0f7b731daf76a039df7665bf7f763be71f76187c0f753d51ff74e9635f74823d5f734eca4f72fb610f71d06d6f7171a79f710e09ff6f995def6d9ee4ff6d4dcd0f6cd3a67f69f542df69e121ef67d0bd4f648d8d6f6482267f6350562f62304d1f60dc387f6062c82f5d95b89f5bfbdc4f5bb8eaef5a92930f5938e4ef5744e06f503d698f5036a60
  | 6, 38 => 0xffcad281ff5de535ff0488a2fefcbf02feec20b6fee28c4dfed4d303fed0b0defeb51ee1fe84a9ecfe6d716efe367f52fe24fcc1fda1a749fd811e5cfd73f736fd6ebdc5fd69a1e7fd59b9f1fd3ca476fce54d30fcd9e891fca63195fc8fb34dfc71f1e2fc6c44a5fc6489cbfc626101fc495cb3fc4733e9fc31af07fc2a3ab4fc1da917fbcfd930fb93918bfb8a11d5fb5910acfb37e22dfb1f86a4fb0f75cefaf16a28fae0e8cefaaa32e7faa79ad1fa8d29d3fa8c0fccfa4df55efa483469
  | 7, 0 => 0x2ffa94c52fda8cfa2f3d66202ece6e812db05b7e2b3f99ab2a8e38012a888a842a54c5e129af788e29116a51282fd1562823b51a26cd203e2616333a2571ad0f243e54b4242e517f22bc7a4a21c360112194e8c9208b28801dc192ce1db20a241c8c6d131c1307991bd883b619756bba18e4d82f17e3da93175bcd9e15f49f2e158fceae15118c4414de6d0412a80b8812550207117223591157e94c11517b4b11471011112d08c50ffda3820fdb77810f1d1a690f1082c50dff79080bde243f09c790d609bd6021097b2278094cab3008df91c306fa6a96069e79f60639a9760628cfec060909e405eddccc058847cc057ad9f9049d523e03eda5ec0345a239
  | 7, 1 => 0x58bf552d58a11c4f583c4bcf578aea2556115ce055d9e04755ae3e4a54ce01505494817d53e31fd350cb2578502e92734f66dc0f4b82ce114ae581bd4a08bc2349ad0c0e49692ff548f8b064489a59ed47e3055c47971c9c460f770545dc8d8145512d7b443e8d7142be05b742b403ca428384d8413b5f0540f974af40c3c81340a89afb407063f94058deb63ff40e363f84ea353f42ac8c3f144ed93eeadb903d3837b33d1f024d3c6da0a33c08d0233b576e793b28c1d238551ee1380f406737bdd503369b9063365ed8e43645a90035fb084333ec86d532dabc3132cc106d32acd744321432e1315275c3312d15c830dc03ee30d6ffe23059e93d30521c54
  | 7, 2 => 0x7fec20777f841ff87df55b907d062af27cf4cfdc7c8fff5c7c7d61477c3a39737c20db5b7c1933297bde9db27bbf2c267b86ccb67b34c34d7b00d6f178fd1a2078c299417857196b77af344e7620d9db759fbe6d74b7e80b748120a37436c2fc74126c6673d43186737400997353b39b7234d19e71f6c46271d89de471c84d1a71bd70cc7199248070aa25dc704f9b9e6fb56d036eb024076d6cc8776d13ab906ce534486bf371d96b6a5fa76b4aab856b2fc32c6b0cda836a9a7a2868f4ceb268cf3d3667d2fe1a67219c7066e558d164cbc27c6451e801638866ec637a6c0262674b945f507eba5ad8f3495a6d65e85a60222459dec8c05929e4ca5916ad99
  | 7, 3 => 0xa413b06aa3f167cea3abdce0a3a686d7a38c974ea30461a0a2db35a4a16a22aba0b0688b9dfb7ec59db35b619d85706a9d84e4199d0893a99c7b86cd9c21b0549befbffb9b6bd24e9b0231099a099c7099c77b5598f2bb2898cdbe3e9774e46f963188df9587ce5994d83cf593eaa56c93e75aab934b6f31915af28d90253ae58f977ff88f6d2d8d8f55c2028ebfa1028eb098a68e7b60388d6fb47a8bf6bb2a8bf27ac28bed52b38b0d15b98a37eba78a2872cb8945e209881ebf3787fdaa9c870a39e186db63a7855cdd6b853d32d1837dbab68355181c832394b5826826e8820e193782035668819395d9816ad54981607a198151f4be80538a1c7ffebd7f
  | 7, 4 => 0xd34df61bd344bad9d2e049c2d2ad1fe8d134b39dcfc0bdb8cf924670cf423319cef53eedcea5639bcd6708c2cc709d48cc6d2730cc3fac67cc33711ecc0856b0cb56f506cb17515ecaa52767c9c5acbcc660f9f5c6174aa0c5bbd83fc48a553dc2ce5cd8c1e0c77ec1d923f7c13068fdc095c867bd5bebfebd1a7810bcb27791bcaa8a54bc6664cebbd776b4b9c6c625b8b5244fb817ab25b784616ab751b9acb6cca5e6b6522288b623ab40b4d26842b4b73b2ab469ededb37837a0b2fcac0fb2ce1606ad1d1118ac6dc0fdac3f49b5abc90794ab087c5aaa738359aa585641a8d480a0a892be35a86fb020a848e060a7be4e76a79e3fb0a56115f2a4ddf391
  | 7, 5 => 0xf7ce6880f7ccf55ef763b84bf6d4dcd0f697b794f5b2ae6df5a92930f34f8eabf1ebed43ee8098a7edb8d4bbed387f54ed329c60ed2fdec6ed04d362eccb0e46ec8120f5ec4c3155ec224d2aec19ac9ceb9f369feb7fc965eaf55d81e9f8bff7e9475e4de8d5bbe9e875cbbfe874b84be8457dafe78a70b2e6bc1dcde5926511e57737f9e36264dde34b7d3be2e6acbbe2354b11e1e8a0f2e1ccd6d3e14790c3df2a736fdf1b7ab2df16e2f0dee86ba8deaec489de5a4849ddfd62dfdd60eb97dd291c64dc9e6a1edc8f392ddbed0874dad67346da216190d8de0600d8310eedd62112c1d4fed372d4bc95c9d4ab1eebd491179fd42c471fd3887c6dd37ae575
  | 7, 6 => 0xffba396cff78601fff45136cfdcc5a23fcffa936fc9b85adfc1c99c2fbf2f866fb6b3818
  | 8, 0 => 0xec19ac9ce2354b11d37ae575a7be4e76a2db35a4578aea253f42ac8c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x209804088510081c0403103a1402207091004088501881c1407103a10022040801c40ec903881d0860902000000076400c4080603881c00640823200e2040301440e0203881ca2051022140e207640144080a0388100000000800000000000000c0000000c0000002000411060010a20041200810000000100000005
  | 1 => 0x1014408500088100403102320842040301c4090430481d0805102244c42070001420291038810220510234485207629004080202881c2442903a40022046298840e8001881100071020000a104609804089110081c00070822000a2048010a40ec130081c0c051022404120400180208812008108205102244c0207
  | 2 => 0x6001440e4002881d8007103b10852072001c40ec82008108220103b0006207289804080000841e00429022400620700100208c93208100020080904c82040018020e020388100003080840062074210040884038811a001102214c42070001c20f003248102420902324022072081c40851200811900110210402204
  | 3 => 0x8220e00104410a00110380006107809084080a0088120801102404852076880440ec00388118005102404c42076801440806008811000110200085107680824080010041d9203103b00022072000440ed021481d22011038440e207000042028530081d2007102240062042880440ed110481180031023440a204
  | 4 => 0x6201440e810388100062883b100e207001922080002041192071022040a2046281440ec401881d8a071038400a204648144080032441c004088231406207209024080020441c0060882000051040001420e000084100062882000841040000c2081101881d0a0710200085104209924080031041ca201102000c1107
  | 5 => 0x60814408c101881c8205103904c12042081c40ec5038811a201102104062076281440891008811a003103b14412044080440e5103881d22209020008110140804408c400881d0a40903a44062076080c408c90088119242903b14022072881c408100388110207103b44062074298a40e850088112207103a0406207
  | 6 => 0x85028811a001103b00022042801c40e8510481022071021000620760804408c100881d0203102000091046480c4088530481c8201103b14022046081c4088510481d8205103b040e207
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x400010106010100080306000303000108070603040103040501040302010100
  | 4, 1 => 0x901010603030001040101
  | 5, 0 => 0x30001120e040107081101011001080506010f000600010e030e010d060c0b0a
  | 5, 1 => 0x7001801030701140100010f0101000107050817011614150508140701130101
  | 5, 2 => 0x1242322082108012020051a1f031e0d011d0a01121c051b011a060503060819
  | 5, 3 => 0x11e2901011a24012807010508060627080101072601052601250801070e0804
  | 5, 4 => 0x708270c010101052f2e082d2c080e042801061908010600082b0c070727072a
  | 5, 5 => 0x326270101283501030334333206010119010831080908010507010830011c00
  | 5, 6 => 0x407010101013a01393801050a08140808010c0107011400061d2c3736010100
  | 5, 7 => 0x7010e142a0627072104013107061e013e1d3d013c083b0100011e0503012600
  | 5, 8 => 0x27071c054241010032270d08270800010101350d40030301010a013f2b04273f
  | 5, 9 => 0x45082831064443080042010839211c010c0e010801011d08062707222714011d
  | 5, 10 => 0x2a07073b07010107010614024903012d480709092e0847250106060701034601
  | 5, 11 => 0x72d01010807013f4b4a0043010607080808032538010e3f14420101140127
  | 5, 12 => 0x1080001010801001c1c080008011c4c21090708041426010106080007270132
  | 5, 13 => 0x751080706040750220104074708004f1e011c0706070106070e4e014d380e07
  | 5, 14 => 0x90131010d0701010a01030102080101003825350d0107081a07040701080808
  | 5, 15 => 0x70701060155030506012601012f08080c012054000553070121060101520137
  | 5, 16 => 0x425010b083801145356073f00011b31065701563b2701082a080c060121201c
  | 5, 17 => 0x1e0803430102010159355808040101013b01282514035302010143033d430803
  | 5, 18 => 0x107010801010042045b14012f102601142601060159255a0507053006402707
  | 5, 19 => 0x60a2400370114021435041840035e09435d085c27000100354d070101000127
  | 5, 20 => 0x1010a0a010a000300040159600845010607065f0807060100352c05281d0801
  | 5, 21 => 0x8271f522b6101010108080503011b2601025654602702480852081f4504012e
  | 5, 22 => 0x643043013f08140a6327040607140208140121082d01012e080e622700010100
  | 5, 23 => 0x7060330002001011c65080131210108082e01140808090832082c01140a08
  | 5, 24 => 0x11e0707010701381407670804010101660106222701051c0108065901140608
  | 5, 25 => 0x752243e57013d011d0701276900400806035700080701010106060807064e68
  | 5, 26 => 0x801070559012601210108010642080906540014011e0a4201010a0808010014
  | 5, 27 => 0x7010157460d08021e0807146b08001c410101281e0152010808060809086a00
  | 5, 28 => 0x241e014608340801010803306c0001030839070121520801060e08002d060102
  | 5, 29 => 0x4b01420801014c081d016e01570a016d0008433204060101011e670101084b
  | 5, 30 => 0x725037301720f01434321082707085201080606000700035671703f6f142109
  | 5, 31 => 0x1e1f01740707130e0401082101271f1e1620010660012f070158064e2f010101
  | 5, 32 => 0x14d041201000507080301225b012a321f05010a422704002a010101034e0103
  | 5, 33 => 0x4e0d010327080107140001012c20040805145e0114010801111f5d011c070808
  | 5, 34 => 0x7072b001b1a0352471f0101030c010709250508270701540907015f65003527
  | 5, 35 => 0x39014514043130012e2f0101011906590a060108340808004e5408244b010a14
  | 5, 36 => 0x1073a14084e0f0753011a08082a0506200a083f0307010730041c3117590512
  | 5, 37 => 0x1e1209057506011d08561a08011a6600010001051f0100003f14080800030114
  | 5, 38 => 0x1010119083108451e0840080c400601080705051403082801280701065100
  | 5, 39 => 0x200c422201000c00080c442808351e20002854053101012b2d03080738071201
  | 5, 40 => 0x30802010148020702012142002d062204303a07031f760845060702050c0100
  | 5, 41 => 0x701020a0400080039080106120101072d03010164561d3807191d01421a0132
  | 5, 42 => 0x67210e010e080e070c0109012e6c481e48050501084a0139316b08060122014f
  | 5, 43 => 0x275c32500132004e3f29140101001c140101050003041e52012139081400063f
  | 5, 44 => 0x140170040311520c0614141c1b3f78013e3d770119080801091d050801010508
  | 5, 45 => 0x52000e12067a0007214b010542520c2708082748007925080904010001030801
  | 5, 46 => 0x3200070f060401012a2948281c242b03000100082101010614550801572a0601
  | 5, 47 => 0x2436d041c1412141c1c010106070608017b122c3b01050701080108011c0030
  | 5, 48 => 0x91c284e011c
  | 6, 0 => 0x12677e000701017f5301430505147e7d0005087c095301010508563f06000706
  | 6, 1 => 0x7051483560756071207145607081e561406298270050814003f472908818001
  | 6, 2 => 0x88144f070527076e4e87018607088514567e0f56530147070859560584010107
  | 6, 3 => 0x117009017c14117e8d118c8b8b878b14708a001e08142c477e018908802c471a
  | 6, 4 => 0x2707008e0508075601086605013e147c3d38014e4705057c2384283b7c147c47
  | 6, 5 => 0x814067c050919918a070a0590311101356e06694701078f8d5629087c568b7e
  | 6, 6 => 0x720939208140708002f010529010c07190d1b090800080829111408018a0901
  | 6, 7 => 0x940501536e088a21074709010801472c2c7c092d0154010147478a0092475706
  | 6, 8 => 0x3e073d89010900016e1a578b95670729050507122c2407560314230188537e47
  | 6, 9 => 0x29870801885607840808077c7008078b1456016b5608531f8b8b4796002c532c
  | 6, 10 => 0x8a6e0600070500000805992c6c3f017c705670982c9700060806080f2108077c
  | 6, 11 => 0x14297c080705087f56237c9a7e92564f6d54017043077e00317e080129077c08
  | 6, 12 => 0x501477c0008144029017c8a14056e017e019c092907148a929b8e010c7f0101
  | 6, 13 => 0x56700106017053477e079e069d006e2c2507194311484707918a471304010c01
  | 6, 14 => 0xa08a0105531d290805290f0814088b113014012f0547080805031e4007019f74
  | 6, 15 => 0x7140111702c7c708b1f0505592c70a10170040147701453874f8b0814200116
  | 6, 16 => 0x5011407078201011a0a472c00071445052ca27056477007569d147008802901
  | 6, 17 => 0x8068b097e080707702c01020106090501567001051fa453140882295392a342
  | 6, 18 => 0x14080114050529010514057e01a5147c3f2b080e27921470002c190805560891
  | 6, 19 => 0x1310c074f07292b03563208083f7e14067e01004807050701012c0e01319106
  | 6, 20 => 0x5670074f09700005380701147f148a487f07566e6a9b1c010706080188060607
  | 6, 21 => 0x6010753560856705605564e05077112560500015653089d2908a6475680079d
  | 6, 22 => 0x723200fa92c234e87a8288a07599b474f1d082c700747017c0006a7147e0656
  | 6, 23 => 0x6088d0807070105051170230005067e2c0517147c7c015914015601087c0601
  | 6, 24 => 0x10808430101ac8a08780038011407082cab2c7e070101aa050805080170142c
  | 6, 25 => 0x8ad4f291c7c0300064f052d08011a070e8a010127010808017e0711006e4005
  | 6, 26 => 0x572f0608290106562c09489d050101087c8e4f11534707061400ae8a146e1419
  | 6, 27 => 0x8b29062908270508010547200806077e45af0123471e070814000532404c0156
  | 6, 28 => 0x68727422c7c5608290852449d8a0101028205888d0108005608705356110706
  | 6, 29 => 0x88a40002c927e08b07e567e117c8a0847012c1a7c8d920c1456086e7c097c2a
  | 6, 30 => 0x147e007e56530802083f0442070007b106064f08010a05080856290756148e7e
  | 6, 31 => 0x317c9108080114140760057008080105010507b29b087e8b4f01122f072c228a
  | 6, 32 => 0x140c2c4711080808060547564707290fb37c8205016e4f08078207320847054f
  | 6, 33 => 0x501c4e9d117c9d538a0101825605072605081408016e147e532914010808016e
  | 6, 34 => 0x2a2c3b84111208112201701e2c0108618e050108004d218b7cb4140701530701
  | 6, 35 => 0x7eb5010808071405568b8a297e1f7e05011d63062c42058a07011e3f07084700
  | 6, 36 => 0x47008201011407922a258a0714b623017008147001012c070f8a057c274f062c
  | 6, 37 => 0x53051429571401142500072b0552140847918a84079289372c70050100701107
  | 6, 38 => 0x357c29060600080b010101820809532c081a080801140e07004f0514292c084e
  | 6, 39 => 0x479b07010806328a3b01061401085308080189012948010119144752080188b7
  | 6, 40 => 0x540800293b009a08070814052c26140120878b0106008a702204078005875670
  | 6, 41 => 0x871108820191100106080107121405010101707e0106019b2729b98a018ab806
  | 6, 42 => 0x537e4f56380800561453057c019214061c08074f14700714009b080aba1a4701
  | 6, 43 => 0x91d08072905534f05050101054d6e0701010807082914016e29142c00058a01
  | 6, 44 => 0x7f0756060905080108050607bc8d29010108700700077001bb31080001060053
  | 6, 45 => 0x8068e2207017e1c011f08536e019d53bd8005002956569d140c478a70080101
  | 6, 46 => 0x14092c22802c7c014606870711070705891425be3705704e082c011401018a08
  | 6, 47 => 0x8060801087c53262905202b56070606560006425608052c1d2089011d7c8456
  | 6, 48 => 0x70105277e05010501051a9d000653014f1401017c000100067e7e2708872a06
  | 6, 49 => 0x5753010808567c1401015403384f217c0856c00111532c0701070570290100bf
  | 6, 50 => 0x142b018a01c14d8a01827c8a149b290e05470e316e8e140714000036674f124f
  | 6, 51 => 0x58a3280320506565680082f8a079b14070800c2482c050506470531088d0805
  | 6, 52 => 0x7c00010007146e9d2c078b00080101c36523263e84063d010100010c09016e06
  | 6, 53 => 0x4771093e00013d010507002c1f292c072c8a07014f8d8a110070010843350147
  | 6, 54 => 0x82570074101004f0870141d011992010706290006088b14018a080943078a09
  | 6, 55 => 0x105148d008753148e01537c14211114115601000847232c0807533f70c41456
  | 6, 56 => 0x820553292e080501828a8a01290129070805057023540707015201147c6e4701
  | 6, 57 => 0x7470800777e059a08068b2c06051101144d1401801121c6140853062708c501
  | 6, 58 => 0x57c14075308011c1c0645083b420601870805071f090814010e072347550700
  | 6, 59 => 0x230108470107072c8d012f0a5701051429085206430701708205294809750807
  | 6, 60 => 0x1432b7f0805015914018705c87c140507087e01012c297c087ec7080801147e
  | 6, 61 => 0x7e8214051414001400018700070806142a0c0106146201080107477e27707f37
  | 6, 62 => 0x70147c0101061109292c066807009111096e4f01387608060708010701877005
  | 6, 63 => 0x7708b4714080812012c08148e0607ca05084f086e080814c927097c8a074f00
  | 6, 64 => 0xf093a01010a00088a07147c230654140570140200011d07057c010111074706
  | 6, 65 => 0xa07017f147f268400018a2c9b53070807112c8b220900561430012c56911414
  | 6, 66 => 0x917e470e2314210640081e5614490806470153060887cb47305680012529011c
  | 6, 67 => 0x590105085608030553140507017005088905050152060e064705531408477e01
  | 6, 68 => 0x14060753013745050173012a8929053209078b7e088b341401082900002a7c6e
  | 6, 69 => 0x14146e1470085608020153008a0807019b0482141408002c013b076e56071406
  | 6, 70 => 0x67c3e0005cc8a3d08274f0105238b01538a8a079b2909072959050607060105
  | 6, 71 => 0x23703e012f013d70582c0614000587cd057001037c5601012c01007f1a4f7e07
  | 6, 72 => 0x8a0170054f01085601057f2614230814406f014507000747ce2c56012c2c1e06
  | 6, 73 => 0x8a2c0767114006cf06470542705b017c05231414082705702c07242606370114
  | 6, 74 => 0x82232c2e455d0a8d921c08911470140105702c0808070606017e074770060714
  | 6, 75 => 0x47d1022c220807d02901015656568b29475e017c217014068e38077f87140748
  | 6, 76 => 0x290801081d708007532c08015654456e705f7e807000084e530801076e2c8706
  | 6, 77 => 0x1d2017002147c027c23070156870109
  | 7, 0 => 0x1405148d470101147e14057c700605140556569d23068905140182059291807c
  | 7, 1 => 0x47060514010909087e2c057e7c14297e060587569d070505805314144f8e4714
  | 7, 2 => 0x8e8d1414141491148a141414142c8a018480092c8d14844f1414054f07057f82
  | 7, 3 => 0x47141414141405700909057f9b7e089d05297f82005387298005055370922906
  | 7, 4 => 0x7f4708018014708a9b051414008e05560105057c7e0805149105140501001405
  | 7, 5 => 0x57c1482141423051414140714140605702c8a8b2c290714008a2c6e848a019b
  | 7, 6 => 0x1405058b051414146e05704705017e8005050514088e47145314569223142914
  | 7, 7 => 0x7c89702905080501081456149d8b077f00478a92052c11147084141101141405
  | 7, 8 => 0x500230514478b0553569d086e7f05472c4f8a9b07050856898a057c05075314
  | 7, 9 => 0x8d11017c098a9b1429050570140714141414058e087c4f82920114147005057c
  | 7, 10 => 0x7c878905058b1405236e569d05050547820911090814708d2c56567e14140514
  | 7, 11 => 0x9006e70116e4714054f7e89921456142c91051429057c05057e000587142901
  | 7, 12 => 0x91068e140706098409
  | 8, 0 => 0x140514050514141405
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 3 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 5 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 7 => checkCutEntry dom_45 roots_45 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4 : ∀ i, 0 ≤ i → i < 112 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1055 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 1040 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1055 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512)))))) (range_split (range_split (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 z5_576)) (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640))) (range_split (range_split (range_split z5_656 z5_672) (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)))) (range_split (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832)) (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896))) (range_split (range_split (range_split z5_912 z5_928) (range_split z5_944 z5_960)) (range_split (range_split z5_976 z5_992) (range_split z5_1008 (range_split z5_1024 z5_1040)))))))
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
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1646 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1632 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1646 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)))))) (range_split (range_split (range_split (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008)))) (range_split (range_split (range_split z6_1024 (range_split z6_1040 z6_1056)) (range_split z6_1072 (range_split z6_1088 z6_1104))) (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 z6_1216))))) (range_split (range_split (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312))) (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424)))) (range_split (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split z6_1488 (range_split z6_1504 z6_1520))) (range_split (range_split z6_1536 (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632)))))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 411 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 411 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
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
    [(0xffff0000ffff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (5642814963336539872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129542__k11_aux

theorem PEqualNP.Outside.V_meta_129542__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642814963336539872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642814963336539872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129542__k11_aux.upper, PEqualNP.Outside.V_meta_129542__k11_aux.lower⟩
