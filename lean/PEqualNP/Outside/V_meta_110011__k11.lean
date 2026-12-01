import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110011__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffa0f000ffa0f0000000000000000000ffa0f000ffa0f0000000000000000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0cccc000000000000ffffffffc0c0c0c0cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff000000ffcc000000000000ffffffffff000000ffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00f000ff00000000000000ffffffffff00f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffe0f0c0ffe0f0c00000000000000000ffe0f0c0ffe0f0c00000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e0c0c0cccc000000000000ffffffffe0e0c0c0cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa0f000ff00000000000000ffffffffffa0f000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0f0c0ffcc000000000000ffffffffffc0f0c0ffcc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0f0c0ffcc000000000000ffffffffffe0f0c0ffcc000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (21, 85), (24, 88), (25, 89), (28, 92), (29, 93), (68, 76), (69, 77), (69, 85), (72, 76), (72, 88), (73, 77), (73, 89), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92)]
def r1sG : List Nat := [12, 13, 21, 24, 25, 28, 29, 68, 69, 69, 72, 72, 73, 73, 80, 81, 81, 84, 84]
def r2sG : List Nat := [76, 77, 85, 88, 89, 92, 93, 76, 77, 85, 76, 88, 77, 89, 88, 85, 89, 85, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [80562066118732, 89375137680472]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07c078f780f9cd9ab7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7cafbf7a5f9dd9ab7ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (18, 50), (22, 54), (22, 86), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (48, 50), (48, 112), (52, 54), (52, 116), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 18, 22, 22, 32, 34, 34, 36, 38, 38, 48, 48, 52, 52, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 50, 54, 86, 96, 50, 98, 100, 54, 102, 50, 112, 54, 116, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [57270507823154, 90323535934048, 92454341730374]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec6338d31836fffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d2ed6b38d73976fffead9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 50), (24, 56), (24, 88), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (64, 96), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 88), (80, 112), (82, 90), (82, 114)]
def r1sG : List Nat := [18, 24, 24, 26, 26, 32, 34, 34, 40, 40, 42, 42, 48, 48, 48, 64, 66, 72, 72, 74, 74, 80, 80, 82, 82]
def r2sG : List Nat := [50, 56, 88, 58, 90, 96, 50, 98, 56, 104, 58, 106, 50, 56, 112, 96, 98, 88, 104, 90, 106, 88, 112, 90, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [81544691069536, 90272431628376, 90341589409842, 52889608794680, 81476237549656, 79337078010464]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8a981bb
  | 5, 0 => 0xefd8dc5f95745bd494313c4089219d1864925a5d30d0535024ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a080808080808080941400001414000014140000141400020202020202020202020202020202020050005000500050005000500050005a0a0a0a000000000a0a0a0a0000000141000001410000014100000141000028002800280028002800280028002805050505050505050000000000000000
  | 0, 1 => 0x500000005000000050000000500000000000000a0a0a0a000000000a0a0a0a0000000000000001414141414141414000282800002828000028280000282d040504050405040504050405040504
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x36c505615b05a36155315905368105361705365405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc66cf81c07f3219b3e1f0e1003ff0600007c3c1e3dff8000
  | 0, 1 => 0x1effc00f801fffc3f1fc19f0fdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffef7efa9d57f3239b341d0e1aafff5ea8d57d7c5e3dffcab4
  | 0, 1 => 0xaa251e55000a000d52c2b1541bf3fdf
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
  | 4, 0 => 0xf40aacc1
  | 5, 0 => 0xfdd9de2f53eefe433175902120cea5fc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000cccccccc, 68, 70)] (by decide +kernel) (by decide +kernel) low_93

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (18, 50), (19, 51), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 7, 18, 19, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [70, 71, 50, 51, 85, 54, 86, 55, 87, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 50, 112, 51, 113, 54, 116, 55, 117, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [58374062759986, 90323552777056, 58442783213106, 75965744177237, 38839778690656, 75965979058246]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcb1696b9863ed0da5be974e82e030715
  | 6, 0 => 0xfee325e5f4c54830eda32f29d3ddc970cf173baa7751cc3664980b294c026c320803c1fa
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aaff00ff00f000f00000000000000000ee000000ee000000ee000000ee0000ff00ff0000000000ff00ff00000000ff000000aa000000ff000000aa0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff00ff00ffee00ee00ee00ee00ee00ee00ee00eeff00ff00aa00aa00ff00ff00aa00aa0000ff000000ff000000ff000000ff330033003300330033003300330033ff00ff00f000f000ff00ff00f000f0e000e000e000e000e000e000e000e0ff000000ff000000ff000000ff0000
  | 0, 2 => 0xf000f000f000f000f000f000f000ff000f000f000f0000000000000000000000000ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x221210291013994822840a4188205
  | 6, 0, 0 => 0x8809e4062202704590209e0067910209d8881382066910208188209d80622047581944404e06
  | 7, 0, 0 => 0x88104e06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19b996665966b80f8000000001f800660007f000001ffffe00198007f80066380f81e1f81f31e01e0079e7bfffffe0000000
  | 0, 1 => 0x7ffffffc7ee7d99f7dff19b997ffffe6800ffe01ffe03e1fe1ff86184380f81ffffff300380607c07cfff001fe001fc
  | 0, 2 => 0x7f07e1e07e0ce03e000000003ffffe00001ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39b996665966bfffff555d7537f9006ea8a7f255957ffffeacbdd007fa8a6f3aafa9e1f81f35e0be2af9e7bffffff555d753
  | 0, 1 => 0x2aa8a2b1feefdbbf7dffbdfddfffffef800bfe015d603a1f41d5061843ffffffffffff6abaa687c07cfff401fea29fc
  | 0, 2 => 0x550561e07e0ceabea5056054daa6a80000153
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe1bfe3c066c2c4d160f6a664467828751c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 13, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 80, 80, 81, 81, 81, 84, 84, 84]
def r2sG : List Nat := [76, 77, 85, 56, 88, 57, 89, 60, 92, 61, 93, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 97, 76, 100, 77, 85, 101, 76, 88, 104, 77, 89, 105, 88, 112, 85, 89, 113, 85, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80562066118732, 76060068165729, 49603807830072, 58468553018424, 75991615037525, 89254206912609, 92548447680864, 76060067969121, 80458113890401, 58399832956984, 76060067379300]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 18
  | 6 => 62
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeda247d9de36fb95d56d8f54d18ee2b6be07c43eb987fdb9b2b8f789a663d73c83ea0b937d999eb47b31981978be709975a01cb76e17243b5a973a765319f99e32eac24700bd1eae
  | 6, 0 => 0xf684b93ef23c4207ef75c688e863d3c4e27314e4e04a872dd7ca5fdad0bfe6c2cc8fa5d9c600064cbdc46414b5cae217b3e63dffae461b19ab643628a58da79fa418ba4d9ed4e4ef9d952cbd9bbebfce959baac08c700fe185f13fbb8562927684f349fc83710225833815697df7bdbe7451403e731587a7731430b7721b09456c33cb6a6b6a8dd46b67b747637774125e11e71a5b7df2155b719aa55ae2ed60554b31523b42634e3ab3b6093a24a2f538f7cefc34ca3c1f3312b03130aaa9962e574ab92b192e34230fc9072253daa81b6ca02618c897a51818d50e0fa4fddf0a89ffb008930b1b069306bb05e6eda100cc62f90095fd5e
  | 7, 0 => 0xf36265a2f0619e8fd61221bdce189fc0cdd223a0cccb0285bcf88b7eab927ca7a916c3b2a3933c6a90b8d5e98b63455082fe925773bf584e7330ab097225d74b66f7d17c62c57de85588ceb151458ca54962669d459f7b6227f2bb8820e0c8c413fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc0003020302030203020302030203020302000cc00cc00cc00cc00cc00cc00cc00cf3220000332200003322000033220000cc00cc00cc00cc00cc00cc00cc00cc03030303030303030303030303030303000000000cccccccc00000000cccccccf3333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccf3333333332233220000000000000000cc000000cc000000cc000000cc00000303030003030300030303000303030008888888888888888888888888888888b33333333030303033333333303030300000000000000000cccccccccccccccf3333333000000003333333300000000
  | 0, 2 => 0xcccccccc88888888cccccccc8888888b33300003322000033330000332200000044cccc0044cccc0044cccc0044cccf3333333302030203333333330203020cc88cc88c080c080cc88cc88c080c08202030302020303020203030202030300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0303030303030300000000000000000
  | 0, 3 => 0xcccccccccccccccccc00cc00cc00cc033003300330033000000000000000000ccccccccc0c0c0c0cccccccc000000022222222222222223333333333333333cc88cc88cc88cc88cc88cc88cc88cc8830303030303030300000000000000008888cccc8888cccc8888cccc8888cccf3330000333300003333000000000000
  | 0, 4 => 0xcccccccc8888888800000000000000033303030333030303330303033303030cccccccccc88cc88cccccccccc88cc8b3003000330030003300300033003000cc88cc88cc88cc8800000000000000033330000222200003333000022220000cc00cc00cc00cc00cc000000cc0000000000000030303030000000003030303
  | 0, 5 => 0xcccc0000cccc0000cc000000cc0000033223322332233222222222222222222cc00cc00cc00cc00cc00cc00000000033300000333000003330000033300000004400440044004400440044004400440000000111111110000000011111111c0c0c0c0c0c0c0c0cccccccccccccccf3222222332222223322222233222222
  | 0, 6 => 0xcccccccccccc0000cccccccccccc00033303330333033303330333033303330cccccccccccccccccccccccc000000033333333330033003333333333003300ccccccccc0c0c0c000000000000000033333333333333333333000033330000cccc0000cccc000000000000000000033333300333333003333330033333300
  | 0, 7 => 0xccccccccccccccccc0c0c0c0c0c0c0c33333030333330303333303033333030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20309501542070c0520408501481d30c0520348f014810344052040c041480c63c052040c601481c308e51c3181014834c2c0528810301492070c6520718501440c20405
  | 5, 0, 1 => 0x2160c201492040c25
  | 6, 0, 0 => 0x21b0c23c0621b10308062070cb80061db0c204065c81c344062077c22de67481c32c062072c501062030993c0624a2070cb67081c308062481db0c262070cb01a62070c264062180c22c065c81c30106
  | 6, 0, 1 => 0x2070c202762079832c069481c308062079022c060081c318052032cf01062070c202361c32c101062481c32d162572070c2620788308062072d114065c81c214062880cb3c062481c32d062078422c06
  | 6, 0, 2 => 0x207b422c062076c3180622c0c22c062070c2ac062022c53c06a481c32c061c22c504062070c2a8062032d13c065c80c23c062881db0c06a492070cb620710308061c32d10406207a0308062481c22c56
  | 6, 0, 3 => 0x810308057092070c262881cb14062076c214062070cb03360c22cf04062320c22f162076c344062303422c06203bc22c062480c22cf62470c22c162070c2b8062076c30106
  | 7, 0, 0 => 0x2381c308b01c81c33422c070081c22c501b72070c22c070081c32d101805c81c308062881c308b01c81f60c22c072070c22cf01f52070c22c070081c32c041881c308b03172070c22c079c02881c32c060081db0c201b42070c22c07
  | 7, 0, 1 => 0x81df0c22c072321c308b01c020308b3c060070c22c10188c070c22c072070c22c501c92070c22c070092070c22d881c3e422c07
  | 8, 0, 0 => 0x2070c22c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0007f8007fc0003860784787ff03fff8078041c000660007fc00fc0007f87fbe003e78786787fffff800007fffffff80000000
  | 0, 1 => 0xfff807ff8031cff90000000000000000007f8e0000787807871ce3966665666e003e7fffff87000007fffffff000007ffff800
  | 0, 2 => 0x1ce397ffffe661c0007f8007fce3fff99fff803000387fffff8700038667fd7870003e607866071ffc187879878e003e00000000
  | 0, 3 => 0xfffff807f87fb00fc000000000e003e7ffff8001ce397fffffff1cff9667fd7ff1ffc1800000001cfffe67ffe67ff0007f800000
  | 0, 4 => 0x1ce3900000000e003e787867ff1cff97fffffff00000007807fb1cff9000000001c0007f80066400fc0000007f81ffc180000078
  | 0, 5 => 0xff000000007f81cff96666566600fc0007f8000e0000780007fce300699802800e31c680000199e003e7fffffff1ce39666657fe
  | 0, 6 => 0xff0007ffffffce0ffe787fe7ffffffffffff80000fc07ffffffbe003e00000000fffffff8007fcff00000000000fffc07fff87ff
  | 0, 7 => 0xffffff8786787ff03e7ff867ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff4907faa87fc6427a68784787b6035d50078047d4906eaa87fc49fca2aff87fbe427e787867876d6da00000557fffffd5557d57
  | 0, 1 => 0xb6f80557803fffffd5557d57494802aaa87f8e425a787807873ce3966665666f6b7fffffffaf000002aaa82a892925fffffaa8
  | 0, 2 => 0xbef3dfffffeeeff4907faa87fc82b6f91557803f6b7fffffffaf74b7b6effd7af2427e607066071bd8187879878e427e50506507
  | 0, 3 => 0xfffffffffffff49fca00550553f6b7fffffffaf3ce396eeed6ee7dffb6effd7ff1bd81850518503cf7fe6777e67ff4907faa87fc
  | 0, 4 => 0xbef3dd5557c46ed6fe7afae7fffffffffffffff496ca2afa87fb7dffb44555557be4107faa86ec49fca2aff87fb0948000000050
  | 0, 5 => 0xff4907faa87fc7dffb6677577749fca2aff87fbed4907aaa87fc8200491002800410c200000111e427e7afae7af7deb96eeed7fe
  | 0, 6 => 0xffdb5fffffffcedffe7affe7fffffffffffffffdbfeffffffffbf6b7fd5557d07fffffffffffffff49055000554fffda7fff87ff
  | 0, 7 => 0xffffffd7d7fd7ff6fe7ffae7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
  | 5 => 9
  | 6 => 66
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc367617f684b93eb772fd08a087101c7a62ea526e99d7ee6265453707eac548020dc463
  | 6, 0 => 0xf56a379cf21c4119e9b9e368e269e89cdc29082cdbd7da04d7432c41c3e03a50c3c59946c067124bbff9652cbff01cf3be60291abcc574f4bbf9d0d5b59ad30ab598b56bb4cbf2f7b162c0c1aaf3836ca843ace6a455e3d39ff5a598969d4bd6954d414492e15c969245cfde81dc182a81c111387d9a8d127d6910797d33b5df76eb40fe746d3b22721698876fd08d8f6fc6b7e66f59a2026e867880668cf683663b838f5889470d515a0da646e1023444bcb20b4406d36a401373de3cc3300e3c5dacc6349c0543345f24ad322b20f83178ef1d2c07dfb329605de02516073023d79c132034d4b71a3d0cf50ea60ebf0c33af110b3484ef06a8ad4204958a0f
  | 6, 1 => 0xfeaf2b45fa0dd59e
  | 7, 0 => 0xfe062aa8f476c5d5f2c48082f0d71c25d19c27b9c3e03a50bdf27411aa938d879b78a8689041d7e28bf79fb68b1f343287b8ef6b7f48a6dc68cbee9b5d899d495c54911350560ced3979f2f7328aca9e3012a4f72b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4010100108200000000040000000800000010008020200000006884090000000001
  | 6, 0 => 0x2000000000003080000000020000c2000000000400050800000e1000000000400304400000000080000000000142000004840000408800000e1000001c2000021040000000008000000200000002000000080000001000000010000c200000000000009080000c11000000420000000000000508000000002
  | 6, 1 => 0x20000000000080800000210000024200000000000000001000000000000000000304400000000000010100000000020002840000030800000000100000000000384000008080000c110000000000000084000000000800c110000000000000000080009080000101000000000400000004000000100000001
  | 6, 2 => 0x708000006100
  | 7, 0 => 0x10000000000000000000000040000000000000010000000000000000000000100000000000000000000000800000010000000000000000000000000000000000000020000000200000000000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 78), (18, 50), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 56), (48, 112), (52, 54), (52, 60), (52, 116), (64, 96), (66, 70), (66, 98), (68, 70), (68, 76), (68, 100), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 12, 14, 18, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 52, 52, 52, 64, 66, 66, 68, 68, 68, 72, 72, 72, 74, 74, 74, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 76, 78, 50, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 50, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 50, 56, 112, 54, 60, 116, 96, 70, 98, 70, 76, 100, 76, 88, 104, 78, 90, 106, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [57304868614194, 81493485826648, 92678185829964, 81587707851360, 90358769279026, 92488701468742, 90323670546528, 81544755955296]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 32
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xea3b8a3a0387ebbb
  | 6, 0 => 0xf77c9c79ede55015eb478e99e2e574d5e28b4b38d68004aed53f521ec349234bbf1ea4f5b6213bcdabe7c392a9922db2a5fb77a3a29f36c09482782b93a27af190c14e07653b719e5de930955204903b4683e52e3fbeb21a3a9f44d42f22857524ddc689233de51b20b6c2f516aba0df1361871f0bd32a63052925b20114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad8994c4b9451aafb03a389f0900429eb586be9ea5623e91edaff88afe4f4e77c76deb63fab46e635d6ed1606222844900c2cb407e183834e3af23
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aa000000aaaa0000aa00000155115511551155115511551155115512828282828282828282828282828282855555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000155115511410141015511551141014102a802a802a802a802a802a802a802a8055555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa00000000000000015555555555555556aaaa828282828282aaaa8282828282855550000555500005555000000000000000000000a0a0a0a000000000a0a0a0b55555555555555555555555400000002222222222222222222222222222222255555555000000000000000000000000
  | 0, 2 => 0xaaaaaaaa00000000aaaaaaaa00440044004400440044004400440046aaaaaaaa82828282aaaaaaaa828282800550055005500550055005500550055aaaaaaaa00000000aaaa00000000000000015554000155540001555400015556aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000
  | 0, 3 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa0155555555540154015555555554015402aaaaaaaaaaa80002aaaaaaaaaaa800055550000000000005555000000000000aaaaaaaaa0a0a0a0000000000000000155100001551000015510000155100002aaaaaaaaaaa80002aaa80002aaa800055555555505050505050505050505050
  | 0, 4 => 0x155555555555555555401540154015402aaaaa802aaaaa802aaaaa802aaaaa8055555555444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10718501440c20405
  | 6, 0, 0 => 0x103058240610604548060c52545c060452525c065440c95006103045580654404948063840c525460d30452406384045252611104525063ce103049610d0c1240610c04524061030492c062830452486
  | 6, 0, 1 => 0x10304580060c60455c061037c524067840c614063c40c124065440c6040610525448065430495c063840c6045675c0452406383045257610304901b61070452406106681140639510304961190452406
  | 7, 0, 0 => 0x7440c114901c40c11495c073840c114901c40c1149008710388114901c40c114901077840c114901c40dc04524070040c604501800c11495c061110c114901c4843045240701510304901803840c1149610304525201ca1030452407
  | 7, 0, 1 => 0x40c525401801011494806
  | 8, 0, 0 => 0x1030452406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000ff0073f180ffdbfffe0038e3c38f0dc00003ffffc000ff000fc000ffe0000000ffdbc3700fc003fc0ff1bffffc00000000
  | 0, 1 => 0xe0038ffffffffc00003ffffffffe0038ffc38f0dffc003f00000001ffc7000000f23fffffffffc0001ce0603336ccf40000000000000
  | 0, 2 => 0xfffff00000ffff8c0e7f0024000e0038ffffff0dffc0fff00fc03900000fc000000003ffc0fffc007ffffffc000ffe3fc00000000000
  | 0, 3 => 0xfc003fc0ff1803f03ffffffc6ff000fffffffe000003f0000000e00380000000007000000003ff8ff000fc000ffe3800e38f0e3c37
  | 0, 4 => 0x3ffffc0ff03fc6fffc0fffc0fff8738180ccdb33d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb480fd552ff61f7f79bffdbfffe427ae3c38f0de4a497ffffd558ff480fd552ffe1d2d79bffdbd7f49fd04bfc0ff1bffffe4aab6aa7
  | 0, 1 => 0xe427aefd7af5fc00001b5549558f627affd7af5fffd203f554bff809480000000a03fffffffffffff3ce0e27336ccf64a4964aab4000
  | 0, 2 => 0x6d6da00000aa9e0808640024000f6b7fffffff5fed80bed00fc03992925fffff556002dfc0aab4007fffffffffffffffd20240002aa0
  | 0, 3 => 0xdbff5dbfedff1b6ffd7ffffffdeffda5fffffffe248003f5549558f6b7f92aada09df5201b554bff8ffda5fffffffe3dadffcfaf7c37
  | 0, 4 => 0x3fffff6ffb7fe7fffd0fffd2fffafbcbedeeff33d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 5 => 1
  | 6 => 35
  | 7 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x42a96e17
  | 6, 0 => 0xfdfd1678f14685faf0d81135eb1b77ace399ed5fdc71c598bde94532b9965a73b87564baaffe837baf7eb4a8ae5a0ed7adb1ba19aab263cfa419e3218d5c9d227bebb8af78a8109f753dfea7721a0e6b712011f86806fd8b47d0e34d3ffaa2fb3f58c65f365b9890321fc6b12e62305c2ded25b22cc3c198220885581ef64d291c041e2e14e06d240794ed70
  | 7, 0 => 0xffa47019d37497c9ce630649ce5d6c26c9dcc0d1be7047f6a95904f9a6db65159629d1cc8ed503768a8e20287d931250743552236b3ea21160b05f565f44859747cb630845cf79b544996c483b20f4e12faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x25041200
  | 6, 0 => 0x8000000000000000004110000018404004110000018400000000200000008000a10100038400000a1000000000000121000000000400c110100000008000000200000000000000200104400000e10000038404000000200104400000610000038400000a100003044040000001000000040012101
  | 6, 1 => 0x12100000000080006101
  | 7, 0 => 0x1000000000000001000000000000001000000080000002000000000000001000000000000000000000000000002000000040000001000000000000000000000040000001000000040000001000000080000000000000040000000000000040000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (12, 76), (13, 77), (14, 78), (15, 79), (18, 50), (19, 51), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 7, 12, 13, 14, 15, 18, 19, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 69, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [70, 71, 76, 77, 78, 79, 50, 51, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 96, 97, 70, 98, 71, 99, 70, 76, 100, 71, 77, 85, 101, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [58442783213106, 76189823157836, 92488718311750, 82665761419873, 76224048678485, 57304852017976, 82597309198936, 38839913953376, 58408674156594, 51811353714738, 76189822965836, 90358786122034, 82648579327584, 51811454574642, 92557069988704, 91393501978712, 91488260612146, 82665627005537, 76000239432277, 54061916571186, 57373336356658]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 68
  | 7 => 555
  | 8 => 313
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfcb59c90aff49a89a4618e2a52f6b8be
  | 6, 0 => 0xf5d78a13f490ecd5f2713393f1cfc59ef0b0f64aee882155e6dc152ddf4548b4dc57b2d2d9b989d4d9b73e02d9206c68c9de89f3c74bc342c5f577b5c11ed75ac0121797bca7cd84b0234f19ad9ee7dbad98eeb89fc2c79d9c9de5639c03c0d99987f9d790635dc98cdb9e198a24bc848914ae4d88c9cd39884c6896809a32067bad638876a9338d75e0edd66f1c74b16540eab462cbe5c7611f797e5e56091e55f236df50d5b99d5016a4144e1689ed4b7392a83fd8b61e3936352a3701c3713185c493311d5e4f2ff6ce3d2d5f8d3f2a62f90b24d2b392212762271f8dc9211e26332d1cab1bd81a444fd7176e0ed41250de420d4e57c208f31af304ff16db
  | 6, 1 => 0xfc607739fab8fb99f7576656f6bf20f4
  | 7, 0 => 0x22340cba20d9d262209fd9b1207ba2a32039438d1f4103751ede54421e483a121e2d3a7e1e01f7391df8bd821b2429571a8af6b41a689af619d472511960133a1930386b18b82046185335d21815c0da17f36915175e0d31161ca6fe15e1007b15c9631714e9bf2213cca60e13aface311b2c035115b71501100ace410f7812610d0e74110c2f505107ee1451058ad200e9ae28d0e68cf550e3a65150e262e370e150fb00c8d03de0ba052fb0ba018d70b37ca880ac3c2f00ab1d04f0a3bd57e09e815d909cbe13e089a90f1081f7bf407b3f6a506e6a5af05b0d54a05356f3f02287e6b0217f6ea01c7c30c0187ef960184448500e6e35400bd3370002d004b
  | 7, 1 => 0x3dff59f23df1af803dc122773db7b0323d8a41553d58aac73cbe34743cabcc2d3bc6ce883bbfd1513b997b553b869eb03b8014423af7f12a3a7e856d3a1647b439e7351939c4b5a9396f1cf4395d477e381509df37ffac0337636a5e36d3a3ac36c2c61035d31eca347ab70e33153461328181fc327dfa05315b24cc300cc547300855542f4f3ae72ee83a8a2ec3067e2e5488252de1a7bd2cc663a72bebff812b895bc02b7899f42adb17f52a77c53e29f8957f29e3487529af40fd28f9aa7628b5ac20289969d02839bed8282ad52b2802ed43275bfc0325fe02b425b64e9e2579799f251ff9a024fc21ca23daaaca22fa8dcb22d2918722cbbd57223b4133
  | 7, 2 => 0x556ef3b3554a7fa65452cfc05429d84b53fe502253d021ab53caa52a53c3432c53b74a9a5374d844536a91e253387eaa530a146a52ab434551ea0e2250da0ef250d6549e50c3c1f5502950cc4fe731ea4fce385c4f0b84d34e04f6154daf738d4d974eeb4d7ce0cc4d745a754d4045134ca95ac74c83a5fa4b93572b4b4d97c54afb74aa49dd75b749dc933d498c6bec48471d16483e998a47670017472c79c2466efa6444f1bd3d44c5664a445e0ad843ad75c14371731e436df6ca435f33b6434e2aa442cc11f3428bfec142870bdb4234e40241ee1c4e4183e57e4141bd0540f0403b40d2088b406732c93f9550f03f84e48c3ec585cf3e453cd83e43a00d
  | 7, 3 => 0x749a7865746eb09572fb2d8c72e1d64372b1571271e9d2a17186e6f8713c407e70bbaed6706079157041b6be703d20ac6f6568216e93a4626e5dc7c06dbcd8ca6da1d0876cf638bd6cf2899a6cae71b66c7766d76bf1dd566b7f01cc6b34f9f16b1685c86b0090816af45aa56acca3e36ab608506ab5e7476a43689a69abe8076989366f6931d89668fe19c4681dfcc567dfa9406747949566e9484066e391a5669befb865f834e66464726f642f99e06403b6576309a56b62750143622c7885608204ad5ff310fc5fb4f8915f8fe6f15f8e52905d379e955d04cb7e5c09febe5bf5f1cd5bb8ca865b2f385c5a9addfb59b96e77593190ac57b3b768566de424
  | 7, 4 => 0x937bc7e49303171f92cbdb9a926503fb92562fbc923af09791d10b019162ab098fd9e90b8f6d02cd8f5a87fa8e8f31768e51afca8dc931fe8d289ce68c0003358a344baf89e8d54489d827e98914ae4d886b0262884a06e7883da61f880cee8687ef607b87af6dbb875bae16873df4368647bd1d848f9194847892e483f8cc0c83134f6282cf0947828287ca8266625e82649a20823641d8821ac34680e6c36080c9428080aa0daa8096d1e38090e31c806297bd80564e057f570ff07f4a37447ebd748f7d2177ed7d13eaf27d0d2faf7c9094a27c09507f7be6350a7ba38387798cf91f79241d7178c5d11c786ac26e78639acb7695f68575f567b074a65cec
  | 7, 5 => 0xafcb7faaaf9c5338af750a15af24759caecd5a69aeb29174ad166f31ac9565f9ac82173dac5bd2c7ab6b9f0daa9420a4a9f54c86a9f31830a9e134e3a92d13a9a79333fca6eefa16a6b712faa5ecd2b1a56f79faa55672b6a4c2c051a3e62296a3663a25a3307e98a1c4a359a1805d3ea072a5069f7181e09f1e984e9f07a1fc9e176ecb9e0341399c2486ca9bd8e9f99b86401d9b7673659b6d139d9abc16a09a7afd2d9a552cae9a1a2efb99be672699a96ef6996999e49964da9a995eda82994f05359921bf1c9886f9ef984822e4981f8bc4974009a196ec295d96c9e3f696c84868966c1a70965608779531e0ab94a1bc98945e343893cbe0d2938157f1
  | 7, 6 => 0xccb0237dcc8bc1fbcc7f1d10cbaf31f0cb37e1d1cb176c72cad384d9ca8e456bc945605bc8c84686c8a2afbdc83d4718c7c61fb2c7bc245cc7a5f6c4c748471ec6ea729bc66150c4c579bcffc537b917c5186684c47e3942c4104d41c31792f3c2c43e82c27ba007c23759ecc1dcdf04c17e92afc0c99b53bfc350b4bd58cf16bd3de92cbcb84041bcb49530bc59c526bc21c0afbbc3745abb7fb36cbb5d50f6ba0d184dba0ae387b94cd0e8b9375b9fb8cf2e03b8cb82f2b77241e9b6d0dfbbb6b254fab5e996d6b5af351fb5371cfab530286ab42f5aa3b4098ec8b3dd09e5b29ba3b2b219a7b7b1c622e1b14e0abcb0eb5c7fb032edd5b023ff7baff3f7a7
  | 7, 7 => 0xeca9b022ec1a5c24ec0c5124eb477ce2eab89a10e9f30323e9c8c069e984d8d0e8eb90d0e6afeeeae603d098e5d3c32de5abbc3ae59bc692e528c86ce42b10f6e4205b86e3e5fccbe2225662e1e899f6e17adff9e13de105e0dd078ce0db54b5e02fe6a6e02c7275dffcea8ddf358e02de8e167bde8dad8fde50faa1de02e232ddbba01fdd6b91dedd4c2fc8dd455094dd17d239dc436037dc33cd8bdbbbd8b2db7056dcd988d2ead969bdaed92a8695d725df11d600ba5dd5fe0f03d57e8cc7d42dbc0fd39c51fed2ba8ec5d275bea4d2514c02d0f9b3c2d045cd86d0246889d000c238cf765337cf03fb04cf007eb0cefcf6b9ce26e691cd2dcdf1cd12cf75
  | 7, 8 => 0xff8e5b83ff3a73d5fd9c6aa0fc792c06fc75436bfc5978d2fbccd141fbc92630fb5e3d05fa7ee474fa6d2ca9fa06cc4ff928661ef8d54773f888fb72f874c9fbf7ae3510f780c77cf76b5307f6d0cfe9f6c39d6ef63a0a61f62f1631f5d73308f4c3c61ff44badfaf447d024f3f424f1f3c522d2f337167cf2f19ae5f1ee5b8bf1c787a8f1b034b2f10f8f43efeb3a30efd50b66ef63cd83eefe3d26eed1d2f7edb54efbedb1d2a7ed4a3eca
  | 8, 0 => 0x38bf936638b59803379bce513758d8c134a6bbf3348ca9593380ffa732b0d2f132a3cb59326090e23158e5f730f8a7682eeb9d9e2e4ff8b42e33970b2de250752d5db3a82d137bb42c54b4db2b61d0852a23fcd82a134ad9299e18fb28f9aa76286ba29d2603f20d25cf8ed224582c842456a36322643afd20d7c66920d53b2f20d44a151e52e8751d29cf891ceb37d71ca7503e1a69146e19cec221191da05118be3e0018275124179e92531783eafc174d8864168f19c114e4c638144d75e413e03d4013d5d67113b0aa691363b45d13525e1412621fea10cf47f70ff72b020c3965cf0b06093107e8d2500703f3cf039fa6b502794b7801701e9d0163536b
  | 8, 1 => 0x6256236e6252acaa6176ff9361437d3a5fe8db155fcb7c025ed814615e46c38d5e2929975e10b92b5d5a6afc5d220a4f5bbbe13e5b5f44915b104e755b03cc9f5a5db14f59e3bf54595bcad858afec9556bc14ea561caa3e53fc49d0535bbafb53580fea52f4ce405200cbb04fd860234ef8d9b44d2c78994c52afd94bda97b44b7de2204a80849f493f1e6c48c49ed048812873485d335648262bfc4750e8494747e7a845c7f056454ab35b451c491b44542e9c443d19be431145a441cdcf1041bf3ebf41bedf3841579f7d4129e34b411db98440bb73743fb6052e3fa2db913f3c68383ea9d6383e70b6583d6ce5633c47a3c83b20111c3ac0c3fa394fb8b4
  | 8, 2 => 0x9c702a6a9c5450049c35912b9a1ae87b999d40fd99563c299953801d98183d3a973ed5bb971b78fa9631d63d9570bdbb93ef512a9315886a90f3b9b09016997d90063eec8f2c762c8e51afca8cf5db518a80765f8a31c07588d05816873abcfc873a781284554d618379858d8335bccb815e91d78096d1e38028538a7f4caa8d7dd906fd7dbe67387caee35a7b71e4607b6994847b4f81ea7adff66a7a897785781bbe88778082467761408c76cfed2f7656ba3b75ae762f74a65cec740f0c9873d65445712eded371246430705be07b702538916fed42076d7021b16c7230226ba28d866b6945db697b9b7e694327da66a00faf6633c4bb65a3f96a632f3cb5
  | 8, 3 => 0xd134612bd051f780cf7e006acd1d64afcc5e2bf6cb510693caa8a944ca247a61c954b4f9c93813c2c8056c20c749d4ecc50d2899c4c3a943c4852277c2e1d632c28f7a3bc25b793ec24a4dcbc2054b3fc1c7c6d9c01f313fbf05185fbe91cc00be9151c1bdbf2075bceb6dddbad1e529bac266c8ba7e2584b8a6039ab7f3667ab78bf1b0b6e81122b6cc9902b3294770b2eae545b2de2e72b1b9b89caf890e33ae97cbcaacfa78fdaba938e9aba72f48aa2928b5a9167427a6132c8fa53e5d47a50c4a0fa4dddfcfa4a1cf37a2dc573ea2856c09a22ad984a1227608a0df5038a0580e3aa01ea3699fdffdca9e80c2f39e7fde839d5b548d9cf57c319c847159
  | 8, 4 => 0xffa1947eff8781e4fe1aa226fd3f6a72fc53be82fbb7c077faea3f8cf9eda84ff80e543ff7e6fda7f7705476f6968bb6f5d284e5f5b7f4c5f2d80fa1f2301733efd70c9eee573222ee43f5cfebedfa60ea5ac554e9f35729e7a23e5ee60659a2e548998ee5439b84e4fa4eb6e4ee52bee3db6be9e27ec387e15a8946e06c94e1dfb16006dfae7212df7e4a35df333469deea97d0ded08536dba22175db9cc1d4da117184d92f797bd909a4cbd8bf007fd7e537bfd7db7475d7575791d64c5e49d4f48d21d4a2d4acd49761c3d4289873d303e22ad2e7ae7fd2353266d22a196ad170931f
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c9544dabc2f82f95b777c4cfb34acaf8aa83b7fa904481bd867a87587be7163e51755fe34d8b8bdc36c21e2330be63352a92cbe429b9032419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccf0c0ffccf0c0ffccf0c0ffccf0c0ffff0000ffff0000ffff0000ffff0000fffffffffff0fff00000000000000000ffffffff00000000ffffffff00000000ffff0000fff00000ffff0000fff00000ffccffccf0c0f0c0ffccffccf0c0f0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000f0f00000ffff0000f0f00000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccfffffffffffff0f00000000000000000fffffffff0f0f0f0ffffffff00000000ffccffccffccffccffccffccffccffccffffffffff00ff000000000000000000fff00000fff00000fff00000fff00000
  | 0, 2 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffcc0000ffcc0000ffcc0000ffcc0000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffaa0000ffaa0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00011ffff0011ffff0011ffff0011ffffffee0000ffee0000ffee0000ffee00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 3 => 0xffff0000ffff00000000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e00000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff000000000000ffffffff000000000000000000000000f0f0f0f0f0f0f0f00000000000000000ffffffff00000000ffff000000000000ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 4 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffffff0fff0fffffffffff0fff0ffff0000ffff00000000ffff0000ffffffff0000ffaa0000ffff0000ffaa0000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffcccccccccccccccccccccccc00000000ffffffff00000000ffffffffffffffffff00ff00ff00ff00ff00ff00
  | 0, 5 => 0xffffffffffff00000000000000000000ffaaffaaffaaffaa0000000000000000ffff0000aaaa0000ffff0000aaaa0000ff00f000ff00f000ff00f000ff00f000fffff0f0fff0f0f0fffff0f0fff0f0f0ffffffffffeeffee0000000000000000ffff0000ffff0000ffff0000f0f00000fffffffff0f0f0f00000000000000000
  | 0, 6 => 0xff00ff00ff00ff00ff00ff0000000000ffffffffff00ff00ffffffffff00ff00f0e0f0e0f0e0f0e0a0a0a0a0a0a0a0a0ffff00000000ffffffff00000000ffff00330033003300330033003300330033ffeeffeef0e0f0e0ffeeffeef0e0f0e00000000000000000ffffffffffffffffffff000000000000ffff000000000000
  | 0, 7 => 0xffffffffffaa0000ffffffffffaa0000ff00ff00ff00ff00ff00ff00f000f000ffffcccceeeeccccccccccccccccccccffffffff0000000000000000fffffffff0f0f0f0f0e0f0e0f0f0f0f0f0e0f0e00000ffff0055ffff0000ffff0055fffff0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffee0000ffff0000ffee0000
  | 0, 8 => 0xaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffff00000000fffffffff0f0f0f0ffff0000f0f00000fffffffff0e0f0e0fffffffff0e0f0e0ffff0000ffaa0000ffff000000000000ffffffffffaaffaa00000000000000000000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 9 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffffffffffff0000ffffffffffff0000aaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000ffffaaaa0000aaaa0000ffff0000ffff0000ffffffffffffffffffff0000ffff0000aaaaffffaaaaffffaaaaffffaaaaffffffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 10 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f00000000055555555ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0fffffffffffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ccccccccccccccccccccccccffffffff00000000555555550000000055555555ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 11 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffeeffeeffeeffeeffeeffeeffeeffee0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000000000000f0f0f0fffffffffffffffffffffffffaaaaaaaa0000000000000000ffeeffeeffeeffeeaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 12 => 0xf0f0f0f0000000000000000f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffccffccffccffccffcc0000ffcc00000000ffff5555ffff0000ffff5555ffffff00ff00ff00ff00ff000000ff000000fffc0000fffc0000fffc0000fffc0000000000000f0f0f0f000000000f0f0f0fffffffffffffffffffff000000000000
  | 0, 13 => 0x11001100110011001100110011001100550055005500550055005500550055ffffffff00000000ffccffcc00000000ffffffffffaaffaaffffffffffaaffaaffaaffaaffaaffaaffffffffffffffffffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffaaaaaaaaaaaa0000000000000000ffffffffffccffccffccffccffccffcc
  | 0, 14 => 0xffffffffffff0000ffff0000ffff0000ffffffff0f0f0f0fffffffff0000000000ff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaaffffff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffffffffffffffaaffaaffaaffaaffaaffaa0f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 0, 15 => 0xffff000000000000ffff00000000cccccfcfcccccfcfcccccfcfcccccfcf0f0f0f0f0f0f0f0f0000000000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0faaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 0 => 0xfffffffffffffffffffffffff0f0f0f00000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffff0000aaaa0000aaaa0000aaaa000000000000f0f0f0f000000000f0f0f0f000000000555555555555555555555555000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff
  | 1, 1 => 0xf000f000f000f000f000f000f000ffffffffff0f0f0f0fffffffffffffffffffff0f0f0f0f0f0ffff000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff55ff55ff00ff00ff55ff5500000f0f0f0f0f0f00000f0f0f0f0f0f
  | 1, 2 => 0xff00ffffff00ffffff00ffffff00ffffffeeffeeffeeffee0000000000000000f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffff000000000f0f0f0f00000000ffffffffffccffccffccffccffccffcc00000000
  | 1, 3 => 0xffffffffffffffffffccffccffccffccffccffccffccffcc0000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffff0000aaaa00000000000000000000000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000aaaa0000afafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 4 => 0xffffffaaffaaffaaffffffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffff0000ff000000ffff0000ff000000ffffffffaaaaaaaaff00ff00aa00aa00ffffffffffccffccffffffffffccffccffccffcc00000000ffccffcc00000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 5 => 0xffaaffaa00000000ffaaffaafffff0f0f0f0f0f00000000000000000ff00ff00ff00ff00ffffffffffffffffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffff
  | 1, 6 => 0x550055005500550000000000000000ffff0000ffff0000ffcc0000ffcc0000cccccccccfcfcfcfcccccccccfcfcfcf0000ffff0000ffff0000fffffffffffffffffffff0f0f0f0ff00ff00f000f000ffff0000ffff0000ffff0000ffffffffff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 7 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffffaaaaffaaaaaaffffaaaaffaaaaaa0000000055555555000000000000000000000000005500550000000000550055ffffffccffffffccffffffccffffffccaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000
  | 1, 8 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffffffffffffccffcccccccccccccccccc00000000555500000000000055550000ffffffffffaaffaaffffffff00000000ffffffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 1, 9 => 0xff00ff0000000000ff00fff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffff0000aaaa0000aaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555ffffffffffeeffeeffffffffffeeffeeff00ff00ff00ff00ff00ff00ffffffffffffffffffaaffaaff00ff00ff00ff00
  | 1, 10 => 0xffffffffffff0000ffffffff00000000fff0fff0fff0fff00000000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffff0000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffff
  | 1, 11 => 0xffeeaaaaffeeaaaaffeeaaaaffeeaaaa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafcfcfcfcfcfcfcfcfccccccccccccccccffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
  | 1, 12 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000fffcfffcf0f0f0f0fffcfffcf0f0f0f0000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00ffffff00ff00ff00ffffff00ff00ff00ffffff00ffaaff00ffffff00ffaaff00ffffffffffffaaaaffffffffffffaaaa
  | 1, 13 => 0xfffafffafffafffafffafffafffafffa00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ff0f0fffff0f0fffff0f0fffff0f0ffffffffff00ffffff00ffffff00ffffff00ccccffffccccccccccccffffccccccccffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 1, 14 => 0xffffff00ffffff000000000000000000000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffffffffffff00ff00ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff00000000000000ffff000000000000ffff0000
  | 1, 15 => 0xffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff0fffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff00ffffffaaffffffaaffffffaaffffffaa
  | 2, 0 => 0xffffffffffffffffffffff00ffffff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x5818140104a81010070080140806010040aa040180802005
  | 6, 0, 0 => 0x20901c0d08001808230402802006058181c22008018220a0704c4200605818400d008018320e068043e1a6020281c1e0e8018380e06804361a60c8601c1306801808060b80802006020182e0700801808160705402006020501c13068018080a0704c2400602044140e080018080f07034020c6
  | 6, 0, 1 => 0x18810280e0983584e04120381a00613810060a008018600e068045e1a6020181c0d140b98082d1604c1a00602044140e0f0018082b030280200612038260d108018080605038262a6020a41c0d008a184e04088281c006130100c020080180c0a0707842006020181401048698080e0983402256
  | 6, 0, 2 => 0x1b0100c0a0f001816060703402096020e0140e09801808061b834022861b010220a0980186c0b0302802006020181c1e1980186c04120282600602018140e1a8018081c07034022861a038260d00801808110704c66006020901c13068018081708828260060200c14130080180806190281c006
  | 6, 0, 3 => 0x21041c13068058380e20034021b618810480e0983587e300704c1a006020187c0d008a18082407034001a6020181c131e80180c0e09834023c6188100c0a07079808060503876006020181413008158080e098347400618810220a0704d84e04030280205602044140e000698320e1c834021f6
  | 6, 0, 4 => 0x21141c0d0087d88804030281c0060210c1c13068018080607034841a6
  | 7, 0, 0 => 0x213c1c0d0807400e4e020b41c1306801c08060704c1a4d00389c080607034020c7188100c0e2003402e4c03038260d00801c620403038260d24b8c4080625838260d7058101c0d0087400e48021281c130687dc08060703492000d38101c13008cc3a00724038260d0e88400e47138100c0e06801c8c1c0704c1a010db8102e0a098043a007
  | 7, 0, 1 => 0x20181c580680450e4603038800d0086dc080e098343a51003810140e099243a00718810a0060704c1ae31138100c0d00955c620403038ae0d00b95808060704c1a0070203402102a87400e5418920080607035c0806070342000173810a6060503802007020181c132900400e04030381a1028801c0850030381a000d38c44e040313c1c0d7
  | 7, 0, 2 => 0x24018140e0988400e060704c1a2100169c084a0704c1a0117b810c00e09834021f702018be130680400e0e09834921d10801c0c5e0503826210038100c0e06804ba00702038b80d0087400e31020186e1306805c080e1c834021d00396c0806070340200702018140e09800b4e040704c1a1d000b9c08061b83402000d38100c0a0704cb2007
  | 7, 0, 3 => 0x2018d00e0980400e0b030381a0110801c080607034020033b810cc0607034020070303826011988400e3602018140108001c0c170504c02210038105606070340200702018ca0e0980400e0403038260d32001c8c061b84c1a010db89c08063183402007020181c130680418e04310281c1300801c1604030281c010038100c0e06934c2007
  | 7, 0, 4 => 0x20601c130687400e06278381a1010801c08061684c1a550038100c0a0704ca2007360100c0e0680034e04031141c0d00801cd60403038260d0039180c4f0704c1a1b702018d40a0704c00e47188100c0e06841c6c040504c021d0038c4080e06804201d702018300e0684000e0407034021d30801c08060704c1a0034b89c9004070343a007
  | 7, 0, 5 => 0x2a11c08060703400e040318c720d00801c084a27838260d0fb950080e068043a00727838260d0e88400e31020181c13069b9c0c0d00840aa210038c4d80403038260d7020181c0d009c000e04030281c3900801c8e3102038260d0eb8100c0a0704cde007020181c0d3700034e460304c1a012a86dc0c0a3683826010038100c0e0680400287
  | 7, 0, 6 => 0x1392008060503800e060c93c1c1306801c4e04030381a002d395062040313c1c0d7138101c0d2487400e041183c1c0d00801c085e088281c1300389c08062f0281c007020701c0d0084000e270200c1c0d00801c0c0e2e0340221003810941306804aa1f70983402550e88400e06070e41a0110801c080638880260d0038181c1306884002e7
  | 7, 0, 7 => 0x188100c2d0704c1ae060c84c1a012a801c087727838260d0039d8080607034020072a0c4080606804aae0405038021d00069c7e0403038260d0038100c1306804ea00702018e80e0983400e46030381a010d869c4e04148381a010038c408060503802107138100c730680400e0403038267200801c08060503802610038100c2d07034001a7
  | 7, 0, 8 => 0x20181c13069f000e0b030381a010006dc620607034021010b91c6204030281c137020181c0d009ec00e043b84c1a012a801c0c0e0680442610038c4080a0704c021d7138100c0e008cc00e0403038260d001e9c0c0e09834027900389c08060b82802007240100c0d2a80034e0403038267806801c084a0c038260d0038c408061604c1a017
  | 7, 0, 9 => 0x2038260d00a0400e800704c1a013f801c08062f0281c1e00391c62060704c1a21718838260d0087442e0401838260d00801c0c180704c1a210038100c0e099f8020072a0100c0a0700400e04250381a010f869c08060703492100038381a010e884001a71b01814130088400e48020181c0d001f5c624802018260d2ab8100c110503826007
  | 7, 0, 10 => 0x3034025510a0c00e27020181c0d000b9c90040318c260d00389c080607034a2007030641c0d0080034e270213c1c0d0e801c08290704c1a01003810a006070342000702018260d00a1800e85188100c0e09835ca8060703402210038100c0e09835080070313c1c0d10a0c00e04071001a010e801c9004030381a001438100c0e0983504007
  | 7, 0, 11 => 0x20181c1306a2c00e31240100c0e06869c08060704c1a00213810380a0704c02007020186e0d0084000e04450181c1306801c08770703402000d38100c0a070540200718818320e0983402e04032241c1306801c08500704c1a1d00389c080d009543a00702038ae0d0087400e04030381a0144001d0e04030381a011438100c4f1004c1a007
  | 7, 0, 12 => 0x10220a0704c00c31030281c1300885c6c0b030381a010038100c0e068052200702019200e0980400e0403028260147801d1c04030381a01003818140e00884001a71b010480e0983400e04032341c0d00801c380e0983402210038100c1311004aa007020dc260d0087400e31022300c0e09835c62043b838260d00b8100c4f0704c44007
  | 7, 0, 13 => 0x2018140e098012ce060704c1a4910801c6227020381a010eb89c08060c0381a00718a5408060703402e040304c1a942a801c8e040304c1a550038100c2006804001a7188181c0d0088506e4a0c838260d0087dc6c270201814010038100c0a0710002007020181c1306a4c00e48020901c1306801c080e0983402920038100c0a0704c92007
  | 7, 0, 14 => 0x20181c130680138e04030381a1037001c0c0e09834029b0db8105a0e09834001f7020181c220080034e04030901c1306801c089a0704c1a010038181c400680442007021400c0a0704c00e6c020181c0d08001c90044c838260d0038c408061004c1a01702018140e2b80400e04030381a98001f5c8e31138100c0e06b8101497098043a007
  | 7, 0, 15 => 0x240100c170504c00e04030340255001f5c0004030281c1e0030100c5e0704c6600702038260d3707400e2703034025510801c08060b97814130038100c0e0983542007360101c130687400e31020181c1311005c0806278381a003eb8100c0e0680540007020193e0e098053ce0403038260d4e801c4c2702018140100389c0c4f0703442007
  | 7, 1, 0 => 0x230181c0d0084036e1c0704c1a010006dc0806168381a100038c408060704c1a947020181a012a80050e0403039481306801c4e040e0381a010038100c17098046600751819440e0980400e04030381a9400069c8e04030381a000d38186e130680442007020189e0e0680050e48058100c0e06801c90040303826330038100c0e06804c2007
  | 7, 1, 1 => 0x20b0260d0087400e0416838260d0e801c90040303420550038641c1306804001f755011520e0983402e2702018040e00801c62040313c1c0d0d3aa0080e098343a007130100c0a0980400e31138100c0a07005ca804030381a010038114e060704c1a007270c09e0e0983400e040503802100e801c08065304c1a0104b8100ca50504c02007
  | 7, 1, 2 => 0x188100c0e06804fae27020181c0d24801c6204330181c0d00b80008240704c1a006568100c0a0980400e0403038260d56001c900409834aa1d0038100c0e5583402007021281c0d008403ee31138181c0d00885c1c0d008403a2100389c08060703402057188100c0d0095434e4e1804c1a012a801c8c0e09834021d0db8100c0d0095506007
  | 7, 1, 3 => 0x2038260d00ad000e040318c1a0100069c0c190703402100038100c0e5983402007188100c0e0680450e040301c1c1300801c08b20704c1a010038181c13069b842007020909e0e0983400e6c03038260d10801cd631020181c1306b8116213068043a007020701c130680400e31580100c0e09835c0c0e0983442af0038100c0e0680400ae7
  | 7, 1, 4 => 0x20181c13068016ee27020186e0d00801c320e09834021d0038c49004030381a1072a0c4080e068043ae48020181c0d30801c62040318c260d00b8100c0a0980400097021dc1c0d0084000e4e180381a0100069c6c04031781413003810a606278381a00702018040e0980400e04052d81c1300801c080638838260d00389c0806072d402007
  | 7, 1, 5 => 0x204c1a492a87400e31240101c1306875c8c060503826010db8100c4b0704c1a007022e82c0e0980400e040704c1ab90e801c08230305c14010038100c0e0983570007020185a0a0704c00e31270c01c1306805c9004070343a000d38c408060703402837020181c13068040ae36240100c0a09801ca847188100c0e06b810a60606804aa007
  | 7, 1, 6 => 0x58100c0d0095400e480304c1a5510801c08bd03038260d0038100c0e09ad402007020181c130680178e04250281c130087dc140e098043a210038100c0e0983576007058100c4f0703400e54240100c0e06801c0c2c0983402210038185a0e09834420071b0100c13008cc00e040304c1a5500169cd80412038260d003818140e0084042007
  | 7, 1, 7 => 0x2a0c408060503802e041004c1a010e801c08060708802100038c40853030381a017020181c1306b0c00e0403178140e00069d840403038260d00391808060703402287608100c0e09834b4e4a0704c1a011087dc1c0d0087442830038101c1306b003a007022fc0c0e0983400e04072f81a010e801c0806100340210003810946309834021f7
  | 7, 1, 8 => 0x20181cb50098400e040304c1a5528801c624802018140e09b8c408060704c1a5a70203826220087400e043b8281c1300801c0c193184c1a010038c4080e09834921d7188100c5e0503826e27020181c0d37001c9004030281c000d38100c0e06800b41a724010380e0983400e060c8281c1300801cd827020181c0d0038101c0d24874001a7
  | 7, 1, 9 => 0x2019900e0983400e31020181c13008cdc624803038260d10b8100c0a0731c02007020181c0d4a04000e47020181c0d08001c08060525c26010038c408060b82826017020198c0e0983400e04030381a0117869c08066284c1a010038100c3906804aa007020181c011980034e48030381a2100069c08060704d880100395062060703402217
  | 7, 1, 10 => 0x213c1c0d0e80034e8e188100c0e06805c4e0405038021d0038100c0e0983598007188100c4f0703420e0403038260d65801c0806278381a61003818140e0088506007650100c0a0704c00e2702018580d00801c4e04030b41c0d0038101c1306a503a007238101c130687400e0403324260d00801c08063408026010038c41604030381a017
  | 7, 1, 11 => 0x18038260d008005ee31020181c13068b9c4e0e068043a210038c408060704c1a517020199a0e0983400e0406804aa1d00069c620427838260d0eb8100c080504c02007188100c0d00840aae040e038800d00801c080607034002e0d38100c0d00954c2007020181c0d2880034e3603029441300801c4e48020181a550038100c0a1004c02007
  | 7, 1, 12 => 0x2a0100c0d0095400ed2021281c1306805d500403038260d0038100c1306805a2007680100c0e0983400e31020181c5c06805c8e3102018260d2ab8100c0a098059e0072a0100c4f0703400e46020181c1306969c080e068043a003eb8c4081306804aa1d7188100c0e1c83402e48020186e1306801c0806073381a0100389c084a07034021f7
  | 7, 1, 13 => 0x20709e0e0983400e3113920080607035da804078381a010038100c0e6983402007240101c0d0807400e3602018140100069c4e04030f81a01003810c613068043a0070208c5a0e0983400e04030281c134a001c9c3007034021000391c08060503826007020381a010e80050e040318c1a0108001c081c1b84c1a010039b06c040302826007
  | 7, 1, 14 => 0x428100c0e0983400e3102018300e09835c8e31020181c0d0d3810381306804aa007138100cd80703400e0425038720d0087dc620407034021d0d38100c0e06804501f7238181c130688400e311b0100c0a09805c08060c0381a000d3b5c600e0983402007020381a010ea0c00e0403028260100359c08060704c1ad50038c408060703402617
  | 7, 1, 15 => 0x700105a0e0983400e060c838720d00801c08066f8281c130038101c1306805bc00702018260d00b7400e043a038260d0e801c0c0d0095442000d38c40c4f0704c1a217020381a010eb7000e04030281c01001f5c08061b9001a010038101c1306805b61f7020181c1306b6800e06278381a2100069c08060736402003eb89c0c0a0700442007
  | 7, 2, 0 => 0x214c1c0d0087400e040e0381a0100069c08e20302826010038101c0d248403a00702018800d0095400ead188100c0a09805c08062f0281c100038104608070340200702018260d2495400e04460181c1306801c08e103038260d0038101c1306874007a702018140e0080050e06070340221001f5c620609834025510b8100c0e0983572007
  | 7, 2, 1 => 0x2038260d0e800b4e04030381a0104869c08500304c1a550038c4080605038021a702018ae0d0095400e31020701c1306805c9004030b0260d003810bc0a0704c3a007270c0140e0980400e04180601c1306801c080605038028300389c0806070349a007030381a011080050e4802018140e08001c08060703420002d38100c4f0715c1a007
  | 7, 2, 2 => 0x31030381a0110869c080e09ba8021d0038101c1306805d2e8773b980c0e0983402e0403394140e00801c600e0983402e40038100c0e0084066007240181c0d0808400e4802019c61306801c900405038261d003818c6130680442007
  | 8, 0, 0 => 0x1891808060704c1a01827018600e0983402008000100c0e09835280070208c0c0a0704c020080011c08060704c1a00702018604f0704c1a008020181c1306805b6008230100c0e06804001a8021280c0e1c8340200802038260d00874fe008518100c0a0704c02008000100c0e09888020071b0181c130680442008138100c0e06804c2008000100c200983402007240100c0e09834001f8
  | 8, 0, 1 => 0xc4080609834025570009c0c0e0680442007020181c13068051e008000100c0d00954001a7000c4080627838260d7118181c13068044200802039d813068043a008020181c1306805d2008000100c4f07034001a713811d6060703402008020181c1306804002f8240100c0e098343a0080009c0806050380200702018601306804aa008020181c1306804c20081392008060704c1a008
  | 8, 0, 2 => 0x20181c13069243a0082401094060704c1a008188100c300704c1a018550c408060704c1a0186b8100c0e0983402008270101c13068043a0080225c1c13068043a008000100c0e068040028702018600e06804001a818811cc060704c1a018240100c0e09834005a8270100c0e06804200081b09c080607034020081b0100ca60983402008000100c0e06804007d72a0100c0e0983402008
  | 8, 0, 3 => 0x2019de4f0704c1a008188100c0e0680420008020181c1306805dc008020181c1306805da00800120080e098343a007240100c170704c1a008188100ca90704c1a018000c4080607034021a702018140e098046600802018260d00954001f8240100c0e2c04c1a00800138600e098340200700120080607034200071309c08060703402008020189e0e09834001f8738100c0e0983402008
  | 8, 0, 4 => 0x270100c0a0704c02008020181c137903402008020181cf10983402008020181c130680536008138100c4f0704c1a008130100c0e0983402008238c408060704c1a00827010940e0983402008020194a0e0983402008188100ca60704c1a018188101c13068043a0084389c08060703402008240100c0e09834a20081381046060703402008020194c0e06804001a803038260d00885e0008
  | 8, 0, 5 => 0x2018260d0095442008000101c13069243a007000100c5e0503826007270181c13068044200802018260d009543a008568100c0e0983402008188100c0e09834021f8020189e0e0983442008020181c1306805c800800010a6060703402007138100c1306804aa008020181c570983402008020189e0e098343a008020181c0d008003e1a802018c00e09834020080201814a20704c02008
  | 8, 0, 6 => 0x20181c0d00874001a8021280c4f0704c1a0081b12008060704c1a008230101c13068043a008020181c130680400098188100c0a0704c020080002c08060703402007000100c0e0980466007001200c0e0983442007230100c0e0680420008000100c170504c02007438100c0e0983402008798100c0e098340200824011d6060704c1a0080012008060503826007000100c0e09834005a7
  | 8, 0, 7 => 0x2018b01306804aa008000100c0e09834a2007000109e0e098343a007188100c0e0983402218000100c0d00840aa007020193e0a0704c0200802019e80e0983402008188100c0e09834021d8020189e0e2c04c1a008021280c1306804aa008020181c0d00884001a8188181c130680442008000100c4f07034200070208c0c1707034020081889c08060704c1a018020c01c1306804001f8
  | 8, 0, 8 => 0x1881094060704c1a01802018380e0983402008020c01c13068043a008230100c0a0704c020082401046060704c1a008021280c0e06804001a802018260d00954001b8020181c1306805e0008020181cec098340200802018600e06804200082709c08060703402008020189e0e09834001b8020181c1306805ec00803038260d0088400f5800010260d009543a007000100c0e09834002e7
  | 8, 0, 9 => 0x1889c08060703402008020194c0e06804200080011c620403038260d7020192e0e0983402008000c4080e09834021d7188100c170704c1a018023e00c4f0704c1a008000100c180704c1a007188100c0e2c04c1a018000101c0d00874001a7230181c130680442008000d808060504c02007020181c130680400f78000c408060703402107000100c0e06804c20070009c9004030381a007
  | 8, 0, 10 => 0x23ac0c0e06804001a8000100c0a07004001a700010380e098340200702038260d00874001f802018100e09834020082a0c408060704c1a01802018600a0704c02008020181c0d00840001f802018400e098340200800018260d0095442007022981c13068043a008188100c0e09834021b87012008060704c1a0080015008060703402007000189e0e0983442007020181c0d00800361a8
  | 8, 0, 11 => 0x2038260d0087400e88000100c0e09834920071b0100c0e06804001a8000c40c0e09834022177d12008060704c1a008020181c130680400f58230181c1306804001b81391808060703402008738c408060704c1a0187c8100c0e0983402008000181c0d00884001a7360d808060704c1a00818811d6060704c1a018000c40806050382601725018320e0983402008020181c13068059e008
  | 8, 0, 12 => 0x9c080606804aa007000100c0e2b8340200702018140e09804001f8023ec0c0e0983402008021281c1306804001f8032981c1306804420080208c0c1306804aa0080009c0806278381a007020181c0d0084042008188d808060704c1a018138101c13068043a0082712008060704c1a008020181c130680400d68020181c0d008403a0080208c0c4f0704c1a0083612008060704c1a008
  | 8, 0, 13 => 0x138100c0a0704c020081881046060704c1a018138100c0e0680400288023880c0e0983402008021280c0e06804200081892008060704c1a008568c408060704c1a0180201814160704c02008240100c2d0704c1a0082a0c408060703402008020181c1306805f800803038260d00884001f86092008060704c1a008400101c13068043a00802038260d008744200800010a0060704c1a007
  | 8, 0, 14 => 0x1b008060704c1a007021280c0e09834021f8020181c0d00840001b8550100c0e098340200803038260d00874420080205c1c13068043a008138100c0f07034020080208c0c2c0983402008138181c13068044200802018140e098044200802038b013068043a008000c44e04030381a01702018140e098043a008000101c0d008403a007021281c13068043a008023f40c0e0983402008
  | 8, 0, 15 => 0x21dc0c0e0983402008021280c0a0704c02008270100c1306804aa0082411808060704c1a008138100c0e06804001f8270100c4f0704c1a0080201a000e098340200802019520e0983402008360100c4f0704c1a008020181c13068040028802038260d00874001b802038260d00ba43a00802019fe4f0704c1a0087f0100c0e0983402008000100c0e09834dc007138100ca60703402008
  | 8, 1, 0 => 0x181c0d0084042007020194c0e2e03402008023ac1c13068043a00800010140e098043a007022e80c0a0704c02008250181c130680442008001180c0e09834021b723010380e0983402008000100c2d0704c1a00702018140e2c04c02008021280c630983402008023ac0c0e0680420008690100c0e09834020080201a020a0704c02008000100c0a0700420007020181e0e0983402008
  | 8, 1, 1 => 0x1893808060704c1a018230100c0e20034020081b0101c13068043a008188100c1306804aa008138100c0e068043a008270100c0e06804001a86a09c0806070340200802018140e09804001b8188100c4f0704c1a00800010940e09834021f71b0100c0e068042000800038260d00874420070305c1c13068044200802018140e09804009e803038b013068044200800120080609834aa007
  | 8, 1, 2 => 0x240100ca60704c1a008758181c13068044200800018140e0980442007024100c0e0983402008188100c0e06804001a86a0100c0e0983402008230100c370983402008000c4900403038260d700010ee0e0983402007020181c130680400e8800120080607034001a700018320e0983402007001506204030381a017020181d0309834020080214c0c0e0983402008020181c130680401028
  | 8, 1, 3 => 0x9c080e068043a007138100c170703402008230100c1306804aa008000181c0d0088506007138100c0e2c034020080208c1c13068043a008400100c0e0983402008230100c4f0704c1a0081381094060703402008
  | 9, 0, 0 => 0x230100c0e0983402008188100c0e09834020080012008060704c1a007270100c0e09834020080009c080607034020070208c0c0e09834020081b0100c0e0983402008000181c130680442007023ac0c0e0983402008000100c0a0704c02007020181c1306804001b8000101c13068043a007020182e0e0983402008020181c580983402008000100c0e0680420007021280c0e0983402008
  | 9, 0, 1 => 0x20181c130680442008020181c13068043a008138100c0e0983402008020181c1306804001f8020194c0e0983402008000c408060704c1a017000100c0e06804001a702018600e0983402008000100c1306804aa007000100c4f0704c1a007
  | 10, 0, 0 => 0x100c0e0983402007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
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
  | 0, 0 => 0xfc0000000000ff00f00fffff7fffff0000007ff80000007fffff03c007ffff00000000000000000000000000001fffffffffe0000000f000000000fff0000000fffff8000000000000007ffff9e7f8078fc38e71c78cb8e333332cb3333355fffffffffe00000000000000000
  | 0, 1 => 0xf000000000fff0000000ff00f800000fff0000007fff8007fff80f03f07e000f0003c3c3cf3c3c3de7fffc003f8000000000000000000f000001fc0ffffffffff000000007e0fff01e0007ffff9e7ffffbfc0007ff800000000000000000001e000000001f800000001fffff00
  | 0, 2 => 0xf001ffffc0fc0fffffc0fffff9f87e000000000000000007ffffb03c000000003f03fc03c03fc03e7e1c70000001ffe0000001fffffc0f000001fc0fc0ff00fc0ff00f9ff803ffffff8e3fffffff800000fc3fe00000038e00000003fffff801fffffc07e07e01fe07e01fe0c0
  | 0, 3 => 0xfffe000000000000000000000000000000f007007f807c07f807cfc0007fffffc003ffffffc000007ffffc000001ffe000000000000000000000000000000000000000007800000fe00000000000000000000000000003ffc000000000000001c70000001c700000001ffff980
  | 0, 4 => 0xf000001fc0ffffffffffff00f9ff800ffffe07ffffffffffffffcfffff8000000003ffffffc000007e1c70000001ffe0000001ffff980fffe001fc0fffff00fc0fffffff87e0fc001e000787879e78787bcffffffffffc0000000003ffffffe0003ffc000001fffe001fffe03c
  | 0, 5 => 0xfffe00000000000000000000000071cffff1900000000000000000038e0000003ffc000000333333000000000000001fe00001fffe03cf000001fc0fffff00fc0fffff9f87fcffff1f000000000000000003fff8000003ffc0000003fc03e01e000003f8000000000000000000
  | 0, 6 => 0x1ffe000000ffff00000000000000fff0007fffffffffffff80f00000007803803300320330032540003ffffffffe0000000000003ff03e001fc3fff00000c300000800000000f0071c7ffffdf7f807cfc0000000003ffffffffffffffffe0000000001ffe00000000000000
  | 0, 7 => 0xe38000000ffffffffffffffcc00000fff0000007fff8007f8000f03fe7e000f0003c3c3cf3c3c3de600000000000000000001fffffff0000001e00fc0ff00fc0ff00f9ff8e3ffffff8007ffffff800019ffc000007f03f000000003fc03e001ff0000001ffe0000001fffffc0
  | 0, 8 => 0xe39c71e32fffffffffffffffffffffffffffffffffffff80000003c000007f03ffc0000003fc03e000000003c01fffffffffffe01f3f0e38000000fff00000000000000071cffff190000000000000000000007ffffffffc0000003fffff81e000003f81f81fe01f800000000
  | 0, 9 => 0xe39fffe32e38ffffcb2ffffcdf7fff0000007fffffffffffffff003ffffff8ff8e333332cb33ff3d40000000001fffffffffe000003f0e38000000fff0000000fffffe07ffffffffffff80000007fffff0038e7ffffff8e3fffffff333337e1c738e3c65ffffffffff99999aa
  | 0, 10 => 0xf000001fc0fc0ff00fc0ff00f9ff8e31c70e6fffffffffffffffffffff8007fffffc0003ffc0003f87e000003f81ffffffffffffffffff000001fc0fffff00fc0ff00f9f87e0fc001e000787879e7fffffffc718e387340000000000cccccaa1c738e3c65fff999996599999aa
  | 0, 11 => 0x1ffe03f000ffff03fffff01e07fcffff1f71c7ffffdf7ffffffc3fffff80fc0fc03fc0fc0000001e000003f80001fe00001fe0003c0fffffe03ffffffffffffffffff871ce38f190000000000000000003fe7fff8fb8e333332cb3333355fffffffffff81fe01f81fe01f3f
  | 0, 12 => 0xfffffe03f000000000000000007800000fe07ffff807e07ffffffc3f07ff80f00000000003ffffd81e38ffffffe001ffffffe666667f0001ffe0000000000000ffff0007fe00000007e000000007fffff003fffff80fc000000000003fc181ffffffffffffe00000000000000
  | 0, 13 => 0xf0060001c11c70000041000000078e30000e68e380001a6800019040000000000003ffffcf000000001c73fffc65ffffffffffffff9be0e39fffe32fffffffffffffffff871ce38f1971c7ffffdf666666a838e71c78c8000000000000000001f83ffc078001ffffe79ffffeff
  | 0, 14 => 0xfffe000000fff0000000fffffe007fffff01fffffffffff80000003fff8007f03ffc0003f000003f861c73ffffffc71fffffffffff9bf0000000000000ffff000ffff01e07e0fc001e0007fffffff8787bfc38e7fff8cb8e3ffff2cbffff37c1fffffc07e07e000000001fe0c0
  | 0, 15 => 0xfffffff000000007e0fff01f800787ff9ff8787bcc3fffff80fc000000000000000001c738e3c65fff9999fff9999feb0fffffe03f03f00ff03f00ff060071cffffff800000000000000003fffffffffc0000000003fffff801c738e3c65f81fe01f81980192a
  | 1, 0 => 0xffffffffffffffffffffff00f9fffff000ffffff80007ff80007f0c38e71c78cbffffffffffffffffe1c70000001c7000000019999980f000001fc00000000000ff00f9ff8e31c70e68e399999a6999999540007fffffc003ffffffc000007e0003fffffffffffffffe000003f
  | 1, 1 => 0xffe00003f03f000003f00000607800000fe07fffffffffffffffffc000007f03ffc000000000000001c738e3c65fff9999965fffffea0e39fffe3fe38ccffcbfcccccd5071ce380007ffffff800666666a3c71fff8734003fffc003fffccfa1fffffc07e00001fe07e01fe0c0
  | 1, 2 => 0x1ffffff000fffffffffff01f87fcffff1f000000000000000003c000007f03fffffffffffc03e7e1c738e3c65c71999996599999aa0e39fffe32e38cccccb2cccccd50000ffffff8007ffffff800000fc3fffff80fc0000000003ffffffe1f83ffc078001ffffe780000000
  | 1, 3 => 0xffffffffff000fffff3cfffff7f87e0fff01e00000000000000000038e71c78cb8e3fffffff333337e1c700000000000000000000000000000000000000000000fffffffffff0000007ff80000007fff8003fff8000003ffc000000333333001ffffffc7fc71999996599999aa
  | 1, 4 => 0xe39fffe32fffffffcb2ffffcdf7fffffffff8007fff8007fff80f00000000003ffc0000003fffc0001c738e3c64001fffe00199980280fc1ffe03cfffffffffffffff7f80000000000007ffff9e0000000038e71c7fff8e33333fff33333561fffffc07e00001fe00001fe000
  | 1, 5 => 0xe39fffe320000000000ffffcdf7800000fe00000000000000000000007ff8003ffffffffffffffffe1fff8e3c7fc7f999997f99999eaf000001fc0fffff00fffff00fffffff0000007ffffffffffffffffc0000000003ffc0000003fffff801c73ffffffffffffffff99999bf
  | 1, 6 => 0xf1c60001cd000000000000000007fff00000000000000007ffffb003fffff80fc003c3c3cf3c3ffde60003fffffe001fffffffffffffff000001fc0000ffff000ff0001e7fff0000007ff80000007ffffffc0007ff8000003ffffffffffc0781c738e3c65ffffffffff99999aa
  | 1, 7 => 0xe38001e00fffff00fc0cccccd57800000fe07e07ffffffff807cfc38e71c78cbfff33332cbffff355e38c71c39a00000000000000000f1c60001cd00000000000000320fffffff01e7fffffff9e7ffffffc38e7ffffff8e333332cb3333355e38c00000038e00000000000640
  | 1, 8 => 0xf000001fc0000ff00f00ff00f1f8000e38f007e07ffffe0666664a80007ff8000003ffffffffffc07e1f83ffc078001e1e1e79e1e1ef3f1c600000000000000003333320071cffff197fffffffff80000003ffffffffffffffffffff33333541c738e3c65c71fffffff99999aa
  | 1, 9 => 0xfffe001fff00000000000000fe1f800000fe07e07f807e07ffffffc38e71c78cbffc000000333333001c73ffffffc71999996599999bff1c638e1cd000333334d333332a87fcffff1f7ffffffffffffffffc0007ff8000003fffc003ffffffe1c73fffc64001fffe001fffe03c
  | 1, 10 => 0xfffe000000ffffffffff00000007800ffffe000000000000000000038e71c78cb8e333332cbffffffffffc003f81ffffffffffffffffff000001fc0fc0fffffffff00f9f8000fffffffffffffffffffffffffff8007fffffc00000000003f801c73fffffffffffffffffffffff
  | 1, 11 => 0xff9c71e32e38cccccb2ffffff50000ffffff8007ffffff80000003fff8007fffffc0003ffc0000001e000003f80001fe01f80000003f0000000000000fffffff000001f871ce38f1971fe67fe5fe67fe7a83fffff80fc003c3c3cf3c3c3de60000003c01c71ffff965fe0193e
  | 1, 12 => 0xfffffffffffffffff80000000007fffffffff80000003c000007f03f03ffffff3fc03e7e0003fffffe0000000000000003f0001ffe000000ffff000cccc0140000fff0007ffffff8007fff80f038e7ff8003ffffffc003ffff379ffff8e3c65fffffffffffffffea
  | 1, 13 => 0xfe39fffff2ff8ffffff2fffffdf8000fff01f800007f81f8000000000000000000fc03fc0fc03fc181e003fffffff81ffffffffe01f3fffffffe000fffffff000ffffffe07e0fc001e0007fffffff8787bcffffffffffc003ffffffc000007e0003fffffe00000000000000000
  | 1, 14 => 0xffffffe000000000000000000000000000fff80000007ff8000000ffffffffffc00000000000000001ffffffc000001fffe001fffe03cffffffffffffffffffffffff01e7fff0000007e000000007f807c03fff80000000000000003fffc001fffc0000000000000001fffffc0
  | 1, 15 => 0xffffffffffe38ffffcb2ffffcdf7fffffffffffffffffffffffff03ffffffffffffffc03f03ffffffe0000000001ffe0001ffe0001fc3ffffffffc0ffffffffc0fffffffff1ce38ff97fffffffffffe67effffffff8003ffffffffffffffff9fffffffc65fffffff965ffffffe
  | 2, 0 => 0x1ffffffffffffffffe001ffffffcfffe001fc0fc0ff00fc0ff00f9fffff000fe0000000000000000003ff07fffff3f03ffffff3ffffffffffffffffff81fffff81fffff3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fd2db66d46dbff55f14fffff7fffff4924007ffaaaaa8a7fffff03fffffffffe492aaaabaeaaaaa7f124a492257fffffffffeaaaaac0fffe924800fff5555514fffffe035a0b6d37e36dfffff9e7faafbfc78e71c78cb8e333332cb3333355ffffffffff24955555d7555553f
  | 0, 1 => 0xfb6c000800fff5555514ff55fe02249fff2402497fff8007fff80f0bf07e009f0927c3c3cf3c3c3de7ffffffffff24955555d7555553ffb6d6dbfffffffffffffff55fffb7e9fff37e36dfffff9e7ffffbff36dfffd6ae492aaaabaeaaa8079edb5249001fa4aaaaa01fffff00
  | 0, 2 => 0xf6dbffffd4fd2fffffc0fffff9fb7e949200036daaaaa8a7ffffb03c92124bb53f03fc03c03fc03e7ebd75249001df6aaaaa29ffffbc0f248493fd4fc0ff00fc0ff00f9fc002b6dbff8825555575800000fdffea492003bed5555453fffff801b6f6d805607e01fe07e01fe0c0
  | 0, 3 => 0xfffe9248009240000000aaaaa803924249f6a7607f807c07f807cfc0005b6dffc002aaaabac000007ffffd249001ffeaaaaa29fffffc0892524912b924aaaaaeb00000007924249fea4805500560550054fe24949244affffffffffd5555580bd75249001d74aaaa821ffff980
  | 0, 4 => 0xfb6d6dbfffffffffffffff55ffffffffffffffffffffffffffffffffffa4920024900000002aaaaa01bf7d249001ffeaaaaa29ffffbc0fffedb7fd4fffff55fd4fffffffd7f2fe49bfdb6fd7d7fff8787bcddb6b6dbb500000000002aaaaa7f9b6fffeb57b6dffff5d7fffe03c
  | 0, 5 => 0xffffb6d92b924aaaaaebaaaaa802f5dffff594105555451555544fa7cf2082003ffd555545377777808925b6c900925feaa001fffe03cfffedb7fd4fffff55fd4fffffffffffffffffc925555575d55554fffffa492003ffd5555453fffff81f6dadb7fff24955555d7540153f
  | 0, 6 => 0x4493ffe480492ffff000ffff01e66dbfffad5ffffffffffffffabf1c92124fb53803b803a03b803a7f1248924da9ffeaaaaa28aaaaaff902c00190392400000c300000803db4b6df7f77dfffffdf7faafffc0000000001b6d555545155555811248000001ffeaaaaa28aaaaac0
  | 0, 7 => 0xdfbfb6d92bffffffffffffffde02249fff2402497fff8007fff80f2fff7e829f2db7c3c3cf3e3e3fe7124a49225724955555d60000000f248493fd4fc0ff00fc0ff00f9f9020b6dbff8005555575800010ffc92124ff53f03fc03f03fc03e7ffffd249001ffeaaaaa29fffffc0
  | 0, 8 => 0x1e39c71e32efbdddddb6dddddf57fffffffffffffffffffffffffffedb5b6fffffffffffffffd57ffff6dadb7ffffffffffffffeabfffdfbe924800fff5555514ffffde06fdfffffddc925555575d55544f80005b6dffdb6fffffffd55555ffe490927fa9f81fe01f81fe01f3f
  | 0, 9 => 0x5ebbfffeb2ebaffffcb2ffffcdf7fffdb6c95ffffffffffffffff007aef5d78cb8e333332cb33bb355124a492257fffffffffeaaaaac01e38820800efb5555514ddddde07ffffffffffffffffffffffffffc78e7beffff8e3bbbbbef333337f3e7bcf3e77ffffffffffbbbbbea
  | 0, 10 => 0xfb6d6dbffffe4ffaafebff00f9fb0610c306236daaaaa8a3bbbbb56edb0006dfedb40003ffc0003f87e490927fa9fb7feabfa9feabffffb6c493fd4fffff55fd4ff55fff97e0fc013e124f87879e78787bcd83086183100000000000888882b3e7b8e3c65fffbbbbb6dbbbbbea
  | 0, 11 => 0x4493ffe4ab492ffff02bffff01e3ffdffff7f77dfffffdf7ffffffc36dedb00ac0fc03fc0fc03fc181e490927fa9b01fe01581fe0153f04929240006db555551455ff5604f9ef3cf9dc925555575c44444a9ffeffffbfb8e3bbbbaebbbbbb7ffffffffffffc9ff55fd7ff55f3f
  | 0, 12 => 0x492924000000000000000aa0007924249fea7edffaafea7faafffdbf4fff9bf1b6fffffcf3ffffdfec186fbeffe00155555d6444443f4493ffe480492ffff000ffff01e7fed4924007edaaaaa8a7fffff00124a490000000000000002a8001fffffffffffffffffffffffffff
  | 0, 13 => 0x80040001011040000041000000050a20000a68a280001a68000190624949244affffffffffd5555581bf7fffff77ffffffffffffffbfe5ebbfffeb2efbffffdb6ffffdff0f9cf3cf1d77dfffffdf6eeeefaa7cf71c78ca492222228a2222255dfefffefffffffffffffffffeff
  | 0, 14 => 0xffffb6d92bfffffffffffffffe046dbdb6895ffffffffffaaffab02edb0006d52db40003f500003f86bd77ffffffd75ffffdf7ffff9bf4493ffe480492ffff000ffff01e17e0fc013e124f87879e78787bcf7efffffeefefbffffbefffff37c1b6f6d805607e01fe07e01fe0c0
  | 0, 15 => 0x124912b000aaaaaeb000000017e0fe413f924f87d79ff8787bcc36dedb00ac09002a80ac02a80003c738e3c65cf39999b6d9999bea049292400001b005501400ff0600f1cf7dfffc105555575c44444fddb6b6dbb500000000002aaaaa7f3e7bcf3e77fc9ff55fd7bb11b2a
  | 1, 0 => 0xfffffffffffffffffffffffffff992400052a124800028a00007f0e7cf79e7cefffffffffff77777d53e79041001e78888882199999807248492ed40000000000aa00a9fb0610c30620618888882199999540001249b500000000000000007f124adb6ffffffffffffeaaaaaff
  | 1, 1 => 0x92400002b02d000003f00000607db6b6dfffffffffffffffaaffffedb124ff53ffffd57f53fd57ffe3c738e3c65df7bbbbb6dbbbbbea1e39e79e3be38cceecbbcccccd54f9ef3c6007ffffffa8a6eeeefa1934fff931124bfffc003fffc87a09276d805600001540560154000
  | 1, 2 => 0x4493fff7ff492ffffaebffff01fbffdffff7f4105555555555554ffc92124ff53f6ffd57f53fd57fff3e7bcf3e77e79dddddf799999aadfbfffffbbf3ceeeeefbeeeecdf4492b6dbffc925555575800000fc124a490000000000000002a8000dfa7ffcdf8db7ffffe79ffffeff
  | 1, 3 => 0xfffffffffffffffffffffffffffb7e9fff37e0005555514555550fc78e71c78cb8e333332cb33333553e79041001248000000111111000000000000000000000000000007fff4924007ffaaaaa8a7fffff03fffa492003ffd5555453fffff803f7fefbc77c7999dd97799dd9aa
  | 1, 4 => 0xdfbffffeb2fffffffdb6ffffdff7fffffffffedb7fffd75ffffd4ff36da490003ffd5555453fffd5813e7bcf3e77b6dffff5d7bbbb12aeff7fff7fffffffffffffffff7f848092401436dfffff9e2aaaab0078e71c7dff8e33333bef33333561b6f6d805606c01fe05601fe000
  | 1, 5 => 0x569adb6e900000000000aaaa89f7db6249fea4925500560550054fd124fff9201b6ffffd453fffd5f83e7b8e3c77c7b999997f99999eaf248493fd4fc9ff00fd4ff00fffffff4924007ffaaaaa8a7fffff000000000001b6d555545155555813e7bdf7fffffffffffffbbbbbff
  | 1, 6 => 0xa14400014d10400002490000200ffff4924007ffaaaaa8a7fffff00bf4fe909f0927c3c3cf3c3ebde60002db6ffe00155555d6000003ffb6d6dbfffdb6ffffaebff55a9fffff4924007ffaaaaa8a7fffff01124fffd6ad24bfffebaffffc0783c738e3c65df7bbbbb6dbbbbbea
  | 1, 7 => 0x9f3cc31f10fffff55fd4dddddf57924b6dffffe07fd57f5ff807cff7eff5d78cbfff77776dbffff7d4c18430c18800000000004444415204000004400000000000000200fffffff77e7fffffff9e7ffffffc78e7beffff8e3bbbbbef333337f428800000028a00002080000640
  | 1, 8 => 0xf248493fd4fc0ff00fc0ff00f9fcb0cf3cf887e97ffffe06eeeeca9124fff920124bfffc003fffc079dfefffefff6dbf5f5ffff5f5eff60c2104000000000000022222006fdfffffddffffffffffffffeffbffffffffffffffffffffffffffe3c73cf3e77c71dddddf799999aa
  | 1, 9 => 0x3248000a5400000000000000a81f924249fea7e07f807e07f807cfe7cf79e7cefffffffffff77777d43c739e7dedc71999996599999bf60c238e1cd0002222249222220afffffffffffffffffffffffffffd124fff920124bfffc003fffc079bf7fffff77b6dffff5d7ffff13e
  | 1, 10 => 0xffffb6d92bfffffffffffffffe07b6dffffea4805555560555554fc78e71c78cb8e333332cb3333355ffffffffffffffffffffffffffff248493fd4fc0ff00fc0ff00f9f8000b6dbffb6dfffffffaaaaabfeedb0006dfedb40003ffc0003f863c73df7fffdf7fffffffbbbbbff
  | 1, 11 => 0x7ffbd75e32efbdddddb6ffffff50000b6dbff8005555575800000feedb0006dfedb40003ffc0003f87e490927fa92015401581540153f0000000000000000000000000000f1ce38f1971de66ee5b666ee7a8bfdffb09fc9b7c3ebcffc3ebde6b452db7d65d75ffff965feab9be
  | 1, 12 => 0x892524912bffffffffff5555560000000000036daaaaa8a2aaaab03ed25b6fff3f6fffffff3fd57ffe0000924da80000000000000003f4493ffe480492ffff000ffff01e66dbfff2407ffffffa8a7fffabf37effffb203ffffffd453ffff7f9ffffefbe77fffffffffffffffea
  | 1, 13 => 0xfefbfffff6ffaffffff2fffffdf8000924015800005501580000000000000000006c01540500154181e492db7ffff81ff55fd7fe01f3fffffffec80fffffff514ffffffe17e0fe49bf924fd7d7fff8787bcffffffffffe492aaaabaeaaaaa7e0002db6ffe00155555d6000003f
  | 1, 14 => 0xffffffec80924aaaa000aaaaa9e00000009bf80000005758000000ddb6b6dbb500000000002aaaaa7fffffffd901b6dfffe001ffff53cfffffffffffffffffffffffffffffff4924007f22a802807fd57c03fffa4920036d95554003fffea00edb524900000000000015555500
  | 1, 15 => 0xfffffffffffbeffffefbffffedfffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000004920000a280000ac0ffffffffd4ffffffffd4fffffffffbef7dfffffffffffffffeefffffffffff6afffffffffffffffff9fffffffd65fffffffb6dffffffe
  | 2, 0 => 0x1ffffffffffffffffffffffffffffffedb7fd4fe4ff00fc0ffaaf9fffff6dbfea4925500560555554ffff6ffffff3f6fffffff3ffffffffffffffffffedfffffd7fffff3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 261 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 261 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 261 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 261 then wireAt i else 0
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
  | 6 => 32
  | 7 => 865
  | 8 => 705
  | 9 => 40
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xeded1784e5fd9c61e07838fcdcab9879d8cc6918cdb7d596c69217b8bb431585bb1a9dbfb418eed9b06512e1a8a174e09bd598649b42f618895c6f8577612cc2745c7f2173ea21566b4a15b0608204ad57a1d9da4eecd6ce3f9ad23335610952244b9d6f1c4975ab1ab30abe1a1595ed19d47db2177d525a09ddfaeb0998780c
  | 7, 0 => 0x13cdcef513b644a2137d159a13525e14133996d812dfbd1b12a578e8124735061234946b12344f22120d0f3e11949130116af1411101aadf10f0ded7100754e30f944e600f86a1250f5ad0bb0eeb83030e5432af0e02eb100d683f020d2eb4f20cf472090c51f0e90c33e2950bab3c220a91bd830a899ff40a74d4000a5779500a35e04f09fc4ace08ff05a50891d3ec087b508f08756717076ca8b5072b8fbc06a874ac067b72fa0609641005ea760e0538722e04c274a203a59d55039d8bc80352193f034829b802d6b59702c0323a02af43b6029260bc0285c8da02225ac901dfd2d501d9bbc60173efe301701e9d01452fa900ed565700bfa29700957acb
  | 7, 1 => 0x2409cb5223c3d3e623bd7fd62378220f236e290823622185231151c2222cbc9921f97daf21c1e7cd219409bf214186472132c337211924c520d7c66920bfad6f20ae5540208cfc25205b4efb2014f6c62004a7f2200418631ff503dc1fd917271f83d1e61f70f68e1e8d2ca81e4eeabc1e40eba91e15127d1e106b711caf01861c71e4881c1b4f211bf5e1041bf30c731bc4a2331b8667f21af41d9e1a57d96b1a49899d1939f47c1931313f1910df2a190d62d619011df918fa93691885cd541874ded0181c0ca3179f56e0177db4111779615f17496375170b0b60168c0136166030cc163044fe16266467152450981515ef1014a27132143cdd4213db80c4
  | 7, 2 => 0x35d2ac59352a871633e68d3533dc524a33c7430733a2557d33a1d4ea338ca33332b0d2f13269850132607e9c31b8a78d31932a863154b121312906ef30c1874830be633530ba657c3061e1e030166e862f3605002f30353c2ea2529b2e51cea52e2d98992dc2b55f2ceadf432cbc75032c46766c2c2916912bd80c312b87e9732b7c21eb2b0f830c2b0e75fe2ae9ebb229c92c4f29b90324299da0842993a3d42931c0292907653628e7344628d519c928727a44283e1289278b7ca527658a05274f2814274327e3272ca486272670ce27240e7a268b5817265d76572604191425c10396259602d12592bbe82559c8a324a81ff22498f403245a8f7724510b1c
  | 7, 3 => 0x4b4b224f4b1ddb444af7ca634ad913654ad4bf8d4a80849f4a39e4714a386e6c4a2d75e2482c689d47fa249147e3a13447b536f4467018b6461875a54610c55146007c0b45c7f056459003fa45553f88453a48094434ab20441b814543c02be142b07a5d425cbab840ec952a4061a006402e194f4027f33c3f9658e93f8ec7693f61959f3f5170263f0ca2f23f0028873eb5fbe93ea2494b3ea0d5ee3e9ab4e33e0eeced3e0109173d6d90453d53b7463cf23fa03cd24bcf3ba5b52b3b8dcaae3b24764f3ad32eb03abf5c353a7021c33a12801f39f0f12a39ab11f4395d73d23927368d39092d6238ed7a2d3823a33e36e9b4de36c814c336823e553652973f
  | 7, 4 => 0x5f57bf115f4173ee5e5e39bd5e2af37d5e248cf35e21f32a5e087dba5e0501665ddd122b5da93c4e5d89450c5d6247a95d557ca95d448e255c6f7e7f5c6f06355c19f3645b839fc65ae63bb05ace75935a3f1ea55a1bef285a18f8a05a08ae9e58ff5b215821f3d657105f8756b3e7e056650c9955e5f96d55d15a3455170b4054c5c3a154bedd22548a745e547e3fb55463fdb553fc49d053f4d4285392541d5339be9452936dfc522f72ed51bceae651755fe35127d96850447e7d4fdfb32d4f594f494ee0995c4ecbfa234ea8df604deb8f024deb255e4de93e584dd2f6ac4d8ff10f4d3320ad4cf7253d4cdeec904c3562914bf7bf074bda97b44b94d3bc
  | 7, 5 => 0x71d8735771d1ec5d71bb6861719afeef7165625d710571fe70fb7b2b70abd6ca708f8134708c04e0703e3a6a6fe18a426fdf32616fb99b076f4ed3d16f0905f06ed9ebf36e295eb96e0aa3406de78ef06d95e93e6d7d4e1a6cdf75ad6ca2f2a26c5f0b096c55282c6c0ff19b6baec7116b7ca9fd6ae472906a5d6d8d6a24140c69fc764669a3cd40698a675c6889e0736875f8cb68619d0b67f8662167f50e07679e922067828600675cdf6966c92d0466b778b9662a61c7653df48664e4a61b63e0daa363686534630a18df62d1bbfe62ccf2c46285074b62551a03614187b8610e0eaf60da198d60c2b5c860a9d6ec604f0b6d5fc3ccf35fc39fa05f6cf897
  | 7, 6 => 0x8645f255861c2e0f857a9b80851dffa6845e76be83bdb7d78395fa12836a643882f8a7a782688dbc8255a15a81c1eef580b06233809a22397fcbd2357f40e1fe7f16c98d7ea358697e7520ea7e36f1407e0913087deab6337d31c4957cff4c067cf9946c7caee35a7c8e66227c3625d37c06d0a07bf5e21c7b2246947b205a2c7af61b53796f7775794141fd7929a6147923b56e78cfeaa478c5c47778b16541789757187856e101785591a8776d562d7703b2f7768856e27635c7567609b9cf7567283f752d1ab174fcac3d74f0820b74d11cd3744c28c07431295d73dba24373a2ad4573405c567318b350731551ac72562a0c72395a88721be5d972198944
  | 7, 7 => 0x99d39a8b999572f698ede31198c5d58397bb0c7996ffd3bf9667385795e0fb97957fab219539aad99472200c9329b46893023c1b92d2e28792ce3a7a92b8edad9254013c919a97cf9181ae30915e8e9f912e8947912d01219110daea90faa97290c20f4b908c724c9063591e8f3183018f212ce38f0716dc8ef38f198eef412e8eec82708ee289038e9086588e6aeefe8e344ac88d32f1478d321c798ccaae4e8cadea3e8c7cc56f8bcf54e98b4ea12b8b4205528b3cc0398afb01f28ab372f48a6c67b38a5d4af88a4be14e8a36db3189a81592894eb3d18949df0988de689b8867a2bc883a1e28880948ff87e642ab878029b287658eed868ac88b867a8758
  | 7, 8 => 0xac65e7a8ac523555ac2d1129ac132a3dac124d99aba21d90ab739c09aafffa6caa64e193aa5056b2a9de97f6a8c8c70fa8b65b9da8b2df49a84c7657a7df69cca7beda6da7bc976ba6f2a527a6d67604a6317da9a5efcd55a56db6dba4dddfcfa4c9cd0ba497090fa44775c2a3b4049ba30fcab5a2ed63c6a2d4b0bba2c5ab50a278eba3a21bb82fa1bba7cca0b572eaa06a69f0a016c197a010f3e09ff356169fe99a059fe06cda9fd19a899f73db939f2c1d989f0c4dd99ee8402f9e103f359d693aad9d577f529d4562d09d1992669d16f8909cd608989c5450049be8896a9bd756da9b92527f9b7b2b2e9b16581e9abf43489a383f6a99eba47299e6ba95
  | 7, 9 => 0xc03691f8bfdddbd3bfd91259bfc28efcbf40bc43bf198673bdefb319bdc78934bd67066dbd339cbebcaeb2babc9c0c5fbbeff342bb34bab4bace1b3bba8f6825ba8a9739ba28122bba1b9cc9b9b0e6b0b99e9bd5b9042b79b8d73c9cb89f86c5b89a4bd5b8980e8cb88be143b846c6edb806e104b78e6097b777c4cfb7743eb8b6c626e1b69bac16b5d52153b5b8f130b57b861fb55bb435b50de9bfb50a61c8b4b13997b400a480b34acaf8b30c7f63b30afdeab2e6f780b2df2d80b2b73e45b20a6775b1ea7882b1d7143db16a41a4b12eba5eb0d83faaafa095e0af52cb6aaf478306af39fd97adcb1738adcaebecadadf519ad78068bacc4bd5cac9d4b7e
  | 7, 10 => 0xd3e17c61d3cffe8dd3c5372bd3bf3db6d3bef083d3628d8ed2f411f7d202a09cd168923cd0dc7e4fd09f043ed04e8caed0463fbbd01e5080cfe00e55cebd5b67ce9ae0cdce85770ace4da72fce2061b1cdf784aecda6858acd3d5fe9cd277a05cc669e25cc5d2d7dcc478247cbd1019bcb82671bcb761153cb214f4fcb03894ccae3e5e9ca63322bca427d5fca413250c9544dabc8e78e14c7778c84c7383d11c6ac3bd8c57678aac56630fac5411131c4a4259ec470b142c465a25dc45e17b7c3e0e389c3c6c763c3af1d8ec3aba13ac3418c63c33ed08dc28f7a3bc1ef4465c1d8c557c18604b2c1816788c1609695c12a3f9ac11c134cc0f11e14c04b1454
  | 7, 11 => 0xe668c321e5eb0704e5e99108e574d706e4ed332ce485ba91e44caa7be43dce63e38db4d9e2d72b5fe2c36058e2bad37ce293de15e27f78bfe23d0160e22c6feae20e9720e0f8803fe0c3e70de08e32fbdfcc4edcde966681de6f68a2de096a95dde30552dc9f5b07dc8abbcedc71d6f2dc185a64dbebb762dbdadf04db8b9fa6db57c61adb3a502fdb34f89ddb126aabdafe5c63d9ec8cf9d9df60e4d9c529f5d9521e35d8fdc39bd8efed87d8b3a6c1d888c4b4d8726130d7ef4a94d7c9d0fdd7b78622d7b762f6d74be65fd74b9fccd72631afd723b091d6d19409d6037abbd5882a16d545c405d53e2f9dd512fa53d4a2d4acd486754ad42cda16d40d082c
  | 7, 12 => 0xf766e720f70c3badf6d3a0f5f6be1b59f5ef30d3f5c285e8f5788333f53d71f8f4f61812f4e3d6c4f4c404daf498790ff4959a9af48dc47df4763a64f3e65ab9f367cc98f2d5091bf270447af264f621f25056e8f1e4bf45f0b3f493f0a4b23ff0970b03f043c8f6ef505835ef04a3ddeecfa477ee9f484bee616020ee573222edc161b4edb6af93ed853575ed828e9eecdf4bdaecc37b31ec0c0acfebbf6fd7eba62559eb8d1f50eb6ae469eb5b6847eab87239eaa74662ea5ac554e9f35729e9dfdecfe9d2a346e95de944e8da68f3e8b96856e89f477be84af824e835be74e7d97a98e7c77049e7911db5e776c717e6e25abfe6d02b6de6ac7296e6904ae3
  | 7, 13 => 0xffdf9f6aff5f177aff3d0c90feae8263fde618fefdacc1effd8d0b63fd3f6a72fcec1601fcd3c5d1fccf5712fc84f220fb3c0fc5fb3647f0fb15e084fb048442faf72a31fad5b815fa88a085fa71e1f6fa0eb0fff9ceb346f9b23920f9a9375ef8e60afef8b10098f88a04c2f84907b6f8029c7af7daad3ff7d7dc52f7aedcd5f77d9447
  | 8, 0 => 0x12034bf411aa665d1134d98b10fb98ac100ddd37100673930f8b0a810f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50d35e4690c773f860c5d09e50c0d30c80bfe0a830bb540450ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6091c8009090539cd089092cb088e2d4807db97c807a8ecb8076dbcc5074f5184072f7f9a072b442106f8520306e1b524069910f8068a0226068504fc05dedabf052a6dd704d92638048b09aa0455b23903c5ab7203adfa42036a1861034fb32f033360f9031a46c5030285c302b2e7c002364b0c0207384501dbcf0801203cb5011ae94c0109c30d00ddf2a3009a68d5006724390028e6e600274461001a2430
  | 8, 1 => 0x2a709c1529cf964b29c14690298a64c92946da27292cd5a028f77bf628e43b1e28d33cda27dc96a027700177265163082629e4ba2592bbe8254a64ef25050bbd24b741472406283b23d66c012386ef3922cbe4a52272cfa32227758f21f21be521d1e5fa21bca959216a7a5e209f67772073dbac20413c611f6c42e51f5f298b1f598dcd1f233dd11ebe6d631e4a28f41e4504de1dedaf2f1d6cc1251cf51ab41c8ec7671c726da01c4f9d401c4397801c21cf931bfa5e071a80a4a9190c087619056fde18d249fc18668b02182316f117beeb921795e897165c071915ecdf7b14d87607143b447a1398ef5013741cbf13172ba712afea60127e084312125046
  | 8, 2 => 0x44a1f9124424224d4340ea8c4210a9cf416d3a76416b83fa40fbaa5140c24e17404f1c0b3f565a033ef803273e95daab3dd234a33d79f0be3d4653de3d421e443cecc7523ceb48163c82caf53c72e43a3bef7fd43a3de66b39def1f938066d9637839df3375cae6736703f8936650291360b263135758c3a351f4ba5351f28e73517af4534f241283415ef49340a2dc333fa8a6f331bd8e2327bf0533271372f32624d2e321af598316461b031579351313616a930bd7041307e3de23061e1e02f6adf782efb36e42ee480802ecb0af82e8161812e5e87332d8fa4172d3767d92cb507312b7606152b6edaf12b6a57012b44983c2ae1f8ba2adb030f2ad6a384
  | 8, 3 => 0x5ab1743c5a659f515a4f1bf45a3189ca59ae2624587c40115843cc14583a9aa157fb0ff157273c375709eed656f6dacc56d70d6f563eb45255b0691a55802c59551bf51d54acda40547a381d546451005408293353af9a6d536d36bc52d9dbb352c7434052936dfc5288adbf5259d3f651e8ca485193eedc5169f3c25148bef55146eedb5132e2df4f47666b4f3dc68f4f23b3f54d654bd94d5b0f1f4d1f0d0a4c976bcf4c5c6bea4c3413564beff0934b8bd0864b1a6c944ad6c4c94a558d7649e3d24e49ae78a44982a83a48f2133348729a8747aa8650479eb2bf4729fcca4719203d460f73274601619d45c4a49d455186bb451304ac44cc331244bce07c
  | 8, 4 => 0x6ecdba586e9f6f316def1a866ddf9bf86dc9ac696ce1db266c3fb0cc6c2ba4d06be59fe46bd100ab6b70b38d6ab65cf36aad1ab569f7689d69f4777369a020e96990f250698745fb6929973568f2e2c1689a8b93687be4eb686b79bd67c38335679d2e7c670c27f966e9ba7566a83bea668492776673a3f365cf86ba65c297b665a071736589e6d0650d01856498198863e0daa362e4a82461ef8f4561c4ca0961ba2ea661aab76f619d587e615cecf9611f4c956119ebcc60e2837260de9ed75ffebdc45fdbcaf95f9c88fb5f0070025efb95e65ec4e5225e76f40d5d9313835d2be6265cd9d4965ccd19515c99a7b05c09abb45b642e405ad63cb15abc8ed0
  | 8, 5 => 0x82912c5381a0fddb81609163814eb243813494a080f8674380bf2f2980761e00800163fe7fd0a08c7fc58d287fb76cb07f4e6f717f3218677e64327c7e439ce07e29b6107e1a41d17e1902957d4fed507cd1c3137cc8d37b7be224367b4906297b34b1e67b0410d47a915ed17a4a86af79fcbc3979eed83c79eac4a479925e63796de2c77922f37978e8b0d5789c2ad678684b4e7824a81777f911f877666fac775fe21d7703944876f5200b769239d87610422375a33844757993917433b9e77432ac4a74202eff73f2d57473c806ee739aba4d737e3fee731551ac726882b6722f1a6071e3484c71d87357709007b37014b70e6ffb47d66ff842d26fe334a9
  | 8, 6 => 0x9abe4f199a24df7599f3538199eba47299e605dd99d191d899b0d3c29917c93398a02c33986b230f9856c76d980b978697c1956c97ac1cb997a08bf0973e175396c7ac3d969dce7695dafd7595a5e402948b2054946db52f9430861d92b76c1d9292db5692586433924c0e4492251e76919acc22916cbbed90bff9e990af3f80904481bd903fd50c8fd5b8278ea617348e8a72468d6196138cac0e998ca08ee28c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b313f378af104c38abc432d8a59084f8a2c30a9891d8b73890870db88f3d1a288d9bf08887fc317887d9a7e878f7c00869920c38679d8ee863e8dca862c0e7885a5fba684515c6283a7510f8366f5eb
  | 8, 7 => 0xb1835a13b12b8a76b0ba412eb08cb4d5afe6373aafb0dd90af29480eaf18598aaec60e88ae42d19aadb40031ada8e087ad512624ac905a35ac857047ac03c689aba80171ab8d39dcab8343f3aaab0016aa8f5ebaa9dcb0daa89c5e09a8836763a87d0737a873edcca854886da7b45779a7a52599a787170ba7451c10a7325707a69ea38aa637c91aa4df6420a4df4548a493f4f9a44f8f04a3bc95ada34944c9a2bcd0bba2b5914ca1f93924a1b7ccb9a1798e48a12d1aaea09fc588a0879d3a9f7083209f665d639e6b37349e57715f9d99e6009d7dd3be9d74f3089d5b9bb69d4346a79d1eedb49cacdeca9c2db8489be8037b9b2729919b2579739af4a614
  | 8, 8 => 0xcb0bf4d2caada87dca6f605dc9a9074bc88e04d1c85c2247c7b2b977c78ef939c74fc98cc6961c3bc665ab70c5abd254c57678aac4d96a24c4724e40c467ff31c401c7bcc3c94e1ec397ce49c1c961a3c1b2fdc6c1a17268c18d666cc0b1d38bc0277fcebeaa9bedbea0b357be46a967bde04f65bd29a123bcfc50b1bcb08eaabca76cc7bc61b383bc493651bbe65413bb73ec4ebb314856baf6b536bac7e909ba9d028bba6412eaba193071b95728e1b917cd8fb91526ddb8fca74cb89cf869b7687b7fb7304f88b6b87180b5f3d32ab4e46663b4ca53c9b3a73663b36f1e86b359fd8cb3030af2b2fefee4b2716118b270e6dfb1c7f7b8b1979858b1969067
  | 8, 9 => 0xe591dc4ae57b7d34e4f1973be48cb912e48b24f7e2b31bb3e2699555e1b418c1e10884fde052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df632782dd4e61d9dd2676c2dcdb46dbdcae7700dbadbba2db22e5a3da67937eda3e4308da3bba91d9ce1a0cd9997548d980a4dad953f517d94d664ed8a058a1d85dc771d7cb2525d76b586dd744e4e4d702bf77d6324223d56e1b5dd56a2110d553ab03d53e2f9dd513ef94d4e71ac7d4029aa7d395ba5ad2ef3c3dd2cc32a8d220727dd0a58c92d0a04b2cd0198869cf2bfc21cf2a06eacee4c0d7cdfdc547cd8669b3cd75390ecd6a2309ccf611f9ccb1442eccaea0ebcb9ed109cb61fcc4cb4a5d35cb1b126c
  | 8, 10 => 0xfea82cddfe9888c1fe2600bafe02d276fdae81a5fcfd74c7fc9a46a4fbfa4a8afbd7cab9fb8c9ad2fb7f6cb6fa8ae9a3fa3b72c5f98187cef8213c27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65a6128f5fca222f589f083f4ea3e47f4e5aef1f4d53b27f4a87c20f4873ac1f44cb708f2d76f2bf2cdd8a2f16dda4df1551f9cf110d2ecf0fa02bdf0cb414af06af465f062e301f02010b5efa22a00ef56e089ef463ff4ed4cb68ced235708ec49cb77ec02065cebba85faeb9a0147eb6e52dfeb693e5be9ece1f0e98d012ee955a311e945017fe90c618ae8518078e8083267e7b46f4be7919837e71ca81ee6c9add1e6b6c017e646e807e5b9d19ce5b3348a
  | 8, 11 => 0xff4ee851
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faac905a35aa179779a31aba40a11191f49222e77085e9baae7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe84328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf1240227957f715d5932113753dcd12859ef006b831c80542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xec20a409808000000000000c62024000063101200e6232409808009410481000c408240000651092000031020900000d810480000c62024000036041200003102090000000104410006c08240000000000030012820902001944248033840a0a60400360812026c1aa409808018c404803b0829026040063101200e621240981000000000040000082208000000000300000208820019442480000c420a4020000041104
  | 7, 0 => 0xc0710080081058808006a1aa404000000e1000001c051008018505880800c222a404001640e2020001c809008000a058808008282c4040000000005003188a90100000018410000002420000000000010021a409010000e0588080000014200000180a20100014829010000a1508080000000002000001210400000000010000a454804000ca284020000000005000000000280006404804000001c2000000000004
  | 7, 1 => 0x200054454804008aa284040000016102000002088200000000014000000000a0046481201000002088200000000008000702440400000141000020a6a90080012058808000000000a00414d4202000240b10100105204808000310240400069052010020a80900800c540480400c62024020000000002000000000280006028808000502440400048542020021a8610100105058804006c902404000490d202
  | 7, 2 => 0x28000e04880800000142080002905202000b28a10100006048808004082c404000385420100000050800000003841000000000080065006202000140b10100000028400000000000800018162010002c8290100000028408000b22a402000690520100328809008000000001400408a840400049052020000c091010018c454808000020220000028542020001c4090100188454808000d10240200460d5202
  | 7, 3 => 0x280000000008000000000400614162010030a0b100800000000080000014208000000a101000240b1010000000000000000142000003812202003288290100119150804000000000800405052010022a8a1008000a454808000710a404000001610000000070800000000001400caa0a4020000000005000000000280000048400000000000a00001051020001c0b10080000000010002a02440400350d5202
  | 7, 4 => 0x70800000a0588040086a0a404001501620200014809008001a204808000000000a00000000040021a8610100000050400000302440200000061040000c4a90100000000008008c1aa4040000000002000000708000000048400000502440200028542010030a0b10100006324808000002420800455142010000005080001843548040000000008000490120100000000020000002840000c62024020000000000
  | 7, 5 => 0xc6a90100000000014000d102404006510920000102091010000002840000000822080000000000000000908200054454808000000000200059052020001c409008018d41480400c622a4020000016100000240b10100000000008002c0244040000000001001a86a90080000048408000702440200000000020001c4a90100000000008008281440400165142020001c649010000010441000031024020036514202
  | 7, 6 => 0x22a8a101001050288040042824404003140a201000000908000181058804004ca284040000012104001b28a1008018543080800000242000000000002000240b1008000e41480800808a840200038d52020020a40900800c520480400000000080016012202002306a9008000000001000c282c402000000e1000032a071010005404880400408244040002854202000000000100000000000000d1024020005915202
  | 7, 7 => 0x1c051010000000001000648244040003905202000000508100000038408004090a40400614812020000009080000000000100000212200004140a201000b28a10080101354804000000000c00415012010000009080000000000140003014404000000000500000000010001945080800c282c40400000000010020a0b10100006038808000000000a00000c01000030a0b10080000424400002c0244040040416201
  | 7, 8 => 0x18a0b10080000000010006c102404004148120200024071010000000001000000000040000000005001026a90100000320404000000c2080002905201000348290100099450804004082440200464542020001c829008000010441000071024040004806202000000000000000404400002a02c4040063115202001028290080115450808002c0244020025412202002322a101000d945080800002282040006881202
  | 7, 9 => 0x5082000000000180000180200004551420200000848800000052040000ca00c40400028162020001c0510100105058804000d10240400160122020000c071008000e41480800c418a402000391520100000000010001241480800628144040000000001001aa091010000a150808000000000a000188120200000000010000602880800c41aa4040001915201001a86a9010000003841000070244040041416201
  | 7, 10 => 0x140910100181430804000920a4040000000002001022a10080000000014000000000c0000012104000000000200016414804006a1aa4040003812202000008488000194414808006ca28404000000e10000000000010001945080400c082c4020002855202000000000100105204808000021220000460d52020000c0910100185058808000000000a00049052020010242901000810388080042a0a4040000109100
  | 7, 11 => 0x4a08080185058808000000000a00000000040000000000000000484100082902402003141620200328031008000a058804000002c20000150162020001c051008000e150808002ca28404004248120200000000028010d430808000920a40200018162020020a4a90100081048808000d20a4040002854201001020b10080000250400000910240400414c9202000000000000000424400000001c200000180a201
  | 7, 12 => 0x20a6a90100000000014000000000800000061040022a8a1008018505880800002122000065105201000aa0b1010009945080800c418a40400028d520100000208820000e414808006ca28404003500a2020000c8a901000004044000000000008002050520200000000028019540480400ca20a40400000000050001c0b101000d520480400000142080000012102000000000280118354808000000000a0000041100
  | 7, 13 => 0x280000000014000000000000160122020001c80900801842548080000024200000000a1040030a8610100054058804006a1aa40200038122010021a8610080000000000000000000800651052020000000000800064048040040824404000000000400000070820001945080800ca9024040000101100000000000000000058408000502440400000061000000c0910080012414808000722a4040004915201
  | 7, 14 => 0x100019450808000502440200150122020010282901000d5058804008c1aa4020061416201000348090080189414808006a02c40400204162020000000001000001044100000000004004140a20200000000010000000840000000000020000000004000000000100099450808006a8a84020000000006000008088000000000010000000000a00350542020020a071010008115080800c622a4040000000002
  | 7, 15 => 0x248a901000c503880400000000000000000004000140b10100000000018000000000a00625052010030a8610080012414808000020220000001011000031882901000000000140040a2a40400038542020002c0910100000058408000001c2080000041100001b28a100801191508080086814404000000e1040030a0b1010001a20480800000000080020485202003086a90100000000010000000000a0000012104
  | 7, 16 => 0x1c8290080000038410000000000a00000000020031880900000580488040000014208000000610400000808800019441480800ca02440400350d52010020a4090100000000004000000000400350d52020000000001000000000100082814404000180a202000b28a10100000104400000001c20400000000040020a8a90080194404804000000c2000000041104000000000000019038804000001c2040003905201
  | 7, 17 => 0x28000e414804000000000c00029012010000007081000000000100003102402000640e201001022a101001183548040000000008000000000600328031010000a0588080000000002004350c2020000000003001944148080000014202004341620200024829010000000000000000000040000000005000142a1010000000001c004ca28402004645420100024809008010d15080800070144040000006100
  | 7, 18 => 0xa08000000000010000001420800000121040018a071010000e028804000001c20000000000040001c2a10100109204808000000000400000000050020a0b10100194204804000302c404000180e202000348090080000000018000d20a40400150122020001c40900801944148080003014402000000a1000020a051008019420480400caa0a40400001011000000080880001850588080000014208000000e100
  | 7, 19 => 0x10001a4148080000128200000285420100000000020000003841000808a840200614162020001c2a9010000000001000c2a184040000012102000000b08000000000014000002c20000150162020020a8a901000000000080000000002006150c2020030a86100800000000080086a1840400000000020001c0b1010001241480400000000040031412201000004a0800000000000000030144040000041104
  | 7, 20 => 0xc6a10100006204808000d1024040036081201000000000200081214808000000000a0003854201000140910100000058408000302c4020036081201000000000200000104410000000000c000690520100000000028010540480400ca00c40200028162010000009082001944148040000212204000000a100002020b1008000a0488080000000004000000610400024829008000000000400000000080000000006
  | 7, 21 => 0x28010d43080400000000080000012100000000508200054048808000000000400038d52010000c0910100101454804006a01c4040061416201001020b1010000e204808004082440200360122020030a8090080115450808000000000a00000c0100000000000100185430808000902c4040031481202003020b1008008115080800031aa4020065105201003188a90100000038410000702c4020004905201
  | 7, 22 => 0x1a204808000002c2000000000002000000000200000058400004090a40400000121040000080880000c541480400c6a0a4040063115201000a80910100000000010000000000a00000000020000000000800d43548080000128200000481620200000090820000e04880800c282c4020000094100000a80b100801810588040000000008002045520200000860810000003841000628244040002812201
  | 7, 23 => 0x28010d018808002a024402002545420200000208820000004840000052024020063109202000a8649010000000001000001282000000000000002306a9010000005840000828144040061416202000b28a1010000a3548080000000004000000000500000000010000025040000000000080063115201001b0409008000001841000070144040004816202000aa0910100000000014008c8a84040021416202
  | 7, 24 => 0x20010920480800c41aa402000280e202000000000200081058804000c81c40200000000020021a071010001a41480800000822080000000002000000000080000000010000000000a0061416202000008088000012058804004a82c4040020454201003088a9008018543080400409a84040000000002000000000380006028808000000000c0032416202000000000100000000008000002c2000036514202
  | 7, 25 => 0x3188a90100000000010008c8a84020035416202003108a90080000000018002c02440400000000040030286100800c541480800828144020000000005000b28a10080000058400000021220000000000060000000000000d5150808000001c20800000121040001c0b10100000000010006a82440200000941000020a4090080105028808006a0244040000000005001020910100000000000008c8a84020000000005
  | 7, 26 => 0x1c2a1010001945080800849024040000000002001028a90080006058808000001c2080046481201000320710080055414808000d20a40400028122020000000001000000000100000014200000000000000000000000000002841000000822080000084104000240510100000000010004ca28404000000000500000070810000000000400c682c40400414162020001c8290100000000010000301c4040061416202
  | 7, 27 => 0x16102
  | 8, 0 => 0x50808000005840800000aa204000000000000000070810000002840800000a82040000000004000008288080000000004000000c2040000000005000008688100000204408000020a2040000054101000002088200000000000000010220200000d5102000000000080000048404000001c2040000000005000000908080000414408000000c2040000081102000008088080000430408000000c2080000109100
  | 8, 1 => 0x6488080000028408000002c202000000000000000000020000004840400000a8202000000000100000000010000003840800000000080000000004000002088200000058408000010a20200000000010000009080800001504080000024204000000e102000000b08100000038408000010a204000001210000000808808000000001400000000020000054102000000000200000000010000000000a0000000002
  | 8, 2 => 0x508100000000000000021a202000010110100000408810000000001000000000000000016101000008288080000204404000002c2040000109100000008088080000350408000000000a000005410100000050808000003840800000a8204000001610200000050820000000000400000000080000012104000004088080000038410000022a2040000016101000000308100000430404000012a2040000114102
  | 8, 3 => 0x908100000430404000001c204000000000200000000020000004840800000242040000000000000006a08080000404400000002c2040000000004000000508100000000010000002420400000951010000000000000000184080000000002000005410200000648810000000000800001022040000081102000008288080000000010000022a204000000a101000008a0808000021440800000242040000109100
  | 8, 4 => 0x908100000000010000001c2020000016102000006a8810000005840400000a82020000101101000008a8810000003840800000142020000000000000002a0810000041440400001022040000000004000002088200000424408000020a2040000016101000006a08080000028408000000000000000811010000082880800003244080000000000000010510200000000020000015040400001aa2040000109100
  | 8, 5 => 0x70808000005840800000a82020000109101000004088100000414404000000c202000000000600000070810000002840800000000040000000004000002a080800000000080000000002000000a10200000000008000041440800000000000000000005000000b0810000004840800002182040000054102000000908100000000008000001c208000001610100000090820000000000800002022000000016102
  | 8, 6 => 0x7081000001504080000014202000000e102000004288100000000000000022a202000000a101000000508200000000010000012a204000005510200000030810000020440400002182040000081102000008288100000414408000000c204000008110100000090810000035440800000242020000016101000000308080000154408000020a20400000c510200000000020000000001000001922040000000002
  | 8, 7 => 0x1420200000d5101000000000200000404404000001c20200001051020000040881000000000100000228204000000000000000808808000000001000001a8204000010d102000000b08100000000000000001420400001011000000082881000000384080000000000000000a101000000908080000000000000000c202000000000000000070808000040440400000000080000101100
  | 8, 8 => 0x200000000000000002c20200001051020000000001000000584040000000000000000e101000008088080000214404000000000a00000000000000007081000000000100000000004000010d10100000000028000040440000000000000000012102000002a0808000043440800000aa2020000000002000004a881000000000140000000000000010c102000000308080000018408000000000a000000a104
  | 8, 9 => 0x90810000005840000000242040000006101000000000200000000000000001c2040000054101000000000200000038408000010a2020000094100000006288080000000010000000000c000000e100000008a08080000000010000020a2040000081102000008288100000000008000000000800000c9102000000000200000028408000010220400000d410200000030810000000000800002182020000101101
  | 8, 10 => 0x70820000000000000000a820400000161010000000002800002544040000128200000000000400000000000000041440800000242020000000001000000308200000254408000000c2020000006102000000000200000434408000021220400000000040000007080800004144040000024204000004110400000000010000000001000000000000000000000000000b0808000000001400000242040000000004
  | 8, 11 => 0x50808000035040400001aa2040000000006000000000000000038404000001c2040000012101000000000100000048408000002420400001051020000000002800000584080000102202000005510100000000000000000000800000000000000000000000000b08100000038408000002c2000000054102000000708080000018408000002c20200000c910100000000000000003840800002122040000105102
  | 8, 12 => 0xb08100000424404000000000a000010510200000408808000000000800000000000000000005000000000200000038404000020a2020000012104000000000000000048408000018a20400000000000000040880800003144080000000008000000e102000004288100000058400000002c2040000115102000006a88080000424404000000c2020000000000000002a8810000000000800001022020000081101
  | 8, 13 => 0x908080000000010000012a202000000e10200000090808000021440800000a82020000109100000000908100000204408000002c20200000161000000007080800004144040000202200000009410000000000020000015440800001022020000000001000008288080000150404000000c204000000a1010000040880800003544080000024202000000000000000408810000002840800002282040000105102
  | 8, 14 => 0xb0800000000000800000000080000000005000002a08080000000014000001c2020000054102000008a88100000250400000000c20200001141020000064881000004144040000102204000010510200000090810000000001000000000080000000004000000b08080000038410000000000a00000d4102000006288080000028408000020a2040000000001000002a0810000005840000000000000000006104
  | 8, 15 => 0x28000000001000000242080000000005000000508100000028408000000c202000000000200000000010000000000400000142000000109102000006a88080000018408000002c202000000a1020000082881000000000000000000000000001210100000000028000003840400000a82020000101101000000b08080000250400000002c204000000e101000000908100000000010000000000a0000016102
  | 8, 16 => 0x280000000000000000000800000061020000000000000004304080000014200000000000000000828808000000001000000aa20400001051020000086881000000000000000000008000001210200000000028000000001000000000000000006102000000708080000214404000000000a000000e100000000000000000414404000000000800000c910200000000028000000001400001022040000055101
  | 8, 17 => 0x8a0810000005840800001aa20200000000050000009080800004144080000000002000000000400000000028000000000800000242020000016102000000b08100000414404000018a20400000000050000007081000000000100000024200000001610200000050808000003840800000a8204000000e10000000828810000000000800002122040000006102000002a08100000018410000000000a0000114101
  | 8, 18 => 0x30808000041440400001a8204000010110100000090808000031440800001022020000000004000006288080000000000000002c20400000121010000009082000000000040000024200000000a10400000000020000015040800000142040000000004000000908080000000014000012a204000001610200000648808000000000800002022020000000004000008688080000414404000000000c0000000000
  | 8, 19 => 0x280000000014000002c2040000054102000000508000000048408000001c2020000000000000002a081000000484080000000000000001610100000070800000000000000000242000000000001000000708080000038400000000c2020000081102000000508080000000014000000c204000000a1000000000001000004244040000014202000010510200000408810000000000000000000000000000000
  | 8, 20 => 0x100000314408000000000800000000000000062880800000484080000202202000000e104000000b08080000038404000001c2040000012102000000708100000414404000000c202000000e1000000000000800004144080000000000000008510200000828808000002840800000822080000101101000008a88100000018404000020a20200000000050000000002800000184080000014204000000a100
  | 8, 21 => 0x908000000000010000000000200000d410200000050808000045440400000000000000000004000000908080000048400000002c2040000000001000008a88080000204404000000000a000001210200000000000000000000000000142040000000000000000000200000028410000001c204000011510100000000010000002840800000000000000105101000008488000000434408000012a204000000e101
  | 8, 22 => 0x1
  | 9, 0 => 0x800000000080000000002000000000200000000020000000000400000000040000000002000000000100000000004000000000400000000020000000002000000000080000000004000000000200000000010000000001000000000020000000001000000000100000000000000000000200000000000000000000800000000000000000008000000000200000000010000000000000000000020000000000
  | 9, 1 => 0x800000000040000000004000000000100000000010000000000800000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 5 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 7 => checkCutEntry dom_93 roots_93 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 555 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 555 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 313 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 313 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900914765309797540183408640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110011__k11_aux

theorem PEqualNP.Outside.V_meta_110011__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900914765309797540183408640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900914765309797540183408640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110011__k11_aux.upper, PEqualNP.Outside.V_meta_110011__k11_aux.lower⟩
