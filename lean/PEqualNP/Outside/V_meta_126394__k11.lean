import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126394__k11_aux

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

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0x5555aaaaffff00005555aaaaffff00005555aaaaffff00005555aaaaffff0000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0ff0f00f0f00000f0ff0f00f0f00000f0ff0f00f0f00000f0ff0f00f0f0000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x55ffcccc55ffcccc55ffcccc55ffcccc55ffcccc55ffcccc55ffcccc55ffcccc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcfcccc0fcfcccc0fcfcccc0fcfcccc0fcfcccc0fcfcccc0fcfcccc0fcfcccc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x5555eeeeffffcccc5555eeeeffffcccc5555eeeeffffcccc5555eeeeffffcccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x505fafa0f0f00000505fafa0f0f00000505fafa0f0f00000505fafa0f0f0000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0ffcfccfcfcccc0f0ffcfccfcfcccc0f0ffcfccfcfcccc0f0ffcfccfcfcccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x5555aaaa55ff00005555aaaa55ff00005555aaaa55ff00005555aaaa55ff0000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x5cfcccc05cfcccc05cfcccc05cfcccc05cfcccc05cfcccc05cfcccc05cfcccc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x505fefecfcfcccc0505fefecfcfcccc0505fefecfcfcccc0505fefecfcfcccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x5555eeee55ffcccc5555eeee55ffcccc5555eeee55ffcccc5555eeee55ffcccc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x505fafa050f00000505fafa050f00000505fafa050f00000505fafa050f0000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0ffcfc0fcfcccc0f0ffcfc0fcfcccc0f0ffcfc0fcfcccc0f0ffcfc0fcfcccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x505fefe05cfcccc0505fefe05cfcccc0505fefe05cfcccc0505fefe05cfcccc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_49
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (1, 33), (49, 17), (32, 33), (32, 48), (49, 33), (49, 48)]
def r1sG : List Nat := [0, 1, 1, 49, 32, 32, 49, 49]
def r2sG : List Nat := [16, 17, 33, 17, 33, 48, 33, 48]
def mpG : Nat := 0xff
def pool6G : List Nat := [54087346294800]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9db55f623f30a6e12b9adeed
  | 3, 0 => 0xffa06c4cec0aa4582e2d95e12b9adeed193cfbdb
  | 4, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300000000400040004000600020002000240004000c000c000300000003c0000000c0002000200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb208882
  | 3, 0, 0 => 0x1a23c61e34c104603
  | 4, 0, 0 => 0x18c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831ce3737c8c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4a15eab54ab54
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_49 == dom_49) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 5 := by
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

theorem low_49 : Lower dom_49 roots_49 goal_49 5 := S_49.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(0, 16), (4, 36), (20, 16), (32, 36), (32, 48), (52, 36), (52, 48)]
def r1sG : List Nat := [0, 4, 20, 32, 32, 52, 52]
def r2sG : List Nat := [16, 36, 16, 36, 48, 36, 48]
def mpG : Nat := 0x7f
def pool6G : List Nat := [57398816411664]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbcd7dd14
  | 3, 0 => 0xc85720768dc8e6ba62972e651b5e8d630a98ef7101e72fcb
  | 4, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800044000000462002200220001000100010001088008800000000400040004000620000002200010001000100000
  | 0, 1 => 0x10001000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148314733143346351433123
  | 4, 0, 0 => 0x3143
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe6fe66f067264
  | 0, 1 => 0x60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaabfaaf556aaa
  | 0, 1 => 0x2a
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
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 5 := by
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

theorem low_52 : Lower dom_52 roots_52 goal_52 5 := S_52.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 3), (1, 17), (8, 10), (8, 24), (9, 11), (27, 11), (25, 17), (27, 19), (25, 24), (27, 26)]
def r1sG : List Nat := [0, 0, 1, 1, 8, 8, 9, 27, 25, 27, 25, 27]
def r2sG : List Nat := [2, 16, 3, 17, 10, 24, 11, 11, 17, 19, 24, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaeebf789
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00a0a0a0af0f0000c0c0c0ca000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0fccf80a80fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf03ccf2aad50c0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (4, 6), (8, 10), (8, 24), (12, 14), (30, 14), (20, 16), (20, 22), (30, 22), (28, 24), (30, 26)]
def r1sG : List Nat := [0, 0, 4, 8, 8, 12, 30, 20, 20, 30, 28, 30]
def r2sG : List Nat := [2, 16, 6, 10, 24, 14, 14, 16, 22, 22, 24, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecbe9476e17a4c91c84f0f71ad69f7795863723657ad957e4e4a92bb3f66265807735b39
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000154015402828000050005000aaaa000141414142222222244004400
  | 0, 1 => 0xaa00aa44444444282828280005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x321b436214362a4361946218437214365143241432104
  | 5, 0, 0 => 0x36214
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe40e78fc0e60fc0fe4a40a40
  | 0, 1 => 0x1875bf01b03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc10c78300060f92364b6d868
  | 0, 1 => 0x387492c9b06d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 0, 2)] (by decide +kernel) (by decide +kernel) low_49

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (1, 33), (4, 36), (5, 37), (20, 16), (21, 17), (49, 17), (32, 33), (32, 36), (32, 48), (49, 33), (52, 36), (53, 37), (49, 48), (52, 48)]
def r1sG : List Nat := [0, 1, 1, 4, 5, 20, 21, 49, 32, 32, 32, 49, 52, 53, 49, 52]
def r2sG : List Nat := [16, 17, 33, 36, 37, 16, 17, 17, 33, 36, 48, 33, 36, 37, 48, 48]
def mpG : Nat := 0xffff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x701ec6ec3ddc1e4c360edae12f79f196
  | 5, 0 => 0xc718bdfc77ec0a576f7e33ba4b506e3342547b2634e74be6
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00000003300000033000088008800cc00cc0000000330033cc00cc00cc00033000000000000c000c000c000c22002200220022
  | 0, 1 => 0x3300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10844761546154432104
  | 5, 0, 0 => 0x762105071084376105061044761085761045
  | 6, 0, 0 => 0x76104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff80f8e068ff007fffe0f880b07868d6
  | 0, 1 => 0x71f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff1cc4e329f700e3ffffc400321829d6
  | 0, 1 => 0x3b1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 12
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbba17ddea0d9de9deeda3dfd0f2582fcf1e7bb9c3d1acaea456bc0b9736108a6c2657a5531db19e3f8abb8130c22fcb
  | 5, 0 => 0xefae9e0ce28df28bd6ebbf24ac23ff76a9f456bea7355e989f0353f59c09c6a78c308bbb8ae29d82531db19e4e565e094757feec43ca2f91327f83aa218c661015d5e500
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x185100061000a100061010a10100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5ac31b408
  | 5, 0 => 0x1860300361b0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (4, 6), (4, 36), (20, 16), (20, 22), (54, 22), (32, 34), (32, 36), (32, 48), (52, 36), (54, 38), (52, 48), (54, 50)]
def r1sG : List Nat := [0, 0, 4, 4, 20, 20, 54, 32, 32, 32, 52, 54, 52, 54]
def r2sG : List Nat := [2, 16, 6, 36, 16, 22, 22, 34, 36, 48, 36, 38, 48, 50]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 18
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd7caa52e9d5afa4e5cc79c8931742597fec2af27f1611307d22532a69e66aa0699b91185a48b5da59976d4f580e184253b4dead3fcfae593099d3e627cf7a1621c0a5702107902d
  | 5, 0 => 0xff2f4bbff5222b96e1d84cacd19745bbb2cf278fa56c3aed9f5e47599ac8fd7985bd89af5d3dccc23870716c0ee9ea8c0784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa800a80088008954015401540002a80000000000050005000500050aa000000aa000140014000000002200220022002205000500050005
  | 0, 1 => 0xaa00880088008940014001400002800000028000000000000550055aa00aa000a000a00015400000154000000028002855005500000000
  | 0, 2 => 0xaa00a000aa00a014001401540156a80280000000055005500500050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x44da1419032488c81480c4141840c443c64440dc14189a142054c458c20419c8244040a419029440ce44314814188204
  | 4, 0, 1 => 0x2082a458c814
  | 5, 0, 0 => 0x8190205020610220640b1408205480190414320640aa0652055032054a8190415820640aa06468540320588898c815
  | 6, 0, 0 => 0x40c814
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf103ff0f103c7cf1c3c40a100383
  | 0, 1 => 0xf103c70f1c003fff0c38f00f3fc0
  | 0, 2 => 0xf1f03bff103ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7b7ffac800d6cc9c8d08a397293
  | 0, 1 => 0xeb94d680180077fe6cd8d0193f88
  | 0, 2 => 0xfdfb2f7fc23fec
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
  | 4 => 6
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc154b64fbd9da288a3d5e39286e9c2f8804afdb76182df8b
  | 5, 0 => 0xe8206d5ccf0cd7f99f7c71e19f2d00d686e9c2f8359d7af4165a03e51198c2390b24ce3b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10002100000000610080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4688
  | 5, 0 => 0x2492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (1, 33), (8, 24), (9, 41), (25, 17), (49, 17), (25, 24), (32, 33), (32, 48), (49, 33), (40, 41), (40, 56), (57, 41), (49, 48), (57, 56)]
def r1sG : List Nat := [0, 1, 1, 8, 9, 25, 49, 25, 32, 32, 49, 40, 40, 57, 49, 57]
def r2sG : List Nat := [16, 17, 33, 24, 41, 17, 17, 24, 33, 48, 33, 41, 56, 41, 48, 56]
def mpG : Nat := 0xffff
def pool6G : List Nat := [62917933273104]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 6
  | 4 => 32
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x60fbdf59451106144494ea2431510cd623f1a73a01665b5b
  | 4, 0 => 0xfe26ac2bee8da6d8ed15e3d2e0288d13d9909b02cc114500c9032eccc4418df9ad6b859cac677e0aac632236abf3c296a80497a8a7fd4cff974c3b4c9009c98a8e9206847e72f9f3773732b975daf61a71894b8f6ee98a775ee6b0f43662dcf13587c8682b97def72a8e7b961ca456f7128a9dd01065ad290fad05b205f0f84a
  | 5, 0 => 0xfda35008ed8a1f23e4690f30e2441e89c7c704b3bc812ecc9f1f72ba7e4193966d2d5b4b5ffe5a234c0dfc713c254b2d3aad88272f6cb821
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808080808080b030303000000004040404040c040e0202020200020000000000c0c0c0f03030303000300c0c00000c0c000202020202020000
  | 0, 1 => 0xc0c0c0c0808080b0003000300030080808080000000101010101010101c040c040c040c0400030300000303c0c0c0c0c0c000303000003000000
  | 0, 2 => 0x808000008080003030300030003000000000000c000f03000000000000c0c08080000000303030301010101c080c080c000c0101010103030303
  | 0, 3 => 0x30302020303020200000000808080b00030303000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc451a42434a0e66094c241988203
  | 4, 0, 0 => 0x71daa40c4ed43056c44d1c740182430b9834305c04985c74905cc4118ea43062740b8f04785cd40b9ac4488274305674
  | 4, 0, 1 => 0x305074104e3471d434369d743070740b8f94360ea4905c741182c41182440b9b743398a4358274304f54304e44104ed4
  | 5, 0, 0 => 0x171c6860b8ed57982e3a982e3b14c171d4a0305cc4005c76a182e3dd5260b8ea6d05c75305c71a804609d00671d4860d1c75
  | 6, 0, 0 => 0x305c74
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4f6ff401b0fe4f000bffff8e4e0e4e0
  | 0, 1 => 0xfff6b8b8e4401b09bbb91b1fffe0e4e0
  | 0, 2 => 0xe4e0fcf80007e440e440ff49fcf81bbf
  | 0, 3 => 0xe4f600b6bbbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d76ff14d2eb2d1400ebff9cd2eb2d76
  | 0, 1 => 0xff76b8982d14d289fa992d14ffffd288
  | 0, 2 => 0x62fa980063d200ff14ff9dbd9cd2eb
  | 0, 3 => 0xffff0062bd9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 2 => 1
  | 3 => 7
  | 4 => 22
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x73674d3e
  | 3, 0 => 0xd4f709b9c56dc9ecc16d97a371894b8f3f9f7e63335b47301879b117
  | 4, 0 => 0xea582277da906242d01b7e88c82f8071c6bdbd1ca6d57b199f92e9e59d862a239311466992535fcf8ddc8f11870d5f35792618c769aba3235c6408e751ef252d4b3af45d43e8b3663f024cd5348d691b0539b89004cbdb57
  | 5, 0 => 0xeb1dce78e0a8eabeb301d67ba81ab3c3861926d85fbb00714b3af45d3511aa232a9cc66915c724c60b8640c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2840000021000001840204802000e2008000080100000000020006200801008021480200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x6454321
  | 4, 0 => 0x3779333994489488344473
  | 5, 0 => 0x33333333333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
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

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 3), (1, 17), (4, 6), (5, 7), (8, 10), (8, 24), (9, 11), (27, 11), (12, 14), (13, 15), (30, 14), (31, 15), (20, 16), (21, 17), (25, 17), (27, 19), (20, 22), (21, 23), (30, 22), (31, 23), (25, 24), (28, 24), (27, 26), (30, 26)]
def r1sG : List Nat := [0, 0, 1, 1, 4, 5, 8, 8, 9, 27, 12, 13, 30, 31, 20, 21, 25, 27, 20, 21, 30, 31, 25, 28, 27, 30]
def r2sG : List Nat := [2, 16, 3, 17, 6, 7, 10, 24, 11, 11, 14, 15, 14, 15, 16, 17, 17, 19, 22, 23, 22, 23, 24, 24, 26, 26]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 8
  | 5 => 44
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecfe4476ec0de74f9c7e704794bd5f097b3a4f7f752abc2b735597b115700f0c
  | 5, 0 => 0xffb7b773fd51d08bfc8b13baf5573c97f1e8da02eea19148e42ed18de416ac97d33acc35ced2532ace52c4facd39c9f0cb163d1ec886b245b81ad043b132508bafa8c7728b2aac9d8a5ce42d86ee8198867e55407f95d5887abe023c76fa7d506c6f13c165463a1e65168de85e2e0e305c1665ea59563ae4552de632526e3f6d49cd86b0472e25f739ccab942bfe5f4f27b9bfe12515df9724d0b50a1eb997e30cd6e0f70726d5300642af3405368859
  | 6, 0 => 0xf178adaaea902df2e5b85aa6e39fa026d5d7a2ceceef2316b41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b89b3f04d7f5dffb962f72036599be9b2258c480e1e29e5df090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000fa00fa00f0f0f0f033333333ff000000f0f0ffffccccccccaaaaaaaa
  | 0, 1 => 0xff00ff00fafafafafff0fff00f0f0000fa0000000000fffffcfcfcfc05ff05ff
  | 0, 2 => 0x5050505cccc0000ff00ffff0f0f0f0f00ff00ffffccccccffffccccfafa0000
  | 0, 3 => 0xffffff00fffff0f0aaffaaffff00cc00aaaaffffff00f00000ff0000f0f00000
  | 0, 4 => 0xffffffffccffcccc00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1cd18140c100c41cb141418504a41c918141c504841c614440c20404
  | 5, 0, 0 => 0x1c338505473d800451ce1414d4748f14051cf1415d513c558051d514101470c101453c5004294704051351d20c5014f38504a51ce18505510c504051cf40505473c93815
  | 5, 0, 1 => 0x78314101473c100c51c3601014760101351c505d4d4770504053c505b294f08100a50c504029450404ca53d8040294734f38151da141014714101951c314011471401135
  | 5, 0, 2 => 0x718505073ce14451c504089473c505b51cf081014f04050a51cf14175473c614151e1160015514100a57c314101473c01145
  | 6, 0, 0 => 0x4473c504061cf0c504061cf141013600f14100a57c73c504067873c504061cf14180061cf24504060073c500450073ce14151cf14100461cf14100a60073c101451e13c504061cf14158061cd3c50406
  | 6, 0, 1 => 0x70c5040500714101350073d80405
  | 7, 0, 0 => 0x73c50405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc803f33f00af3f0c0cdcdfffccc802bcfdffcc8c8016bab2c
  | 0, 1 => 0xfccff03ffff3cfffffc1430200fccc800000dffefbf8c00cc0ff
  | 0, 2 => 0x30f323200fccfffd4303cf03300fff33200fffc803fff200
  | 0, 3 => 0xfffff03fffe305bfacfff332005aebffff33e000330002bcf000
  | 0, 4 => 0xccdfffccff03323200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0228003f000f0f0c0c1c08af0002003c3f75cf8fdd42bab2c
  | 0, 1 => 0xf00ff003fbf3cff0ffc3c3c08a0000000003f75cf8fdd7ffc0ff
  | 0, 2 => 0xf01030f3e0000f00ffd7c3c3cf0ff00fffe3ff5ffffffc3f8008
  | 0, 3 => 0xfffff2bfffcba0ffacffc03fc00aefdf7c03c800ff00283c0000
  | 0, 4 => 0x3fff7fff8ffd7003f40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 4
  | 5 => 37
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd6a2192ac659da0c59c509d43a3d6918
  | 5, 0 => 0xfc36fb60e9ce3d21e743f508e05b7550dc94bc9bdb83a204ccb50bf0c439a1f2c2e94eaebfb64ee0bf55ea1abda86fa6b8cdcf28b3f5fbdca9e72701a4249164a09b4a5b900ae543887f5fa9825980d9678271716491cfe860f1b9815f84236f5da9503058d17ce452b9fb645193853b505612e64f673110433f09702c87c5e027d98ae8273501e11f90a7a41f16380d05cd3a89
  | 6, 0 => 0xed53d943e269044ac3e14ac6b98e8086b762f0af922f5a4b8fd54a87569c8b90564c935634b0cb8f2c35619121a8620b202fbf561f16380d14e17f6b0d59fc0a09e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc81000a100c410080100061000e1000000102100000008410080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2010
  | 5, 0 => 0x8642a4298544a352a349842462765423
  | 5, 1 => 0x64a92
  | 6, 0 => 0x24422224422222222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 3), (1, 17), (1, 33), (4, 6), (4, 36), (5, 7), (5, 37), (20, 16), (21, 17), (49, 17), (51, 19), (20, 22), (21, 23), (54, 22), (55, 23), (32, 33), (32, 34), (32, 36), (32, 48), (49, 33), (51, 35), (52, 36), (53, 37), (54, 38), (55, 39), (49, 48), (52, 48), (51, 50), (54, 50)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 4, 4, 5, 5, 20, 21, 49, 51, 20, 21, 54, 55, 32, 32, 32, 32, 49, 51, 52, 53, 54, 55, 49, 52, 51, 54]
def r2sG : List Nat := [2, 16, 3, 17, 33, 6, 36, 7, 37, 16, 17, 17, 19, 22, 23, 22, 23, 33, 34, 36, 48, 33, 35, 36, 37, 38, 39, 48, 48, 50, 50]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 20
  | 5 => 71
  | 6 => 63
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe3ed6b1adf9b4665ccd7a4a2c34d26e2beb636f7bce74143b8168e59ad9832bb535e5bfd51db3c094a973ae64a47b58d475ce06b40bd37cd3fcf99443d4002bc215ccf331e463aae071cefed00040e0f
  | 5, 0 => 0xdb802bbadb65f815d46b2b1ecdcb8280c8a0fa5cc4bea504c34d26e2c136c48cbe1efc66bd7bb019bcc25192bb49fb73bb2aef8cb6ff2500b6e4f15bb511d02cb3a0a0c8add14749a33fcea4a1aa6abc9d4560a49d2f6ac69ae62b409a1ca18b97286cc6955dce07928f5a6491cf84d08a4af61485b91d1668e49e7668aa4d7464a68efe632da751601e2a465d5546bd5d3b13185629b3f4540c4f1f518c533e5121a70049a574a34384ebff3e4624383b9ae6ca3aa67d6e2b753a5d2af9f75425df386822b257691f0485c91ec068cf1bf2fa611b0ce9d91a5b5eb718cce25d145f73e51388b3041249596c0a205b92046f1086040367b4026efb2400345c9e
  | 5, 1 => 0xff9e5d9cfbcf5286f6bcca24f3d2fb4af2b34698f150f6e8dcab91a3
  | 6, 0 => 0xf0ed9ce9ec090fb3eac79de7e9d907e1e9a5e9c5e55b1352e540dfade445f68ddfcb022dd3461684d32be2dfd071de20c1bbf05bbe98f3a0bde63789bb2ae187ac2e5e41a542467ea52812d9a0dd3c669553dd50941ee1eb928aab738fd40b788d251d198b0cbb42856379f184f7d11f8322b60d822e4cb18092c7077e5f419b72c2b7ec6eb2bb816e98fec85f214d135ed935a35df5e72a5a3bd4ed59d128af5246f923505b71954e181c254dbffdd947bc2be140c6c33940aeeb7b3f1df3553c61b9213c111c863c031f573974e07037b848e4379e153f1fd54fb91bda94ab19b85bdb155351c312c3ee3b1028c99f0ffabc5e0dced233044a20d5
  | 7, 0 => 0xbef1a836ba2e045497e340d867d0cec255bbd1f427b801ee236d2b7b2352f7d61249c6e80322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa0000ff00ff0000f000f000f000f001000100330033ff000000ff0000fe00fe00fc00fcfe00fe00cc00ccfa00fa00000000
  | 0, 1 => 0xff0000000000fff000ff00f000ff05000500ff00ff0000ff000000fffa000000000000fe00cc00cc00ccff00f000f000f0cc00cc00cc00cc
  | 0, 2 => 0xfa00fa00fa00faff00ff0000000000000000ff00ffff00cc00cc00ccff00fa00ff0000000000000f000fff00ff00f000f0ff000000f00000
  | 0, 3 => 0xf000f000f000faa00aa00ff00aaf000f000f000fff000f000f0000000000000fa00fafa00fa00ff00ffff00ff00ff000005000500050005
  | 0, 4 => 0xff000000000000ff000000ff00ff00000000ff0000ff00ff00fa00faff00ff000000ff0000ff00000000fa000000fa0000ff00ff00050005
  | 0, 5 => 0xaa00aa00af00afff00fa00ff00faaa00aa00aa00fffa00fa00fa00000000ff00ff00ffaa00aa00ff00ff0f000f000f0000000000000000ff
  | 0, 6 => 0xff00ff00ff00f0f000f000ff00ffff00f000000000ff00f000ff00f0ff00fc00cc00cc0000330033003305000500000000ff00fa00000000
  | 0, 7 => 0xf0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x44304040c0212444020c444320d40d0008404014c43c5207400e20c40c114d414834c40c12c540ca005424300841481c640c014440c20404
  | 4, 0, 1 => 0x50300544cb14840c038840c520d4
  | 5, 0, 0 => 0x8035c521481df31550c521e55437081d5558305715560dd207559c20731435c521b55835ce21560da1485643005215158321855835c849510d7215558304015430052155
  | 5, 0, 1 => 0xe700521530c01485645207ad4322a7d55148a8c55599dc2075583207a5671481e856675c521661481e5590300521631481e250c0845214044300845940d715510d70085
  | 5, 0, 2 => 0xd714835600c52185b830052143148615558521831560c521e5583417214300520d55c520c554368521550c02c521565ce20c5583148b5560ec14855890d721515830085
  | 5, 0, 3 => 0x58322a7d56148a8c5003040150000520c40c01486143057005500314835160c51f255c014831560c523150c014831540c51d55c035c521565031df559414731560c522f5
  | 5, 0, 4 => 0x1159720c55801483156ba114855b30c51d59527147558314835599c81df5
  | 6, 0, 0 => 0x5b50c520765b41481cc65a60c520760e71481d5601650314755839c81df65a71481cc60160c5218558340520760035c521550165c520c558e1481cc65835c521865852073226583148a9565835c520c6
  | 6, 0, 1 => 0x160c014850f61481d565835c014868d60c520760199c520756560dc20760160c522a55831481e866560d714860c520756560000c014846439c520765940e714765835c52156d031481d560035c01485
  | 6, 0, 2 => 0x5831481eb65839d714860032077d5500520731550162077cc558338520760c520731565831481e265832077cc66569c520769160d714865831481d264431481d565835e114860115835c854561481cc6
  | 6, 0, 3 => 0x583d8520768d61481cc65ae0d714865890c520766431481d566560c81df66561481cc65b49c52076003148a9555832077d5658520731565831481e565831481f86dd60c520769831481d56
  | 7, 0, 0 => 0x5b40c520765839c520760160d714856560c520765831481d560031481d550160c81df50161481cc55831481cc64560c52076
  | 8, 0, 0 => 0x160c52075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5ac2bb3800799802bc0f3f0001e67ffffc3fc01ff87ff83ff0cc007fe19800
  | 0, 1 => 0xffc333ff5e7f9ffc00f33ff801e01ffffc33001ff866003ff0fff066419000
  | 0, 2 => 0xffc3fff9fffe600000033ffffe19800ffc3fc000000007fffffff07fe1fe00
  | 0, 3 => 0x50fc303eb585fe72bc0f3ffd781e6000000cff9ff87fffffffff00001e0003
  | 0, 4 => 0xffc33001ff87fffc00033007ffffffcffff33fe00780003ff0ff007fff9803
  | 0, 5 => 0x5ac2bb3fff87fff16b0aeffffe1fe00003ccffeb585fffd43f0c00000001ff
  | 0, 6 => 0xffffffc15e079fffff0cc007fe1ffe0ffc3300000799ffc00f00007fe19800
  | 0, 7 => 0x1e001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xac6bb381fbffd683c4f0f018100e0af023fc159fbfc7d73f7f8fa87ea0150
  | 0, 1 => 0xf020014a1fbf87d7c0aff5787ee01f5000000019917c297fccf0f06645f0a5
  | 0, 2 => 0xfd7fbf9fff80540000ff57fe55f0a5fff7feb40000783fffff0f87811e000
  | 0, 3 => 0xf0ec3c3e158ffe783c4f0f28789e1400003f9581faffffffffffad78140203
  | 0, 4 => 0xf0200001e047fabc000ff057ffffdfcfffc03ea1fb80540000fe047ffe0353
  | 0, 5 => 0xac6bf3fffeffff82b1aede87ebfd580fdffffe158ffeffc3b0f0d000000a5
  | 0, 6 => 0xfffffff41e27ffbffcc00a07f99ffeaffbbe3ca06a83d6bc0a00007ffa0150
  | 0, 7 => 0x660015
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 28
  | 5 => 108
  | 6 => 162
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc6ca7b3ec580a78e8feff60df3d46b8d46b2b1ec427615fbd87b8c1b3095d23abd7faf4a65610e4a53852569ab9f6b886c10f2e7c42b3905f49bfc5522efc0551f56fae505b71954b55c7104809920a4763d87640d76b724017a7d6397b15f62efcba5827c8416b030c505100d1b1cb
  | 5, 0 => 0x98bfa3c697ff294e97e340d89742a06b966c73ef945a99ae92dd96538ff3803a8f91614d8eeba7b98b84e32f8a2414b5879f77198567ef5183727d138102e5397efc96c87c45c19b7a7e29126f5010ae6e1b77dc6a113bf1696a32e05ee665c65df5e72a55cc1171519311dc4d851dbd4b7a95a3418c2a6840da797d408207974017a7d63fe1672a3fc733853c3dcb893b7c5d123754ce4933dfd9bb306b21bc2c81b5182b970ae527c8416b27b801ee25b22e8925923813236d2b7b2352f7d6212d2dfb1e5e82d01a8f1863190dbd61181bbb5110f1d9f410d7a64f0fbb1d040f9185fa0f31ae2c0cb403ca0c8ccfdc0bf730850974921c0950fe43050f8804
  | 5, 1 => 0xfc534415fbe9862bfbc0e648fba6b2a3f9c06dbff9a47829f75bdc30f1f15a20eed91a8ceddde027ec0b8fa0ea0ed511dfcb022ddc3c65f9d8cadc67d851d1dfd414011cd406fb6cd3ecc7c7d3ab698dd2ade889d0d265d2ce48de71cde5b625cad0e089c9a57aa0c8e457c9c281578ac257229ac0912a16be39300bbc0b050bbbc0772cb8c96750b5b4f4beb59fecddb30c6b2ead9b40c6ac5e7ef1abb943fba5e2e6eb9d5f94499bc8ffd89abd04c3
  | 6, 0 => 0x68c866b264ee17b563a4733160769a71602887c15c4907235acf0d6c59a155e65990c8e257227ddb568436f9567cb6dc566a035455bbd1f454cfd6d554cd250053a251f4511544f250d8cd864f3d47dc49a9e390479e5ac5416dcc4a3e5066413d22f5d73d08c2323c7becc639f23b4436a95e293660e9cf32abd2bd326207383135faf82c7c9cd62aa13bac26f831bc25dd97ca25cd91e92182bb76216887d11b3fc8261b3338d0186a9eb3185a3515183709d6180b7bd416ea88c315704800156d8568153da8bc14a6b23413d1ffbe13a671bc12bc9db9128b312f1249c6e810aca41e1085cab80fe0112403de45710392d44e02faf5b5026fef6e00513693
  | 6, 1 => 0xb437223bb1990b34b1452999b0f20223aeadde77ace8e794ac3a71beab525bfcab07f9e6a82ef62ba6bd2373a6a2efcea5e2e6eba3c9ec13a3bd1d10a2103d099dc1d6c89ceb4dcc997e9dea996aad23990c61559661eed3954c8cce9367956490aa02728ffb421a8f1cbef18f028b4c8dfb50e08c5f2bff8c44f85a8a68fb87886248c087e8588e879f77198603f16f84d010b882112b2681ac4a3180acfaac80816caa802b286e7e36a1b87df95a5e7dc654b37dac210e7c89c1b179ebcb4579d197a0792c266a783eeb3e7824b79974e14ff774c71c52742a57f47409845b73259031731eda286fbbb0286edab9be6ed249926ec086196c5436476b56a610
  | 6, 2 => 0xff793b59ff1c5b1cfa943a71f8c743faf5231009f05af2a0eff69d78ebabc705eb919360e5da9ff9e4ecff9ee350cf1be25e28a0e114841cde1e2226d3806238cafa4c56c635aae5c5095a34c3cd90dec257229ac1ead472c1d0a0cdc1975700c16b656ac0aa4293bfb70f65bf413fccbe4f6e8cbe0c4c27bdf21882bc5f6c20bc45387bb4d44326
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67f150752eede69525d8f9f269d1cd36f1bf98b147a5e2e6eba3f876e69661eed3963660d182092a6e6e21827544608fe2408207973ed527902932dee32659db2811927a610ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0101000180e200000280e200000180a2000000006100000000000000000c4100000180e202000280e20200324c820000000021010000000002000180a20200324c8202000000e1010034041202000000a101003000e20100240c420000048c420000414c0201003100a200003000a201c53404130200244c020100048c02010031084200d41040a302163404130200314c420000404c4200003100e200
  | 1 => 0x6102000000a102000008510200000c8102000008510000000c9102000000a10000000c810000000c5102000000e10200000c9100000004110200000c5100003240e2000032406200003240a2000034085200003140e200003440a200003140a20000404c820000104c52020004841202001440a2020000084100001040e202001040a202000000e10000410c9200000440e2020000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x28e34304b24604828c1031832ca2481c61440c2040
  | 5, 0 => 0x7de75071081f65065d69e79d71b69a6585d654f51349140f
  | 5, 1 => 0xb6c6916ab3eaa60a279a542469069a7d07d18d95228517da
  | 5, 2 => 0x8f2a31ab0bd095091f4a18cf8d17d03d04567df42e69b419
  | 5, 3 => 0x8df79d59071a429410
  | 6, 0 => 0x537f20ee36f8d73d334636ba81ae4fe38e38df6811cf5d33
  | 6, 1 => 0xe14f60d23d72ea0f9af636b7d7bcfdf3ed60fbd82047381a
  | 6, 2 => 0x81b80fd63820c948fd6f88dbe236f86f8ca0d738fedbd838
  | 6, 3 => 0x8f38208388d4d75fbd6bd6dbca0694c9b6b58f8fbdf9be11
  | 6, 4 => 0x83a8238dbe1aef3f7d8f9cf58338fef54d6383bd1be1be20
  | 6, 5 => 0x3cf
  | 7, 0 => 0x1a69a51a51451a6a06a069469a51451a81a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 71 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 71 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 63 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 63 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_57

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 16, 20)] (by decide +kernel) (by decide +kernel) low_57

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (4, 6), (4, 36), (8, 10), (8, 24), (12, 14), (12, 44), (30, 14), (20, 16), (20, 22), (30, 22), (54, 22), (28, 24), (30, 26), (32, 34), (32, 36), (32, 48), (52, 36), (54, 38), (40, 42), (40, 44), (40, 56), (60, 44), (62, 46), (52, 48), (54, 50), (60, 56), (62, 58)]
def r1sG : List Nat := [0, 0, 4, 4, 8, 8, 12, 12, 30, 20, 20, 30, 54, 28, 30, 32, 32, 32, 52, 54, 40, 40, 40, 60, 62, 52, 54, 60, 62]
def r2sG : List Nat := [2, 16, 6, 36, 10, 24, 14, 44, 14, 16, 22, 22, 22, 24, 26, 34, 36, 48, 36, 38, 42, 44, 56, 44, 46, 48, 50, 56, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 30
  | 5 => 153
  | 6 => 120
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf87e0917f7cd4d33efebbddaef0c2cd2d664a774d4dc2745cdbf19ebc30f1df2bccdb801b1568052aeee191dad303cc3a8df79fea857d4efa0ca52b8996923a693eb0d028ace301d8a7999b77e14f56a5bebaafd5679d3095572f8ca3c3df95727608e37215fc33713eef5e011189c3c0d5d7f250bc576d5
  | 5, 0 => 0x5d07b7375be37f315b3c985d5b1b8bc45a54500e56f16ead560442d052268888520c77f9512c5dcc4fa454154d6bc84b4c0210f24a2eb96749e74f9548bcdba642740666420a50dc41f4909c413a91933c699f5f3b845ada3b3f09fb3ab2b7333ab299733a66f071397f032a38d6c08a36fcceb736eb88bb359d0d1e3545406f312cbbd12fb6f4782f74d0462eca552c2df3ff612d9675162c1a350c2964f3a627cbf797276bbfd826fd4259268fce3e2297849d223c2a7a20c1d5641fdcef2919d4c67b1808b75d17e788a4170f6f1a1567f53f1431bee0134e6d55120e17f40f3226910d58bb640c2b522508cbeb16082b11ee057b8d7c0541c348026caf36
  | 5, 1 => 0xce5bb87ccdb3bb66ca324fc6c7d06a8cc7b504aec6cc7e18c3abbc83c075591dbf4752b5be1d3816bcecc59cba99de33b448b408b36d3c1db23cc9a3aed0d5b3ae801d32ae30e315ac897fa3a6d151d9a569ecf7a48d062aa33399379ecdda9a9ac5b6bf999544459809fc8e941ddea19237f7129161a1478ea2d2028e5bf9438a5a391589c9436a88a55672872879f784dd6e9a834619ac825bd1f48165eeb18142f5cf7faa3d1c7f8b7b1d7f6277307e6759967ba78bf97aa1956a7a48f004795c42f177dca2fe779f60c675f683a574b27b376f98f40b6df4421b6c398cfc6ab3fd5769dbe3cd6702b7be65cb87bd65bfd438657a99285f67121c5d29cab1
  | 5, 2 => 0xfcaa2be2fbf97036f9f6bf98f8dbbb20f447d6b0f383ccc7eeb8e6a2edbebbe6ebdaa53ae891680be7033ddae6c11781e5d4ffcde5c41a50e54f39c0e02bd928dfc3b5f8df3e7510ddb691ead96a3587d932d33ad745154dd6116144d5561a56d243b5c7
  | 6, 0 => 0x91ff33658b13676e8836e7e48605268385fd3e0485d4c82284dfda797b7659437b62296b7b4d420b7b35d1fe7a48f0047734fd5d729fc8776da0fbeb6d62882867f6157266a0421165eb532362a5bcad61eb50795e5d17965d0ee82a5cd684815c9b55a65520dbb94e0866dc4ce1e6e64bd84eaf4b4bde274a70dfc04979593248e9f6c247fdffd54667053340d4c2e93f1144463f087e6b3ea55e613be4ac673b0dd745389af75a3430462c33f562683330c95131c95a6224708675226651e7218ad9fc205a67821a6a0aca19b565d918c456a217b655ee16f211d71543760312a1467011b6feb80f0569e00ae7630606279a6d05ae739b04e11b64023b7c80
  | 6, 1 => 0xff0f2590fd4f6edffb779e74f904be89f65de482f4d5c5ecedc7dafbec84f775ec12920fead57825e99c12a0e84d7c5fe7de3c41e640298ae55f6f94e5223ad3e2d01916df9bec01ddb691eadb726faadacb947ad9d1d6f1d8d19b36cfaf19ffca0de3f7ca011d10c93929a3c62e3ea9c5cda1a8c483c607c17fe893c0442667bdc1f1f4ba271f44b81aee53b6cb362ead39bea2ac1b3a35ab745361a95ca7daa3a24136a25f397aa24432fda16944b89ef53df79eb9aac29eacabe19e8d53559c39cbf69c2af7fb9bdc36d997b565bd979de8129560467f9409aec99373b4d7
  | 7, 0 => 0xe96adfeab9f5ec8eb88e7d9fa92b7524a21300479e7b792b9c08994085d3f3cd7d2307bf69953c533ee011901a38d8140cca49c002274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aa0000014141414141400002aaaaaaaaaaa80000000555500555555aaaaaaaaaa0a000155540001555400028282828282828284444444444444444
  | 0, 1 => 0xa8a8a8a8a8a8a8a94141414140014002aaa80002a8280000505050505050505aaaaaaaa0000000154015401540154028280282a82802828000000000550055
  | 0, 2 => 0xaaaa8888aaaa888951515151500150028282828282820205555555505050505aaaaaaaaaa00aa001414141414155556aaaaaaaaaaaa2225555555544444444
  | 0, 3 => 0xaaaaaaaaa0a000000001555400015556aaaa2222a8022001111111111111111a0a0a0a0a00000001415414014154140000000000002aaad555444455444444
  | 0, 4 => 0xaa0aaa0aaa0aaa0a00000001555555568282aaaa8282aaad555555501010101a0a0aaaa0000000154015555540155568282828000000005050505040404040
  | 0, 5 => 0xa8a8a8a80000000000000001555541400000000002a80005500550055005555aaaaa0a0000000014001414140014142aaaaaaaaa82aa828505050505550555
  | 0, 6 => 0xaaaaaaaaaa00aaab5555555555415542aaaaaaa828280005500555055005550aa02aa02aa02aa035401544554015446aaaa8282aaaa8285050000050500000
  | 0, 7 => 0xaa0aaa00aa0aaa011515111115151112a8280002a82800000000000005000508888aaaa0000000141414141414155542828000028280000000050500000505
  | 0, 8 => 0xaa0aaaaaaa0aaaaa0000000141414142aaa800022220000550055055500550500000000222222234141414141414000282aaaa8282aaaad050000050000000
  | 0, 9 => 0xaaaaaaaaaaaaaa015401540154155414282828282828000555555550000050500000000a8a8a8a90101111101011112a802a802a88aa888000505000005050
  | 0, 10 => 0x8888aaaa8888aaab1515151515151514000088880000888d555555554545454aaaaa8a8aaaaa8a955541415555414168282020282820205555505055005000
  | 0, 11 => 0xaaaaaaaaaaaaa0a00404040404040406aaaaaaaaaa22aa25555555550505050aaaa0000a0a000015555555400015556a2a22222a2a22225454000054540000
  | 0, 12 => 0x5050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa603814205c38142008b014163408042608a804280870042834080426080124221c0804200878e4163400c416284804041800840a1c30040a04004406080804
  | 4, 0, 1 => 0x283400c426087a043e087004260831c4261801e4207410140a1c00c40a1c09c4041c3004041870040418d804162801a40e040194060800c4
  | 5, 0, 0 => 0x160851500a2d100187945014270f2ab140401e516080aa00aa4582003145820201429126080805264010018a2d10138794a02147062824e00626504292a100a9010a020145230200f28244050805
  | 5, 0, 1 => 0x14381008ac10a02715b0b043802b5042800c5280938018a2c134020145826604029004040085160990100a880803c99498b62c0028a5e0401e5148400c3ca0850100b9458202016a8b04b00805
  | 5, 0, 2 => 0x161c0803ca2c10100f142820238028a02ec01e5165c38100a2c10a7401410a4270629328080805042908072aac10a003145a70200f28b3008381516047003ca2c1160201458a6001c2b716080805
  | 5, 0, 3 => 0x49d08018a2d88a607158ab14c0028b041c09c5160870018a50501007949902e080a8b049c09c514858003ca2c10a02f945820238e285041c08052e290b000a2c13d0201410a5e0062a928080805
  | 5, 0, 4 => 0x4297b000a2ce820201548b040402b114c00265262c09c3ca5010a02714982021802824e04026504290b038aac10a600142930200f28b041c00c516283003ca4c101006545827e04028026083004
  | 5, 0, 5 => 0xa4c10018a2c10e600145978a280a8b04287a05160a20100a4c101010d49820280028a4a8401e5262c14200a14982027145b114020a93160061e5160850638a880a10079458203000294042800c5
  | 5, 0, 6 => 0x6e2c0803ca091010099499f0404028b680401e5160808008a14101002145828e04028b048800c5140401e8ca2c0803c21498b0470628b048809c56a0850100a50127020145815400f28214840415
  | 5, 0, 7 => 0x140061e4ca149820c01588a42c00282140404b516280ca3ca401011c014501387932824e050805160a48100a08500191945820030428b621c08051628e0c3ca08501391945820270428b14940485
  | 5, 0, 8 => 0x174010100a0851c189945827a00628b042801259e2c38100aa4a02003145829c04028b042804d5160878e00a5010a020166021404029316601015265010018a2d380187942930e040290041c0805
  | 5, 0, 9 => 0xba62980051609f8018a2e90a00e54990043c0a8214868805282800c3ca2c1273831458214f86293200401e5
  | 6, 0, 0 => 0x85010119400b0404008562085014201828b042800c616085250201800b1404e1e5262c10100318597140401e61608501010d8582140500060a2c10a02718582143d8006004c58200316a0b042808061608501a201800b04880805
  | 6, 0, 1 => 0x16280803d218b8214040266262c101600185821560080604287814201858a035c01e6160850018798f8b04280806002c10a38314597042800c61608556003185821404e1e616280801879800a0200f26516085010155800b140061e5
  | 6, 0, 2 => 0x160ad8a02018a0b042800c604280801899858a02c001e6262c1011c01ad0b140401e60a2c10a0c01800b049c00c5165c501600180021400626504280803c9985d3042808061608501383185821404039600085013899458215640806
  | 6, 0, 3 => 0x162928100798a02140400c6202c10a1e05800a028401e516085300031858214040386174810a0031800b440401e5b82c50100798582140581c6202c50100798014042800c5262d882020180132008080516093810031898b041c0806
  | 6, 0, 4 => 0x16085010179a7931608080604280a10079888b0428080616085010105ae0b042800c600085014271480b042800c62e085014201ae9316080806262c10f02018582440401e61608501ac01810a02c00266b82c10a027185b1140401e6
  | 6, 0, 5 => 0x282c10a0201800b62298005002c10702015882140402661608501ae01898b04040086160a28a0201800b049c0805002c1011c01410a028400c61628781007985b1042800c6be2c10a020185b1042809c662ac10a02018002148400c5
  | 6, 0, 6 => 0x6c4c5820201810a1e04026604280a1600185d204280806160850018e585b104298006202cb821405ad0b04280806004c5810079410a1ebc0806005010a02014582143c00c616c4501600185821404060600085216001458214040486
  | 6, 0, 7 => 0x262c1010079858214043006004c5820271498b2e0808060a2c501007985821404019600149820201400b04283005
  | 7, 0, 0 => 0x5821405800616085010031800214040265002c10a00314582140401e6002c10a0271459704280806002c5010079428b04280806004c58202014582143c080616c410a0201800214050805b82c10a0201880b04280806
  | 8, 0, 0 => 0xb04280805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc63c807e31fc03ffffe0007386ffffffc807e31fc03f18ff995085900
  | 0, 1 => 0xfc63fe67e31e703f18f2000738033fffc80067c1a7c3ffffe66000060f
  | 0, 2 => 0xfc63f807e31e703f18fe01fff9033ffffcf801ce03ffffffe01fffd900
  | 0, 3 => 0xfffff8001ce03fff18f200af7a6fffc63c800000033000001fff8c7900
  | 0, 4 => 0xcf9f4f98001bfffffffffffff9033fffc80067cfa7fff182001f8c5900
  | 0, 5 => 0xfc608000001bf300000c019f069fffc608006601a733ffff3e6073863f
  | 0, 6 => 0xffffcfffffffff3fff20019f069fccf9f4f9e7cfa7fff18ff99f8c7f00
  | 0, 7 => 0xcf834f854216403300d200000060cabdc8007e31fffc00000000738033
  | 0, 8 => 0xcf9f4ff8001bf33f18b2019f3e9f3000137ffe31ff000e701fff8c7900
  | 0, 9 => 0xffffff867c1a7cc0e70001fff903300037e6542164033e0dffe00000cc
  | 0, 10 => 0xabdecffd5ef64cc0e701fffffffccfc63fe67ffffccff18fe01f8c79c0
  | 0, 11 => 0xfffffe601ce00cfffff3e1fffffccfc63f807ffe43fff18fe01f8c7f00
  | 0, 12 => 0x33
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf21301006b47223ffffd541bd9fdfffff1557909f88835a3b99518dd55
  | 0, 1 => 0xadeeeee86b40723c84c445e52e233fffc04467c187c002138220001e07
  | 0, 2 => 0xfad7fbbd6f7076035a3b99fffe2bbffff0fc794b8ddfffffffffffdddd
  | 0, 3 => 0xfffce4406f60777eb5c2e0ae722aa0d680447fbd8fb800002abf5afd75
  | 0, 4 => 0xff971f98001fddc37b3bbbfffa2aa0dec04467f787f435a01101ad1dcc
  | 0, 5 => 0xadec0440001fd980003c059f061f5ff7804406b40733fffc7f7e52fe37
  | 0, 6 => 0xffff0fefffff7f3fffc5559fd61fcdf931f967d587e3fdeffdc0001c00
  | 0, 7 => 0xff931f97d6bfddfc84c4440001c04adec04406b47777c84c4440108011
  | 0, 8 => 0xffff1ff80007513c84b8019f0e1f1000111106b47723fffc7fe0000000
  | 0, 9 => 0xffffffd67c18fcfca5c445fff80990002eaa846275573e0c7e41ad01cc
  | 0, 10 => 0xadeeeeefd6bfddc14a0111fffddddffffffff94bf8cc2103a89fef61e8
  | 0, 11 => 0xffffff72908888bffffbfbfff9dccf210e007ffe0776a31baab4005c00
  | 0, 12 => 0x6233
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 97 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 97 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 97 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 97 then wireAt i else 0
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
  | 4 => 19
  | 5 => 248
  | 6 => 248
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe8b25d85e6ba24d9e2b50982cf0238b2c55adc2ebe9bd9f4acfd537a9b44589d69a3d1295fbfe5395ef3d5305d29cab15cc650a046c7bf63464c4fd23caf09f62f2a8d141039f339041f8968
  | 5, 0 => 0x4549bad144ebf8c2444b92d341995f003f854d773f6de0e93f4389783e0a2ce23d9b63c43d2b0f413ca314883a8911f03a4662f53a2c7bed392fc24337f1c95137e0ff3436d703ab35cdc07f3250dcf1300ad86e2f2f60832e1b71dc2c2707b22b8020de2b4b67b32a4fda1b2a1beedf2677870b255adc75243d7eb6227e8d2d22097bda218f103a218ad9fc2115eb5f208b9a381d840dde1ae21ce81abb508c1a185c581994337618044fc917f23f00176b5a0b16d1335f1407adf8137f82541215a8dd0d4243070cca49c00c99170a0c368eeb0b49f6cd0a5116c40957b1ff07d8724f06906366066500190658cd2304822a98038ba2ac023b7c8001b1090d
  | 5, 1 => 0x7f28cd6e7e28f2727b7659437b4b188d7943fbbe780444a37716e0c775ab2eef752e903874e13409735319cc713ad19470e26c32709b1c94708851866e6e028b6c0b5c116ac8e4b76a737d9869c66f0969b7588969953c5368a13c28685b57e768437a1968124763650b66c362c562406125490b60966dce5f5cbf455d9de44c5d937e205d3a2cd05cd684815b4bc1515b494aa85abd0e2559d1da9f5815664757f3973657acab97575cd0be55a85e4852ede85351cde9f15189b2b25172f333514bd80350ce4c9d5076e13d4ff9b6ca4f1e3edf4efb8ecc4e7a27eb4cfad8264c1fff6b4abed99b4a5df82d49cf086249811cbe48b25dcc46c2f73a463a0c26
  | 5, 2 => 0xc2d8b26fc1fd3a84c13a773ec0442667be85b9d8bdf324aabda84979bccf93f1baa3090db9749f43b968c51cb94732e4b88e7d9fb7012e61b58dba78b3988b66b392bbfdb36758b0b21d0102ad6965dcac513268ab6bc9b4aac00be9a95ca7daa92b7524a7dc54e7a76d0509a45703eda38ab6dea2b12b5ea285b0289efaa5bc9e7b792b9c9d64299a75d8479a6e621e98dacc1a987a5e0a984e780d97b86d7593a9ad0a931a07ce9255111d91c583e29091a95c900c10228ec57fab8e9d958c8d1825608cf757fd8c06e6858bb2d93e8abe3e0488e7ef4f87f3bc5687ed768b871587e9862cde2985dde95985d3f3cd8583b1d584443c8483706a1582b4409c
  | 5, 3 => 0xfbc5984ffbbc19f3fba8d12afad0b7a0fa297dfcf9f4a984f82b0748f81c5d39f7bfe540f79481f3f6abc7cff5933c41f49abda9f35d3ee4f149d6b3f0b02ca1f0495df0edf8505aed5d92dfed2d9f1becb62a2bec84f775eb5b1871e92639b5e67621bde64d45cfe386c55fe328e5b2e31800fde3014bcce14d2426e071ac3bdeb8ba73ddfa8a64d8930d2ed88008a5d7a5a397d6f00cbdd6ea3d54d69d282dd23bbaead0debee4cf78fdf7ce0bdce1cd11730fcc4fce17cc4010c4cc3a415bcb7fe949c96a5c59c938923dc8c66d5fc7ffb4d0c632da5fc5ceb85ec4c41da7
  | 6, 0 => 0x499dd5ac4968b5bc4854183d47cc3cf74563143145093d4044bac60c42a4d7b0428560cf41c788de41add2ab41782dc641682c4a40b3ea863f2ed2b23c7af9c83c605f043c09d9fe3a7cbc833a5daea33a57df3a38eb2da836c831cd34f51437339225152fbab18b2f8e5a1e2deafb612d8b32a72d4f1bbe29fd525229e206dc29892a7d29186e5428d6cd9d27dd5e9b26d2e27b264654551f7c0f2b1e20ac6f1dec13431d9568471b5608241a6ed0471943b97d1729a81a16fe44cd158aa2e8133c174a12de553b10c692c60fcbd32f0f9f7bc20d603d620cbc72200c99170a0b5e997d0b281df30838bf6e07715fa302587f5e022c27f101e1f4f50043396a
  | 6, 1 => 0x93dd575c93787a549349d9a990f8d48d90cb0ee88f166cc68c26b56e8c218fa68be7ff488b32a04a8b03fdee8ac78e468a2be4648a016f8989dd40728895658687271ee186b9d33086541d108634cdb6818ae7df818518767d543a757d1800dc7b5fe0e678dcbecd77754fde76a859d574685c7d73c6f5fc725c7890709df2ce6db4f8616d738d916c7376736ac1f46b69c66f0968cf34176812476367ee39f26505540265007d2a6304fc68619c098360f9d2865f63ea145f2371f15ef71a845d624b6a5aef6b7f5a69a25b5a684d165900de27561dc11653802aa84d54d3a94c93db9b4c907c9d4c8498174ad47ae34ab7b3be4a8681084a7d49104a5d770a
  | 6, 2 => 0xc8a4289ec79a7315c6330426c5ea55e1c528ed43c492eaf1c3c15dcbc3b07b47c2a3927fc28d1a22c10e1ee7c10b8632c0e1c77abeb6ec8ebea2891abd4a6355bcad567cbaab389cb9f5ec8eb9d7929eb9cd01b3b916002eb6cffbabb4e09519b36758b0b29a675cb26930b2afb786ceaf9bf0daaf93ea70af3f809fae1cb33dadf05bd0ad54f17bad3caa48ac1fffb2abd77041aab66ca2aa6ecab7a9ad1fc7a962e3a7a851b229a7e4669ba782a651a771c3cda4e5cfaca48f84a6a403bdbda299ad30a292d48aa26d55c3a2130047a1bc92ada02e17639f91547c9ec973069ec082bf9dd492579cef1a329a44a59199ffdb2c99f2e1fe99ac438895b3f9e7
  | 6, 3 => 0xfdfd34e7fddc0404fdc6e3cffd9eafc8fc0dce55fbc51578fa9491ecf89ee378f70f6671f67be79df53325c8f469e384f34d38eef33de235f18e07f4f115197feff19a92ef207b24eea04230ebe9d19beb5cfab4ea4e3e79e7c8fadae797c824e7895171e718df22e707fc9ee621e282e3fe4f6be171decde12916b5e0d1f76bdf527218deb8ba73dde55a01dd789f2ddc5800a5daa5b390da1f2d08d91faa53d86d9421d84ed5efd7c1ea25d70f1a9dd6beda07d54d5e5cd4191629d153ccfdd0d7ae80d0c273b1cfa6652acea83d2ccc0ede0ecbb11bffcb413f36c99bfe23
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754d1229a47cb7fe949c872f5e8b0c2758fad0b7792a4e5cfac8159b529616ad6cd5f32b75e4a8681084a759e843a2c7bed2957f7c720b8053b1a3d9d9112ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4202000284040046080b240620000182200060388010a051001440a20064804400c4028801a2031000080e20062108400000184040005080000021026010a404c931080000030813040620082192400c1028801900310000080102640044000031040400050813200a2008099040000000004000000100000000
  | 1 => 0x88144008531080122031000008510200188200002104048207100310022000000c200d01048010a421000004c1012080c400c5018801880310000806200628044008503880102621000440620000192200000384001407100214062002081440006028800a0071003140a20042804400d021480000070808080a200
  | 2 => 0x102200002144000042080000021000018a2000010440192051002040e2004201c400810188010803100000c8100420044008102880082621002100a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4008f1c3460b14244070c140040608080
  | 5, 0 => 0x41013c74095160069c3604d19305cb000254114224c992024088d
  | 5, 1 => 0x4058fad10a560656095135200aa142a03274c9522344180212c80f80
  | 5, 2 => 0x707db8b2445b1442d5a3328846b2242c0a64a4808d02140310cc17ae
  | 5, 3 => 0x5489226505013a41e00007c2a16e85abb740180d62ddc9a207d49a
  | 5, 4 => 0x2855f0c0019e932c003120435080002c1100cd52953e000290014f9a
  | 5, 5 => 0x4c9433704ec810844804152c5b968044900702c3123454f8b7e01d08
  | 5, 6 => 0x271c006008532505181086ac62a0531000000a9c4300749000401088
  | 5, 7 => 0x200f8216c00866ad411a920412902064410c18a92
  | 6, 0 => 0x10088ce02466216eac0bb053668298ec0cb36a808094a95370408100
  | 6, 1 => 0x6e4414e56008cc220489200ecdcf76ac03b0008fab052cd8124a8882
  | 6, 2 => 0x6e465020485b826eaa63b22ec102993c0b75408137040a5011130091
  | 6, 3 => 0x2440826f2c9022240fab04366800330082760012a00dd50d5409081
  | 6, 4 => 0x409dcc9eae5cf0b3670104aa6379634d9102aa70104080802044112
  | 6, 5 => 0x76dd5100c046a122025aa36095370539b823601b8023301110005b82
  | 6, 6 => 0x6e4092a9e01081940814d3e4414e22041376e140bb9e0488298ec14f
  | 6, 7 => 0x6e0250800dc8829a1413b986c14c3e040ab9404102
  | 7, 0 => 0x104001000000000040000002080010000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_52 roots_52 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 153 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 153 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 120 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 3), (1, 17), (1, 33), (4, 6), (4, 36), (5, 7), (5, 37), (8, 10), (8, 24), (9, 11), (9, 41), (27, 11), (12, 14), (12, 44), (13, 15), (13, 45), (30, 14), (31, 15), (20, 16), (21, 17), (25, 17), (49, 17), (27, 19), (51, 19), (20, 22), (21, 23), (30, 22), (54, 22), (31, 23), (55, 23), (25, 24), (28, 24), (27, 26), (30, 26), (32, 33), (32, 34), (32, 36), (32, 48), (49, 33), (51, 35), (52, 36), (53, 37), (54, 38), (55, 39), (40, 41), (40, 42), (40, 44), (40, 56), (57, 41), (59, 43), (60, 44), (61, 45), (62, 46), (63, 47), (49, 48), (52, 48), (51, 50), (54, 50), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 4, 4, 5, 5, 8, 8, 9, 9, 27, 12, 12, 13, 13, 30, 31, 20, 21, 25, 49, 27, 51, 20, 21, 30, 54, 31, 55, 25, 28, 27, 30, 32, 32, 32, 32, 49, 51, 52, 53, 54, 55, 40, 40, 40, 40, 57, 59, 60, 61, 62, 63, 49, 52, 51, 54, 57, 60, 59, 62]
def r2sG : List Nat := [2, 16, 3, 17, 33, 6, 36, 7, 37, 10, 24, 11, 41, 11, 14, 44, 15, 45, 14, 15, 16, 17, 17, 17, 19, 19, 22, 23, 22, 22, 23, 23, 24, 24, 26, 26, 33, 34, 36, 48, 33, 35, 36, 37, 38, 39, 41, 42, 44, 56, 41, 43, 44, 45, 46, 47, 48, 48, 50, 50, 56, 56, 58, 58]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 91
  | 6 => 387
  | 7 => 332
  | 8 => 85
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0b56f355d98d9d2
  | 5, 0 => 0xad5d9970a9378f6ca199b6979f2c468d9eb1bc329e092ad997b35c93964de5509566b0329269e201901c131c8ae9816a86d2680882970af97eb307aa7c4382397c3da42c7a573b687845b40b73eb2dbb72909cca722b8ff571e796db71b87c59719caa116fab5ed66266d3f55fc9fea75e1a266a588178f7551ada2d53de84dc4b4bb2f04b146d7a4a59632241dfaa7c4171d852399e35193287ad413159cff23120e6912f394ba22d68b18d2be5cf342bc8948e2b20b4092af1dc7b2a9319ad29a1a19226391a1b2619ba4924b80fbe1eba91fc1b82714b1a37f7f81807d14613d089f313795e5312e115c20d06e429056d523b04699fe401f65e1a00e23b62
  | 5, 1 => 0xfc354daafb171fb1f84187d1f6c174fdf35fd5adf2fbf1c3ee52d91fede8333aebe8d9d8e7cbe6d1e514b799dfaf2b4cdc94cefcd8b0cbadd7703b7ed19bd507d154ce4cccc34d10ca16464dc0a0b58abe273702bd80afe2bc8ff929b86fbe08b7a9f209b50d0795b2c325bd
  | 6, 0 => 0x2522a21524275e8424069b9423c0d13122d524822220fa761fee3db91fdd5b4b1fb281c41fa49a0f1f94b94f1f87b0661f86c2e31f2aba071f23cc7c1f149ae31d31115a1d1478de1d0c0d5b1c9338d51c47ecd01bde5db51a9f341f1a1f259119db05eb18feadaf18f98b311824ce9517ebe35117a96ecc1750d28015a28e4f13a1392e135ae9d911da7f4211b56056108551f90f7bdc100e8c4c7f0e7cb97f0cbbfbd00c95253b0c3cb1060c2d7a710b9c4c600aa9ee380a4a5c030a3e90ca0a2f8942099d62b407033fe3061ec7a90596b9f90542b0da041e013403ba1d4a038781a4036642ab034a9c17023a08720207ae4701b3055e00655e23006244bc
  | 6, 1 => 0x50974e524fece0504f2b20954e89739b4d49f8764c73adc54bedc0014aec683f4a5261a24a4d09d549412ca948e4d60848b27bdd48624acc485dd2f446f0e8de469d5aca46485cf9460fbaf5460f3e2845f2cb0a4560884f44f32b9f44109c8f440c5eb643eda7f943871aa64360fd384152ec113f7c429e3e9b72e63e378efc3e1941823d6a61a83c2de0ff3c148ecb3a376919393ef6eb38f7f0b735fffa2f3597208734a3189d323bf0b33198c2063150b5d430c15847306c83a4304b9b6e30007a942f6ebe852f50c4822ec32a262e4069822d1e22052c686e9f2b76d19a2b6d215f2af1dc7b2a49cac22a2625712897897f269669112627b80525b6c81c
  | 6, 2 => 0x82447bbc82246035821cae838219c11382128f2a811a89f2807392b2806db4a57f5e823d7e874be17c355ed57b4de633772fe0de7681300675e52b937568d6a0745170c373ee0e8773878134726e3c9d70fef35c70f6142170ded7d56cc603a86c011bc468ccd48a68b2ba2567948c2c676894d7666ae73065d5879d64bef44c6492fcf76306af9e62c7bfdd6259aa8d6218e7616085d381604c01fc604baa585fdd42285f84b7635f795e3e5e96b0e75d5296345ad0459a5a6ae1c35a04349559e822da59cd97d959a259855905406058f9d2f658cd40b058548f2b57927f4455371a1554bfbea753d84dea533fc14c531010b452456de15102b60a50ecf360
  | 6, 3 => 0xa989727fa982b915a8edc349a81f4b87a75affb6a6271bfba5a69028a506b000a3f4f774a3e01e6fa37c3a85a3401c54a2d0f848a2949db3a2582e89a24bd05aa183429ba11485c6a0e63a30a0606c4ea04d271ba034c9159f9ad8369f8296a99e97d77d9e33f3939dc0e3769be042789b4975de9991b76398f03b7798460109979e20849789c5ae9615775695ee0b1e95da67b295d5ee2b94b2b5669415b32991866671902fc4048f1991e38e00e97f8b0278818908ea7788f9e094881865da87cffb7b87ca576186ef6cda86cbf15f868b88f0860824c78524dc5384a3f47e84853dc18459466c8419d4fa83fb632583b5f11083a423cc83441780827669c2
  | 6, 4 => 0xd2b01efcd2a31613d23e1764d0352fa3ce5c1ebbcdff1969cd25bc5dca4ef162c997f37ac9879fc1c8ef4952c88b21b1c855e1eac57e6c38c52da03cc4d0c603c3bd82f1c2d39f8cc29741bdc213cf3fc1d17afbc1c8aa38c1c3e2a8c19846a8c1803fd9c0ede7dcc05c25b8c05bf157bf48e01ebf481790bee69e5abe44736dbe170964bddaae74bd61b8cebd37183bbd0fae09bc9fce81ba5ba0dfb9432325b8a1b230b7a9c0f2b7623933b73cfdcdb6f31968b68197d4b63d8776b57ad505b4ccf629b485a44fb4808231b2b5eb73b1edae0eaf77a220ae46b574ad679fe5ad5d9970acb50817ac30c488ac146625ab71abd9ab3ecb68ab0f5498aaf3bb68
  | 6, 5 => 0xfd2ce598fc2cd247fbe810d1fb77c3bffb680628faf18576fac76bddfac2a196fa9c53abf999a26af8ac4efef8987ba4f880135af7d49395f73d9dadf72c023cf5a0b63ef4f1830af3c094d7f320d342f2f36783f28b2a7bf21ea9f6f20623b9f1c79abef02e9329efb5929bef85aceeef3cc8dcedcad483ec6730fcec642aeaebfbf74aeb4cd050ea86cd37e97d1936e944c812e8a60864e7bf535ce766c69ee6b6a718e4cc0404e4c253c9e1ecbbe9e1da18b4e1cca062e1974fb9dfaf2b4cde349344de265d62ddff0c54dd628520dc98d8b4dc91d1c2dc853548dc05b23dd9328db5d8dce2d0d6da919ad6613fc5d65995efd5a78ea1d309a366d2f6df7c
  | 6, 6 => 0xff647092fd90c982fd6dc74f
  | 7, 0 => 0x303aef6c2fa0d4092f3364f52e939f012dafee422d6b378a2be503562a1efc2e2791efa123faec6c23ba6a482360e5de2353dcf5228eabcb220e8aa6213473fe20fe3bd91ff941171e4f360a1be4486a19db05eb19c2e9c419af0e9618b8ed9a181b6ec8178afa521682538b157fbb2e14d22dbd14b56272146e49d31348089f1194d57e115340f21082e40b107c41a7105d8aea10185dbd0ff9a7000fb172a50ef2837c0eb3b8b70e8c4c7f0d2e4a990c2d1daa0b1543f80ae4e73e0ab1600e0a58b2b90a200d4a0972c1530935d84d082d6e1307c6e25906a947f1069f2ae0063e63f9061ec7a905f7878c05ab6a7703a7940c0207ae470118105d00461b48
  | 7, 1 => 0x6648f7da65131c6b647c127564520010616eef8560b03220603fdd455f63bb305d8ff6bf5d6a45655d4a29de5d3550d95c0319695bc28fbd5b96d7675a06035558ab8d1057fe0e8857ed09e7549ea848549473ae528cf0845142489f508168074fe0a5e34f6aa9c04e7d1a4e4e1e8e314dabd0274d5415874ca255224b5a26174b2cf85c4a058ddf49ffafd249233c184819470e47dc3ca447c2ddf345a249ec44cab21a43f73adc43486f2d41953c0c405df17840449f443ffa0d8e3d6f07643c90f9c23bc953e53b71e0ed3af5e5423a6fbc5c3a15b8653935e699391f6c3e38d202af366c012c358a913f347babe733f67b8d3389510b327079fb31173372
  | 7, 2 => 0xa0b0d0eba006866a9f7986579f67cab99f15a26d9bd8d4009aec82239937be1a9708cd8896b7b78a9607d66b95ee0b1e95d908dc95a3f2818ee8cb438e62c1308d2939978cca85dd8c4876538c000bf48b55b5f88a53a1b789eaf3ab8991e55988b5cdd988522a64882db04586ab4905869c920c8649d18c863ce0d584a23b10834540c382dcd22b8280c95f8277192481acfd1180a2987a80851495800a691e7fcb0c4b7fca39d47fa181447edca55a7e2a12b67d308eda7bdfce387b84fd7d7a88c2e67a451b0378ba1d81772fe0de76d0c1e37565c0a574f75875741605206eec8df16d72199c6c3bd3fd6b33d05d6aa680f3691e7a1968ccd48a6752dea3
  | 7, 3 => 0xcfd785f5cdaffc61cb0a92c0caea07e8c9f74faec95db0b5c8d10e7ac7ed936ac75e4d5ec722c4afc6b536b4c6658f55c5a16398c582acdbc48380a3c40febbfc3db5c70c27483e6c058724dc0296ae5beab9042bd73339ebcb2ce6fbbe92203b6e5fbecb5a0a8acb58df277b5739d95b53d433bb4bef9b9b4808231b320141eb2eed4d4b2d6c33fb170981ab1514e89afc947afae9b1d1cadf95653ad1dd3c2acf3c570ac2a5629abe05ce5abbdea01ab73dc60ab30037aab23be73aa572c74aa19eb2ca90ac505a8a72a10a891fb46a87be044a72006eda6eaaadba6b4d594a5bc6366a4f94880a4d1a43aa41512fba264040ca241a4fda1f2eaa6a183429b
  | 7, 4 => 0xf9cd2f8cf8d17508f8552553f82aba96f7f0a550f724e67df657570af5831369f4a423e9f44b17acf3dbc5eff3b74bd0f381bf2af36cd955f33f8a84f3270447f308f56bf1fe0360f1de31ecf1dad110f1ce8c09f1970112f105a9a5f0974175f0335d8bef520e25ef489e5feef3d63deeb49d42ee5b088aee599796edebceb8ed5fa32aec72c60aebfa3cc0e9447cf1e8c4691de8bab8e2e88e6a2ee7e8d16be77177a8e6538932e5e52102e5637c48e3df3bc5ddb39b1edc8fc509da8e8008da89a668da59a4deda536e43da1a51bad9437023d90a0e73d8e9ebb9d8dce2d0d84578c6d5e86b3fd59398d9d466f399d3d218a7d35ef7f2d32f5de1d16ef345
  | 7, 5 => 0xfef77c56fe1fe484fe03d2ecfdb82a02fd65cef9fcb023d3fc1e6b2bfb3af9c0fb2b4fc7fb2abd33faea6e76f9ef8a24
  | 8, 0 => 0xa6ea9da8a5b35314a54f6f2aa3ac4ce7a0c6aa129b0132a1936f842492e1305c91ffdd07917f8e9790c13cd387052ecb859d96c68402ce378128f3f38077f71973e927a16d7b8cdc6d16df32690b818467f04f866438425e636f1d9661fc5c7a61d112ae6162aa7e603fd0125e4e7aea5e26d6a45ad87505595bb8d45931249a58bcfd2355da7180552e066a51bfab724f5d08d54b550f71467e6c0144aae86243a8d42142de074341e4c4533f6fb3563bd5fbc93bcc4b8e3a2919be38f6b3ae34bd92e32c9d909e26c74c06248902c71dbf2e791c1a73291ae55435180f157b12b53745128657040d2e3d6609efeca509d69a710701029106d33f7402c7e1c6
  | 8, 1 => 0xfffdfc59fdf4a2a0fb1f0ac0f8437cc5f28b1903ebe13684d94e7381d71460e3d304bc80ce276027c9d81675c9d17411c808eb21c5825014c3753fb4c182a07dbf74c458bd4946fdad7136f2ac94bceea89dd0c9
  | 9, 0 => 0xf8c4e5c0ee12c54de5f2c308d43a869fc02871debc1d1430b749d50ab4743d2ab03b1c5f5d017f513ef2c930167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa0000ffff00fffffffffffffffff00000ffff0000ffff0000ffffffffffff0000ffff0000fff00000fafafafafa00fa00cccccccccccccccc
  | 0, 1 => 0xffff0000ff000000aaaaaaaaaaaafffffafafafafa00fafaffffffff00000000fffffafafffffa00fafa0000fa000000ffffffff00ff0000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xfafafafafafafafa0f0f0f0f0f0f0f0fffffffffff00ff00fafafafafafa00000000ffff0000fffff0f0f0f0f0f0f0ff0000cccc00ccccccffffffff05050505
  | 0, 3 => 0xf000ffffffffffafa0000ffffccccffffcccc00000000333333330505050505ff05ffffffffffcccccccc0000333300ff33ffffffffffff050000
  | 0, 4 => 0xffffccccff00cc000000000000ff00ffffffffffffffcccc3333333333333333f0f0fffff0f0ffffffffccccffccccccaaaaaaaaaaffaaff000000000000ffff
  | 0, 5 => 0xff00ff00ff00ff00fafa0505fafa0505fffffffffff0fff0fafafafa00000000fa00fafafa00fafa0000333300333333fffff0f0fff0f0f00000ffff00ffff00
  | 0, 6 => 0xfafafafafa0000000f0f0f0f0f0f00000000ffff00ff0000ccccccccccccfffff0f0f0f0f0f0ffff0000000000003333ffff0000ff00fffff0f0f0f0f0f00000
  | 0, 7 => 0x333300003333ffff0000ff0000ff0505fafa0505fafafafa0000fafa0000fefeccccfecccccccccccccccfcfcccc0f0f0f0f0f0f0f000505050505050505
  | 0, 8 => 0xffffffff000000ffffff0000ffff00ff0000000000ff0000ffffffffff00ffffff00ffffff00ffffff00ff33ff00ff3300000000ffffffff050505050505ffff
  | 0, 9 => 0xf0f0f0f0f0f0f000ffffffffffffff00aaaaaaaaaaafaaaffffffafa000000000000ffff3333ffffffffffff00000505000000000f0f0f0ffffff0f0fffff0f0
  | 0, 10 => 0xfafa0000fafafffffffff0f0f0f0fafafffffafaffffffffffffff00ff0fff00ff00ff00ffffff05ff05ff05ff05ff050000ff050000ffffffffff05ff05
  | 0, 11 => 0xaaaaaaaaaabbaabbffffffff05050000fffffffff0f0ffffffff0505ffff05050505000005050000ffffffffffffffccf5f5f0f0f5f5f0f0ffffffffffcccccc
  | 0, 12 => 0xff00ff00ff00ff33fffffafaff00fa00fffffffffffff0f0cdcdcccccdcdccccffff0000cccc0000aaaaaaaaaaffaaaaffff0000ffff33330000ffff0000ff00
  | 0, 13 => 0xfafafafaccccffffccccffff0000000000ff00ccfffffafafffffafaffffffffffccffccfafafafafafffafffafafafafafaffffff05ff00ff05ff00
  | 0, 14 => 0xfffffffffffafffa0505050505000500ccccccccccffccffff00ffffff00ffccffff0000f0f00000aaaaaaaaaaaaaaffff00ff00ff00ff0f0505050505050000
  | 0, 15 => 0xffff0000ccccfffff0f0ff00f0000000050500000505fff0fffffff0ffffff00ffffff000000ff00ff05ff00ff05ffff0000ffcc0000ff00fffaff00fffa
  | 1, 0 => 0xfafafafafafafa00ff00ff0fff00ff0ff0f0f5f5f0f0f5f5aaaaaaaaaaaabbbb00000000000000ff0000000000fa00faff00ff00ff05ff05ffffffff0000ffff
  | 1, 1 => 0xff05ffffff05ffff0505ffff0505ffff0000000000ff00f000000f0f00000f0fffffffffff00ff33fffffffffffffff000000f0f00ff0ffffafaffff00000000
  | 1, 2 => 0xffccffffffccfffff0f0f0f0f0fff0ffffffffffccccffffff00ffffff00fff000000000fffffafaf0f0f0f0f0f0f3f3000000000f0f0000aaaaaaaaaaaaafaf
  | 1, 3 => 0xfffffffffffffafa0000000000330033ffffffff000033330000000000000f0ffffffffffafafafa00000000050505050000ffff0000f0f00000000033330000
  | 1, 4 => 0xffffffff00000f0fffff0000fafa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50401004030201004
  | 5, 0, 0 => 0xc0401001f51e0401080051d0f08071c5030408001b51a040807195030f14080051804170800503000716065151408001350c0f12000750308070611510040108005030f08000e50c040d080050c0b0a0800509080007065
  | 5, 0, 1 => 0xc2904010050c0d08001350f000716205090f08000750c0800072851a270807135041408002650c22040108525220f08075040f14080050f0807242050c04012300503220807065030f08002150c0408001b50f170800205
  | 5, 0, 2 => 0xf3300072050f0800073251a1d0807065310800072050c01230013503220f300750c2f2e08005250800070650c08001b135032d040100504140108005270408071c5220f0807205042c2b08005030f08072a5030f0807115
  | 5, 0, 3 => 0x30800070650c0f0007395180408003852c2b08001350800070620504010800205080007063550431080007504143708005040800073552d150414005030f3300075030f000736503310800075030800073550f083400075
  | 5, 0, 4 => 0xf080007205310f08000750f08000735503220f0716503290f170050c3e08000750c2f08003d50c040201005030f08003852f2c3c230050c043b010852d0c01001350c0f172300503220f170850c042f173a503300007065
  | 5, 0, 5 => 0x32d0f1700503080724065031708000650f08000e20503010800135030f0108005031502170052d0c04001b5150408004051a0f08073f50f300007205
  | 6, 0, 0 => 0xc4808000706603150408000e62f080038134160c042f33000760c0400211626625030f0800076151a1d0807136151a1d0f0807615470408000760c46080007456150c172300136440c0408072460c042f00073660443000716416032d1504170060442080007416
  | 6, 0, 1 => 0x3040800070664e0c0f0807246151a220408076150c0800381364e0c0f17080060c0007161326610042f17080060c04010a08006150c0408004d64c042f3c0800603150208000760c0f0007161360c1d2f08074b60c040108001b64a042f17080060c042f0038496
  | 6, 0, 2 => 0xc042f33000e603154608000760c431723001360c5217080013625040800072660c045117080060c044f0007266032d0f08000760c04080007066501004170800625040f080007603220f08000760c04433000076150c0412000760c040f4f000760c04080021456
  | 6, 0, 3 => 0x15100408003860c22040f170860c2f1723005760c041708004561a1d0408072665610042f170060c220f08071362f552c08001360315041408006540c0408000760c170108001360c080007134561a1d040f08076440c0400071660c0f0800074560c04533000076
  | 6, 0, 4 => 0x10045217080060c04080007196031504080021615041708002065a0c0f08000760c040f08003860c042f59003860c430800381364308072413416000c0408001b5151d0408071c6150f08000720643170800134160c0408072445609040800074565815220408076
  | 6, 0, 5 => 0xc29040f17006151a2704080761a0f08000713600030f0807245031508000760600030f1708005150c0408005f65e042f17080061a040800212665d0c042f17006030f08000720615040807242060c5c2f08005b60c045308000e60c040800382664e0c0f0007166
  | 6, 0, 6 => 0xc042f1708646500c0408003861509040800076440c170800136040f080007206251563080007603480f0800076150c0108001364e0c220f080760c22040f071660c040007164560c0408006226615610408000761a08000713266031530000713603150f3000076
  | 6, 0, 7 => 0xc632f08073f60c04680800386441a04080007615040007162062d150c17001360c04670800076151a1d63080760c660417080060c2708000713665030f08000760408000726206440c0807241360c2f0007361360c1d220f08076430007161341615080007131c6
  | 6, 0, 8 => 0x30f0800070666c4c2f3c080060c04172b0800600030f00071650c040800076d60c0f4308000766c2f3c0800416036b0f0800076102f1708001360c04170a080060c042f3307246150c046a080060c042f6933006042f172c230060c042f17330060c041708001b6
  | 6, 0, 9 => 0xc04531708006150c6c3c080060c04010800266040f0800071c60c0f086e000760c080007061364e1a0f08000760c040108003860c04010800136150c0408072a60c040f01080060c433000071360304300007266150c040217006045217080041603040f3000076
  | 6, 0, 10 => 0xc047108000761a22040f080761a040800074560c042f0800706560c0443170060315220408076560c0452003860003220f080752d0c041700266042f1708006f62d0c040f170060c040807240660c045308072460c6c040108006440c0007161360c04170800066
  | 6, 0, 11 => 0x443172c0800604522c08003860c732f17001364e0c0f4f000760c222704080764c2f170800136150408340007615043300072060c040807061161504080007326150c0800211365d0c2f1700136150c220408076150c040800726002d0c0401005150c0408001b6
  | 6, 0, 12 => 0x6b0c1d0f080765822040f080760315080724136150c04080076603150f08072460c042f30000e6151a0408750764e0c0800070660c040007160660c0453000716603151708001364e0c04010800603150f17080060c04740800076150c0408212460346080007266
  | 6, 0, 13 => 0xc040f08002160c047c4317006560c2f003813610042f08003860c047b0800076441a08000713603040800212660c047a170800603157908000760c0478170800603150433000762d150c04003860315040007366770c0401080060c1d080007066251d0f0800076
  | 6, 0, 14 => 0xc0f08000713615040800077f6037e04080007650100408003860c172b0800136150c040021166440408000720603040f17080060308000713266030f08000726615100417080062d0c041701006030f0800071360c2f3c08007d62f172c23001360c22040807066
  | 6, 0, 15 => 0xc042f08008465610042f003860c0f0800078360c041708008262f2c080038136251a0f080007603040807242660c042f17590060c52080038136031500071613603150f00071660c0451080038603041708002660c0481170800603040f0807246802f0800077f6
  | 6, 1, 0 => 0xc042f23003861a04080007066440c04080007600250f0800075042f1723004162f170800136f60344040800076150c04000739600030800070650003040108005150c048708006048608000741609040800072660c042f17850060c04013c080060c2f550800576
  | 6, 1, 1 => 0xc04080062456150c2208071365e042f08003860c040800078962f88170800136150c041723006150c0417001f6001a1d0f080750c046a0800266560c43170013610045208003860315220f08076151e0417080060c042f69080060c045333000760c042f0800406
  | 6, 1, 2 => 0x31d0f08000760c04732f003860304000716266150c2204170864c042f08003862527040800076150c1d79080760c040f08072a66b0c2704080768b0c0408000762d150c04010060c040f080711603040f00071660c2f173c23006500c0417080068a0c0f0800076
  | 6, 1, 3 => 0x3041701080060304080007456042f2c08008e6151a0408002160c042f080e2460c042f086438600150414080050c740800071360c48220f080760c2f17001349643172c08001360c046817080061a1d2704080760c040800078d60c0f0800078c60315040800386
  | 6, 1, 4 => 0xc7c4317001360c08000706456150c0408006260c2f140800136102f0800381360c220408072660c7b080007136150c290417006042f552c080060c040800074560c781708001360c044317230060c0f2308000760c048f17080060322040f080760c042f083a076
  | 6, 1, 5 => 0x151a0408073f60c042f000e1661a04087507266560c04521700615043000072060c0408212426615080007137f6560c6c2f3c0060c042f08009060c0443080038604430807244160443170800416150c22040716604520800384160c08002113266000f080007205
  | 6, 1, 6 => 0xc042f9200076034408000713600030f30000751504171408006001a2704080750c080724132662f2c3c0800136042f2c08005b60c042f1700916042f0800386f60c1708001326603290f08000760c0f0807241360c7e0800071360c0f1708001360c0b040108006
  | 6, 1, 7 => 0x25150f0800076440c080007606150c4f00071360c2f2300381360c94080007136150408000e206440c0f08000760452172c080060c6c2f08008e6000c0108001356c2f2c3c080062f172300134160c0f0800073f60315080007066042f1708009360315040108006
  | 6, 1, 8 => 0x440c04170800625150800071360327040800076
  | 7, 0, 0 => 0xc04431708001371d2f08000713417250315040800077800c04430800077030c2f3000071370c040f080007137950c042f0800077002d150c04170060c5c042f0800387000c042f33000761a0c04430800077042f00071613417000c27040800076000c042f00073660c1d042f086e0770015040800071c6
  | 7, 0, 1 => 0x800c2f0007161370c042f1708005770c2f080007131c74e150c080007137150c040007161374e150c0f0800077150c040f00071670c042f080007917250c632f080007700560c2f17001360010042f17080060c0443080724137650c2f0800071370c04080007132670c61042f08000770c040f080007267
  | 7, 0, 2 => 0xc2f55170800137002f172c0800136032d150408000770c042f300007137000c0408000706677150c041708007000c04530800076440c044308000770c042f0007162074e150c0408072472f23080007134171a0c1d632f08077150c1d0800071374e150c041708007150c1d0f0800077150c04000716267
  | 7, 0, 3 => 0xc1d040f08000770c042f086e073f74e0c040800072670c1d430800071370c042f1708007d7000c042f17230064e0c040f08000770c0443000716137000c0486080007665560c042f17007150c22040f08077150c04170108007150c04080007457150c22040800077000c1d632f08076150c23080007137
  | 7, 0, 4 => 0x150c04960800077150c04173c08007000c04732f170060c4323080007137004c042f17080060c6c042f3c080070003150800071360c48042f23000770003150f080007603150408000720700150c0408002164e150c0400071670c042f3c08003870c1d040800072675a150c040800077042f173c0800417
  | 7, 0, 5 => 0xc480f08000760c042f0834000770c042f3300072070315480408000770c042f0800073270c042f0800074b70c1d2f086e0713744150c0800071370c9743080007137044308000713417151a040800072671a802f080007137151a04080007137000315040807246151a040f0800077000315041708006
  | 7, 0, 6 => 0x30c042f33000770c2f170800135770003040800072660003040f0800076030c042f00073675d0c042f08000770c1d04420800077030c2f080724137800c4308000713700560c042f00386650315040800077150c27040800077030c2f170800137950c2f0800071371a0c4308000713780042f080007207
  | 7, 0, 7 => 0x150c04086e00077030c044308000774e151a040800077150c04080007067440c0408000713700042f2c0800386000c04430807246440c430800071370c0453080007207000c04431708006000c045208003860003150400071660c29040f0800077036b15040800077042f086e00074170380042f0800077
  | 7, 0, 8 => 0xc042f0800385b70c2f08000713997150c0402080007700150c2204080760c042f080007987560c042f1700387560c042f1700137000c2f1723001360c042f330800077030c2f000716137030c045308000772d150c0800071370c042f0800077f70c480443080007700042f1708006f6100c042f1708007
  | 7, 0, 9 => 0xc0452170800387000c042f1700496000c2f080038136002f080724134160c042f1708009a7000c042f08000e61e0c042f17080070c0443086e000770c04420800073f70c482f230007137002f170800134160c5c042f17080070c4804860800077000c04430007166000c04420800076560c6c042f17007
  | 7, 0, 10 => 0x150c0807241366c042f172c0800725151d0408000776b150c1d0408077482f0800071341700150c1708001362d0c04080007267150c460408000770c04080007264570c1d04632f08077151a04630800077042f172c08003872d0c040f08000774e150c044f00077042f172c08001370c22040f0800077
  | 7, 0, 11 => 0x3802f0800071370c732f080007137031504080007137002f000716134160315040f08000779b0c2f170800137000c040800212665d0c2f080007137000443080007416000c042f1408006150c480800071370010042f0800386150c04087500077150c480f0800077560c04430800077030c042f0800387
  | 7, 0, 12 => 0x150c000716136000c041708002666b150c080007137000c040f08072460c2f17080038137000c7e040800076000c43080724136150c04080007607000c040f17080060c632f080007137000c08000713266000c431708001360315040800072672f086e0007134170c0496080007267000c0f080007136
  | 7, 0, 13 => 0xc0401080050c042f3000072070c48040f08000770c2f080007137f70c48430800071370c6c2f170800137800c042f0807247150c04080007837150c086e00071370c042f0800079c7000c04080724266030c4308000713700042f2c3c0800644800c040800077800c042f170800725151a040800077
  | 7, 0, 14 => 0xc430007161368a150c04080007700042f080038416560c042f173c007042f0800078c41700151a1d04080760c042f17140800710042f170800387002515040800076000c2f3000071361a0c042f08073f70c047c43080007700150c044f000760c480408000726700440c0408000760c042f2300078c7
  | 7, 0, 15 => 0x42f230800074171a0c1d2f080713700150c040800386800c042f0007167000c1d0f0800076150c040800078c7000c0400071626603151d0408000776b0c04080007267250c2f0800071370c43086e00071370c040f080007067004e0c0f0800076000c040f00071660c042f08000e2076b0c040f0800077
  | 7, 1, 0 => 0x150c042308000770c042f1723001370c042f55170800700151a080007136000c22040f080760c1d27040800077000c04170108006000c04080007456150c040800071f7000c04521708006560c430800071379d0c042f0800077000c6c2f3c080060c042f1708008e7030c042f08000e7042f172c3c08007
  | 7, 1, 1 => 0x150c080007136076c042f170800417150c0f080007137030c042f14080070c042f080038137042f080724134179f0c042f17080070c1d044308000770c2f08000713497042f17080038417042f17080013417150c040800212670015040800072060043080007134169b0c042f0800387150c040800079e7
  | 7, 1, 2 => 0x150c040f0807247042f0800073f417a10c042f080007744800c080007137800c2f170800137150c7e040800077150c04170800387150c04170800137150c040f17080070c6c042f0800387150c080007132670c4604080007267100c042f08003870000030f08000750c04a02f17080076c4c042f1708007
  | 7, 1, 3 => 0xc6c2f173c08007001a040800072660c042f1708002070c04860800078c7000315043000076150c6c041708007150c04080724267001a040f0800076800c2f0807241370c04432308000770c1d042f08071c7151a040800071c7150c04170800267150c040807241370c2f173c08001370c042f1708005b7
  | 7, 1, 4 => 0x44150c0408000770c0497430800077150c047908000770c487e04080007700150c040108006150c040800073f70c7c430800071370c040875000726700440c0800071360c042f0807242071a80042f0800077150c29040800077
  | 8, 0, 0 => 0x2f0800071341600560c2f08000713700030c042f0007167002d150c040800077000c2f086e0007137650c48042f080007800000c2f00071613665030c042f0800078030c48042f080007800000c04430800076800c042f0800071381a0c042f08000713800030c042f080724700030c042f1708007000c482f08000713700030c2f080007137
  | 8, 0, 1 => 0x42f000716416250c1d042f0800078009b0c042f17080071a0c04632f080007800150c48040800077000c042f2308000770000150c0408072460048042f0800074170000150c0417080060c1d042f0800073f865560c042f08000780000150c08000713600000c042f08003860000042f080724416000c042f0800078c70000042f170800416
  | 8, 0, 2 => 0x251a0c042f0800078000c042f0800073f70c48042f080007138030c042f080007138000c6c042f1708007000c042f0807241370000150c040007166006b150c040800077000c042f170800387000c042f17080013700800c042f0800077000c04632f080007700000c0408000726600000c040f0800076000c04732f080007700000c43080007136
  | 8, 0, 3 => 0x800c2f08000713700150c0408000713700150c040f0800077001a0c2f080007137000c042f08000749700042f080007134170000151a040800076560c042f080007138000c2f23080007137030c1d042f08000780c48042f0800078c8001a0c1d042f08077000c1d2f0800071370c042f086e0007138000c042f00071613700250c042f0800077
  | 8, 0, 4 => 0xc1d042f0800071380000042f172c08006000c042f086e0007725030c042f080007800150c1d040800077000c042f0800071c7004e150c0408000770000560c042f1700600650c042f0800077001d042f08000741700030c042f3000077000c04430800071371a0c042f0800071c8000c042f080007207000c042f173c0800700150c04080007267
  | 8, 0, 5 => 0x30c042f08000720800000c2f08072413600000c2f1708001360c042f2308000713800000315040800076
  | 9, 0, 0 => 0x150c04080007600042f080007416560c042f0800077000c042f00071660c48042f0800077030c042f0800077000c042f0807246000c042f1708006000c2f0800071361a0c042f08000770c1d042f08000770c042f080007137
  | 10, 0, 0 => 0xc042f0800076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x55ac2b05cbeb399c0003c0f00c33dffffffffffffffc2000fffc3f0ffffc2000fffffffffffc2000fffc3f0ffffc2000fffc3f0ff3cff800ccc8320cf30c2000
  | 0, 1 => 0xfffc3f0ff3cc200055ac2b05cbebfffffffc3f0ff3cff9fcfffffff0a2800000fffc3f0ffffff800fffc3f0ff3cc2000fffffff0aeb00000aaf03c0afc3fc1e0
  | 0, 2 => 0xfffc3f0ffffff9fc550fc3f503c03e1ffffffffff3cffe00fffc3f0ffffc20000003c0f00003dfffaaf03c0afc3fc1ff0000000000000000fffffff0a2800603
  | 0, 3 => 0x1ffffffffffffc2000fffc3f0ffffc2000000000030c73dfff0003c0f00c3007fffffffffcf38c20000003c0f00c33dffffffffffff3cc2000
  | 0, 4 => 0xfffc3f0ff3cc2000000000000c3001fffffffffffffc20003337cdf30cf3dfffaaf3fcfafc3fdffffffc3f0ff3cc200055ac2b05cffb39ff000000000003dfff
  | 0, 5 => 0xf0ffc00f514ffe00fffffffffffc2603ffffffffffffffe0fffc3f00a2800000f0fc000f514ff9fc0003c0f00c33dffffffc3f0fffffe1e00003c0f00c33de00
  | 0, 6 => 0xfffc3f0ff3cc2000550fc3f503c020000003c0f00c300000ccc8320cf30fffffaaf03c0afc3fdfff000000000003dffffffc3f0ff3cfffffaaf03c0afc3c0000
  | 0, 7 => 0x3c0f00003dffffffc3f0ff3cc21ff000000000003d9fcfffc3f0ffffc2000fffc3f0ff3cc2000ccc8320df34c2000550fc3f503c03e000003c0f000000603
  | 0, 8 => 0xfffffff0a28001fffffc3f0ffffc21ff000000000c300000fffffffff3cffffff0ffc0ff514ffffff0ffc0ff514fffff0000000f5d7fffff0003c0f00003dfff
  | 0, 9 => 0xaaf03c0afc3fc000fffffffffffffe0055ac2b05cbeb399ffffc3f00a28000000003c0f30c73dffffffffff0a28006030000000501403e1ffffc3f0fffffe1e0
  | 0, 10 => 0x3d9fcfffffffafebfc1e0fffffffffffffffffffffffff3cffe1ff0ffc00f514ffffff0ffc0ff514ffe03f0fc000f514c2000fffffffff3cffe03
  | 0, 11 => 0x55ac2b05cffb39fffffffff0a2800000fffffffafebfdffffffffffffffc26030000000000000000fffffffffffffe00aaf03c0afc3fc1e0fffffffff3cc2000
  | 0, 12 => 0xf0ffc00f514ffffffffc3f0ff3cff800ffffffffffffe1e0ccc8320cf30c2000fffc3f0cf38c200055ac2b05cffb399cfffc3f0fffffffff0003c0f00003de00
  | 0, 13 => 0xf5d7ff9fccccbf2fcf30fffff000000000c300000fffc3f0ffffff9fcfffffffff3cffe00fffc3f0ffffff9fffffc3f0ffffffffff0ffc00f514ffe00
  | 0, 14 => 0xfffffffffffffffc0003c0f000000600ccc8320cff3c21fff0ffc0ff514ffe00fffc3f0afebc000055ac2b05cbeb39fff0ffc00f514ffe1f0003c0f000000000
  | 0, 15 => 0x3c0f000000000fffc3f0ff3cfe0000003c0f000000603fafffcfffd7ffffff0ffc0ff514c2000f0ffc0ff514ffe03fffc3f0ff3cc2000f0ffc00f514ffffc
  | 1, 0 => 0xfffc3f0ffffff800f0ffc0ff514ffe1faaf3fcfafc3fc7e355ac2b05cbebffff00000000000001ff000000000c3001fcf0ffc00f514ffe03fffffff0a283dfff
  | 1, 1 => 0xf0ffc0ff514fffff0003c0f00003dfff000000000c3001e00003c0f000001e1ffffffffff3cfffffffffffffffffffe00003c0f00c301ffffffffff0a2800000
  | 1, 2 => 0xfcfff2fff34fffffaaf03c0afc3fc1fffffffffcf38ffffff0ffc0ff514fffe00000000f5d7ff9fcaaf03c0afc3fdfff000000050140200055ac2b05cbeb3f9f
  | 1, 3 => 0xfffffffffffff9fc000000000c3001fffffffff0a283dfff0000000000001e1ffffffffffffff9fc00000000000006030003c0f00003c1e0000000030c700000
  | 1, 4 => 0xfffffff0a2801e1ffffc3f0ffffc2000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xac6b10cbeb399c00fdff70fffffbfffffffffffc029550ff02008ffff0040afffffffffff2955aff02008ffc00040000fd7f50000ff950ccc8b22cff0d6aa5
  | 0, 1 => 0xff02008f0000040000ac6b10cbef7bbd00fd7f50000ff9f4fffffff000029150ffff7fdffffffd5a0000000000000000fffffff0fff2915a00f13c40fc0fc1e0
  | 0, 2 => 0xfd7f50ffeff9fcff0ec3bf03f03e1fffffffff000fff5000fd7f50ffe2915800fdff70000ffbf500f13c40fc0fc1e500c8b220ff0d6aa5ffffffff00129753
  | 0, 3 => 0x3f0000ffffffff0ffe29158ffcab2affffd6eaf0000000300f0040aff0280affff006affffffffcff0ffbf500354d50fff291ffffffffff00129552
  | 0, 4 => 0xffcab2af000d6e0000000000fff000afffffffffffffffff33374dd300f2955a00fdff70fc0ffbf5ffcab2afff0d6ea500ac6b10fffb39bf00000000000d6aa5
  | 0, 5 => 0xf0ffc00f000ffe0000008020ffe00209fffffffffc0ffff000fd7f500002915000fd7f50000ff9f400354d5000f2915afff33ccffc0fc5e000fdff70fffffb5a
  | 0, 6 => 0xfd7f5000029150ff0ec3bf03f0141a00fdff70fff2915accc8b22cff0d6aa500f13c40fc0febe50000000000000000ff02008f000d6ea500f13c40fc028140
  | 0, 7 => 0x354d5000029150ff02008f000004a5ffff7fdf001ffdf600000000ffe00008ccc8b22cff0d6aa5ccc8b22ffffd6eafff0ec3bf03f03e1aff0280af00100603
  | 0, 8 => 0xfffffff0000291f5ff02008ffff004af00000000fff0000affffffff000ffff5f0ffff7f000ffff5f0ffcd5f000fff500000000ffffd6eafff0280af001d6ea7
  | 0, 9 => 0xf13c40fc0fc140ffffffffffffff5a00ac6b10cbfb399fffff7fd00002915000fdff7300fffffffffffff0000293510000000f03f02e0ffff33ccfffffc5ea
  | 0, 10 => 0xfd7f50000ff9f4fffffff0fc0fd1f000fdff70ffeffbfdffffffff000fff55f0ffc00f000ffea5ffffc0af001ffe03ff02008f00100402ffffffff001fff53
  | 0, 11 => 0xac6b10cbfb399effffffff00129552fffffff0fc0ffbf5ff0280affff0060bff02008f00100402fffffffffffffffffff33ccffc1fc5e2ffffffffff0ffff5
  | 0, 12 => 0xf0ffc00f000ffe00ffff7fdf000ffd50ffffffffffffd5faffcab2afff1d6ea7ff02008cff00000000ac6b10fffb399eff02008ffff0040a00fdff70000ffb50
  | 0, 13 => 0xffed68acccfdff7cff0ffbf500000000fff000afffff7fdffffffdfeffffffffff0ffff500fd7f50fffff9ff00fd7f50ffeffbfdffffc08f001ffe02
  | 0, 14 => 0xffffffffffeffffcff0280af00000600ccc8b22cfffd6aaff0ffff7f000ffff5ff020080fc00000000ac6b10cbeb39bdf0ffc00f000ffe05ff0280af00100402
  | 0, 15 => 0xfdff70000ffbf5fff33ccf000fc5400000802000000201f0ffff7ffc0ffff5f0ffff7f00029550f0ffc02f000ffe01ff02008fff000400f0ffff5f000ffff4
  | 1, 0 => 0xfd7f50ffeff958f0ffc33f000ffe1500f1bc60fc0fc3e100ac6b10cbeb399c00000000000000a500000000ffe000acf0ffc00f001ffe03fffffff0000ffbf5
  | 1, 1 => 0xffffffff001ffff7ffffffff001ffff700000000fff000aa000cc33000003a15ffffffff000fff50fffffffffffffffa000cc330fff03abf00fdff7000029150
  | 1, 2 => 0xfcffff7fff0ffff500f13c40ffffc1effffffffcff0ffbf5f0ffff7f000ffff00000000ffffd6cae00f13c40fc0fc1e00000000f03f0040a00ac6b10cbeb3b9d
  | 1, 3 => 0xfffffffffffffdfe0000000000f0000afffffff0000291500000000000002a05fffffff0ffeff9fc0000000f0010060300fdff70000fd1f00000000300f0040a
  | 1, 4 => 0xfffffff00002bb55ff020080ffe00008
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 162 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 162 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 162 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 162 then wireAt i else 0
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
  | 4 => 7
  | 5 => 169
  | 6 => 1054
  | 7 => 1601
  | 8 => 543
  | 9 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd80a9273d3d2ec83928dab3a8d281eed67c53ebd501e75ac011ad37d
  | 5, 0 => 0x6443da4061cf0b83600eb3735ef973a35d9d9f595ccfca995c5c50de59126ac7539ede1951c199034fcc12d24bd5b2ca4a4663ac4a27930e495a65ba47d6608d475328ab4695b9644487feee4187b31a417a1b183feb38353f1280b63ea483383e868a723e0e03a93dd755e43dc2f0133d8acef338ea540638d4effd37cff43336162983342a894f32ee33fe31e75eea2dc6efd22d7481a1291f3d3f249fc8fd23ed5afb20695ef21e73d8c11e269ba21d6023491adf429e197b118f175f3fed175b2a4815ed837c155c75431415854210d63e3d108fc9f70faa215c0d2e50610c2caec00a30632b091ce9aa06cfb05d0427118603c497a70135ea0d006f71b4
  | 5, 1 => 0xc39eb1d4c32d01dfbe6054d7b9432325b8e1f019b81b77c0b734f84fb681c953b67feaa0b5e45bf7b470dabeb32335d2b2eed4d4b2b5eb73b265056db21a9464b13008c1b0ab8429af7452ffaf6c3e97aad36605a6bec6a1a4d0868ea3e92ec19fb064ac9d6b6ec69bc727809abf61ea96b9a12b959c1451944440ce92808060927b8d0291180ef58e04d2978df08b238d281eed8b71de708ac1124289e3152787779ae586f87d2c821f48e27ebfbd187e1c18ee7ab79dcd78ab62bc77d746b577b58741741f4f37727ef4b271f93b9d717bba84716f6e82710feb00708a2ab96f67324f6ce030aa6cc603a86acf080c6a505dfc69f9308c68ad289e65e2172a
  | 5, 2 => 0xffeaebceff96e99ffe8684bbfd99d9d4fd2c96e9fd25d0bbfa92206dfa6e8e58fa67a217f87f3e0af83df057f6da4cd0f61e0399f3f578e5f38b5a2ff2f36783efb88ee8ee5b088ae88d3260e788099ae47d015de29d2f36dfb4e454de5cc3d5dc3aa2ecdb44fcccd79f1912d52b9c4ed384c49fd28b48aad20ba0e5d115726ecfe72c0fcd6ab7accd25bc5dcd1f6bffcc98ca70c8824449c7b516f5c59c7adfc3f1cc88
  | 6, 0 => 0xe11f88e0df7960b0db727de0d93b2210d587b960d4cfa230d2893920d1444820cb83bb60c277c5c0c16afe00bcdb1020ba441720b7c7d970b7865740b156d5e0af0576e0ae780680a6b045009d8f39b09d61b670986f7e9095f5c430915fe1708d7f62e08c84e4108ba74ab086f868e085721ff084493fb07eef283075f48af073f44a906242b94061dee9105aff5d505a9cb9c057b9a3b0565fa86053fb7e905250efe049f822d03c6fa1803a7940c035a2eed034e2fdc02f6c97c02a503db02475b1c01c9ea4d01858c60017c992b0161ef60015e20280155e134014b8fc801442a0600f0e3ae00a85b15009c0038009842f40084970d0080e9630021319c
  | 6, 1 => 0x1d990caa1d473e1e1d1339621d0e65291c91bdd51c264b8e1c0861cf1be9ab121b3a2e0e1b243ded1b059b4a1ae57fc31ae554351a92b70919c0038a19af61171901cf5d18c41901184ea60d180a9c0917d9b59417c24af117b0d5ef1796de8817802805168a94bb166915f1161e143616034669150c572a15064eb614e05e4f14db3e0f14c424b714561f6f1415854213ecf13913da31d513b4fcdb138464a0133c331c12d849b812cb14c012865704121169221209b54911ca3ec311abb01b1194e2b1114b9fd510fa7cf010669b3c0fd72f710fd2c3540fc997920f62cd430f06c4770efd143c0ed6183b0ebf4ad10e4dfd540e3a90fb0e388cb00e2cbd68
  | 6, 2 => 0x2bedc5d12ba27d712b85e7b82b7961372b3eaee92b02aa232ae695562a8a095b2a8401f32a3ed9ea2979f96a296057ba295cb8f729541abe281d6b7427ee85d027d3d7fb27bb0696278f668c27390ca5272d5b6b26b96e1b26a371fa267fe9a526682a6f2605b91f25ec4e81255d0960250f3db524fe401b24abf43224358b81242f2f082402dac123a1f180233db2a22274063622725c46226ea30f2256ac1b224005502205532a21c73131219033c2218b9ee820f132ae20ef29e120d4f66120b566dc20934e40205e4de5203d5ff4203d0b3320257d751feea7ce1fd92f451fcc19671f98fd591f6ef8a71f380cb11eb6f18b1e527fdc1e4b88051e3c64b3
  | 6, 3 => 0x3d0500763c97b1a23c2573fb3bd5fbc93bcc4b8e3b5bc78f3abc37383aa873573a7f73ba3a4c3d0c3a4639fc3a231f3039bfb9bf392363473902f8b538f7d1fc38f6b3ae38ed67383814ef8237f9d77837714b5836e34e7c36a22e6636950bcc35b4ca9635ab4eb7358a913f355c0907353e8b0935018cb734bd92e334a18784338def0e32e2feee32d2f00d320a226331f7004b31e5caca31cc0d4d31a90e84312387673120427a308f9d4f30814ff13062d3692ff6b33a2faa6e5a2f5149132f43e1072ee14f7b2ed376a42eb288b42eb1aa0b2ead87ba2e9c61b02e95622f2e43b4962d8d3b892d6b378a2d5ea3882d4190052d1471ca2caeb9592c231b97
  | 6, 4 => 0x4bea11a04bd5b2ca4bb9f9a74b4235f14b2cf85c4b2a09a94b1f553a4aa65d5b4a8fe4a44a31d1b84a23da1c4a08fd634a05235f4968147649067a2648d69aa648bfad1f48a697fb482766c147f5a0bd47eef79c46f8474e46c8fd9f468afb49467e6c014646e0764610216745c0fcba45aa2b91459c63af4550fb1444ec895344d53fa344c4899044c206c143b5636943aebfc643a8d4214394238f4342912f433c99aa42d493b142b3cd7c428c57a4423e1422423c7d694226a3c4421e5f3741caa551419089a3413b88164092a315406701ca401c1f443fae5c663f77ffb73f6fb3563f125af93ee3d0a13eabaf813e7c507d3e53d7153df477883d3cd729
  | 6, 5 => 0x5cf85b635c8e5b1f5c6d3ef85c6222725c45d2c05b9ea8335afa90355ad875055a0e924359ff432c59df76b159577a6a5931249a58bcfd2358a1b0a45835fbdc577aa6305738c896572c9c7056c0a13056ad197f55cfa3d1551a4f68550fe02954bb1dd6545f52f45458b12154530d6f543b55a953c998ef53a89e1453896103538205c951f23e4c51c03af45192f7f951924dfe51611a4d50e198d150a17daa5086d692506d75dc501d02394fe7e19f4fc134884f8d09444f8270bd4f38733f4f2e5af84f2be3f74ee082ab4e99c0194e8b826d4e79c6324e7674254e57a3874e4c7e254e046a534dffa1894d9973384d5384fe4cde6d654cc9953f4bf19050
  | 6, 6 => 0x6da849806cfbb9a86cf279076cf0f31d6cdd39176cdc17666bca7cfa6af0531e6adb6b746a853b2b6a49c46d69904ec9692c5bf4690f324568be3e4468830a786871fec7681006cf66e7d8c966d71ce566a61aea66a24aa9663e66bf6631fe15660b5f6865c62ebe65b5312465a80c2c659b381264bb5cd264a1ee12643ec3ec637bacde636f1d966357b94b62c5a03262b58e1c628461666268093f625b3ec0621a9eb961eae90961b068e0613f78e460c2b27360b03220608c6157605a2ead6059dc2c605813bf604c1744603fdd45602d4b3f5e8c7f675e4862125e26d6a45e098afe5dc5e6a75d8a4fb95d7e15e85d6c623d5d6a45655d5f59545d4a29de
  | 6, 7 => 0x7d43a2b57d3fd9627d3ba6787d308eda7cbb798f7c6318d37c07572e7be1b65f7bac5a4d7b24bdcb7b198e4f7ad2b1d07ac203ee7a59250079f54116799353ac793fd518793684557924b78e78aa1b3b7890986077b58741770682a876a180d07664e0737644f20d75aea5d4759262397576486575529d08754b75e27548eccd7547ac3375402fc57444e0177430eac874297a2b7416052073ead01173948a1d73746c2373705eb77275de02727354ed720f930f71a17aaf715349d87115383170e8c03d70e71281708a2ab9704a1b4770420422703bd3727020915d6f6478c36eff18856ef5db166e7c8f1a6e51cbe26e3cbd376dd829016db2c7586db10354
  | 6, 8 => 0x8ea02d678e938c508e8da95f8e4e35018cf1ae0c8cb8c27c8c6bca508ba7ab5e8b288da58b21a1648aa378ed8aa1b4e98aa13e2d8a62581e8a23cf0e89fef2ad89e99ac989898b3389616fa0894231a3892b672e88d6051288bfdec788a5e8a588681f8b88514f3b882a0a908829429d87817de3877feea887640e0d868a24cb8666d2f28458280b843a01ed84359c898419e66682aa039a828be9a781e8457d81b43f7881b2852a80f4326980a20c57808c1c837fce30dd7fadc64b7f9ac1aa7f72d93c7f6434077f30a7b17f1f48967f1ab1dc7ef54a257ee7ae467edb9a9e7e5aa1887e4e37367e3460e17e2001327df88b5a7df3c8327dad2c0e7d53aab8
  | 6, 9 => 0x9b65eb6c9b39b3cf9b1247979afff91c9aec82239adb9aeb9ab7f3729a97cf0e9a63130a9a445c4d98eb2b0e98e67e9d98c3bed6989d0be2983d959098106d5d97f831ae9708cd8896e9c96696b7b78a96ab9d7b9685419e96600761964cacef9610e6bd95cd731d957de50595535ea094db20ef94b1cd8f93f7343d938b0a029383c124937a82fb936f842493362f3b92a4c2c1923c277792399e629234e3109205890f91e87ab691dc35af9180cfe5916d6e8c91512af1913c453e90db81a690c2f9d490bad9ca90b3caf990a4eb1b906c34399037dd7c8fb5df208fa029e88f9ce4d08f9c91128f6a616f8f5946698f4084088f3900e68efa56868eeac0ea
  | 6, 10 => 0xaa30b36eaa1ba8b3a95085e7a94d6697a9060c56a9009707a8f52ea1a8ec0c70a8be133aa8ac322ea8a0be17a8727c55a840e73da8193f3aa810745ea7d48bffa7b70882a74bccfea74610d3a72006eda6eaaadba691012aa6713dcca660055ca647c9ada6167490a59ea2caa592c8c7a5525c78a53adc7ea519f432a4ab6539a49c44eea47d430ba4351d4fa41512fba3cedb92a3934aa5a384d6b7a2cd3213a1dd53c5a193f693a149c944a1379b55a07af23fa069a8789eb8ff209e7745fd9e5d7c6f9e5232709e45b0099e33e0809e31851a9e2dbe589e29fc8a9de84fae9db09e269d92bdec9d8463749d5e40bb9d2430019d1b46d99c1d43d79bc85fb7
  | 6, 11 => 0xb94b6405b941672fb8ba60a5b8a0eb37b84c4845b7fe176eb7a2a9e1b73ba46fb6f21876b6e5fbecb6865acbb62d396eb5e1a8aeb5d73032b5400809b5275cb0b4e7dbd1b4ce464bb48dd4dbb4660c8fb3fa08f0b3f2a11cb39c4f10b37c63ccb32a45f6b2754a90b25a85abb1cbd284b1abdf08b1a27f24b170c127b143219db1319265b1235e3fb06b3490b03b1c5fb02cebc4b00d48f8aff4d2ceaf873354af2dd80eaf03767eaedc012cae9485beae69b861ae6720c7ae5d7d69ae54081eae051f95ade1a844ad9e9242acd99b96ac7f3c2fac1a49a1ac072602ab93ab1aab8765cdab74c811ab23cba6ab22ed9eab05a67fab03b01faaeed71aaa4c6581
  | 6, 12 => 0xc7f461b4c7aec757c76087dec75cace6c74d6610c7290989c70c5a48c6f5b774c6c3bc99c6a3ec50c68382cbc60d6e20c5dcbe05c5c57f72c5a95344c5a017bbc58c95ccc566fd88c50f1914c50125f3c4f2da93c4d92f77c4a72eb3c486eedbc3ebe547c3db5c70c31cb7fcc315fde2c2edb199c28a9bcec285fee0c22c8166c1d71bc1c1d306a8c1cf8b61c176fd74c120e699c0cd3770c0a00eacc0763040bff45771bf6796dbbf379d41bf0d94a0bf088a57be59099dbe15617fbdf6ca6bbd877412bd15572dbd120092bcbdc7a6bc9f72fcbc4b8839bbe3b2d8bb91ede1bb0124debae3eb25ba0d07c3b9f132a2b9d9c977b9c1d36ab9720104b951115d
  | 6, 13 => 0xd7c90b2bd7c4a83bd7a7b246d74fb8b1d74c7487d72dc157d6c95db9d5e86b3fd5a5241cd5958e80d581c8ddd54afafdd544709ed52a9519d507cabad42c5604d3ed2044d3ce33ded3bc0852d3770c60d313dc7ed2d043f9d28acbebd24398e8d1f5bbcbd1177d5bd096586cd03a4fa0d00c3d36cfecff39cfda818dcfaf6ee0cf64d69ccf61d17ccecd6000ce955c10ce8bf19ecde4fb5ccd96df15cd93247acd5b0785ccb254c2cc8c1feecc67da50cc27a264cb5a69f6cb4022ebcaea151bcae4cf83caa677e4ca9699bdca44c2dbc9f74faec9d11e18c9ba68b7c9a45353c9995479c9561203c8845cafc821dd01c8147d3bc808eb21c803b5f7c7f7dc05
  | 6, 14 => 0xea400da0e9cd10eae9cc6a14e98553e2e9750443e9141bbfe911acb9e8d91e95e828a90ee77359b8e72fa03ee7282ed5e6cd3fafe68a060ee657861ae6535bd2e5d796c0e568c2abe4e004dee4be2fa9e49f78ece484d32be4713dcbe4525ffce3a7915fe39037cee2a22ed1e2746fa9e267e590e1ca9d55e15c7fa5e1370215e0e498f6e0834d89e05e34b9e03a41a5e006af77dfdd78cdded964a1ded069d8deb2f1dbde9f40b7de76a818ddb39b1edd9496fcdd102cebdc7840b3dc6a50eadbf0a4d8dbc78eb0dae0771bda9ad626da4c6b82da255091da010457d9c1cb4cd9be915cd9a21c17d957f101d94e7381d9437023d878f6b8d869437ed80d27f8
  | 6, 15 => 0xf92d62a1f8f09b52f8603c34f80b1241f7ef4aebf7ea40d2f7d3716df7560a7bf7347db7f718227df7160226f6d03a18f6c44b46f6920993f61ebfe7f56729dff552cfa2f4fdd98df4d98d2ef4d981f0f375e9a7f30446e1f28b1903f2323363f227b230f21f95a7f203f54ef1da4f48f1ce993cf1cdbb34f106e14ff0c67649f0c172c3efee4f89efe4c917efc5f8c3ef56ffc4ef486a15ef38a241ee9cb55dee93bd73ee7f5995ee70be08edf0de69eddb106dedb7deaeed90b3f9ed82a910ed38b708ed362d38ed2b0135ed2150faec7e99b0ec0ea018ebe74499ebb81a13eb9e1ad9eb445690eafe40eeeae7a477ea793c47ea78b9d1ea68fdc7ea4bb91a
  | 6, 16 => 0xffb9a841ff0316fafef8f97dfecc5288fe5741dbfe4d7777fdf4a2a0fdf35df1fded9a48fdc42210fd870524fd5a2292fcb827c7fcafb7e6fc539f13fc081e03fbb25762fb38a271fb302535fb2b4fc7fb1f0ac0fb0a5d49faa1d52ffa4e1412f9f7e4eef9c4c7d9f9b47882f97e2408f97151aef92ed4b3
  | 7, 0 => 0xb87a54f0b7a8be00b70e1e80b6ee8fc0b6c46ab0b2284d00b0b71380b05ba070ae82a630ab14cfb0ab126a70a9f2e4d0a36dea5098a34cd097f4255095a8d79095537f909508fc6093db6800931d2630909fc9008f7dde208cb9ce10895d519088ec9d50882600e0835910107f8a01807c6446507b641fb07983db6076c3ff507455b71073ecf1f073325e006d1977a06d133fa06d066ef05e066a50533fba60519782504fa6d9d04d064d104c05c3504715e16043a6e840414247203e015290371beab02e65fec02d3c230029be288025cfb0e0254e4e002463e4701dfe0b3017d2616015f401001442a060118921800ed4cdb0095b9cd001e30090010041b
  | 7, 1 => 0x13e16ae813cb4ab1138b29e31370e8061357233a1347f58c133bd6551335d6de12e7b17412c95c4f12865704127fe546127da1a7127ca1c8122391de11387630112ec5f510a1b9c310910222108dfb0010663e75101cf3100fe61c190fd56a830fd149670fb89c5c0fac8e100fa21c940f8285440f52f7e70f4df9e70f4449ac0f3c26be0f2e5edc0eeac9300e7e84800e6190cb0e61175a0e592e150e5684bd0e41de8b0e3d16ac0dffae9a0ded8fec0de050250db727de0daeef0b0d82c0a60d5e0bf70d16ec7b0cfdf2310cf85eba0cd494d50cd48c5c0c8bf6790c7d955a0c6eb1cc0c668ede0c6443de0c3154750c3025590bf0099c0bd00f4f0b9ea832
  | 7, 2 => 0x1ddd26ef1dbf2e791d55a8d21d31dfd61d134ea11cb8bbfe1c9533741c723f491c0377111be0e6681bb397971b8240731b5236211b401b731adb9ef91acf13831a95b0881a6abccf19f66a1f19991faf19729319196c97d4195b09371958781419570811191f0471191c8807190b4e8818f4353018c0fcbb18aca893188c8d0c18862fe81882c7a11877b407186b8f5c183b7d3018086f5217e1b1d117e0543f17919cb61783d36c176707ad173ef4c417355bf61720d23f16c4ecbb16a0d74d16890971168319a4167ebc1d1639c5c215f1e84e15c271621585bdc915729b1c155737d014bc04d61491a4f1145613db143162c81407586c14025c6513fda563
  | 7, 3 => 0x278f668c27872db92737a5c42707f9c226d7aaab268316fa263149d0260856bf25fd7cc625a09b1c258ba56b258171fe257d279f2549209625305a40250506da24cde72424a4de90248e5e5e247297eb245dbecd241eb847241068ab24093fbe23efb98523da46b823c774a923347ccc230d06f422b12ef022a78fbf228611c72254b62c223fc74c21f84f4421eec748218826ed21770d2e21677a512116d1c720f1dcc920d83d9920387248202b40b22016bee31ff77d131fce16b31fb5a0c21f6f64471f6c68931f21ddca1f08344e1efe00631ec8cee61ec849061eb906901e9a33da1e85d81f1e6e6ef41e6d8bf11e55f5b71e4205ed1e0b09831e0943ad
  | 7, 4 => 0x31b7afd6319ed4c2316e3c873128e71d30f18c7d30c2219f3067662a305bb512303247ff302c87ea2ffb41092ff39f242fe696962f9ebac62f9a24772f6e533c2f6b1e142f472c512ecb7acf2ea7cf722e9e1f372e5073232e1f778a2e1d68462e11824d2df2d40c2dd5e4112dd0bf192d861d322d7eac952d5d0d202d4ca52a2d20474d2cfaed672cf45da32caf1be12ca922b82c60eef42bdb38e82bc887572b8ad2742b6d142c2b411ce62b3290202b1f21562b08aee72ae3339f2ad101ba2a7dc5052a35c9982a260c4a2a1e5c842a02da8f29d1e5ae29b7a5ed297add0d294cfc6728e07b21289b69732898a3ce2885da4d282ec36b282e0aca27da4ea9
  | 7, 5 => 0x398636d1393a51e63921e01d391ab80638f9f1d038ef733138e99df938d3faad38d197fd38c80ba6389113b23888048438879a0738816de9387cf5323872f208384d62593830cd0838217dad3801c6a5377cbc0b376cca4537410a9537223166371be021371a04a937130f673703008636cc2f4536be0bec36950bcc367a2d423648f4883637d5323620a030361f349f35f33d5935d37e7e35c4726635b2022735ac22d835a75d523564cd0835017f8434ee4cf734b3dda7349084c734824e4b3457b9423434cfff342c2e133417365833b8069c339a4d6d337098c0333fecef33102a5c32f5b1f632e8861632e0e3de32b97fb33270438c320f04dc31f3ad76
  | 7, 6 => 0x4605170145c0fcba45bd00e645a9b39c45a4de7d459ded534599525b459604e5457ce1024566e4914515936d44b61a424458557d43f9671443f8ab57437f917b43485c1a43426b724340b35a433ecd3342f9159c42e7690642c78bf94258c7cf423d3c4e41be98b94197cdb140d2c0a340b9407740b8263e4098e045401e39ef40026967400015073fc6f07c3f792a5a3f65fe1a3ef2c9303ec4f5c93e94301c3e6a270f3e2a98cc3e26e31a3e066e433dd1d9ef3dcb3f8e3dad5a753dad09ed3d8acef33d2d1dd73d1bf2473d1bc8603cc1254f3ca5cde93c7bdb083b6fdf4c3b5500ec3b22fa393b07b7943adc2b563a9480853a6372fa3a57310839f7320a
  | 7, 7 => 0x51204e9350f4e59f50b7377450953e8450841c1b5073a02550500dc6502eaa454ffb3acc4fb4ae9d4f84e4414f2d2da44f26c42a4f0a1a614ea2fe414e5a8cf94e53ea954e49a58d4e2ff7f04e2e2e584e09aa3b4e089b954d4c66a74d368a9f4d20604a4d098e084c99da144c8b61a54c4bcb864c49ee244c2d8c7d4b9c124d4b8ed0cc4b550f714b4480574aee95694aacdde34aac3dc34a97a0934a3328014a117e824a07ce474a04c69849d78fd049b03c2b492cdc8c491357a7490b118a4904d46948f2173a48d8910148acad094879a973486b9cc54827f3ac4810d7fb480fd2eb47ffda1347c65c0e4732366747219aae46f8474e46da15bd4615dd32
  | 7, 8 => 0x5a7264ec5a5f46385a56ee1d5a36e6485a24f22f59c808ea5931249a59276f5e590cad6c58fc5c9c58d6963f58a0143c5897919d58198bc757cde3c95789f01b578258d0573f27d2573d8218570a160756e04e1e56d73f1f565e118d55fdc57d55eaa36555e3586255ca845455a0b5dc55784b9c555e5e36553eb09b5539a68b5529dc4954cd266354ba88d254b6e70b54a2e657548ee639548cc5b55478803b54552b8654347e27540d25dc53f0c63353dc75bd53857156535d66b75359b3fb532862f05311a3bb530f7a3a52a9d6ab524b30b6524975c852405d785237fd6952368d0152084b2c5202795f51e1ba9751d54e5151b72dd551ae9cdc5198072c
  | 7, 9 => 0x6678e4496673126166704cbc66606e586653a3d965d8cf8365d46e9965c94296656aca3b655c4e5a64e8dd846438425e6430b85d63b72ebb639a5bfb6385e5d8633da97362adb27b62a5b851623f17f6623567bb622d0e09621345a461d112ae61c762736162aa7e60e5b79460d6c19560be6b98604d6085603fd0126001d5a75fc670365f6459b65f5fcfdb5f5776295f2aa0ae5f165cf25f0fe0325ebaaa545e0f872a5e0129b55df3faaf5dda24d95dd275755d240dfc5d0c7e285d017f515cda09215c90af7e5c876ec45c6222725bc6de3d5bb9c0fe5b6d297d5b62bd445b4d603d5b3c72875b32862f5b26af105aef23a75ac2232f5ab8a9c85a96d7c9
  | 7, 10 => 0x70e551cc70cd5ae470a843f57060cb4f704a65907025aaa36fc2e55f6fc2e2136f93c2616f6cf1286f508a4a6f309df76f02ea3a6ecee4516e6a8d9d6e553f6a6e3d60666e07b1dc6de2735a6dc77a586d939a626d31c8a06d1832df6ce7882e6c7982e66bee9c076bad69396baa447f6ba70ca76b9ca6a46b78b4ba6ac5f3916a86c4cf6a7890a96a6e77386a3012d36a167a296a11f04e6a0ced6c6a03c48169b9a14269904ec969821e2e69627b626930df5d69136c2968ff83c268ebf65168e6746468ddca6368d1fe8b68c2b46168badc8d68a31cda689eda7668832f4968830a786831339668022d336742cff1672e598166e7824266c18c7966c0728d
  | 7, 11 => 0x7a083cc179fd2fbd79f5411679d7027478f859d878bfd33b78b596cc789e7b0c786f6a6f786dfc59785ddb1277fc92bc77f91bf477d84c0477cfa46977ae3c07778e151277817eff776a93e97734b50676c0ec22768b95547668f330765f42f57622c1f8761d21f87603aaa77590c5d175885984755c77a17538e5427506c33e7480d24774730a6574391d8f73fac79c73c4e757739f2b3973944620738b1b167389ab1573722950736cfd007349cac273273495731705d472982c35729292347274f43372428908722f623072285f1a7224cbf9720f930f71fe46de71ebea7c71e9a12d71ab3a67717d774a712532d471226d2f71196b497114f9d670edda11
  | 7, 12 => 0x8580cb7b857f3bd88574e55285567d178549cd208544060d850d081f84eb872d84d1b0b0848ff2d18457d7838421ed8983e79ad983ddb49583d7eb6d83b31a7d839e5a0f8394a9d4834689b882e87a79828b485b825011ab823c15fd8236f38f8232e66482289bd381d98f19818cb966814fd14e8147aab0814191328128f3f3810ac0a180d3e75480d38bea80bf11f48077f719803070bd8012e2997f9a40c77f2c3b7f7f1dbf9e7ebc2ff27e7089337e480cfd7e3528c17debd82b7dc7732a7d5f803b7c9e0aef7c85f1297c6b304c7c42fc2b7bfdc2f27bd9c1ce7bd8a2127bac4d1a7afa0ced7af000fe7acc2fde7a7502867a5716df7a2269da7a111e9c
  | 7, 13 => 0x9025d6a9900fa6578ff96af68ff3586c8fa4fd5f8f909c258f8ed6c38f6f7fe28f6a7ab58f69047f8f63df1e8f577a9f8f4ddcde8f333a9d8f171ff98ed298248ec00c0e8e5910f58e3d634f8e29d7d78dd3064a8d8425078d5262dc8c87d5528c7cbb378c6bca508c569bc08c1669d48bd6858c8b8379158b5e0f9f8b303a9c8af653848ae403688ae291308addff2e8abc8d908aa3ab568a8e52cd8a7a9db88a699586898f820a8952d79488d6051288cd9d7788bc836488b703e688a0cf36888486d1887a3d668869664f8856635b8832670687eb04ca87e29fff87a505d88762aa58874f8de9874a584a86b039ef86a3fbbf864cf5ee85dd83668594be75
  | 7, 14 => 0x993a6632990ffb6b990e95b2990b316898f5fe4c98d07cd098c6cc959836ef26979e95799747c874971329b996fce5c696e9c966967e2090967b68509677bd2a965f7c33965c958996444fef9638fdd29635998895f134b595d6b18d95780f709575de8b955cb4e894ed445194a5263e9492ddb2943673ca93cfe37993ce49b893a98caf93987dbb9386fda993593a8c934ff48a9344a7aa93364e8092fb6e8992f2bb9f92eeee7292c39cc99276841a926e1ede92646ea39229add191ffdd0791fc78bd91ecb7d991ce723291bd45d291b813ea91b3d82e919894d39180cfe591625a62913874e8912ace6d910a122a90a0c47b90825d66906c0573902705c5
  | 7, 15 => 0xa3b74bbea3a0eb84a34a1e4ca3451d52a33be304a3224354a30cf008a2e90f99a2e78caba29ebe27a26fa34ca263f0f9a24b4faca223d9d4a21667e8a1d1a3aea18ed7a9a129dd9da0e1b3dea0cfbfc5a08cc731a0855b69a06a0ba9a0430a9b9fd92c0e9fbed9729facb8849f7bf9f09f6690979f505c889f219ef39f0e8e4d9e99c5e79e9323839e878ede9e2dbe589dfb72369daa7bcd9d7c221c9d6b65889d4e037f9d44baad9d168f169ce940459ce56a389c14133a9c13384c9c0945a09c029e899bd4a9df9b9703f59b4c72869b0132a19ac056629ab8455a9a43ff869a40f7369a1b24f299bc715199ba47d0998f740f9972845b995be1e1994e82a6
  | 7, 16 => 0xae49084eae326ac5ae16ce58adf473f8adcd7a96adbb5be8ad653a6cad3be70cad2a5befad253f1aace04adbacd3b800acc6719fac6ebf02ac40f81cac08d977ac08012babf9e0bdabd61055ab8fc774ab49c28aaae5c408aadb85f3aaaa4cddaa4ad4a5aa452991a9e87709a9c2e99ca9744f92a9536d8da9334197a932694ba90b794ba8f44276a8e4332ca89dd0c9a88b9f08a8866956a862bd1da7e70519a7db6d6fa78d22eda76b4f4da74b4787a7352dc1a716169ba7153f15a715035ca6ea9da8a6c9a987a6bea662a6b4befca697cd48a680339fa6768364a5c4070ca5b35314a5ae4bd4a551f3c9a54714f0a4d35194a4b1ae6aa43fa735a3be3031
  | 7, 17 => 0xb7d4552cb7d3b0e4b7ac7445b7a8f6efb7901f62b749d50ab7401fceb66db2f5b647135db63e8ff7b5ff4747b5fbe2fdb5e1844eb5a9d5c7b59e2c06b5902909b583e6a1b54a1540b4b27f72b4add3aeb48dd4dbb4743d2ab46b6fb3b46a988ab4547426b437329ab435d447b4267005b4265a72b401a675b3f91853b3dc9636b37b6639b3686ebfb34d471eb333087eb29c2d66b28d8de2b275c1e6b252427ab23f27e3b23ccd8fb1a60c98b1838f47b176d427b13f733cb128a3d7b1200722b0b39c0bb0701990b05f3adcb03b1c5fafd5efccafb5e2bbaf8a98efaf552038af1c30bfaede2913aedd696eaeb0ede8aeacd1bbaea4b1b1ae7bead3ae530bf7
  | 7, 18 => 0xc24d104cc18ac36bc1499c9cc1438dfbc124aa0ac1213c4fc1009540c0a7fd53c09a8ddbc0947713c035b94cc02871dec00b4860bfd83e40bfb0bb14bf74c458bf33a12bbe83199abe38e2a8be1a8f32be164af7bd569d44bcf9ed34bcaf6157bca9ea1ebca36246bc878051bc3b9256bc28f49abc1d1430bbd22795bbb190d4bb887e76bb7a1ba9bb35131dbadabecaba5eb004ba35e8acba1aa519ba0740abb9f6f76eb9d9c977b9d8a051b9d61bcdb9c476c0b98ffc78b985498cb976c444b9720104b96a9b09b954389eb9238bb6b8d24840b8cf998fb8baf8c6b8ba60a5b8b4c543b88ec8b7b8635ab1b85f7b3db85423bdb8490022b8387008b804a938
  | 7, 19 => 0xccaf2f41cca69450cc7b4a84cc3ce3decc20472acc0ce254cb9af471cb7d8f0bcb7c3922cb737e99cb5be57acb4f5e73cb00e285cae7dc61cad584d8cabe2c2bcaac0d7dca546425ca0d48bdc9f3d846c9f1574ec9e6348cc93615f1c8f98b0cc8f8b2c0c8bbac56c894367ec85bf6e1c85246a6c82b4aa5c7e93d08c7b58e37c75c52b8c74cc875c72a8082c71dc212c6af14d6c62abf24c60d6e20c6031721c5e971fbc5a7cf69c58dfe2bc58686dfc5825014c57caec6c4edaadfc4dff657c49c5876c4828b8bc46e9559c46c3b3bc45b15b3c41dc497c4065911c405f0aac3f229dac3e00f3fc3c143e6c397a754c32e2605c3101f35c2e0e040c25f2efa
  | 7, 20 => 0xd8afa00ad8681368d825c4b2d7e76ba7d7db0a89d7899138d7781e3dd73f0427d73ae944d72c78d1d71460e3d6d828a2d6a4388cd67e6aedd61a4d78d5fe0fffd5ea65ded5a576d8d57fac65d57f7a4cd558a97bd5068498d4f171c4d4e60e6fd4a7688bd4767f3fd43a869fd430d163d3fcff7dd3eac63ed3df7f59d3c51035d36dccc9d3647976d3571d07d34656f1d2bc0217d2bbd33ad2b65212d29a875cd266c4afd1e91d2cd16ca0bed130e37ad0dcc7b2d0818527d008a737cf34abfecf0d3626cef7f5b3cee27a34cedefb63ce9708dece317d5acdefb0f9cdea7930cd86227ccd6d5593cd6ab7accd58f545cd4223a3cd207d1bccffafb3ccd9970a
  | 7, 21 => 0xe5e1b3ece542f83be5325c74e4c24696e4a90531e4a63fcce4966ad9e48f5f95e46f7636e4629d61e43bc7c0e426d693e3ef8843e398d376e385f4c2e32d7cebe2d452cfe2d1c9bae2d0f16ee2a94d28e29557f5e257e2a3e1b65364e1b40182e199c4cce1588151e143b83ae1290a65dfb96348df6578c1df5aeb89df4f26fbde9849e3de858caade64701fde53bb01de537285de4dbcd2de49630fde0555efddde2f58ddc7ca55dd06e3d7dce3cb68dc4e7c8edc20ac21dbff3966dbf4b8b4dba0175fdb94eee6db8537eadb43c94ddb3dab48db27b5cbdadd5957da894ae3da7ab10fda58f74bda34e9b4da2a45bcd9e0ee8ed9b07ceed95bb36bd8ed43cd
  | 7, 22 => 0xed6973f8ecf958ccecf6989eece32178ecc5cb2aeca61c17ec91d1aaec4cabf8ec20b13cec180b64ec088505ebe8a748ebaa9873eba52384eba36a31eb9e1ad9eb9e1840eb9cb511eb9a1cd5eb7e1f2aeb222eefeb01c5aeead47602eaa78c21eaa5f6f1ea9d6dadea75f7d5ea5edef2ea07a739e9ea32a0e9e08265e9d6825be9cae13be97494e8e95e1494e8f61d42e8f3d50ae8cea76ae8cb42f1e8c88060e8904fcbe881f5cbe8227d93e818f2fae807bb1ee802ba24e7f1941ae7d1f441e7baf5ffe789f63ae75621b1e7480676e72b167be70aea85e6e489dbe6cd35a2e67ed2fee6653cdde62b425de626c786e6029dcae5ff52e7e5fe5522e5f2c308
  | 7, 23 => 0xf5ece40cf5e05daef5ae1a73f599b56ff517e2e5f47849c7f4782ca3f4764a9ef4375beef41c0488f3f6093cf3e6b4a2f3cd0828f375d4f4f36f8d69f367d1f7f334163ef32da28df2d49e06f2af6a0ef280ddebf25261f5f227c1ddf21bf636f20fcb3bf1dd36eef1af66a1f1a294c3f165d328f0c67649f0be3d76f0ba83bff07522b8f05982cff04f03a7f047ce9cefdf40eeefcf5facefa703a7ef746709ef57b8faef488b4cef366c9eef19a4d0ef015542ee903b48ee894606ee803053ee570dc6ee381535ee37f083ee352a56ee1af5c0ee12c54dee091011edf6151dedf0de69edebcf4cede8a596ede5b731edc45974ed8311e1ed81607ded719ee4
  | 7, 24 => 0xffb78faeffb3f673ff86098aff5a23edff3f466aff04cf00fef3cdb8fed227d0fea4321afe7e7e7afe27f567fe24198cfe19bbfafdeaed64fd03f230fccb74fdfcaa14ddfca86e1afca6fadefc8bca0cfc1a514bfbc7ad2efbb66d61fb9c1d90fb88fb78fb870272fb50f6a5fb3e6e67fb2e4632faac740bfaaa813cfa9bc2dbfa9321d7fa4e962dfa4e432ffa2afac7fa09d96dfa0187f4f9d2d63af9a5131df989d721f97151aef9554771f94ab239f91c22e6f8efbda3f8cd3221f8c4e5c0f8bb3084f8b16a92f848f742f839030bf82e5cddf821a1bdf7c46fa3f7bd89f7f7a8b911f7270c59f6f4507cf6d2d1aff6920993f66671a5f65743f7f6452549
  | 7, 25 => 0xffff0634
  | 8, 0 => 0x18b98c20179ba5681780280517416487172f574316c885cc167ebc1d167506e114c25be714b7efae147be17a147387c814445611140ddc3213ec0a3313b478a2133606d9131d3b54126ac74e122bc8a911f546a611ecc40711b6e00f116ebe311106cdc710dfc44d109989db0f970d4b0f52f7e70ecd7e060e9187990de1f81f0db3a33c0d359d660d31a8270cda57470cd4669f0cc838990c5bdf350bedd9ed0b8d2fd30b8bbf6b0b15b6280b0c603f0af1fed60ae68dfb0a9f6c030a4a180909c8d28f09508fc607f0d02407852a5a075d3abb07540f0806940e5505a02dba0499b2c10402104d03e57276025a06d3022dc36b01c0cf2f00f26ece002f4827
  | 8, 1 => 0x3a4a87f9387f886f3860df7e380b1a5e37fc88ca36aa157735db239335982e95352ef43834d1c21a33dbc03533ac494933513a603263f9b8321505a531c49cd931c32ec331b30d7c315f0dca30d6b16930797d6f3069bd2d30161e8c2ff1212a2f21b87a2f1583e82ee5f83b2eb1aa0b2dbb214e2cf45da32b5379482b3ed3972ad2a9b42a5066c52a430c7b2900b4f728a5bcb4268e2ccc25029ba324f1d90e24ba3ed623937e85236bac932358f6eb2232fccd21f40ce02085ba6f1f2e01ed1f1e75001ebffca51eb180c41da0f8bb1d43fbd41d291e511d22f2e51d0c61251cc1ea541c3bd1d81c02e4e51ad3e37a1a52295d19edd2a919959b0d19179537
  | 8, 2 => 0x5619d07f55fdc57d555e780a552f3dc753fb90b353ad13b65370575c52652dd55123e0195111b384509cfade4fed6a864fd352fa4fc5f4ae4f2be3f74eb1e7524dcff4e94d2e4be94cfebf194cae6cf64c50a0f34be20cd84bba97004b51ab274b0d465449c137dd497c382f497b091348bfad1f48be36e948a30f48479295b946d9577145d1eda14541e848452bb7f6443935d2443331984411bffa43cfd022436b49e542ed440f42a809fe41a234a6414c634941403734412582f040fa3842409f8ab4409e34a4400015073fd89f2f3eca17bc3eabaf813d41059b3d3ccd433d0bb5b13d084ce73ce7d84a3cc117773c8ae61d3c79d3023b8c25f93a9cdd1a
  | 8, 3 => 0x7937382476b73a4776abcfae7673e45e764401fc75b7bbb0759045d87584e273752759ff73f742fa73be14ec73a4843a739f2b3973793d247278be20720f930f71e3fb21712a2db9700149d46fef2b266f36b6b86ef5db166ef35e706ee55b736e3ca8b56d97aec66bf5ec266be3cd786b3d020a6afb3f026ad542766a75398c6a314b076999900369904ec96986998d6874221a679e3ab867360e8c6722ad006716b47367108e52655e0be1655be55d64ede015643af67263ff7f4763a0070f62a89ff76288740160f5b64260c081b7608a602b6013f4556001d5a75fecffb25f037e3e5e4f53365e471a635c5597f65a9a336259e1f99b59bf3e1358652e3d
  | 8, 4 => 0x95546bd094ea215094dbd1b49492ddb29452b81d9406f9df93a06ffc92427637923c767591bd45d290dec3a290943691902d5b0c8fd39d578faa1b9f8f95124e8ed4acb68e3118c78dcbb1a98d8425078d29a2818cac4f718c27a7848c0b847c8b9a7c8c8b3625d88ac1d32889d6b79189941c668969c355895dd9a18889de6888626890881c49d687ec3b4887a8462486bb277686ac8c4884fccbd184d2c17584135e9584013fe783b31a7d836a9b7e83490ab082fc9636824f20f6824ebd76813e6f7280b18522804dee4d7dd7bdf57dc3c7c37db0481d7d475c447c3a52057b9abeb87b7c8fb07af98ef17ac297f57ab727867a98c06579fc07f67985c097
  | 8, 5 => 0xb1838f47b0316723af8e44b8af359018aeeee7d9adcd7c31adb8d1c0ad8c8e58ad70b361acd99b96aba7945fab858806ab7128a0aaea7c7eaabb0592aa1ba8b3a99d0106a9536d8da8fc3611a8aceb64a89dbdb6a88b9f08a7e56db2a7de7870a7787976a74610d3a6bea662a64e8b36a643b4c5a61c3eeda5fb4e81a558841ea4c9dd97a4c92733a32013a5a30cf008a304b735a0bdc985a08ce91fa039bc45a022680c9f57d0349deb9d439de491ff9d717a869cee05e09c6b500d9c4dfd449c26fc249bed4a379bea8a5f9bce994c9b87d20b9b237b57999e3acc99661cd897a2ad88979476b8977c745d97181da9960bbbd995cb9afe95b97c50958aec45
  | 8, 6 => 0xcf7791e2cedaf033ceb7c1d8ce904c00ce63f497cdc8ba32cd869532cd578ecfcd52d7cdcc3ce3decb78c448ca93785dca5896e9c9ad816cc972257ac90dcec6c7abb727c70c5a48c66c1ee5c6579413c6457565c638f60bc629c73fc58557c3c4c41b66c492f2f4c33bcbb0c2d474bfc2afbfe3c1ad5ec7c18ac36bc1522335c11b76cfc0edcc81c088584ac026c9e4c016ba9bbe769f18bd880469bd15572dbc41653bbb553d6fbab4727aba7a062eba427f45b9fc0058b96ac126b9653685b940c30cb8db3bf4b806c79fb7f96484b7acf0edb7794bf6b750509fb5e0fc76b535655eb41a71fab401a675b399a266b35f0bd7b2fa4587b1f1f8aeb19e29ac
  | 8, 7 => 0xed070007ecc677f9ec9f0221ec4ae460ec361648ebc575f6eb406b8feacf38b1eace13c6eac36ef1e9f6ba3be9877a69e8f3ed30e892c0b4e78c552be72b167be6c3db03e6918e0be62388c3e6044e4be4e004dee45de151e4386609e2a22ed1e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee183f5d5e0e498f6e03fa7b4df0b1436de2570bcddb2f137dd659b15dd44ebefdc06615adb43f9b2dae1e332dadd5957dabcacbbd9e2caf7d99ad6ebd963f390d8c496b1d80e38fad7cf11d9d7c3a15ed749a837d6a4388cd6363344d60dee68d5be2d13d58f793dd42445edd3f99519d3bfef39d2c7c583d271ba71d118e234d0bc3a17cff609b7
  | 8, 8 => 0xff652815ff123350feeb374ffcd4c3e5fc4e4806fc3c9b70fbadfa39fb1f7172fabb6945fab21684f9ee12aff98cef47f8037aa5f779aaaaf75ba0adf6b00b97f42e45c1f3c7c4c5f36e4cfcf2084b3af1de1c4af1dd36eef1dccc71f179c596f0715766f071128bef073491eecba126eeb98278edacebaced6973f8
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75c6222724e31041e46d9577144efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0a1aa6212803954608103900800c221207180801183508130200280628146060046081038c0a1ac621203200800c9420c53030018a80192606006210d038c080086a8084983000120590d302000348a1026040046081048c0800ca21a0718100000400c520360a02a62128020036081048c14000aa180918173501531094010000000190208000010831480e1a0d29884a00c358c424024010021aa621260f0d531444250061a8c10207201761095110d401ea21a8a10280400000c00388021286a2840a01715095110d401
  | 1 => 0x21aa221260200000000000000064a006298180184424c4301001b2a021260c0043514204c08004c82c86981435415310940100328868146040060109038c18008600c07181000814300e302001b0a22126020063109434c1800a002c84983000d8450813020002c8018a606005150d430c0b9884a8886a00c0594424c1401002880b2126020053144424c040086a98849830001a350813058c1b04081c8040045016204c08008c9a840982c35455310940100212a021a60dcc42416435004000d28a86181000580590c302
  | 2 => 0xa6a1240c0056081434c0800649a8409828001a51109301000320b21a605c54354c4250040040a128618100185450c530200212a221a6020043114204c0b888682c84a008000000000002000008a10240a000014c42481c00a418a64981a55182040e4020030a860146040000000028400008aa0a03180c25844340e40100102a4a186040043016204c08008c18a07181001094508130200102a2a186040006940424c1800c2a1807181001454150c30200218a421a604004300a038c0b8286a9884a008014551109301
  | 3 => 0x502440a00001444248040000000628818000053109206000000501c4040000000048418000001c0910100000058d0205000004a80c402000010501880400001a840902801094340230100000000000080000015048814000021286903801095050d3010000064814406000010903881c00002126290180195424c5301000040b21260200000c532480c0040a1207181000005341220500000a021a40c0046416204c0800002128690300000424c4201001024a81c6040000115018804000021a07103001090180e301
  | 4 => 0x702440c0000000000018004c81c09180800002040a205000000302440a000005102880c000002c869010000603812302000004082440a0000095038818000000c09101001942041230200000a2a12402000000203880c0084a1a071808010d53109301000000702440e0042515304c04004082c849810001a2040e302000000b21240c00424d4204c0800c229a8498080000414d020500000408244040000000000014000010240101801954240e3010010207024604000000003841c0000280849030000041006201
  | 5 => 0x42060000109038818000022a40902800c15310930100000a6a1240e0025481038c080062a988498080000054122020000c0b212602002550d038c04000020001103000005210d202002286a1026040043416424c04000002c849008014d53109301003188480c602000010c018808000012a0110300006038123010000060100406000009503881c000018a01101800002050c202000000001420600354d4204c0800000246290180000400c02060018aa620a604000010c038808006481c0918100101424c1301
  | 6 => 0x4081c4040046481038c0800ca902071810008153109302000002a81c4020000000028410008c1aa409810000034006205000008a18a404000280e048c0800001a88490280000204c92050000005024404000000603880400000000908280000204d0205000008482440e000014943480800001024810280000000000010000082188402000001404881800001a009102800003140a203000000302440200000c943080800000a201101800004500e2070000082988402004250d018c040000228409010000005909207
  | 7 => 0x2b020a1260e0042416204c08000021a861038000043402206000000101c40c00000d5048808000702c84980800d82040e302000000b10240400000c13008180086a8a849808000203812301000004a82440a000010d42481c008482c86980800004201220500000a41a240a0000016430808000001c09100800004300a2020000082a18404000001620481400001a201101800950080e301000006a82440a0000006038808000000000004801094040e3010000000000006006054c424c04006c02c849808000042406201
  | 8 => 0x3288680c6020000145340814000012a071008000035012202003188481c6020065109304c0400c6a12011808018c45481302002120b202602000011403881400000040910300000454022060012a0301c602000005504881400c6a120718080099058c130100000849a040a000000032440c008082c84980801015310930100000a2a1840400000d4414814000018a071018001a2041230200000a6a0a40400000d1340814000001407101800003400a205000000001c20600000c002880c000022807101000004500a205
  | 9 => 0x868144040061509038c040000212011030000030002203001a80b10260400424d5204c0800c6212011808000043012202000002a8244040036081048c0800ca212629808010d0180e3020000008814406000000000002000c6a1203180800814340e3020029a0b212602000694c424c04008a82c40981001844340e301000002a01c402000010d018808000022a6290100000000c81030021aa0a126020000081434808006c82c40981000004340e2020000086a1840400000000384100084804071808000034081203
  | 10 => 0x8280c40a0043416204c08006c902071810010d4540e3010018a070246040000000018414000002407102800000080a20300000a2a1a4040046495038c0400a282c84980800004145020500202a6a12602005154c424c0400002286090300109535013010031a8281c6020000105038808000018a86101000004350920600000a221a402000005004881400868140718100000314c4201003128a81c6020010545424c1c000020a09102800d545081302000000801c406000000000001c000000007083000004000e206
  | 11 => 0x84a18404003054c404c04000018809100800004540e207001aa0b1026040036481048c0800002a040902800005350520100102a6a126040042545434c04008680c07180800990590d3010032a84982602000010403880400a082c84980800003440a20300282a62126020063509038c08000029286101000590590d301000000b20a4020000016314808000002c64901000004140e2010021a0101c602000010504880800c6a02071808018d4140e3020000080192406000008103881400c0a1207180800003100e201
  | 12 => 0x21a20e0000000048408000000084082800005350920100000a621240200001090388040000000860810000000006101000000021820c0000000028414000000040882800003141220100000a6a12404000000041441400000000908380000434c1201000000021220a0000081424808000028a8490300000414c5202000000001c2040000000424418000021201100800003140e2020000000180206000001643480400000a80910080099058c5301002326a10260400464d5204c08000022a071010000031006201
  | 13 => 0x8481c4040000000008418000002a07100800000010910700000001002060000109018818000000086083800004250d2010000020a1240e00000020388040000000600830000005841207000002082440e000000603881c0000298829008000000101106000002a81c4040000109314804000000c0910300000058c520100000809824020000105314818000021282903000000000e105000000102440200000d5204808000018207100800003140e207000004a81c40400000004344180000228209038000000104101
  | 14 => 0xa020a0000101038804000022a40901000000009010500000a0a1a4020000016304804000018209100800000181220700000869924040000109404804000021a031008000042406207000008698a40400000d4204808000028284900800004540e201000008a992404000014c40480400000820710380000000c1103000000020020c0000016424808000020a0710300000000d0105000006281c40c0000000304418000021a03103000003141220200000849824020000006038818000019209101000000010d102
  | 15 => 0x8a88240e00001153148040000082869038000000012101000008681c40e000000020440c000028a8690080000434c5201000008498a40c000014d404804000022a07103000004241220500000001882020000000414404000018a09103000003140e201000000001c20200000164048040000082829038000043402201000000b20a404000010931481c000020a071038000053105202000000020a204000010d038804000022a60900800005110d20700000001a220a000014c4248080000192071010000031412207
  | 16 => 0x1841800000002088380000001051060000000212202000000041441c00000006288380000000c5102000000018a20c000000000840400000008488100000000c5101000000001420400000004344040000000408810000000006107000000018220200000003244080000000808808000000006102000000018a20a00000d510481c00000aa07103000001540e207000008680c40e000014542481c00001a82090380000000c9105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x60140400c0200400
  | 5, 0 => 0x88210801f0641e0741c0281b06819060170581505013048110201003c0e01c0d0300b0280902007
  | 5, 1 => 0xd83506034028330c8310c02f04c2e0282d0b02b06c0e0a81f06007060290a007028270982509023
  | 5, 2 => 0x204403c130e82908c430301802442038180bc411001e024070fc3e0f43c0ec3a07c19054390e037
  | 5, 3 => 0x401f074520b4510d85013c4e0883a07407134151304b0a01910c1808829128490a44811c4606c45
  | 5, 4 => 0xf8290a43205c331485c0884601c5b1683a0c03f1643a1603d15c56118551505302c2d0b42c0bc0c
  | 5, 5 => 0xe10410060500a45e0f45d
  | 6, 0 => 0x1e478098771d8751d0731c8711c0521bc6e1b46c1ac6a1a46819c66194521905304063188611805f
  | 6, 1 => 0x248911ec9023c8e16c8d2308322c8a2248821c86214841c4832088102c801fc7c14c7e1f47c1ec7a
  | 6, 2 => 0x2829240a2284a022c9f0289e0689d270881f09b268991d47c1c8531788d2309825c962549424c6d
  | 6, 3 => 0x204b42ccb22c4102c0af14cae258ad2b0ab240aa240a92a06e150a7148a6278a50f8a427c941d0a3
  | 6, 4 => 0x31cc63145e198c430cc2304c01e46a214bf178292f8bd2f0bb2e8662e4901a8902e0b7148b62d461
  | 6, 5 => 0x358d5150d434cc7348d1200d033c90338791f48c1b8cd1e4b1330cb04062328c914cb420cc815010
  | 6, 6 => 0x25c5224086308e72a8e6258e5304e4254e338881384e037c16330de1fcdd3708736cda364d82c8d7
  | 6, 7 => 0x3d46f178c73d0663cc533c8073c4f03bcaa39cee3b4e53b0b31d4dc3acea380b32c4e918ce82b00a
  | 6, 8 => 0x3c0c8240a523cb12046a148653fc811c4fe058fd028863f077028fb3e81a3e4903e0f73d86227c9f
  | 6, 9 => 0x4310b4287e1f109040844210741905410f324103150be1a0812f8d1408c01ac9e1c5011a857400a0
  | 6, 10 => 0x991344911210522cd1043cc33046d438ea2590d22cb13387b028881f45739cbd33c1034d083cce2
  | 6, 11 => 0x39c2929c543a4940291b468bd1f077274ac4651822cf41485445ce71507c321161f467454621d514
  | 6, 12 => 0x294b71f0a81d45f258963fd212592047cea194aa39ca6334e8028a21ccf92991e268101d51d47077
  | 6, 13 => 0x4a4b04a0ea49ca22750949857318cc494cb31cc11e48118c7822d2448cea2a9082a5222b87c1486a
  | 6, 14 => 0x32cdd3a9302b0db2b81016ce0258832783e278a84a0f72052f4b89923d2d3092c2680a2592b4092a
  | 6, 15 => 0x4e0974dd134d8521c1353a0a70dc6e4b0a248cf9298621f05239c7e4d1334c91b2353125c8c26898
  | 6, 16 => 0x204972681a314bb3b0752006e2406b3a8aa1a13b390530e4ea218731a8604e877218070611523539
  | 6, 17 => 0x508900dcff505284048e1a8d45013f3cd2c298894f85e29c844a0821993d17810429203fd3c1b900
  | 6, 18 => 0x2b49b434970e496358a03406825d4152147400ec33146414972f47551544245432183e1f49044c84
  | 6, 19 => 0x320691994a2c50c25cbd2c0af1a40a1991322c102e09d32c531d0813050b1f0e7150f33609b524c0
  | 6, 20 => 0x42d4f2691d538f03494d1e4b91f454194c02f1231e0522cc9039cd1434971f8b7530a32fc5252ca4
  | 6, 21 => 0x68e656157258f12409520d56554161e865398c9270eb37c7c3a154414752e08745d53548df54550
  | 6, 22 => 0x2b0c81fd5c1e55b0a45425cb4390a34f15a148b23886238486068d73fc985086e26959240c51a853
  | 6, 23 => 0x30010580f1138612e8951887150cea57c7c1c89a5785e2c48719853308904209d2cd043007f57554
  | 6, 24 => 0x2c42929d651dd6428896335233acbd14cc81a4ea58d4215ce95886a180532049f2e0ba52d61504d0
  | 6, 25 => 0x1dcae225691c91f1ecd9268a61d4f734cf3370da4781a3a87b5a0a8364801c9132416701caa5987e
  | 6, 26 => 0x2a96e1516d01d623890d41457028cc450805b09a268cd3410c1489e01cbd2a8903588e2596b5a8dc
  | 6, 27 => 0x304b02d8972bccc47c7744c84259703316f45cd33a84e344ca3fcb4178ab1dca740d5829d472950f
  | 6, 28 => 0x1e47e17ca75d4d91e574204ea1489d500a539d733f9425b0b71509b14c0a040fe2057238971468c8
  | 6, 29 => 0x3fd7222cf74214d25d7837c075dc925d89a349320287e151233b10958d573a5211507e2192531c26
  | 6, 30 => 0x364e73a8905597a2cd2e2e8c95d0df50453504735e426349051d4e026c71208c939826068962f89f
  | 6, 31 => 0x2ac3942d511f11b320d142cb31fd7e2957d218f7250be02837028943c57c5ec6e1f0a926959510e6
  | 6, 32 => 0x41864e4fe244633d0902a8c14d4b83158561183478f9609813b465214651486216ccf6017f
  | 7, 0 => 0x62cf71e4ed34cdf6259464d921e991344536414263d7c1b98e6358c1e88262d68629896208261d41
  | 7, 1 => 0x649411e99a21c866799d6719b669996609e3b4df31d8b65d42474e763cc74fcdb27ccc3488b65995
  | 7, 2 => 0x4394b6b1ab6a88640ca7255a92c5a869c7b1ed8e699a54a58a6910e629a31e9a2684a7399a067caa
  | 7, 3 => 0x3051d631b131ce0439962f9b04758e6251d620bf644b16bda76888f6b9a6638ed6499f62886661ad
  | 7, 4 => 0x6e19d4fc866dce315192645966d9b56d18a644a76c5423b59238ce35059b68903259b3668e01b9b2
  | 7, 5 => 0x6d1bd21db8508d12a87c345bc6ece6449893486e6559a6e93f53994679696e4ea1e47d194b137cf7
  | 7, 6 => 0x2794129ca7505bc23cc16555a6709536dc06f5416fdbe639b750486305a5331a31859224da617ce0
  | 7, 7 => 0x1e4792798766c99151a6395b37198e7147a47465209c470d1d709ae669b86d9c1569bc6f14e278cc
  | 7, 8 => 0x67969508d22599165487620d127cd3625c96d8c721cd12c5a266dc86491d4909e6d9c7218d163ccc
  | 7, 9 => 0x7308b27dbb2ec9e3052a539a26589572c8266ce0148bf654f72547c40db15091d23d0e498c73ddca
  | 7, 10 => 0x304521e8d12f99b208df29c7a151d06d0ed2a903348824754b31ce5605cf739882c4d1301cd6ccd1
  | 7, 11 => 0x301d72c5d26d896330ea1f5d67546e3991d6b47b504e0721d4705d33316a345956f1b8749d1654e7
  | 7, 12 => 0x2d0827419b669d9710ce3815a68d68475d6654aa3051d34c826dcd17059e1e9c26f18a2d1d865899
  | 7, 13 => 0x6748639995770c776cdf505d87505238c5472dbf759b85a8931e4df2c482768a76458a6f19637d8a
  | 7, 14 => 0x34d41209d9785e077d8b3dc9563caa65d8e77c86779b829c86438e662d95381dd21887720d120995
  | 7, 15 => 0x7a168675e7655e6381e5710964a4db790e54a19178dc83b5d1758b44fdb85099839d95305bc78882
  | 7, 16 => 0x6bde24398f3dd8e29d03218df654527a4861e95a68d81151921e4aa638df6c9cf7488276141301a8
  | 7, 17 => 0x305a562c97508d14751d56886505b637cdf7b4547b0c0654e6658e57acd1348cc645c31edea69de5
  | 7, 18 => 0x40ced1e8df1f4d11509e629955ac793305426dee331d9750546ad8639988638961509f399a63b5de
  | 7, 19 => 0x6f5a77c541504be305416687b255b6279f06bcc14747b2fdbe6b4e621d9869def5095a1956a344d1
  | 7, 20 => 0x31c7d701f36698a688823dccc151c4741a1505cb151416f1f269ca729deb655d66f1c34a1a936d03
  | 7, 21 => 0x509c41514b6591d604ed5098a1e5ee24dbc759a07d8547d5c141d1d22dba6247a7d1ed330d2209a6
  | 7, 22 => 0x439d51e87b5088229c9e21da2625296d1d138d8629c7d31d2929df31ec9f2f9a2505897dd8a3319a
  | 7, 23 => 0x6547f6658c6e897630d1621de1ed89569cd6547d50541639ed1b98f3dc956298e2c4d25ade638142
  | 7, 24 => 0x3994166c8767d91498964747b30487330df6f5962c4be1e5ec37dcc49054741b724ccc668a71519b
  | 7, 25 => 0x4999b3b4df7e0b1505b968c8b2a8b166987474d23dc954752a6d871648826186a34cbf3dd241f0d2
  | 7, 26 => 0x625cd6f0d1505f9774e6758bf1ec822c5dd150bf705a129d2a29ca729cdf304543450352cf743997
  | 7, 27 => 0x504872787a2c5241e8db784ed6f0f34918a655287e95a345ee1e4ed1f1bc504d166d9b1e59566dbc
  | 7, 28 => 0x3b5ca499e134ce72f5c2348f76e1956f903148db3455a621fc1e5e5721411f5263dd2922caa7ed9a
  | 7, 29 => 0x7114129d5a1e4f7255d96c9412788272d4e6d1a72592a52d4165487668c01514e381fd69d1d331bc
  | 7, 30 => 0x7b99c218d11edfe208e3344541f5b5625915087b1e9af729d73b5d469dfe6299a6058138d42754f7
  | 7, 31 => 0x26c7a2d1dd4a5a062dc3730b1509b82a89a278866518925c8237cd3514994fcd1330d27499b265fa
  | 7, 32 => 0x801bc7fcb166454644e0644961eca7779d14a19f740522798a1ed9840dae668a76553f505cf65d8a
  | 7, 33 => 0x209d240d426d89b720d11f5b81f59572d266b8e66e4866f59b65897505b2735af474d131db637d28
  | 7, 34 => 0x748c74fcb4649bc5085367596798c723d9b1f4d16a19c7e4ed34dbc2fc7a29cb165987332028058a
  | 7, 35 => 0x394796e0c7811a76d98171082505961e5fa208e666d9f68da12c4cc80dfe2d086654e0209b91511d
  | 7, 36 => 0x7ad952098e1f20521d8a6449e6a4e07f98e218ea505d63b5bf2c4a76ed417b1b6744a773ce76f9d3
  | 7, 37 => 0x39cc765479645ed2087f62d9e3a994629b02191d1f5cd504e0759b63dce37adbc40d421b98634482
  | 7, 38 => 0x7c1b834c715a47a3dc656a4cc2794268887758df6888f505994147966997345a2649c021d915691d
  | 7, 39 => 0x55c7d660e0305416d0d2279be438e3569a2304d21fc7a819b6475af6d87b4a1b31e8f725595798e6
  | 7, 40 => 0x6ddbb2098a1c5996d9c6684e3709c16f8a76d86e321ec29c935059f330716e1b9151db7051d1e87a
  | 7, 41 => 0x6289729dd668de6648ed7219520882505cd36ca72a9d5688d22198a2649e218be31cd267dda63ccc
  | 7, 42 => 0x7b11d21c9e1f5a76c9927711d1e941745af6fd9c799f06e8ce26c9e7cda836dbc5e19534d9527882
  | 7, 43 => 0x788d3344d173c7b3b52434d95661d662cd140e025a47977d9e6d8f724ddd6287d3ddbc29ddd721cf
  | 7, 44 => 0x5a14238caa2189a5a926771d86cd412d1dd65995278c14391d69c873498881cbf6b0d27859c2596b
  | 7, 45 => 0x504d264595604df710c0645bc3ddd51e9a71c4824a8ea37d41439b47a15a2c4520296b1f4f7255d6
  | 7, 46 => 0x645d21e8a71f0e7348d13b59a3448229ca7209033dc7d2598a758ed3b4a737cc037caa295df4759b
  | 7, 47 => 0x278d27852415124709a6734d16e0d163991654957508b6dcd16f541698e67398938c9e208e6398d1
  | 7, 48 => 0x569416ecbf6696a499e155dbe50893740c1304b166926505d21fc8f505956f11d345bc1e9a76255a
  | 7, 49 => 0x72db9349ed394b139de8784796f0a71f5b66458c5052a79db26692966c867552a794c769cd17c9dd
  | 7, 50 => 0xed
  | 8, 0 => 0x62d8b50a0983886279f28360c79c9e82def829f23318b829fc8258b70086508547020938e087bd42
  | 8, 1 => 0x7f20927a0a67a0e7bdef822141e98b821fc3320b7008684c9e84a0d8460d82e107c88221a0f828e3
  | 8, 2 => 0x279a285e09678e32199862e0b85d42278e38458a27a1783e0a858e582a108559283e1050a0b701c0
  | 8, 3 => 0x2188650942825f267a0d700cc38ce315142656148260f62c9e862116f1ef64a09660cc8454283d8a
  | 8, 4 => 0x7f09e5059e8648627a088461183e09828e37be0d219f2208a77f20d70217845985058b279ef509c0
  | 8, 5 => 0x508d183c9e8254185c9e6898b27a1579c9e85de720a147f20a8699f438866794285c9e151fc70086
  | 8, 6 => 0x7020b331ef509427be128455a8221382d958321984a0d62e0f825ef3460f38d8b62e0e82a0d21a0b
  | 8, 7 => 0x8460e84a0950a1627a142198b7ca102098b8449e849ef8418f6789e50a088298b8388679e0e7bc86
  | 8, 8 => 0x1f60e27a09851f27bd98661965061884a097be0f838cc2799127903219ef63def27a1062d9e62e14
  | 8, 9 => 0x846107bd5a50a112794284195839fc50a1982da26620e628d17014284212209ef868e385a14849bc
  | 8, 10 => 0x79e107c98b62e0e7c9981520a7f05463c868519f67a1484a0b8561082c8662de767e0e851f2218e3
  | 8, 11 => 0x659ef21998701c08261982c8627941820e350a0838c82661fc85c8638d4279e0d27998208a7834e3
  | 8, 12 => 0x661f2679fc8518b83942344e37c9e7851e72789e855987ca0a824e384e0c67de7218e385e0a7c89e
  | 8, 13 => 0x79c9e509428298b85dbc8318a851f2701ef645fc38e0f82def345e750a0885d8b219fc836141ea16
  | 8, 14 => 0x62e1679e1a85e12150e37bc9e6448284086844cc8609e841417bc863960e6f21385de7679ef848e3
  | 8, 15 => 0x8514250a1421a197be1062c7a505e7509ef209918389e841981509e84854689ef83a12279ef2199e
  | 8, 16 => 0x1f28220d1519e835427be0a62e0d82d8b854cc702113459f860826f2087bdc021a0d82d9266141
  | 9, 0 => 0x38c5415054150cc150cc15054151423309e330cc150cc5085433086508cc3309e330cc330cc21854
  | 9, 1 => 0x27942
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 4 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 6 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 7 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 8 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 9 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 91 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 91 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 387 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 387 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 332 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 332 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 85 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 85 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (361975712045845708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126394__k11_aux

theorem PEqualNP.Outside.V_meta_126394__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361975712045845708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361975712045845708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126394__k11_aux.upper, PEqualNP.Outside.V_meta_126394__k11_aux.lower⟩
