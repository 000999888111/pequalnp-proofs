import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130180__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xdd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x5555dddd5555dddd5555dddd5555dddd5555dddd5555dddd5555dddd5555dddd
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xcf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xcd00cd00cd00cd00cd00cd00cd00cd00cd00cd00cd00cd00cd00cd00cd00cd
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x4545cdcd4545cdcd4545cdcd4545cdcd4545cdcd4545cdcd4545cdcd4545cdcd
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x5500dd005500dd005500dd005500dd005500dd005500dd005500dd005500dd
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xdddddddd5555dddddddddddd5555dddddddddddd5555dddddddddddd5555dddd
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa55005500550055aa55005500550055aa55005500550055aa55005500550055
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf00f000f000f000ff00f000f000f000ff00f000f000f000ff00f000f000f000f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x4500cd004500cd004500cd004500cd004500cd004500cd004500cd004500cd
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcdcdcdcd4545cdcdcdcdcdcd4545cdcdcdcdcdcd4545cdcdcdcdcdcd4545cdcd
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaadd00dd005500ddaadd00dd005500ddaadd00dd005500ddaadd00dd005500dd
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfa05000500050005fa05000500050005fa05000500050005fa05000500050005
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0cf00cf00cf00cff0cf00cf00cf00cff0cf00cf00cf00cff0cf00cf00cf00cf
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfacd00cd004500cdfacd00cd004500cdfacd00cd004500cdfacd00cd004500cd
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (11, 3)]
def r1sG : List Nat := [1, 8, 1, 10, 11]
def r2sG : List Nat := [0, 0, 3, 2, 3]
def mpG : Nat := 0x1f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6b15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x394
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(1, 0), (1, 3), (19, 3), (17, 16), (19, 18)]
def r1sG : List Nat := [1, 1, 19, 17, 19]
def r2sG : List Nat := [0, 3, 3, 16, 18]
def mpG : Nat := 0x1f
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000c000ca000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_14 : Lower dom_14 roots_14 goal_14 4 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_14

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 3), (19, 3), (4, 6), (5, 7), (23, 7), (17, 16), (20, 16), (19, 18), (20, 22), (23, 22)]
def r1sG : List Nat := [1, 4, 1, 19, 4, 5, 23, 17, 20, 19, 20, 23]
def r2sG : List Nat := [0, 0, 3, 3, 6, 7, 7, 16, 16, 18, 22, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe73926ef
  | 4, 0 => 0xd3bc31ecaf9c5d5fa7c90e05947df13987f6a35c59834f45435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055ff0000f000f0aa00aa0000fffa00facc00ccaa0000
  | 0, 1 => 0xfc00fc330033cc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x514046a1446549451844651746214451434
  | 5, 0, 0 => 0x65144
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x512fc8d72aed037fffa48ac8
  | 0, 1 => 0xf7a5b7a48
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93f80c7006c07fc7ce7c000
  | 0, 1 => 0xe7c183e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb98739f58a1670c0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_19

theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 19, 51)] (by decide +kernel) (by decide +kernel) low_19

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (17, 16), (24, 16), (25, 57), (33, 32), (40, 32), (41, 57), (49, 48), (56, 48), (49, 57), (56, 57)]
def r1sG : List Nat := [1, 8, 17, 24, 25, 33, 40, 41, 49, 56, 49, 56]
def r2sG : List Nat := [0, 0, 16, 16, 57, 32, 32, 57, 48, 48, 57, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc52ec99bade3731b53e88f2c317adb13
  | 4, 0 => 0xbc812ecca2533b9559b0075a53e88f2c4b3af45d3aad8827
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000003030000030340404040404040400030303030303c0c00000000000300030003000300c0000000000000202020202020202
  | 0, 1 => 0xc000c000000000303000003030000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3253204332032103
  | 4, 0, 0 => 0x782547320482904032037820472064
  | 5, 0, 0 => 0x78204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe00e3a4a0fff00adaa005b5
  | 0, 1 => 0xac0f1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff006336f06ff90c90c90c90
  | 0, 1 => 0xc90f9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 6 := by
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

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S_57.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_23

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 19, 51)] (by decide +kernel) (by decide +kernel) low_23

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (11, 3), (19, 3), (17, 16), (24, 16), (19, 18), (26, 18), (19, 51), (25, 57), (27, 59), (33, 32), (40, 32), (33, 35), (42, 34), (43, 35), (41, 57), (43, 59), (49, 48), (56, 48), (49, 51), (49, 57), (58, 50), (56, 57), (58, 59)]
def r1sG : List Nat := [1, 8, 1, 10, 11, 19, 17, 24, 19, 26, 19, 25, 27, 33, 40, 33, 42, 43, 41, 43, 49, 56, 49, 49, 58, 56, 58]
def r2sG : List Nat := [0, 0, 3, 2, 3, 3, 16, 16, 18, 18, 51, 57, 59, 32, 32, 35, 34, 35, 57, 59, 48, 48, 51, 57, 50, 57, 59]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 38
  | 5 => 463
  | 6 => 306
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x89bf7172
  | 4, 0 => 0xe504b41ce114ec93dd082a99d7589b6bd45619ffd149b82ccc4f78f3caf11746c69817c8c5f22637bbdf41dcb8175ab5a2e4bb9d9bea879899970adc8ffe398b83bd22537f9e95957d2ca5217a9308b1727b845b69da570b596a1ff455a238cd4685e6a039cdbd533721e8f429a7433328ce335c2642826b2373db4a2148006b0e4619500e267ada05a92f7504f2a7fc03648baa01acea84
  | 5, 0 => 0x24acfbf622396a8921f2460b2157b65321013bc420aa75691e43c5491dcec2691d76d3481d4b00d31bfbc69c1afe07d11a9e20e919e9044f196dab0e18c8e18017bf90de170f280216d7b26816b2f5231660530215895c0414554aac139abff41171396810eeeb95107f45e00fff61c00eedb47e0e16b7620dcc620c0d96d3420d52fb880cbdbcef0b4314f60a46b3ea0a3568b70a21b2010a0bf77509a2140a093052a9092c98f90886f90b07de256c07c9bd9c07a368f7076bba990741ad140739858c06f0653606ada57b06799a1205bb7c08054e1c15053ff4f804110b94034c657302f5773902d7667a02a2f3ce021abb5200821998000f850c000988c5
  | 5, 1 => 0x3e0d04fa3e0941273dc190793da166973d8a7e9e3d721ea33d2dbb403cc4658c3b3111f03a5bd70e39cdbd533968662039665497393d3eaa3804c3bb38009b2537f8630f37f02343372a7c5d358fd491353afde2346e26e7338667e63337229532fc405a32c77ce0329a2e74327020ef326bbbf8320df3d031d9e3de305eee62302618602fd7bb072fb23a1d2f4793972eb0c8922dec53182dbb37ea2d15c45b2c97073b2c542e752c490d8b2c408cac2c298d462b49df182a63c2a82a1210ca29eb9ff729de22a229646c9c29173c0127882bf8277798272747e97f26aead832642c0bc2623b8d025cd3e4125c998632548b2b9253c66e6251f9d7a24e8c204
  | 5, 2 => 0x646cdcb0640c727f63de1e05620001ae60c3122b60784b955fc7fb5f5f26cc2d5e1c458f5bb3b7115b42a7935b2dd11a5b1aeb1b5a4cfabb589667f85865f59c580443fc56048a12556e89b054a79cb054600b5253f0659d53e6ed8353df1a6a52f21bb652aa374d51d5bfc1518fca975187d71f507306415041a8cf5034b3544fdb9a334fd137024e91cb7e4de777ad4d7d17324d6bcbff4ca6f86a4ba1f4734b1488b44a3e69ec49b9836348eb3d9548b114b5486d0c2847490c7946488637458c22a64586913d447c8f9243a759ac4337b3f742f4003f4281d5cb427b8fa5421f50a941f9bdbd40fa423340cf2579403d32003f939fb83ec5b8ce3e73e990
  | 5, 3 => 0x8f08ccf88ecf41788cefe6ab8cba6d998b65d0e18abd6e5c8a3a882188fd42638823e42e875fa09e871dff6d869f5b9a85356fb984b570ef832b745882042e678128a5bc80fb9e5b805ad8bd7f263b447cb1d5ec7bf4df697b75e3787b360c1d7a676e72792ee46f78c15956784490bd7788de67769249ab762f248374f50788745454fb73e40ec872bb3d4172b8b354727a74c372673d5c7131ddab7042ecb5704288986f0c98036eecf4856ee96c316ec94f2d6e7577b76df6cc346de271a96ce2e3cc6c8b8b0c6c870a786b79e32b6b0ad3e96abe8f406abd31d269cb3c2c699167cb68a4bde0685600c267d459a6670c46a46555c40a6517699e64a3b826
  | 5, 4 => 0xaff82a35af2d6904aead4d80ae931d26ae877c75ad891cd1ad34ee19ad32a242ad1fdc89ad01d09eacfa3d82ac1eedf7ab0abceeaa42a9ecaa414c7ea971ad12a94f56d8a888895ba8536fd3a7da1b6ea6e88dcda668c7f6a59f118ca576a76fa4d782cda44a5150a444a07aa3f6ac6ea30e18f1a2fe5ea7a2e45ba1a299cda8a1baec9aa039c3f29f3f788f9e9636349e6434629e3d16699e325c2a9da0603b9d835e039cafa5729c5192699b8bf4b19b37d1bd99d11567999831e598efb2e297cfd7b597580d40967b719a9645566a95dfbc9394cb33dc94c62ddf93e425fe937300329363351692949db791c5f127917f8c7e91715b7690e11452904a863a
  | 5, 5 => 0xd2ccdec1d279ecb5d1f904ffd0f81d72d0652efecf7e460ecf74395fcf429dbecedf216ccd9fb5e8cd430eaccd39a243cc65017acbc8bb1acbb75136ca1c9840c95f21bec86bd301c7a7fedac6d5942dc6a21a19c68a05b6c62b6e49c5ca0169c56ea528c4e204a8c46d05afc4398b9bc429c98dc4034cd6c39fd084c302f451c2bcbc36c2606500c217b8cdc1c13b0fc05440a0bfddce8dbfb7ce64bf65ff26bdd88e2fbcad5705bc986908bc35d8eabaf9fe24ba51bee0b9e2ce30b96587cbb8ff1142b8743f01b5bb3732b50b8a3fb4d3ea2bb40706ceb3b99276b3ad2a2fb2e82829b292bd3ab1a818deb17e0b59b1591820b15103f8b1259e0cb0c9d09d
  | 5, 6 => 0xf665d984f65947e6f509d70ff4dd3992f4d6245ef4ca37ddf48f7b68f42597fdf223f341f1c9806ef0fd1e05f0a9b8b8f096824aeff3f632efbb64c3ef8c025aef50d71fef2fc12eef1bc31cee65425eee2df3cceda7374ced8b67b4ecfd7df1ecb3349eec85eb4ae7f37d7be6b9c265e62e0954e60aed65e5c2d51de5a09640e4118637e40408b6e37ac71ae3545715e2ed5588e2b61e50e296daf9e1813b6be04d8fd2df9364abdd5a9ed6dd0778afdc0d00b1db1a063dda777a25d99f470fd966b459d93507a3d88aa6dfd83b7632d7a45262d7589b6bd6ec4777d6e41fefd677e492d5e13f80d5523bbfd5379bccd5305f29d4e27b33d4d13000d3bba5f7
  | 5, 7 => 0xfec35a75fb02c9d3faffbc11fad2dddffac360dbfa82e5b3fa0df30bf98e0244f966e8dcf90edd25f8ed7376f8c01b92f881c7fcf83cced9f72573c6
  | 6, 0 => 0x36af15f83483af6e344e52893413961431a80ded3060454f2fd609292f4793972f3f7f6f2eb3dbda2d2ec19c2c81989d2c72e1272c4877812b7939922adb6a2a29dfe90325f66452249d61082395a0e320a80f5e2092ca611f67255c1f65d2121c2b91e01c2883c71bc5544f1bad76361b70da591a9e20e919fb94d119c45e54192361bb17bf90de175bcfd61742376015ba0beb15862d3b13d1fcd712edf1a3125ffa7211f3f23f0fef5db80fd568ce0fb6f6d10f87332f0e7b5f980e5af45c0e310d2b0cbdbcef0be91c2609d5b74f09310292092d8ebb090c821006b4a15706a72c5f068985ba054e1c150447e247038767820323eb3002ba013b01e47fac
  | 6, 1 => 0x5edd3ff35dd032dd5d06a59a5cfaedf45cf4d2525ccf1b7f592b2ba858f1c5ba58bc9083565bcd1456370fcf556511fc541ee3ac53f08e0653de039153660379531edaa051be7225518fca9750fd74fb5096e8204faa48a44ee0f1de4d507cb84ca2224f4c2eb4744bc13e3c4bbcd9454a25c1144a002b7b49ce25c849a5ccad495a244b4928d85448727a02480b13b747e1077647979cfd4677704444c40fa444ac605643e5a6ea42d0801f42ce3c6142b589e9425b812641bbbb9d408ebacf400634443fc300563ea163cb3e70bac73dffed743de9876c3be970a93aeb8cb53a86e47f3a07005f396d0f6e394fb1eb386e1284385ec8e5380242eb378eeb79
  | 6, 2 => 0x92e607d592cc13e392590b099257979f9195ae0a9113e543907948c58fef09218f8041d08f5fb4df8da572488be91fc38b8e711089809145883e11d288352f618823e42e881a6c7a8747e98185cca0e381a71e0f812576f37f60166a7df8043c7d6da2187cf787ec7cb1d5ec78c159567784b5d1777c7dbb7753fbaf766ca3b67513ef3d7504d45e74bf188e7493c4e07407ca1a7361c2ea734caeea730a829272b8b35470e4206c6ecbae436eaf9cda6dbcc28b6d3f52966d380ad06b26dd0e69e39a5d696d0a13670c46a467047b9566cc042b64a3b826641c84cb629c355a620001ae61acb03860dbd0ff608556705f99a3845f90f1ee5f4421ba5f2fdeee
  | 6, 3 => 0xd2dbdfc6d2b6a518d2a3c54dd2502e8fd0c36bd4cf7e460ecdeaa29bcbef1430cb3c9edecacf28a6ca1aedeac97e0056c9193029c7a7fedac59e75ecc5700b44c51c6662c45bda3bc3c051f7c1a9de74c18c7e91c0b515ecbffd4df6bf8fd7bebf414ff6bc5f363ebb78fa15b960281ab81bfaa1b76cb34fb6285ee9b56d6f80b3e83135b3ac1a97b23cce00b1259e0cb0b5f857b0a92a8daf39fffdae4d69d9ac2d6267ab5661ebaa42a9eca8edd36da828d88ca7da1b6ea60b8ae6a576a76fa4e31380a30e18f1a30732c0a27a8502a24e5fb0a1841c5aa01711039ff078e79f150c9a9e068e3c9dae82859b397c4a961dd61194c62ddf949eeb849374a8b2
  | 6, 4 => 0xffee85a9ff7f26a1ff13f26afeea19d2fd61eb87fd1d9b12fc4496c0fac9d792f6194ea3f41d9ffaf33df63bf18240daf0dd32ccf0dc2aa3f0a9b8b8eebe098eee6432c6ee31682cecb908c5e7d78a7fe6f491ece5ece2a2e5c2d51de519d867e4fac21be3671ea8e292339de13f0746e0fe902ae0633eb1e021f484de2e8696ddc13115ddb676d6dd36efa1dc3b20a1dc02bcbcd91c4c91d88f1b14d83b7632d7f7b97cd6572792d5fe7452d58f6e51d579ca03d50c53cbd44a488bd3d117a3d3a2dc2dd3113b85
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21be292339ddf9b2bafdd329d31dabd96f6d44a488bcf7e460ebc5f363eb5f0be62b23cce00a967b509a1841c5a9d544d899374a8b29113e54389a9dbc07d6da21878f12a1a771306257407ca1a6ecbae436cb2dc485bafac8c4638bc0343cbfcf3104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0d0c0d0c0d0c0d003000300030003f0f0f0f00000000a0a00000a0a0000002000200020002f0c0f0c00000000f000f000f000f00a0a00020a0a0002
  | 0, 1 => 0xf0f050505050505a0a05050a0a0505d0d0d0d0d0d0d0da0a000000000000f0f000f0000000fa0a0a0a0a0a0a0af0d0f0d0f0d0f0dc0c0c0c0c0c0c0c
  | 0, 2 => 0xf0f00000f0f0000a0a0a0a0505050520202020202020200000000f0f0f0ff0f000000000000f0c0f0c0f0c0f0cf0a0f000f0a0f00303020203030202
  | 0, 3 => 0xf0f00000f0ff0f0f0f05050505c0c0d0d0c0c0d0da050a050a050a05a0a0a0a000000000000f0c00000f0c00f000f000f000f5050f0f05050f0f
  | 0, 4 => 0x808080808080808f00000f0f00000f302030203020302f0f0f000f0f0f00f080f080f080f08f0f00030f0f0003f020f020f020f02f0c0f0c00000f0c
  | 0, 5 => 0xc080c080c080c08f050f050f050f05500050005000500103010301030103f0a0f0a0f0a0f0a303030303030303f0c00000f0c0000505050505050505
  | 0, 6 => 0xc0c08080c0c0808a000a000a000a00e0e00000e0e0000f0a0f0a00000000c0c0c0c08080808f0a00000f0a0000f0f0f0f00000505f0f01010f0f0101
  | 0, 7 => 0xa080a080a080a08f0f05050f0f05050000f0f0f0f0f0ff0f0f0f0a0a0a0af0f00000a0a0000e0e0e0e000000000000a0a00000a0af0f00000c0c0000
  | 0, 8 => 0xf0000000ff0f0a0a0f0f0a0a0000f0000000f00f0f0f0f00000f0ff080f0808080808f0f00000f0f05050000a0a0a0a0a0af0c0c0c0f0c0c0c
  | 0, 9 => 0x3030300030303f0f0a0a00000000f0e0f0e0f0e0f0ef0f00000f0c0000e0e0e0e0e0e0e0e0000e0e00000e0e00000000f0f0000f0000000f000000
  | 0, 10 => 0xa0a0a0aa0800000a080000f0f0f000000000000000000f0f0c0cf080f0800000000f0c0f0c0a080a08c0c080808080808d0d0c0c0d0d0c0c
  | 0, 11 => 0xc0c0c0c0d0d0d0df0f0f0f05050000f0f0f0f00050005f0f0f0f00000a0a505000005050000f0f0f0f0000000f005000500050005c0c0f0c0c0c0f0c
  | 0, 12 => 0xc000c000c000cf0c000000000000f0f0f0c0f0f0f0cf0f00050f0f0005f0f0e0e0f0f0e0ef0f0f0f0f000f00f000f000000000050505050f0f0f0f
  | 0, 13 => 0x50500000505f0f0f0f05000500f0f0f0f00000f00f0f0f0f0f0f0000f0f0f0f0003000300000000e0e0e0e505050500000000f0f0f0a0f0f0f0a
  | 0, 14 => 0xe0c0e0c0e0c0e0ce0c00000e0c000000000000f0f0a0af0f000005050000f0f0f0f0101010100a000a000a000af0f00000f0f0303f0808080f080808
  | 0, 15 => 0xa080a0800000000f0e00000f0e00000030f0f00030f0f0000f0f00000c0c507050705070507000000005050505003000303030303101010101010101
  | 1, 0 => 0x303030302020202a080a080808080800000000f0a0f0a00000000f0f0f0000000000f0c0f0cf0c0f0c0c0c0c0cd0d0d0d0c0c0c0cf0f050500000000
  | 1, 1 => 0xa0a0f0a0a0a0f0a008000800080008f0800000f080000a0a0a000a0a0a00f0f05050f0f0000a0a0a0a00000a0aa0808080a0808080000f0a00000f0a
  | 1, 2 => 0xf0f0f0f0f0c0f0c0000f0f00000a0ad0c0d0c0d0c0d0cf0f05000f0f0500f0f0c0c00000000007000700070007f0c0a080f0c0a08f0f0f0f00000303
  | 1, 3 => 0xf0f0f0f0f0f0c0cf0f0f0f0c0c0c0cf0f0f0f0f0a0f0ae0e0c0c0e0e0c0ce0e0e0e0c0c0c0c000000003030303f0f0a0a0a0a0a0af0f0c0c0f0f0c0c
  | 1, 4 => 0xf0f0f0f0f0f0a0a00f0000000f0000000030300000303f0a0a0a0f0a0a0aa0a08080a0a0808f0f0c0c0c0c0c0cf0f0f0f0f0f0f00a0a0a0a08080808
  | 1, 5 => 0xf0f0a000f0f0a00f0a0f0a0a0a0a0af0f0f0f0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x50d0419405010d184170108164050104154010d041441312110a40501041040f01080440501080e4010d040c40b01080a4050901044050108004050107044050100064050104034
  | 4, 0, 1 => 0x1301041540512010042202010a41720010a405041519405011815405210104420010a1f40104151441e010d04401040c15405011d0440517081c4010d1b04402010a1a413010d044
  | 4, 0, 2 => 0x526080a412110a0c4011b0415405010d0440501042542413230a4
  | 5, 0, 0 => 0x501330a0452b3201081b5311701080a505012f0a1f5053001080a5051229010a50108281f14505012f0a0450517230128505172e082d5010804281450517010a2c5172b011b2a5052901082850f170108285170a1b27195
  | 5, 0, 1 => 0x51201350a50517010a0651301080a395080a1b191f51e1708281950538010828512010a1f1450501330a1f5171301370a50517230a36505013508285080a1b04195052212010a512010a041451734012f0a5052b012f045
  | 5, 0, 2 => 0x53e01080a5052e010804505171228195170108283d50523010a0453c17011b2751e17010a2a505170128155053b080a19517010d28145010a271f1451202010a1f5053812010a5010a042714517013a082851202010a045
  | 5, 0, 3 => 0x17010a0c275054201080a517010a273d505010818285053201082851701080a415051701070a505172b013f5051740012850517272819501080a1b3950517010a0350517010a3f51701370a1b51701080c2850523010a1f5
  | 5, 0, 4 => 0x5120a041950548080a4750546120104505010a151f5050828191f5051709010a51713120128505010a041554401080a4550512010a185051232010a544010a2a1f5051743010a505172b362a505080428195053e01282a5
  | 5, 0, 5 => 0x5170150285054601042752b0108040c5170108281450517010a4f54e17010a2a51713012728505174d013f505010a2718505120a191f5054c12010a50532010a2750517014b3f50501080a4a517010a2a495052b3208365
  | 5, 0, 6 => 0x130108281f51701080a545051701372851301080428517020108285051701041550524480828505170d28195172353010a5050a27191f51734010a2a5052b01042a5014b3a08045051752010a5171301510a5050a0427195
  | 5, 0, 7 => 0x14b08040c50512010a3950529010a0651701081b595170a2a191450501580a1f5170108285751312010a1f505010a3f5651312010a04500050104154052417230a55517010a2a5050108283953e0108281451712011b285
  | 5, 0, 8 => 0x2b0108041455d1701080a505010a273951713010d28513010a271f55c01080a395052201080a50517010d5b50517010a1051712010a5755a1701080a513010a042750522010a0650f1701080a50524480a27517011b27285
  | 5, 0, 9 => 0x53b01082854417010a2a517010a602a50517015f0a512010a1b1f51e1712012850501370a1f50529010a3f512010a1b0450501370a0451e17080a1954e1701370a501081b281f517010a275755e17010828501081b04285
  | 5, 0, 10 => 0x122966010a5056529010a51e1701081b5053b12010a517010d1b285010a1b271f5014b08041451e170127285056401080a501080a1f5750563010804505170828195010a1b0427517010d0a14501080a045756217610a2a5
  | 5, 0, 11 => 0x53e010a2a5052b01081856b1712010a517130108285051708365951701080a6a517080a194951e1701086951e0108281f51e0108042850568010804544080a191f5053b010a275053e08281952413010a2a505170128675
  | 5, 0, 12 => 0x4401080a3956d01080a1f517010a0614505010a04675120229010a5051201281f53e1301082851e17010d285053e01085b56c13010828505120104285052b080419505080a191f50512110a0451229010a14505080a04195
  | 5, 0, 13 => 0x50108047256c13010a27505170d0a1951701081b2851702010a06505014b08185050127281f517130a2a195057101080a5051770010a5050108046f56e170108285050104272853c1701331b50501080459505010a671f5
  | 5, 0, 14 => 0x172b011b275170a1b2a1951702010a3f5050177760a51701080a5751701282a1453e01081b2851701080a75517010a3f145010a040c2a50501080a395132b01080453e01080a14517740108285054b0804195731701080a5
  | 5, 0, 15 => 0x10a042a14505170a190651e1712010a5050108047852b01081b1f5651702010a51101080a0c52b01081b0451e1701082850512290a19505010d281f513014b080454417080a19505010d042851713010d0a50532012f0a5
  | 5, 1, 0 => 0x131229010a5014b081b0453c17011b2a50512010a7d50501080a7c50517010a7b50517120128517010d0a1b51701330a1451e17010a2751701081b7a5051712110a50517010a795010a2a1f1451e3e010828517012f0a145
  | 5, 1, 1 => 0x4e17010828517010a3f7f51713010a0656b1701080a54412010a1f50517282a195170108284951e01080a1f5053e120128505170a3f1956b17010a065057e12010a51e01080a045053e080a195440108281f50517011d0a5
  | 5, 1, 2 => 0x1e17010d0a51229010a1b5051782012850512010a045051701812851734010828517010a0c2a5050108281f544010a271f505172b3627580170108285053e0127285050108042851712010a49517010a2a3d51723010a145
  | 5, 1, 3 => 0x17010a1b0655c01080a1f5171301282a5080a040c195052b08361f505010a182a5551701082850532010a2a51713010a3f53e8001082854e17010a275052b080436505122b010450512010a1f53e1301080a517010a27495
  | 5, 1, 4 => 0x5010d080455517010a2750517330a1951701080a8451712010a835053b01330a5050a2a191f50512010a1a517010a1514505172f0a1951734010a275052b010427517082819145050a042a1950517010d285054601042a5
  | 5, 1, 5 => 0x1301080a475170108602850529080a19513010a042a50517010a8651701080a8550524480a2a517011b282a517010a1b3f52b340108045170a2719145051721010a53e01080a1b5054d1201045053e010d2850512014b045
  | 5, 1, 6 => 0x17010a2a575441712010a51e1701080a5080a191f14505010d0a1f50517010a875171301330a50512290128505010a2a3950517230a195080a041914505010d0a04513010a2a1f562176108285441701082851713012f0a5
  | 5, 1, 7 => 0x131101080a5010a1b042a50517010d04501080a8a1f51e3e01080a5051701082850517010a8956217610a2754417010a27517010a276050501080a8850517012806524130108285054601370450538080a1950535080a195
  | 5, 1, 8 => 0x5238d010a55c1701080a501080a39145053e01082852413010a2750005010d044172b012f1b51701330a1b51701370a1451301080a8c5171323010a5058b010828505170a15195010a1b2a1f51e1701282a517012f0a1b5
  | 5, 1, 9 => 0x171308281950517010a925053e010a275051791010a505080a1819505010a061f50532080a195901701080a505010a040650501088f1f505170a198e5053e12010a5053b010a2a50517013f2850517281967505170177285
  | 5, 1, 10 => 0x17130a27195931701082850501770a1f50501080a1a505010a043f50517010a255050a04196750108040c2850501770a0453e8001080a505170901285172e01081b5054608041951723010a1b5052b01080451713010a155
  | 5, 1, 11 => 0x508041972517010a1b155054d01080450512010a5656c13010a2a517081b2819517120128145051701332850501282a1f512010a040c50517012f2850517010d0a505010a3f1f5050a19671f5050104282a51701080a835
  | 5, 1, 12 => 0x17080a19575170127281451701080a8a505080a193950501080a9651712020128505172b2f36513080a191f5053e010d0a5053e0108045051701952850517370a19505940108285010a040c27513080a04195
  | 6, 0, 0 => 0x5170108285b6000517010a06500241301080a599171301080a6981701080a14697051712010a60517010a282a6051701082814605651701080a624171301080a600051229010a5051701083628600621761080a500441701080a50501080a1f456001701080a605
  | 6, 0, 1 => 0x51701770a500053e01080a50501080a04366241701080a1b6171201080a1463c0517080a1963c053b01080a60517019b080a6053e1701080a60517010a2714646171301080a6051701080a9a60517080a197260517010a36276051101080a04605174d01080a6
  | 6, 0, 2 => 0x517010a042a63c171301080a6051701080aa06001713080a195461701080a1b605172b012f0a69f051701080a69e0517080a19600051701282a51701080a281469d051701080a617120201080a605019c080a046000517010a3f50005170a196750501080a361f6
  | 6, 0, 3 => 0x3c1701080a1b605241701082860017080a1b195001712010a1450005010a2a1f505172e01080a69e171301080a600170108281450005010a042a500931701080a505170161082860001080a040c5a1051701080a60517010a2a1f6059817080a196051701080a476
  | 6, 0, 4 => 0x52901080a5052417010a27605174001080a60517080a28196051701080a8c6054617010828698171301080a605171101080a60017010a2714500171202010a5051713010828605241712010a6051701610a276620517010a2a6051712080a1960517014808286
  | 6, 0, 5 => 0x501080a1f396054617010a27617131201080a600050135080a50517019c080a6052401080a04605014b35080a60001080a1f145051713010a27697051701080a600051723010a5051701480a27605461712010a60001080a04145a2171301080a69e1701080a1b6
  | 6, 0, 6 => 0x517010a15524551701080a60005170828195054601080a046052b3201080a6464e1701080a6171301080a2860017013a080a5981701080a1b60517010a2a19605172b010a2a617014b3a080a6051701081b286052401080a1f6003c1701081b500053801080a5
  | 6, 0, 7 => 0x172b01080a1469e05170108286051701080aa3600051740010a56c0517010a2a60005170a27195171201080a1b6001701080a0c53c051712010a6000517120a195001701080a3d50517010a1b276051701080a5763c051701082860517010828696054601080a1f6
  | 6, 0, 8 => 0x5981701082863c0501080a1f60005080a191f53c0501080a04600171312010a50005080a0419500054601080459e051712010a600171301082850517080a191f6000501080a18500053201080a51701080a1b2861e051701082860517080a041963c0517010a276
  | 6, 0, 9 => 0x1301080a0451e1701080a28600170201080a505681701080a605241701080a6051701080a3969e0501080a1f600052448080a5001701081b2859e0501080a046001701080a14505981712010a60517a401080a6001713010a27517014b080a14605631701080a6
  | 6, 0, 10 => 0x1e1701082850517010a27286051701080a5960001080a1b045051712010a28605172b080a196059801080a1f60017010a1b27505461701080a6059801080a046001701080a575000501080a395001712010a1b5001301080a1f505991701080a60517120108286
  | 6, 0, 11 => 0x517010a2a1460517010d082866c0517080a1960501080a281f617132b01080a6000517080a1950517010a362a60501080a0428605174b080a19600053b01080a5051701080a726051201080a1f6051701080aa56051201080a046051701080a6f60001080a1b1f5
  | 6, 0, 12 => 0x51712010a1f60005010804285a8051701080a6051712010a046172b01080a1b600171301080a505170108281f61713014b080a61e051701080a60517010d0a28605170108042860005170127285a7051701080a600051712012850517080a19a663c051701080a6
  | 6, 0, 13 => 0x1701080a14576051712010a066001701080a1b5000517010d2850005010a271f517014b080a1b605a21701080a60005010a0427562051701082860517010a271f6000512010a1f50517010a04276006c1301080a5000512010a045051701080a78600050108281f5
  | 6, 0, 14 => 0x53e01080a2860517122b010a6051701480a2a6620501080a1f6051712010a3f6052417010a2a6051701082819605172b0108286620501080a046051701080a2860017010a2a145051701610a2a63c051701330a6620517010a27617019b080a1b600172b01081b5
  | 6, 0, 15 => 0x53e170108286051712014b0a6052b01080a0460517010d080a66c0517010828600051701082850517014b0828605651712010a60517010a2719605172b010a276054617010a2a605178201080a698931701080a6001e1701080a5051713010a2a605172b080a366
  | 6, 1, 0 => 0x461701080a146051701080a7a66c0517010a276004401080a1f50005172b0836500053e01082859e053801080a60517010a1b2a6172b3401080a66c051712010a60501080a191f6052b01080a1f600051712010a5241701080a14605174d12010a60501080a04196
  | 6, 1, 1 => 0x551701080a500051782010a505122901080a600173401080a500052b010804505461701370a6000501080a1f505014b080a1f6000501080a045004e1701080a505014b080a04605172b01080463c0517010a2a60517a901080a60005170a2a195001701080a495
  | 6, 1, 2 => 0x5172b01080a60017010a1b2a505170108282d69e1701080a146051701080a3f605170177080a6052417080a1960005014b080453c1701080a14605aa1701080a60017080a1914505172e0108286000517010d0a50517014b08046051701080a066001713010a2a5
  | 6, 1, 3 => 0x5171229010a6054617080a196
  | 7, 0, 0 => 0x9e051701080a63c051701080a6000517080a195051701080a1b605461701080a605171301080a605170148080a605241701080a6001701080a14505170161080a6000517010a2a5051701080a146051701080a3666c051701080a600051701080a50517014b080a6
  | 7, 0, 1 => 0x51701080a19605172b01080a662051701080a6000501080a1f5000501080a045051701080a1f6051701080a046000517010a27500051712010a50005170108285051701080a28605171201080a6001701080a1b505981701080a600171301080a5
  | 8, 0, 0 => 0x51701080a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa162e703428117fff0000d01d601a1408bcbd000397ad4d0d0bd65
  | 0, 1 => 0xfe2851434575ab95abdd0d00000fe1400a37af5d797afdd50b1738
  | 0, 2 => 0xfe03fc037a8a286a54228001ffffe00001cbd7eebffaffd2f4a8c5
  | 0, 3 => 0x1fc03ffff8a2a85ab9d00e18101bd400003d00686852b2f2fe29f
  | 0, 4 => 0x142a61c82ea157a7463fff5ffae5ebf75fc2ff97fffd6ff2f401a
  | 0, 5 => 0xa162e71cbd6a6b90a1452f0e0c7ffffffebd3a31f900fd0721428a
  | 0, 6 => 0xa142e600386042e80fb07ffe000a162a61fc07f83fff0057f05fe2
  | 0, 7 => 0x1c3a61fc57fa807ffffffffd75fe03ac177e800007500aff01720
  | 0, 8 => 0x1400bffaffd407a00d7ffe01fe5eaa61fc07fa8075ebaf2b1fb8
  | 0, 9 => 0x1a9c08fffa8003ffffffff01fa0bbf7efa03e8074000ff07201a80
  | 0, 10 => 0x3aea0007483ffa0000001ff8e5e8001cbd74c2850a9872b17b8
  | 0, 11 => 0xa162f75fff8a03fff0007ffe015e400501fff801400000050f573a
  | 0, 12 => 0xa41c800003ffaffd7f01fe0fff7ffbfffea6b97a0007215fff
  | 0, 13 => 0x28015fff8a2bfff00d7ffffe0fffc08a0007df790a0007ffffff
  | 0, 14 => 0xa1e3e714007c80000ffaff00280fffc1043429597f80ff3f2a1fb0
  | 0, 15 => 0x1c0001fc07f806ff02f80fe018fe3c59e0000a28685463a204082
  | 1, 0 => 0x5e9d08a03854c0000fff8001ffa0003f75cbd5ce395ab9c7f14000
  | 1, 1 => 0x1bffafe0001483900fd00de1d70fe2bfc037a8054050e9800fe01f
  | 1, 2 => 0xfffff7403f805795abdd7f15feaff600003428117970fd87ffe007
  | 1, 3 => 0xffffff1fffdce3ffffffddb1f78bbf6e70000231fff5ebaffb1ff8
  | 1, 4 => 0xfffffea3401580027003ffebff51b43ae1fec5ce3fffffd0deb530
  | 1, 5 => 0x1ff87fc3fffebafffff7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf7effe0c1830ffffe006cc1c000000001f3e7003460c006cc1c00
  | 0, 1 => 0xffaff97b35f02ebdfbffecc1c00ffff87fb3a70d3ffffffd4b973c
  | 0, 2 => 0xff83f81b3a7f2d42040000003ffff83801f3e7cf3660e002b408c0
  | 0, 3 => 0x7c07ffffff2ea5fb9ffbd7bcbd9d380000e00f0b9f3ff933e3ff
  | 0, 4 => 0x8952869a3fe0fd4204007fc1fc0d9d3869ff1ff0f460c007cf9c3c
  | 0, 5 => 0x8952869ef5ef2c00000003060c3d9d3868ad1a30fe60f8013163cb
  | 0, 6 => 0xa952e69a306003e60f806ce9c00a972869b307003fffe05ffc7fc3
  | 0, 7 => 0xd9d3869ff5ff2c01f1ffffffc34ff83801f3e700001401a7fc1f00
  | 0, 8 => 0x7c07fffa7fd00000007fffc3fd9d3869ff07f2c01401a7cf9f3c
  | 0, 9 => 0x60c187ffa7003e7cf9e7fc1f00f9f3e7800e00f00001e068c1800
  | 0, 10 => 0x69b307003fe0e0000003fcd9d3801f3e70d2a54a1a57b97fc
  | 0, 11 => 0xa972ffffffff03ffffe5ffffc342600781ffff0fc98b1e5d4b973c
  | 0, 12 => 0x2870e79f307003ffcffe7fd7fcbfff3ff9ffff003460c0013163ff
  | 0, 13 => 0x2c017ffff003fffe007ffffc0ffff9860000cf098b0007fe9ff4
  | 0, 14 => 0xf9f3e79f307c000001fa7fc1fc0ffff98610a10d3fe0fe1ece9c34
  | 0, 15 => 0xd9d3801f307c0019f07f803e03c262c7960000f2c18306183060c3
  | 1, 0 => 0x568d001b3a70d000001a00003c00000679f3e7cf2bdfb9e7fd7c00
  | 1, 1 => 0xd9d386810a10d3660e006cc1c00ffaff81b3a70d3674e1a0028034
  | 1, 2 => 0xffffe7800f80d2a5cb9e7fc1fc0fff38004c58f2fe74f9a7fffc03
  | 1, 3 => 0xffffff9ffffcf3fffe1a7cf9f3cf9f3e78000030fff4e1a7ff9ffc
  | 1, 4 => 0xfffffe85c01f00003001ece9c34d9d3869ffe7cf3ffffe06ce9c34
  | 1, 5 => 0x1ff07f03674e1a7ffff3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 171 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 171 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 171 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 171 then wireAt i else 0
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
  | 4 => 2
  | 5 => 408
  | 6 => 290
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe1ae9ec40759581c
  | 5, 0 => 0x24524c2424163fa12395a0e32348de19230ab1c321e1707f216a8f862140332c20e04f9b20c0d0841fc687291f3f20551e39ad8b1e03d84a1d770ab61d5df8ab1c8d003c1c2b91e01b7ef7a01b4956ba19fb94d1192361bb190bb2f4185d57ef17cbe56317520628169c66b31644efd8156102e913c649f3139155721298648911a6998a1145c8b10fb50d6c0f160d990f0260ba0ec24c770e8c41b80d9abd5f0c59bdf90c298a3d0be91c260bd44e960bc16a800a83197e0a7860c20970e87a07c863930756f2110658de2f0645ab6b058c3e320515212c04ac3d3b04163e4503f3e90603bfc3b60323eb300243aebd020147a001e47fac01b7ca1700355b3a
  | 5, 1 => 0x4ab779ef4aaf9d8a49ce25c849a5ccad484eeb71480b13b747a0d808469a83244588cd9144f886f044c40fa443feef5e42d0801f425b812640caebcc407a4eca4065c1cb400634443ec685b43e10334d3b4174e73a86e47f3a5f78bd3a07005f39ee452d39ce784a389371cd3858689d38526a63377ef409376fd85836ba2bea36592b5734ea6a5b344e52893413961433d7e03733a9b2a932f34f55329a222531a80ded3194120130c6c19f308ac0d7308138b12f9551c12f6534102f3f7f6f2eea271b2eb3dbda2dad78c52d7df7062d4e6cda2cf183872c81989d2c803d902c570ca22c2f71302a971f512a3a5d1529c6e2b2270070722551b65025200326
  | 5, 2 => 0x74bf188e7437e15c736d5709734b89fc730a829272724afc716c746f715d64c8709427076ecbae436eca8d4e6e5a87dc6d70c05d6d3f52966b10d6b469e90f0868217efc67fe672b67c36be167653e8e670125ba66d8bdf766cc042b660ef8f464f39de3641c84cb637f2fb663508bcf6274d20461b888a160dbd0ff608556705f9681ec5e02de625cfaedf45cdbcc015ccf1b7f5c22673a5bafac8c5b794efd5b491a4d5a20126e5a10a59d59e5eb9459b7eb29596cd2af58f1c5ba581013b5570aba3b565bcd1456370fcf546ba53e53f85bbf536bac1a531edaa05315701e50c12a9d4d9442534d507cb84d30fda14c170be74c1250dc4b6093304b26b2ad
  | 5, 3 => 0xa608a0efa5c2ec18a48d46f9a1841c5aa1366c639fcf81cd9f58283e9e391b919dd702e59b7d85019b397c4a9b34e6449a815ffc99fdc88a9975d77499040e1698c7670b9818d17e97ea10489653187f94b85f89949e03c3948803ac92bc5c2b91e8b7819179596a9113e5438f8370998f5fb4df8ee0809b8dfec17e8dfaa0af8cb380168b11f7c5896392e688572ff488352f6186592fb58614932b85cca0e38504e3ef84e5d0f283f6043581d2e59e7f24ddea7ecabef37df8043c7dcbe34f7daeae6a7bc9885a7b6127ac7ab557517a59461f79c4e25a78ecaf447784b5d1777c7dbb7739fa187731055c770f5df576ae9709766c204b7513ef3d75053a43
  | 5, 4 => 0xc7e289b6c72c677dc6c1e011c6c190bfc61073e7c50866bfc4dd6949c488fe9bc4543333c3e5d254c356c586c2b16a26c24164b4c16c6460c1030fccc0ccab5ac0a51e88c09c0f9bc04ea3f9c048dba8c012fe95bfd8d636bdcfebe0bd360217bcc43b7dbc5dcf01bc1884e8bbe54403bbbbfbe2bb78fa15bb675d62badb6f9fb97cb585b7dd73d4b7852981b73768a7b677141cb6251a9db6166457b56d6f80b4ceda29b3aed837b38994f1b23cce00b200f096b14649b9b12a749bb0c56063b0b5f857af799cfcae638f30ae4d69d9ae0be9cbac7d5071aba51d5bab4b065bab34ca73aacb35ffa98018b1a96f1a36a90ca648a7d46140a6f5d577a686ef17
  | 5, 5 => 0xece039f3ecb908c5eb4580fdeae1d90be9c83045e97dba26e8dd88b4e7d78a7fe720f60ce5ece2a2e5cff3aee4fac21be3f5569ee3c8bb26e34bc01be340a18ae2b01c15e292339de266222de13f0746e0b5df76e0452f9edf0c727dddc13115ddb676d6dc5c9147dc3e0cccdc27884ddb034a43dabd96f6da917609da8ccf57d9d57e4ed984d15cd97fc8e3d955f39bd91c4c91d91be07fd88f1b14d85a42ffd8489458d7dce10dd7173a65d6b3be13d6440ce0d574528fd526f4a7d462707fd44a488bd4374d11d2d3d01bd287efe4d25132a4d21ed165d13103f7d0fd6e99d06aea91cf620141cc930956cbdfaa51caad909aca2b79edc991ffd9c7fbe8e7
  | 5, 6 => 0xfeea19d2fdf52cebfb64177ffa6f1216f9963a5af945d06af8c512bcf840a0b2f6d09d17f69e406bf4a8dc1cf452b6d3f41d9ffaf3fbc3abf35d8c9ff3071210f1a4b42cf141f70df0dd32ccf0849a02ef7ca994ef290268ee31682cedcc4aed
  | 6, 0 => 0x3983e33f38c9eb16371b54c134996d1433a9b2a931fac41930d9886e308138b1305ed37a2f0c0d762da41d8f2cc19fda2c18e5692b11d46e2a827dde293946c128d369af28a459e927a96b342722023124bd8a7824076732226cfde921f45fcd214ab403213b33881e4484171d5d7cea1cde1e181c69f4651c4a60561c311d641c2d5a561c2b97601afd6b9b1a7060ed1a4d736b19c88ee6170178b31550288014ecd21f134e83c4128d66fb1227ae8811740e1f10e5f546104786801036f8d60fed498e0f0260ba0e6d31dd0d6ebd470ca4cb440bbb60490b80a3d40a625f7c0994c1c50913e4c406c5ef240657c9850645ab6b0620e99a03eea65d029e0a34
  | 6, 1 => 0x5fa23d215f9e7a135f5742815f4ab62b5ebcee5f5e6e8b585e63dae35d39aea35d0e41fb5bafac8c5b7c3a935b25c0045af908cd5a1c091959092ccc58f1d00358550ce056fd873c545ec2f55315701e523241d6519c681a501b71054ef1c3914ee98b7b4ee5c86d4decfdf44db5d9b24db527d74db2e2874d0b67864c80fcfd4c2c264e4c0bcfb04b7aca9c4aa2d9084a7528c3494e4b3549493e3648d48d6a485e7ca746fc9e734638bc034588060d4446364143cbfcf34370c8e142ab7d4b42ab3da941a37f504174a18f4042af2b3f6af7753f6479383e7591563e3911eb3d5622633d45a29b3cfbeaba3ce606333c5aedf63c55fb053aa69dd83a9ef4f8
  | 6, 2 => 0xa3f04d9fa3954a7ca32e88d4a2c94220a2bbd5e8a15648f79d544d899d1f6fec97ea1048942a331093621e3d9317d488925c6e2e92032442912c7f738ff3dfb08feb42498f97c61e8eebea598ec3f0f58cda7d408a001e7389a9dbc0895ee1208902944a886918308850daf38715e09a82d598f581abf49e81729c498114018c807c05e3806d0a777f95e64c7ebb14a77eb9f2877e3338b37db7c2577cdff2217c8bfab27bb003667b0a16d17a230fa47990861f795292f678f12a1a7713062576ae970975b96b537522eb4573f2fc8a721ce74f71f4eae171eaaaae7010d4096fb458d16dc3019c6daaec266cb2dc48690f83c568b6b4d468420393638b81de
  | 6, 3 => 0xe0908fa9df9b2bafdd329d31dceac13fdc502ae6daf47542dabd96f6da90f8f0d9ec5d2dd9518d6cd929f383d8ba77a3d7735298d6e04b7ad6dc53aed64db893d57ca830d4ec02b3d413f5b4d3bcb625d39940c0d0fd7416d0b1d339cfd7de03ce1d5439ce10085dcdf7ec3ecdef792acc7c29d1cb4886e5c84a408cc5dd817cc50b935fc4c95073c488fe9bc4261685c354cf67c2e35fefc2e08f1ac025d92fbf67a6ecbd59f062bc640ccdbbe5f767bb341e12bb2aee5ab99e7f7ab8ac1506b5f0be62b5238496b381f3c6b32afe92b2a3e9edb1857134b0f964e4b0895a51aea3e454aa1a58f5a9833453a967b509a5a38837a5240f61a4a5e337a3ff4a9c
  | 6, 4 => 0xffd1ac94ffa8b84cff8168a2ff3497e8fdd207b7fc9147a8fc34942dfba20aa8fb02aea3fab971d8f9248aaef7ceb243f61500dbf60d3d7ef1098be0f0322c32ef6113a7eec460d1ee82f3c0ec490353ebb17d13eac8395dea01995be9ceeface9732949e8c92918e7066a39e6e07e95e63fe7e1e59d0667e3d75963e3a77b58e35629e6e17805f1
  | 7, 0 => 0xbc640ccdbb341e127a230fa4638b81de3d562263
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc93208072006201c802880400c41010003840400021010000001000c01018532080720022010002840720802010020040400c8101d020080400061011232080400000010000000c0084101000000080000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4008322c4a4806811c262806400c000000010420
  | 5, 1 => 0x880600002000001184207406433dc8481a042583
  | 5, 2 => 0x463210005922020009020200a403781c300d20
  | 5, 3 => 0x2028024260100320132088800c4830406378c12
  | 5, 4 => 0x81e130c8b204037802143c2023c88005c10c420
  | 5, 5 => 0x939017802f004661a06f48dc0010719010308400
  | 5, 6 => 0x104660006084061421c020d0308c630180820400
  | 5, 7 => 0x121000937820f5b8284248848420041ee00003
  | 5, 8 => 0x3c0008c03000011820358dc900c71181c078163
  | 5, 9 => 0xd1019c04180605c9e100c007240300c6004406
  | 5, 10 => 0x4d408045e018000002812200048c6020c03001c3
  | 5, 11 => 0x4002006f086000846078001021e603d6819000
  | 5, 12 => 0x700c81c00f1802148c0000c600010f
  | 6, 0 => 0x88624001e402c041a4040922440c6f03dc420404
  | 6, 1 => 0x5912423de40802f00501208800c10e7840e00080
  | 6, 2 => 0x846023d201bc2f03c2001080200c32180f79010
  | 6, 3 => 0x3803039e001000211ef23c6878163021e802400
  | 6, 4 => 0x2002420c100c0042102f2108403c8000c0f23de4
  | 6, 5 => 0xc80190912002458d6920469180200bde001083
  | 6, 6 => 0x7bc818bc213048f2100120000240602102420c83
  | 6, 7 => 0x70004584808848123c037bc20090081bc240846f
  | 6, 8 => 0x7860f3186078c882102f1906f2482418c060046f
  | 6, 9 => 0x80
  | 7, 0 => 0x421084
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 463 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 463 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 306 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 306 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (10, 2), (4, 6), (14, 6), (20, 16), (24, 16), (26, 18), (20, 22), (30, 22), (28, 60), (30, 62), (36, 32), (40, 32), (42, 34), (36, 38), (46, 38), (44, 60), (46, 62), (52, 48), (56, 48), (58, 50), (52, 54), (52, 60), (56, 60), (58, 62)]
def r1sG : List Nat := [4, 8, 10, 4, 14, 20, 24, 26, 20, 30, 28, 30, 36, 40, 42, 36, 46, 44, 46, 52, 56, 58, 52, 52, 56, 58]
def r2sG : List Nat := [0, 0, 2, 6, 6, 16, 16, 18, 22, 22, 60, 62, 32, 32, 34, 38, 38, 60, 62, 48, 48, 50, 54, 60, 60, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 3
  | 4 => 31
  | 5 => 43
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xad30bb5e9825643b8a80ddb4
  | 4, 0 => 0xeed0409eee407518eca5f024ec16249ee68a10d8dc4fdd54bd6b6742a4b482c29b5b2531947e23d18481f02a812ae53d7e93682d7b93c7b77a8df42673865eb67385b4315f529d855dd6a1db59c689bf579c39454f8c563b4d6205c142953b2626c057282544790d20d9092820d092871135f0ca1018124b03916a43
  | 5, 0 => 0xeffe501aef3c1581eb92e035df01699dde719e17cc0e6fe5cac8f024b8fa4c25b6cffbab96b0ffc095a2cace9478e05193787a54904061778c1d927188253e4f6fec06cc69be318a68a0cdff51ae16fe4f83c68449f7b2be494d3f3a47f34b78442f8a2f420539b53fbd7f3a3e05690b3bdb1891376d759b36864a972a0c749228e1c410289078e8266b1acd226651e7218ad9fc1c9920c11a6ed0470efafc5a0d4f12330668c33a01ad06c9
  | 6, 0 => 0xb9f5ec8eb0c2758fa92b752485d3f3cd616ad6cd5f32b75e41df3ffd3460b32e2e36920a1c67ee0b1a3d9d9112ad22850cca49c002274ca8
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa000000014140014141400142828000000000000454545454545454500aa00aa00aa00ab54015401540154028280028002800284444444444444444
  | 0, 1 => 0xa000a000a000a0000001414141414140008800880088008d555000000000000a0a0a0a0a0a0a0a15541554155415542aaa8282828282828505050505050505
  | 0, 2 => 0xaa00aa00aa014101410141014102aa20000000000005555005500550055a888a888a888a8895400000000000002aa22aa22aa22aa20000555555555555
  | 0, 3 => 0xa0a0a0a14141414000000002aaa80002aaa80005555550055555500aa000000aa00000155540154000000028280000282800005555000005050000
  | 0, 4 => 0xaa880000aa8800000000000154015402aaa8282aaaa8282d500550000000000aaaaaaaaa0a0a0a15555555401540156aaaaa802a802a800000555500005555
  | 0, 5 => 0x2aaaaaaaaa802a805555505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x214430400cc20403
  | 4, 0, 0 => 0x5022c042422c043112c343024cb444248b448b00344422d042c00d0430a3c0408b00e43022cd43022c4428214041c6003424200841c21804
  | 4, 0, 1 => 0x4422c5431108842c50034300203409200840802104302108468b00341c26444602008408b017450b00343022d64085008445508b4
  | 5, 0, 0 => 0x1cc4422d4730b00358cc08b016274b00351dd44b0d627422c051dd0932d613022c051c2008815d08b01f575108b795d2de00351ca099014774a3c0570c08b014709b0085
  | 5, 0, 1 => 0x30a08b01472c00e05a0c08b014746708b51dd084215d08b02651c26402147942008500c4422d0030b003400248b01077422d653022cf015d44290b57642c00d4008b0104
  | 5, 0, 2 => 0x77422cd53022c021477422c450022c5010030200841e508b014730200851dd442214774020353022c00d474422e05
  | 6, 0, 0 => 0x1dd08b0086a477422c06007742008500708b02051dd08b00361dd2822c060003022c0401d0a42c050073022c0500775108b500774b00351dd08b3c0601d08b78058c77422c06
  | 7, 0, 0 => 0x77422c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc000c89f293200003356ad632244a7376ed632244a6254a94
  | 0, 1 => 0x1c3840079f3932244a7f8000033e7ce7fffffffe1831b3060c6
  | 0, 2 => 0x1dbb58070e10cc00003f8912989d3a53300000cddbb5807ffff
  | 0, 3 => 0x3ce4cf9000fe03f83ff6ff6cc03b03f890003203c83f800c0
  | 0, 4 => 0xcc03b00000ed6fe1bf9b376000ffffce7fff129ffdbb5807f01f
  | 0, 5 => 0xffffb5bff9f39
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff003c78f18f1830027dfbff1e7cfff860c00f1e3c6265cb9c
  | 0, 1 => 0xe183000018318060c18ffe0c00f1e3c63c78f18ff9f39c3870e7
  | 0, 2 => 0x3c78f18f983003fffffff9f3e73860c00f9f3e7001f3ff
  | 0, 3 => 0xc63c78c00ff83f83fe0fe0e183003fffc00f183c03fe0ce0
  | 0, 4 => 0xf983e00000000ff9ff9f860c00ffffc63ffffffff8300001f01f
  | 0, 5 => 0xffff003ff8f18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 4 => 26
  | 5 => 57
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7565452e16628a5dbda14dfd19fe15bcd995793c0379f64baab8b9eb9810533b075175eb071581a970ffc3b8ef1017f843547987690c11170e3cbbe705400386f5a21ed6cca28ee4fb5427d4f2576f741df3ffd2f264d79229297771c9813ad10623ff7007decb9
  | 5, 0 => 0xfdb91edbdb1c1704d759293ad3c1a21ed29b0783cd5d0626cb58bbaaca011d10c643154fc018f42bbbd3327db29318ddac1fffb2a5148c0e9eea6aea98532ea093147e40915cd8778ce244d38af1767187d43a3882b6317d7fcca9fb7d9a06b479213a0574263a837205c589654bdb6562865e7d5f0e35915e9e20ba5e16a0ef55fe2e2e542b65c34eef1ea54bb708f84baf2d78482ccf6f414a981e3ddfac503b0dd74537411e2e364f04cb31c95a622e46ccdc2c14d147297ed9c12942567f24f844c324da80471eb108dd1cddf11719df4e0417b655ee15384fb311100f440c99170a
  | 6, 0 => 0xf438b0ceef945754e96adfeac872f5e8a21300479e7b792b7d4cefea7d2307bf4a8681084a759e843ee011902957f7c720b8053b0c99170a01faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x310400000308000080100001802000032040000070800008c100000042000002840000000003204120048188400c80188019001100048c820080990400000000058246100240c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x463910638844108c6014420148218820
  | 5, 0 => 0x7084283842144421260b6084f139a26084b50849
  | 5, 1 => 0xe489ce10852609d19312e10a2213842
  | 6, 0 => 0x2522489291244948929
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (8, 0), (1, 3), (10, 2), (11, 3), (19, 3), (4, 6), (5, 7), (14, 6), (15, 7), (23, 7), (17, 16), (20, 16), (24, 16), (19, 18), (26, 18), (19, 51), (20, 22), (23, 22), (30, 22), (23, 55), (25, 57), (27, 59), (28, 60), (29, 61), (30, 62), (31, 63), (33, 32), (36, 32), (40, 32), (33, 35), (42, 34), (43, 35), (36, 38), (37, 39), (46, 38), (47, 39), (41, 57), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (49, 48), (52, 48), (56, 48), (49, 51), (49, 57), (58, 50), (52, 54), (52, 60), (53, 55), (53, 61), (56, 57), (56, 60), (58, 59), (58, 62)]
def r1sG : List Nat := [1, 4, 8, 1, 10, 11, 19, 4, 5, 14, 15, 23, 17, 20, 24, 19, 26, 19, 20, 23, 30, 23, 25, 27, 28, 29, 30, 31, 33, 36, 40, 33, 42, 43, 36, 37, 46, 47, 41, 43, 44, 45, 46, 47, 49, 52, 56, 49, 49, 58, 52, 52, 53, 53, 56, 56, 58, 58]
def r2sG : List Nat := [0, 0, 0, 3, 2, 3, 3, 6, 7, 6, 7, 7, 16, 16, 16, 18, 18, 51, 22, 22, 22, 55, 57, 59, 60, 61, 62, 63, 32, 32, 32, 35, 34, 35, 38, 39, 38, 39, 57, 59, 60, 61, 62, 63, 48, 48, 48, 51, 57, 50, 54, 60, 55, 61, 57, 60, 59, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 208
  | 6 => 1397
  | 7 => 1356
  | 8 => 341
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd014dfd99aad568c81cd56564c65cd09
  | 5, 0 => 0x51b652e8512fd21d50823ea45005f4784ee31e5a4d86ad974cb717cd4c7aaca04ad8187647141e4d458162944534ac7343f71d2a4381b4f74031ee5d3e5d787e3e0dc9003d72ec243c07086b3b7e306338b8439c389f62c236f0d58336c25eaa35ffd1dd357ba0752f1cf0fb2eba78c42dc5cc332cf75b372b65eeaf2ae4b1c32ac122362a1d79b928d7f3c025c2777f24573604241979fa23f4374a232ff5b9226fb724211d779d1f314d9a1f05897e1ddf68591ddb8dd41d68fb8d1d5078a51d3e1ee11d3b49d31c4ec99b155dfe211055a0040fadbe720fad1f560dfbe1030deaf1760dab95260d5a798d0d46ca3c0844759e077657b0069f7f1e00eb912d
  | 5, 1 => 0x94a888db9430e1b19341defd91c93e7a91a3b1729190a0aa9100a5968d6e3c408ca502018b1fe7f289c5b9e689a48d4d89291f888849ffc787391adb870f6a8c86ffcd1f856ab7ac84d8bcaa848050d483f7825b82ee36e481e235ed7e2718977d6e0beb7d0283067bc065d57aed9b2579945f48759977aa7531737c740a010270a7b28d6f8948746f5274d26ddb9c206bb085106b52cff36b09fee668be0fc067875247650e270d64872b7d6421621263fb463b62906e9e625ee4845f6aafdd5e9d29875c9d1b6d5c17ef825b8e53bf5999a69f595bc09757e8684c57aa427d5619d3a1542a6efa53c1963b5346f1a652a2d320525497855202203551d1918e
  | 5, 2 => 0xe1a546dce1796766ddac686edd4f667cdd21fcd2dcfafcf7dbd5f036dbb5c5c3db8e0172db3f0224da78b869d9677175d8832fdbd691894ad4e86c36d3b2412fd2e3b8b3d20ece63d135c067caa8ddf4c9ee2bd4c9bfb4fbc9208005c716749ec58d9dfdc292d857c1729fc6c066d1cabff4b188bf12f00abead5b52be6bbb33be34d99dbae9e7aab97d564fb95f0ba8b8395ba1b6f18d9bb5cedbcab2ceb500b276ab9fb202dfcfb179d1bbb156559bb0dcbeaab05736a2af2d58abadb23960ad7e64f2acd0c073ab1072afaae4a4f0aa310c8ca7638458a4b23744a4899814a3cf38caa196c9c69bce371a9bbd227399a7360698661b769679cf35965ce83e
  | 5, 3 => 0xfc3fe5fcf6636c88f5a0c467f55c3ad5f4e3c551f41d93d5f3159f23f22d93c7eee4df9cec5916e8e8ab7864e8960579e6e15b08e64447f7e430f917e2f0125e
  | 6, 0 => 0xc315cf50c046c520bea18e70be0205e0bdb199f0b9431190b299e9a0aefd4120ae4f14e0a2ee20b09c53602099f22840992a44d09849600095848ed0941028a08fd980d08ec842108a8f062086d85e10866fb0708604d60085db15708431f8a08376d5a08265c8d08007aaa07e2627607dd3fa807c05fac077b3a9a075de0340722e32e069782a3054c2c5805434362050c7f8504dc03800462e135043c72c204340c7403fe10b503ba28a40370abb103474f3f033f839f032c339902f677b102c9357e02911c0a0253501b024e383402384d6501d5cf8301abaa81019b9df0015c7c0b014ff8f200e8412800d8e5c500ac4c74004494e90040d29b000c46d8
  | 6, 1 => 0x15c1648915bfac4e157a5690156e6c4d155c002a155b23ec152d5b941511a0eb14b2448214a43823146d3c6d1455df8314100e591367a58812f3d01912e21c6e12b28ec1126014cc12442677123931b212221a61121d415512076bbc11c8ba9611385467110c790110ff770a10efce2610ac74f6109bea6b1098cccf106a7f9b10091f1b1004b54c0fb1c0bc0f7a31d50f78dd850f67b32d0f64de5c0f5558da0f4b40d70f1e5b190f0bd2040efd143c0edf94d60e92cd3b0e665a980e5dec350e57ee7b0e4110920e1c7b980e10c09a0e041c470dedd4870da2053a0d91ef260d8df3090d6ae7b90d5e83790d5ba9d30d213aee0caebfee0ca47e1d0c3ec7d9
  | 6, 2 => 0x1fb2b34e1f7a38b41f6be29c1ee6ac961edeee741ecd8a541ec89e6b1ec0dd921eab58161e963c391e7822ad1e739ea21dee88e11de661951db0e5091d7ddb241d68a0031d5dba1e1d5903701d5078a51d3f599d1cce8d991c4c1c201c1073f11bfdf2541bef2c8f1be0a1611bb82eb51b6c82151b5751ba1b4698101b2f00511b2da16b1b1503341b0d5b6a1b0216911af0cf271ae5a1021a8ad6861a8a014d1a60f79a1a5d94531a1cd76319b651d119a94ddb19a461f2198e98d3198718f5195806f918f1b69418f0dae018bb43ac18599eab185829f61815b93a17c3fa1a17801d04176862f016f35f3e16d6cd8216432b461611256f160630d815fbda03
  | 6, 3 => 0x2b2e3c042b0ca9142affed782ae89d252aafa8fc2a47205a29f473a129b6793629a892b3299eb09c293ded0a2923be04292248b228d82d2228cfbd0728638cdd2823da6427d9f5442779d214271d03af26d1605a26aedcaa269365ef267d30a32656562b26507ac1262e4d852615388f25f1481c25d75716259c488e2582335c257ca50b254aa83a253a5a8824faad2924dc19012402d8e52400e0ab23e93202239825c9238d75302389e1ab238902c82380f939230caaff22e5189122d4c01222bdfd6f22a6522222725c4622649c5e21fb3e6b21c1045c2161e8242158f42a2126026820eca7c220e70f7120b31a9d2091f6e2206df7b4202215df1ff2102c
  | 6, 4 => 0x395f5dd7393f19b038cdb21238cd23333892c7fd383ef5c93814eae738085b9d37c8003637b1316b377c4b0137471223371e5cce36f91a1e366ed38136110e47360887a635ff710d35bac5da3574399435349e863452ac52342b85ae341add373419d2033415a09c33afc0ba33a8e6ba337719163338718f325516ab3218192a31acb5c531a2353031803b4a31274298311b77ca30ee925f30e44b2d30db524a30c99e9f30c35e5730909b133086156930402ca72fdb59522fab1b0a2f53ac6f2f5223272f5212f42f1637202e6890082e16b6bd2d7298372d64c8582d2efd1d2d1e40b12cf75b372ce371302cabab1c2c8617ff2c7ecd862b8d663f2b83a60f
  | 6, 5 => 0x43c93d0343aebfc64373fdf54370852943471f5542f344c7429e41fd4283b1dc4274edd6425bd43d42410deb423825b0423339c74205e9b541be26e140e9f4e84074951240598f0b404ce1d740487ba5403237753ffc3e0b3fb839393fb4b5ff3fb2592c3fafbfed3fa469c13f742cc83f53fb923f51c85e3f44da893f2ea98e3e9f2c513e7258153e2408213dda9db13dba21e63d7f0aa63d30a7633d27e8f93d1856f63c9eb00f3c99ea683c9359693c7d678b3c4086713c3548bf3c1d56973c151c9b3c093bd13bd59e553b9850f93b953f803b930ffa3b7415ff3b3a508c3af245df3a9079863a6752dc3a3468313a2a6f8d39cecdd639a0ce8f39629df7
  | 6, 6 => 0x52977453521c677651b796f651a4f4b6516587f3512c89a35105dfe650ee8f3850e9b62c50693cc1506210e7504aa24b5041c697501a5c0f5003cc2c4fb77e8d4f8a812a4f69c09e4f2ff3c24f2fcaab4f2d629e4ee23af04e22ccf94e08adca4dfc4dfd4d9b8d2e4d7d42874d3e89cf4c084d2a4bd047704bca52bf4accd0644aabf7a44a18112b49e879db49bdbf2a494fc69649149a1f48ed797c48a3bbd8487750b5486739e94818e05547ab0a8547a7ee55479893a047960ce54783b35b46eba03146bc0c584661b0c8465b31fb4633db4d45ee2bed45c9271445c5cf9a4598089a4587bb2b456d4dbb45599a07453a9da844c35bf24438d3484422d53a
  | 6, 7 => 0x5dea9a3c5dce9dc55dbdfbfb5dab634b5d542cd15d07d0b75cedf8dc5cb1fb045c9886805c59c8585c447ab85c1939e35bc465f75b6308595b5b8b7b5b07e5fc5afe37d95ab50d4659fb752859eba05c59bab10559ac6525595285b659476673590ae262590414f158ab3a6e586d202f585b0daa5808f3e757fd47e35756322f5746b8015738c89656a49812569ad5395676c5f7566a8de35645227855f0f39b55da1d2b55aef3955532c42f55300fef5526f70d552376a754f4c9c454d738af54c7492e54aeceab543cbcbc5415b54f541118ea5409510f53f5ff4253e8842753dd438553af8e885336d131532cafce52f2721c52de4dea52d90b6a52cb9231
  | 6, 8 => 0x69511fb869444d9b68ea44c068d49a8168c1f05d68c0e8786882ee0d684d89c868324807680cb5ba6807c9d167e9a23c679c31de672f738c672be0e666c6790f66aacd4366a893f46649324b663001a9655b93e36559095e655492f9654109cf6525ac1564f952e764dd567064d6746264ba1bf664a22c5e649c0b146467d5df64542e9a640a84c863f8e49f63b14f2c631e845a62ca52236299fa256277f565626bc7a8625ee484624d825362405679623bcf52621d79166208dff261df50ea61d91fd661ce981d617ef19060caaf6d60a78e56608b906b5ffdacb85f7f8f745f77ce9b5f4fa06f5f3c4d2a5ea81ca65e83ee525e6c86fa5e45adb75e2696f4
  | 6, 9 => 0x74cc91a574c72d5d74c2d1757481860e74592a947452eaad73f898ac73cf29e873bad7837364daac733ff5da72d036307272d2a4722db30d7222386872192d5d71bdbbdd7187260c71425c077140c3fa709f413770792a9c703ffff07020915d6fed26d06fbc5c096fa9be676f91a6b86f55f9ca6eea91046ea3ed1e6e5b398c6e3db9036e28334e6e1e97fe6e1bb9616de5ee266dd3eb2b6daed7776d7c2df06d51870c6d47fe956d43526a6cf316cc6c5c35cc6beab5886be933226bbcd2c76b86e3206b7b09506b54ee236b537c756b3c71466b1289b16aabae416a9afe7e6a2bd3286a15a8c96a10d72669fab0db69f2f00269c45f84699eef7e6986ffe9
  | 6, 10 => 0x81e51e2281df43eb81d5266a81c118b3817f4afb8178f5c38169c1c0815026b381072b9c80df35c780d5aebb80c2773d809f4ccd805b5aca804e0b277fa91fdd7f47b30c7f3dbb337e70de987e6f316e7dea680a7ddeda027dc4607e7d861b8c7d39b9aa7cd063437cc7a83f7c93be3f7c2933727be1df2c7bca74fa7ba061757b40b9687b180d9f7aff91e77af3a5c07ae160967adb19a87a666dfe7962f6f2794ca21f7914f3e7790d91457896dac87887a1957878122b78610f8d782415f177d3228d77d28ace77d27bf977ac265877837e8676dd444576adc765769a211c763d5d2376170ac9760b20f275d240337599c6ae7550e22075408957750e8700
  | 6, 11 => 0x8c746e238c745f748c73f4aa8c46b2778b7e7e938b34c7898b0ee31f8afd52478ae267d88ad67c318ad26a508a8a6ddf8a396920893f7f66893ca7da890fbe768906a1d388f3e16588f3d6cd88e557b988d803098891354e888087398874937988640bb0885edf5e8859fb69882c496a87f378d68714526786e5552c86e13e658665b59d864bcaa68617042686108b1085f8baee85ef98618589a020857f97438573891885734b02855c81fd84dde8a184b537d884a2adb384856b47842a4b35842679de840c693083e106c983b781bb838e1573834f2540833142f5830677ff8305f2998303167b82f2e26d82e613f0829a35d58285088f827e451682400d16
  | 6, 12 => 0x98faaa159878928598552b089820c7a897d7573997962a43976b518097610d0496fc652f96f087d096ec942d96c69cfb966d90a3964891be96148e34960fa24b96053d6d95d83034955cffc6953eb8c094d76de694bd687294b1cd8f94a900d294a71b939468e49c942ed0bf93ff390693eb5d5d93eb230a93d50124933afaf5932c2ab29312b23392da00c592d5c5e692b31ac09280755b927b150692247bbe91db2e5091cf34e191aed0e891a58041912ff96f9123dde190f4119e90e8dc4d90e36d76908bac7790840bcd90688cc0904e38118f66dace8f4176b68f221e4b8eaf66d08e5dedaf8e0d070e8dfc3f828db5c44c8d6e80fa8d57cc958c88f5dc
  | 6, 13 => 0xa449f532a445359da3e10d80a3be910ba3b5faaba39a1810a3548f93a344042ea33aa08ea301508da2e03184a2d46a1fa2c9265ea2c29491a2c082e2a291b11ca28f600aa24bd05aa20c32cfa1e6ffdaa1db79f4a19a3910a170deb3a0d41944a09b7969a0947c55a08ea89aa0246a3b9ff522049fc6a4749f7777d99f0141bc9eca218f9ebcd1079ebc5f909eb5ddb99de2479f9dc8dc759d2f353d9d260f109d13f6189d035b489cfcda189c54e81f9c50a1329c20a1a89bdd91c59bdd88ec9bbf85be9baf93c39b7e13529b75659e9ac5a1ca9a6bb5099a5a5c1e9a3df8c19a2dba9e9a28e1929a2800529a144d6099e47e91995647e7994ea49d990a318e
  | 6, 14 => 0xb042703ab03ee8f2afc06d05afbc9e2faf6bb60eaf19c587aef8575eaeea7d7daed319eeae84e6a5ae170cd9ae0d7589adf90e08adc06974ad4f8b86ad49b02eacf819bcaced1e92acab6d00ac9c1927ac47281bac3507dcac0a005fac05857eabfd4371abcd077babbeecc8ab826085ab7f81dfab6b78d9ab581427ab184b3caaf0b4e2aadbb1f8aacf9c70aac11805aa7f27b7aa36e021aa3243c1aa1cf5d5aa14d430a9defe88a98762daa909bfd9a900b035a8e93910a8bebadaa7f8a698a78e6534a74fcc2aa6ea8eb1a6e6f2b2a69feb6fa6950096a6640d94a6486b35a609f0f5a5f855bda5f1266aa5586549a4bac20fa4b6e125a4a14780a46f8ec4
  | 6, 15 => 0xbc0ac838bba36a9ebb9cd81abb756c55bb657033bb41f295bafdb843baf0d05abacc42f9baaac816baa36642ba95af62ba6ed4b9ba65a519ba54e1b7ba397d49b9b85602b909f068b8b01008b8a03c6cb828db2ab8126e29b7cad691b7c07274b792a617b75dc364b75b0349b6fbb9dfb68bc31fb6799811b64ff35db645b8beb600ee57b5d21663b5736a69b549bca1b529e0eeb522d89fb4f256c6b48d164fb4835206b3995386b371e7c1b3645a77b359ef7cb339dc41b323c05db3127227b2c48d1bb21ecf50b20013deb1fd9f38b1c21973b1b9460eb19fdedfb19ae3dcb1621419b0db5d44b0861d90b06f2d1ab0683fc0b06159afb055bb89b0431366
  | 6, 16 => 0xc889eef6c8738d83c84099e8c8359318c7f6f96fc7b009fec7807c51c7581aaac728dbffc71f749fc6cef19fc690682dc674a0e0c672cac1c62357e2c5f7544fc5ce6675c5ade41dc5526cfcc49535a0c47eb48fc45faf5ec4014d3ec3f48561c3e1a17ec3c4a733c3c4a0d6c3bd291ec342643cc32bd9c5c2f454eec2d1eea5c27428dec24b2f0bc20c70eec202fbe2c1c6a296c1b1201fc19e7356c19031d2c16d9981c12b6152c1159216c1140d0ec11139d2c0456a9abff4b188bfbfc17dbf811498bf80a1adbf2f4170bf27cfa1bf124768bef854a6bee53345bed3a99bbe712a0ebcf75d9ebcd131e9bcb5ee88bca5e904bc8ed76fbc5f59edbc238b31
  | 6, 17 => 0xd40c31e0d2fe8045d2fc45bfd2f9945cd2e20650d2a175fbd24a5c85d21312d9d1e0001fd1b9b0b5d18769cfd1669360d1427908d12fc961d1215e72d05f014bd0248092cffc0837cfb38e92cfa2118acf949be8cf54d149cf3a8cd3cf2569d9cf12ec0fce8f34fcce66d355ce49a255ce410e89ce3f2aa1ce1dc8c9ce1be702cdf96a8dcdf26ae1cdcb02fbcdbf1ffdcd68955bcd3123f6cd0a2ee1ccffcc27ccf9c739cc823923cbfe43e8cbf4c6b9cb3e53c3cb0f0c62cae09589cacf55d7ca8f5219ca8bd416ca46d7f1ca3a9270ca238710ca1e08bcc9f6706fc9b4a4b3c9a2f108c960a0e0c959e7b6c8fe20aac8fe1d1ec8f7aa89c8dc60bac8a28442
  | 6, 18 => 0xdee335bede6acd45de5fa645ddfc93d8ddf424f5ddd7e4a6ddac686edd5e678ddd406118dd3e646cdcf50e73dcc78de7dc488e5ddc42e6a2dc14f14cdbef3dc0dbeacfcddb689384db382d48db26a102db1636c6dae4aba7daaa069cda824915da5430bbda2807b3d9cd424ed9c32a1ed9bb320ad9aa0691d96edcd2d9679a8cd92490a7d8e9d8fad8bfc027d89bee19d87b6051d8564288d8562624d851e65bd822bcbed808f13ed7a2ada2d743bb4bd73b6ae8d7202b8bd6d8bed1d6c92bfbd6c69354d68f213dd687a62bd6619683d660e6bdd647fce5d607e0fdd59e56b2d55324bed4fd4bcdd4b630e3d47191d6d46d1d43d45748fbd429749dd4194e90
  | 6, 19 => 0xe9f27d6ee9e1a94de9d2dd78e8e7bf93e8dfc370e8b03614e8643e70e84a610fe82ce05be8094cf5e7f80730e7f60c43e7e18693e7c02e7ce7a6d6ebe7652885e747ed67e723043be6b97b9ae601a4bbe5efc86de5bd2872e5b238bde5b045d7e5933245e55fcd0ee513b137e4fa772de42b8116e395664ee3672bb8e35f268fe34109b2e331b968e329e21ee283b555e263b4ace25e4431e2461cc7e22d262ae22032ebe1e28efce1b8bf47e17ac4dce16d1a26e141b4bbe116829fe10a42a4e103af6be0dc3edce09450b6e07cc942e06357b4e046dc7be0300a3be001157ddffc2994dfe89859df8a6e1adf6c67a5df6a6af9df4468d3df3a5559df2c708e
  | 6, 20 => 0xf5ab7411f562c931f55c3ad5f53e9f67f4feffdff4e774f2f4c774d3f4ab2c8df47dad7df45140fff43fdf40f3aa84aff3760b87f31e29eef2fd55c1f2f1f5b1f2d5c059f2d57ebff25acdc1f2323363f213e083f20e046ef20832f5f1e52de1f1abc9b0f19c1916f1961ef1f168aad2f15c3627f13e6566f12908b6f0eb4427f0cd909af069971af04f27cbeff6783eefe8bd9fefe1fde1ef96d993ef6640b1ef647d3cef378123ef30f9b1ef1ba2c7ee9cbb66ee7a8df3ee31bce6ee1d5074ee0095e0edff7a58edc1b24eedc19966ed79f776ed1deec3ecc0f168ecb73138ec017c18ebe74499ebc707aeead67536ea695ea1ea389ac9ea37edb0ea33afc6
  | 6, 21 => 0xff8f1ec3ff769ed3ff34496dff280e83fee8e2c0feaecc71fe2c590cfdbb670cfdae2d85fd50e1c0fd1e9235fcf04653fcbcdc33fc54c593fc4566aafc1c613cfbf48a37fba16ea4fb8c6628fb3ba438fb37e3e5fa72a4d9fa559ad7fa19949ffa03d20af99f9daaf91f7a7cf9078b96f903a508f8fb8b5ff8aae174f8972a93f87055ccf8629050f83782c4f83057d3f829c2dcf816b0f0f7f9fcd2f7a6a26af7a36eddf79af572f7785dc9f751495cf73c12cff730891af70c2745f6a36f71f697f449f607924bf5e29066f5b7e278f5aba884
  | 7, 0 => 0xa200d4a09bde616097f42550958fe9609503ad5092cbddf08eb11d108d2a61808c04d1d08bad874088b9c3708376d5a0812e9d207d3a70607cb813407b8934507b0971c078c51520788554107793dee073fa10a073b4383072330e4071c2f1f06dc61c406d1977a065405ad064fcace0620bd3c0613f48205d05fe505aa94bf0573298d056af0ba05411f1e051f8529050cdc2204fa6d9d04e90f2c04e59cd904e3ea0204ddb57304c9b95304a641cb0462e13503fe10b5037430a90311799102e65fec02213183021cc56901dfe0b301bb2cb60188bf720176446a0146ad93012ae19900fd20bf00ac236c00918f1c006c81500062ddb2005394b100252651
  | 7, 1 => 0x16432b46162e87fb160f739715e3d4b915dafb3d15c53b8515907a51156235b01530eee714c7e7e2148f3e3a14157e5113e16e3413c1fd621395806b12f5bc5712d14cd912863df512678564125ba482124426771229b727122391de11881a5e1182c6e91157f089112ec5f5112bac0110ee966510bf0909108dfb00108893bb1082e40b10661cc4105c4fa70fcf05c80fcc143d0f9aa6900f5e8c8c0f4650ca0ef2837c0ed51c0e0e9fbdea0e22363c0de050250da2053a0d80b17a0d5e83790d4e55230d21590a0d16ec7b0cfdf2310c6465da0c1b94cd0be9eca30bd00f4f0bab8a350b97e4e20b515c210b16dd100ae4e73e0a82b9610a5db90d0a43c1a2
  | 7, 2 => 0x2190f9bd21877a7121677a51216592fb215cfc3b213b8299211f0f8f20fa502420e47f5820d83d9920814bc4207bcd012038101b20044b421f8534131ed2190f1ea8a4be1ea7e76f1e778fca1de93ccb1dd645d51db0e5091d828b091d6c46091d64beba1d5903701d31547f1d05f3ec1cf2098d1ca1fc5c1c92c2ce1c7cb5f41c11afb51b8240731b72ab801b60776d1b44cdd41b086a1c1ad9e7321ac5428019d3606619a5946319763e0f1972931919725aa519324a891910320218f5929718917f9417f7ae1017e4f71b17e17fa417e0543f179f831d179a632d17919cb6177188ad175b1268173fcca61723d02f1711194c16e3f63b167616ca165a2db3
  | 7, 3 => 0x2f3d7c162f16dd022eef713d2ea60f622e8c3ecf2e82a4b62e32843f2e19b6e22de3d37c2dd5e4112d9bba682d6b19862d2193672cf755ea2c6407552c60eef42c41c6622bc026802bb7e6892b82e5772b77caf02b75cd092b1a9c0e2b045b022aef02c72aa8dd7929c9f84529c9cb492964de6828f432d328f292102890b9ae28775b92285367de284d079e282ec36b2818b9f227f3380327af0de9279971a127872db926b85e48262cf771261a9513260c96da25ea529125d1910e2565128124cde72424a4c63e243ddeef2414ac9723e9320223b0b507238685eb22e5baf622ab1e22228b5c7e2278eb6c22725c46226f301821d8207721d6d25821d3fb2b
  | 7, 4 => 0x3d1ee7143d1cf5f03cb7623b3c7fe2df3c4e2a8a3bd23dc43b3a508c3ab865803aa5591d3aa0f6463a99cd023a7dbf433a5021ae3a1fbb533a046aa139f7320a39be70d739a84894393591f53918d83838f9f1d038879a073865c14c383f3d5c37c6110237ba5ddd37a336f5374100aa3729589337223166371992e83715bd4b36db4df6364f86a93604f69035d968a535d6de8935a8cf6a35959eff3532e67c34f2ac5c34d0c55034678be9346473883413a16833dcc8ea33bf6f82338b1457337098c03344fbd332f5b1f632c69f3432a1d489329dd293327f1b883176575e3139d8e630fab302303247ff2fea18ad2fb2927d2fa0d4092f903c322f434f70
  | 7, 5 => 0x486b9cc54828eedb4819470e47a379854788396f47623978473c5cb24727e3c346f8474e46928162465ec409462ec233461b7ae345c9271445c4616d45bd00e6459be4e14587ac7f45207a8444f3d80d449462734486769f4473f268442f2b6e4421a80f43f8662a43e06de543db2003436fa5d7434b0b84434409bf4340b35a432d937a42e4851042cae7634294b1d0427c32d8423d3c4e420c355541ce3aea41c4469841b769044197cdb14195ebea41953c0c41817bd4413cffa540eda65a40c8eea340c06580409a68f4405380cd404a4d194006d6f13ffc3e0b3fe0c39e3fcfecc43f4bc00b3f0906453eded28a3eba6e693e9595b03da547b63d2ea99b
  | 7, 6 => 0x51ff788351f0381351e1ba9751c02e4f5185f6b55102dbdc50fc577850efc28250c083ea50b9f53e50816807506f7319506d52fe4ffb3acc4f968dac4f79f3ad4f75b00f4f64d4b54f5a6fd74f49d5074f419c344f2d629e4f2b68574f0f8b4b4f0b02504ed927454ebdb7684eb232304eaa1c204e9605f64e8e76284e7a72fa4e5a8cf94e40162e4e2e2ce84e240b844dfc4dfd4d9ef2534d6d7cb44cf75ca14cefaf374cd1a6274cc3be474ca0b7c64c73a7f84c2af8504bfbeabe4bf9df2a4bd6d2034bd047704bce73ae4b9cc1a64b59e9114b4480574b3060ba4aee956949c16cfa49b1cb3f49aacb76499b5245496451b748dcf39548c6f342487750b5
  | 7, 7 => 0x5dd47c0b5dd2db925db1f2985d9f279c5d9e8de65d4fb8a95d26ffb55d0c7e285cd2934a5c8cb3dc5c59c8585c47f1045c3394dc5c1d940b5bc465f75ba069075b6d297d5b68e28d5b62bd445b0dcb595ad7cc6a5ac1f24f5a79a54a5a5f46385a4eb54a5a24817b59f6299659f313b859cc1afc59cb15b4595448ac592a4abf58c7185158ae9f19589ceb6e5852a2d8584d72e05830905d5814477457f295f257a5f30856cabf7a567c9fe4565e118d563d1d975629f48555cf56fe559b09525539a68b5532c42f54f4c9c454a144df547db45354617bf953fd63be53be5018539ce4735382ed08534612f9532040f152f219fd523c84395238a3ef520d1e33
  | 7, 8 => 0x6d19a2926d0f80b76ce2ddcd6c97a56b6c745d036c7367036c1cce2b6c1691c86bb816d26b78b4ba6b77d9276b7401ba6b174bdd6af689c76ab49fc66aa680f36a4247fd6a41b0736a06ec3369a17d0869548d2468832f4967d6a2c867b9e428679a9a7566bfacda66b723b066a3ea206625159d65fe36fe65f754f065ba3c9e655f32c9651d95c56465490f63d803d4639a5bfb6329c08062e1216e628562b1627d29de623262fc622d0e0961db2acb619b706161507de5614251e66130f73c60fdff7e60d99d8460d6c19560a07002608375a0603530f4603207d25fdd15045f4744c65eef7e535ebc28465e9230975e7bfcba5e507a1e5de69a595de6174d
  | 7, 9 => 0x7a8096417a666c3c7a2e71d37a0e315979717365796641d9792ecc977901098278f1bde378d0df7878c9ddb37887c635786dfc597814e034780206cc77e54d0f77d9cbd577c666a777a34c8377540ede773236237697c9ef7677772d765f42f5760b20f27603a2dd7501988374e4177e74c4f4bc74baa29d7452eaad73e5a4f873b11193739c80e87371dd9672a2136b728c3b3c7285e4cb7252fca471faf0d171c71b6c71c312f17199d05d7162bd4571356bf4712ef71270cd5ae470c6591f704740e0700473e37001ac806ffe82386fa224ac6f987e2f6f6ddda66f508a4a6f44d7e16ea5d3ac6e72679a6e6a04f06e550da16dc766ec6d96c7aa6d7b8cdc
  | 7, 10 => 0x85f68da185c19340859d96c68574e5528571dfe78542bf7e852202208515b8cd8490d64484689b4d8444c2a684310318842679de8406f47e83f484c783e4848383b34186839ca32e8381d86c83474475834619258342e14583365d7082c055b28285088f82771924823c15fd821eccbf819b4b08818ac5828168cc8a8167be348147aab0810ac0a181053c6880d5aebb80a290518077f7198038e4a0800599bc7fd2bddc7f8b9f887f3d5b7b7f18940b7eed37017e7211e27e6b005c7e62c7897e01b3e17dd684707d9eb2267d6f894a7d64da457d4e9b737d19276c7d1763c57cd24dd57cafc4267c8d51b07c810c2f7c7227b97c14733b7ba061757b38ee6a
  | 7, 11 => 0x92ce46f592acd3a992478f3c9242a3539238ce43921287d091e2fa7491b901cf9132cadd90f1fd3290ba0e179071a97c903e54b5901e5e65900c104f9007a5c38ff516208f78159e8f6ded998f4ddcde8ecbd7548ec5f6a58ead3fb68e8f081c8e6302838e5fa5ea8e5910f58e2e82d68e29d7d78dfcf9d38df81ec48d7869e68d4cb4338cd9cabb8c120b358b90331e8b6866ad8b537b518ae267d88ad5ef488aa94f158a7a9db88a2cd1c08a0f033c89af8da289a6aaae8908c0fc88d6051288c355e788b702eb88b5fc0488a7607c88a614e5889d2f59885f34ee8856635b882c496a881a72168803253b8705671286b1a48786759676862d03eb862acd24
  | 7, 12 => 0x9fa66f5c9f9d87719f9d3cf39f076b279f03282d9efdaaf79ede6ce49edb5df39eb146729e99c5e79e62a20d9e2dbe589dcdc3749d5eeb2d9d3c8f249d185a189ce503cd9cc727419c7f14889c5909559c3145639c28230c9c14133a9bdd91c59b1923549acff7469ab180269a3c86029a28e19299f7358b995d02aa99515bfe993a663298c99df3989b05a998999b3d9881a2f89863be119851b8fb9836ef26981278089810daea97671cb1974a5a3996d1ba509661ea12965c958995f2f05495ec69ca956a23b6955a7cc095522fc3953310fb9507779f94c0b9329466acaa9427350a940e413b9400e2b093ff390693c13e9b938876f3933aba0793247f63
  | 7, 13 => 0xa9df9b68a9b25c38a9828c8ea97834fda9775949a9713338a927f774a902b10ca8de6e08a8a95c51a82b66d9a7fb6463a7f1edd0a7b2173fa79fb3c7a78974f5a778c454a7352dc1a72e4336a715035ca71206f8a70c7473a6ddb94ca6c2e021a6b4cb06a67b0d35a640a41ca63fddc9a5f1ecc4a53cfe2da51c3a18a4caabd5a4a14780a496d994a4759156a46da3d8a42ba7a0a4011212a3e292d5a3b74bbea39e769ca3971464a38de0b0a3724959a33be304a3140ebda30914bca3045da6a27c2314a26f432ea23cf1fda23a6990a1908e8da14b3eada13deac6a138fd27a0f982e0a0cf4f11a09d1fd1a0840dbca07836a5a06bbb55a03a73ba9ff9507e
  | 7, 14 => 0xb63f02efb5e1844eb5902909b53cf170b5382bc9b530cb42b4265a72b36c0fb2b32ebae7b3162dc0b2eaae39b2e24281b29c2d66b258ad07b2003480b1f7fbadb1ec5cfdb176d427b1514e89b12de8efb0ec7e09affed840afdef203afacb969af975b7faf0d14e2af0a1d0eaee5e214ae6c4ac7ae40f7faadf95653add2dfe7adbb5be8ad821df7ad7e5da4acd98761acba8732acb91e98aca6d6e2ac9b3570ac4ee4a6ac47281bac204cd4ac117481ac0baff4ac08d977ac08012babe61769abbc5544ab8e4396ab641a42ab42051eab1cd5c8aae729a5aae5143aaab8f28eaab8de38aab59f25aa72cb2caa452991aa407691aa2190c3aa0d975ea9f47719
  | 7, 15 => 0xc3653885c2e83803c2b9dd55c29d6816c234ed9cc232b877c22670ffc2100adec20805b5c1a1f633c1438dfbc1413232c1247875c1159216c10c93d2c105920dc1009540c0933a44c03dbb26c0344e46bfd6f555bfa4fd38bf8fc338bf487896befb92b4beee1fccbeb104f9be854198be7444b9be4929dbbe25fc8cbdec5b41bde508e2bdc6c992bcf03cf9bce14710bce13b08bc677e64bc3f83edbbce6b82bb386982bb35131dbb21f33dbaa42b16ba9c640eba3e134fba3a7919b9f0fb2cb9cec865b97a58bbb91bd792b8bd4e66b8b4c543b88ec8b7b85f3f6eb850bdf1b827d0a8b7df6721b792a617b78a874fb7401fceb7109976b66aa11cb645a547
  | 7, 16 => 0xced1b316cec5b634ce7e9b12ce317d5ace2e5755ce0776eccdd001aacdaa44eccd757a10cd721b3acd6d5593cd4803e3cd3ae17acd197cd1ccd15045cccc8a9eccc52a17ccbbc728cc86101fcbd51292cb774ccbcb5012d4cb44679ecb21bee4cb1750fdcaf5ba38cadd4cc8caa8e8cdca9f525dca4770c4ca1edfc3c9f3d846c9d81675c9860befc8e42245c8c9026fc8c589dfc89d7b8fc85246a6c849bc8dc81312a9c7db80e1c7b58e37c7581aaac722c4afc71fc81ac703eb0ec6b3b62cc69e7be3c6568818c603f258c55ae50bc502820cc4f3c18dc4a68e8bc489c356c47ed87dc47bb400c4689420c463bb14c44de57bc43c116bc3e22da4c3c143e6
  | 7, 17 => 0xd99c40dfd98d4285d94f481ad89ed535d88d0844d8697810d8410c19d83420ded81dd0d5d8160ffcd7e773e2d7c8ad1bd7a22de9d78489b0d7790bb2d7781e3dd734ab98d7120befd6e1b064d6d8e7e8d6d828a2d6b7954cd6827ea1d64c4e03d64732f5d6454c3ed5f72ec6d5ba5b61d55324bed5220327d509cd6ed4d6ab94d4cf5e84d475a5e5d466f399d3fcff7dd3eac63ed3d3e2c2d35d4250d3571d07d2f9945cd2d954e0d2b65212d23889ebd222218ed21f9782d1efac84d1e5404bd19abbccd17225bbd146747cd13a2985d1368dd5d1256833d0b1121bd02bffecd008a737cfe51cc6cf933ecbcf73c5f6cf47fcefcf203f68cf150758cf0b2d9e
  | 7, 18 => 0xe70ceedae6cd35a2e6b3bce3e6aaed47e6842f87e649397ae5d3fff0e5d30d51e5972005e5933245e52ea9fae50cd6afe4aea01ae4194ab1e3f32f84e3f10501e3b83e5ce3ac7695e3672bb8e35cc72ae30baba0e2ca9982e2a82170e29953d7e1989ce6e0b9caaae0b7f111e0a57a9ee05e00c5df64ba70df38302cdf26c378deb0384fde9849e3de50c2b5de06b0baddf7daf6dd82a33bdd7db9c3dd74b5c3dd6aec7fdd580b4fdd3e646cdd2587bbdd006a01dce85762dcdbb855dcdb69addc9dbdeadc3aed60dc20ac21dc054a56dc03037edbfcf2f5dbe3be41db68c271db61cf48db3dab48db1636c6daaa069cda5157a6da4e3c2ada4931d4d9c33733
  | 7, 19 => 0xf31cf5e0f2a008caf217ee22f1fe0360f1eae380f165d328f15d8e07f127f201f1260796f0faafcef0f8695ff0e61da6f0cb9f1af0be3d76f07e8afdf07522b8eff3f66cef95be8def8df65bef3f8a25ef37b997ef04ec8eeee27d5cee8c5e67ee894606ee6fe928ee09d73beddecab8eddbee4dedd691e5eda6a622eda01207ed6ad306ed231185ed105b43ed0826efed04f324ecebced9ece046c1ecd22522ecc5cb2aec519efdec4ae460ec484022ec28e3f4ec1a7a9beb9e1ad9eb865f3cead47602eace13c6eaa78c21ea6a199cea38ae46e9f4609de9f2ba73e98ae433e9840b59e9799f20e8c8a84de8bab8e2e8b2556ce8a7455ee7c7a543e7566ab9
  | 7, 20 => 0xfd563f8cfd03f230fcd7b509fc4e747bfc1f4ed7fc1ba1ebfbfcccbffbddfcdcfbd8e446fbc1bc8dfbada986fb964055fb8a5da7fb50f6a5fb372713fb2abd33fb2a38fffaea6e76fac745adfaac740bfa9321d7fa8c2d8bfa5f5a14fa37f49ffa2cbe89fa04de59fa0187f4f9ee6814f95b18eaf903a508f9008fb6f8f99c2bf8f4ab41f896582af821a1bdf80adb2cf7d411bdf7ca2db7f7a84e94f7813a1af75b3d8ef72f125df6e35ff7f68f2ba7f67d1b63f66671a5f62716d1f61f6178f60c94a5f6045146f5e7bc4bf52542cff4ca2b9bf4c296b8f4b303e2f4a423e9f4a345a8f3f65f4df3d61ba2f3a77070f399338af38454f7f37fa1f7f32d76d3
  | 7, 21 => 0xff13e819fee1b7f5fede9f94fed227d0feb95951feaecc71fe69f639fe188e5cfe1454f1fdeaed64fd90ee05fd676c26
  | 8, 0 => 0x2cc710002c8995d12a8a9e5e2956deea2900b4f728a5bcb426ebfa1426dddbc72664b321257200952547379b24c639ab2358f6eb22b3913a1f601c511ede1f2a1dbf2e791dba7b791c3bd1d81b9b06e31a2ecfee186b8f5c1844b0bd17c0281517a5ac88179ba568168319a414c25be714b7efae147387c8141724b913b478a2131d3b54126f593f116979de1147c85c1106cdc710bcd6ce108a262d0f970d4b0e49fc2e0db6ae630db3a33c0d4c5b2b0cd4669f0b54aaed0af1fed609efeca509d69a710970372307793dee07540f08073b4383058c8cb804be9b5d0499b2c10406a80e0306fda902c7e1c6020fff7e01dd076b01c0cf2f00f8abef00f26ece
  | 8, 1 => 0x655e0be16438425e6257e376615096cd60f5b642608a602b603fd0126001d5a75ebd6c475e4f53365e4e7aea5e471a635a2dc1cb5a24f22f58871ddb56b41d9755fdc57d55da718053fb90b353ebb6ee5391b86c537f76e652b2351451bfab725111b384509f8ca350556e954e240b844d1671054b97d5bd48a30f4846cd9c504514c0b443cfd02243cc419642de074342d860fb41b4675841817bd44125de8a411da5b740b9cff8409f8ab4400015073ff1a89f3eca17bc3d99f5103d41059b3cc117773bcc4b8e3a9cdd1a386dc675375c328c35895b0434bd92e333e83ed832c6a5cf3263f9b831c32ec3315f0dca30b17a1b30a941482f21b87a2f1583e8
  | 8, 2 => 0x8cac4f718c8fab938c0b847c8a7a9a9d8969c355895dd9a188c8f860878389bf86bb2776861a5c81860042dd85db428985a3bc0f859d96c684fccbd184689b4d8436264383490ab0824f20f681684513810644fc8077f719801c3ae37dd7bdf57dbdc68a7c3a52057b2a9c047a98c0657a076bf279fc07f679e86cae7985c097794a64cd78e4f5a2773a3b4c76374ac77584e273752fd481747725a773e927a1739f2b3971e3fb217134998b70227bd66f36b6b86ee55b736ea16f056e85fdac6e04382c6d97aec66d7ee3416d7b8cdc6d6ed5cb6d686cfc6c3774eb6bf2d3266bd02c766afb3f026ad542766a0e5a806986998d685bd80f67360e8c67108e52
  | 8, 3 => 0xbe620e8cbd4946fdbd15572dbcc844cbba11faf3b9a8c71bb89a7f6cb6b375dab535655eb467ab42b401a675b3439a7eb258d772b0b06ff8b0316723af8e44b8ae1f5e05ae08364cad7136f2ad1f9a1cacd99b96ab4015eaaabb0592aa70fe3da9536d8da8aceb64a88cec01a7e190d1a7de7870a6ea9da8a54e664ba45e67e1a3ac4ce7a32c9765a304b7359e60f45a9d3b975e9cee05e09c6b500d9bce994c9bca85189b0132a19972845b97a2ad88979476b89790a9e096f519d996559c6b95feb81b95f2f0549552255f94dfcd969492ddb292a47a8491e23aae917f8e9790dec3a290761323902d5b0c900cc7b68e3118c78d8425078d452c7b8d29a281
  | 8, 4 => 0xed070007ecfedf3fece046c1ec663512ec4ae460ec43e29bebe13684eb7c0bb4eb5f51f7eb406b8feace13c6eaac3b0bea11ced7e9877a69e892c0b4e78c552be72b167be50d18f3e183f5d5e03fa7b4de2570bcdb2c04c2dabcacbbda39b1c2d9e2caf7d71460e3d68458aed65b2656d5f72ec6d5d1e85ed4d1d63dd4b5a9d7d41a74ead3ac0cbad304bc80d2c7c583d24ac501d1c37e0ed14ce07ad11892cecf1a6defcdc8ba32cbdb705fcbbcb7cecb78c448cad7f953c9d81675c82a4e78c77768a6c66c1ee5c638f60bc3d7ebcbc3753fb4c2d474bfc2a56d3fc2157f87c2100adec1ad5ec7c0716189c026c9e4c02126d4c016ba9bbfa4fd38bf75efa6
  | 8, 5 => 0xffb3f673ff123350ff0a3806fdf4a2a0fd76da79fc82c5e4fc2019cdfb236d54fab21684f9ef9b5ef9a8b337f98cef47f80fa0d3f80adb2cf8037aa5f6b00b97f4da989ff1dccc71ef2e9b0feeb98278ee18b783
  | 9, 0 => 0xf9554771f61649e1ee12c54deab44034c708d5a6c0a94172c09075edbc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e1879562a89ff75d017f5146d957713f5575473ef2c9303e51fe3b3ba45360358f846f26bd9f66242a74e01957081117a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c8c8c8c8c8c8c80000ffff5555ffffffff0000aaaa00003232323232323232ffaa0000ffaa0000ff00ff00ff00ff00fafafafa00000000cdcdcdcdcdcdcdcd
  | 0, 1 => 0xffffff00ffffff00ffccffccffccffccfafa0000fafa0000fafa000000000000aaaaaaaaaaaaaaaa0000ffff0000ffffffffffff00000000fafafafafafafafa
  | 0, 2 => 0xffff000000000000ffff0000ffff0000ffcdffcdffcdffcdffff0505aaaa0000050505050505050500000000ffffffffffffffff05050505cccccccccccccccc
  | 0, 3 => 0xf0f0f0f0f0f0f0f0cccccccc3333333305050505ffffffffffaaffaaffaaffaafa00fa00fa00fa0000ff00ff00ff00fffafffaff005500550055ffff0055ffff
  | 0, 4 => 0xffffffff00003333cccc3333cccc33330032003200320032ffffffffaaaaaaaaffaf0505ffaf0505ccccc8c8ccccc8c8ffffffff00550055ffff0000ffff3333
  | 0, 5 => 0xffaa000000000000ffffffff000000ffff0000ffff0000ff0050fafa0050fafa00000000ffaaffaaffff0505ffff0505ffaa0000aaaa00003333333333333333
  | 0, 6 => 0xffcc0000ffcc0000fac8fac8fac8fac8fa05fa05fa05fa053332333233323332cccccdcdcccccdcdfafa0050fafa0050ff32ff32ff32ff32cccdcccdcccdcccd
  | 0, 7 => 0x33003300330033aaaa0022aaaa0022ffaaffaa00000000ffff003300330033ffffffff00330033cc33cc33cc33cc33ff05ff05ff05ff05ffccffcc0000ffcc
  | 0, 8 => 0xffff0000ffaa0000ffff00ff000000ffcccc0000cccc00000505ffff0505ffffccccc8c8c8c8c8c8ffcc0033ffcc0033ffaa0500ffaa0500ccc8c8c8ccc8c8c8
  | 0, 9 => 0xffff0000cccc0000ffff050505050505ffff0055ffff00550000fafa5050fafa00000000fafafafaffc8ffc8ffc8ffc8cccccccccdcdcdcdfefefefefefefefe
  | 0, 10 => 0xffff00cc000000ccffff00000000ccccffffcccc00000000fafa0032fafa00320033ffff0033ffffffff0505afaf0505fafafafa0032003205cd05cd05cd05cd
  | 0, 11 => 0xfa00fa00fa00fafafafafa0050005033333333323232320055005500550055ffff00ff003300ffff00ffffff00ffffffff005500550055fafafafa05050505
  | 0, 12 => 0x3333323233333232fafa0505fafa05055555555555555555ffff00000000ffffffff0033ffff0033ffcc0000aa880000ccc8ccc8ccc8ccc8ffff003300000000
  | 0, 13 => 0xaaaaeeeeaaaaeeeeff00cc00ff00cc000033333300333333ffccffcc00000000ffffffff0000ffff00cc00cc00cc00ccccccccccc8c8c8c80033ffcc0033ffcc
  | 0, 14 => 0xffccff0000000000ffff00000000ffcc0000ffccfaf0fff0faf0fff000050005000500050000ffffffffffff0033003333333333ffffffccffffffcc
  | 0, 15 => 0xffccffccaabbaabbaabbaabbfafafffafafafffa00003333ffffffffffff3333ffff3333ffccccccffcccccc0000ffaa0000ffaa0000ffff0000cccc
  | 1, 0 => 0xafaaafaaafaaafaa3333ff333333ff330000ffff0000aaaafffafffafffafffaff33ff33ff33ff33ffffffffff00ff00ff00ff0000000000f0f0fffaf0f0fffa
  | 1, 1 => 0xf0f0fff0f0f0fff0ffffffff00110011ffffff0000000000ffccffccccccffccffaacc88ffaacc88f0f0fcfcf0f0fcfcffff0000050500000000050500000505
  | 1, 2 => 0xffccffccaa88aa88fffa0000fffa0000ffff0000ffee0000fffffffffafafafa0f0f000f0f0f000f0000fffa0000fffaffffffff0000ffcc0000fafa0000fafa
  | 1, 3 => 0xccccffffccccffff0000cccc0000ccccaaaaffaaaaaaffaa000000ff000000ffffff0000ffff0055fffaff00fffaff000000333300003333ccccffccccccffcc
  | 1, 4 => 0xaaaaffffaaaaffff000000cc000000ccaaaaffeeaaaaffeef0fcf0fcf0fcf0fcffffffffffaaffaafffffafa00000000ffeeffee00000000ffff050500000000
  | 1, 5 => 0xfffffafafffffafafffefffe00000000ffaaffaaaaaaaaaaffffffff0000cccc0000ffff00000000ffff0000ffff5555fffe0000fffe0000f0f0f0f0fffcfffc
  | 1, 6 => 0xffffaaaa0000000000000000fefefefeffffffcc0000000000000000ffeeffeeffffaaaaaaaaaaaafefe0000fefe000000000000ffffccccfafafafa0000fafa
  | 1, 7 => 0xffffffccfefefefe00000000ffffccccffffcccccccccc00cccccc00ff000000ff0000000505050500000000ffffffff00333333ffffffff05000500
  | 1, 8 => 0xffcc000000000000f0f0fffcf0f0fffccc00cc00cc00cc00ffffffff0000ff00ffc80000ffc80000ffff0000ffff0505ffee0000ffee0000ffffffff0000ffaa
  | 1, 9 => 0xfafafa00fafafa00ffffffffcccccccccccccccc0000000001010101010101010000ff000000ff000000ffcc0000ccccffff0000ffffccccffff0101ffff0101
  | 1, 10 => 0x55555555fffafffa00000000ffffffff050500000000ffff3333fffff0f0f0f0fcfcfcfcffffffaa000000000033000000330000ffffffff00005555
  | 1, 11 => 0xff33ff3333333333ffaaaaaaffaaaaaa000000003333333300000000ffffaaaaffffffff0000fafaffffffff33333333ccccccccffffcccc00000000cccccccc
  | 1, 12 => 0xcdcdcccccdcdccccffccff00ffccff00ffccfac8ffccfac8ffccffcccccccccc0000ffff0033ffffffffffff0033ffffffffffff000033ffffffcccc0000cccc
  | 1, 13 => 0xfeccfeccfeccfeccfffffafafafafafa013301330133013300000000ffffeeeefac80000fac80000ffccffffffccffffffff0000ffff0033ffff0000fafa0000
  | 1, 14 => 0xffff005500000000ffff0000ffcc00003333003333330033aaaaaaffaaaaaaffff00ff33ff00ff33ffffffff0000003305000500050005000011ffff0011ffff
  | 1, 15 => 0x333333333333003300ff003300ffffcc0000cccc0000ffff0505ffff000000000000ffffff00ffffffff01010101ffee000000000000fffefffefffefffe
  | 2, 0 => 0xffff0000ffff111100000000fffffafa00005555ffffffff0000ccccffffccccffffffff00050005ffff0000eeee0000ffff0500ffff05000000ffff0000fafa
  | 2, 1 => 0xffff3333ffffff00ffaaff00ffff0011ffff00110037003700370037aaaaaaaabbbbbbbb0000ffee0000ffeeffaaffaacc88cc88ffffffffffff0000
  | 2, 2 => 0xffff0000ffaaffff0033ffff3333ffffffff00330000ffeeccccffeeccccfffffefefffffefeffffffff00000505cdcccdcccdcccdccffaaffaa0000ffaa
  | 2, 3 => 0xccccffffccccccccfac8c8c8fac8c8c8f0f0f0f0fffafffa0537053705370537aa00ff00aa00ff000000fefe0000fefecc00cccccc00ccccff00ff00ff33ff33
  | 2, 4 => 0xff00cc00ff00ccafafaaaaafafaaaaffccffff00000000ffffffaaffffffaaffeeffeeffeeffeeffc8c8c8ffc8c8c80000ffff0000ffcc000000000000cccc
  | 2, 5 => 0xffcc0000ffffffff003300ff0000000000550055fac8fac8000000000505000005050000fffffffffefefefeffaafaaaffaafaaaff00ffccff00ffcc
  | 2, 6 => 0xffff333300003333cdcdcdcdccccccccaaaabbbbaaaabbbb0000fafafafafafaffccffff0000ffffcccccccc0000ccccffffcccceeeeccccff33ff00ff33ff00
  | 2, 7 => 0xffccffccfac8fac85555005555550055ffaaeeaaffaaeeaa0000003300000033ffffffff00000055ffc8ffc800000000fe00fe00fe00fe00ffc8ffc8c8c8c8c8
  | 2, 8 => 0xffff000000330000ffeeaaaa00000000ff00fa00ff00fa00ffffffff00001111fac8fac8c8c8c8c8eeccffcceeccffcc0000ffff0000eeeefecc0000fecc0000
  | 2, 9 => 0xafafafafaaaaaaaa000000000505050500000000fffafffafffffffafffffffafffafafafffafafa000000000000ffffffff0005ffff0005ff333333ff333333
  | 2, 10 => 0xffeeffeeeeeeeeeeffffeeeeeeeeeeeeffffffffffffccccff00ff00ffffff00ffccfeccffccfeccffffffffeeeeeeeecc00ff00cc00ff0000000000ffffffaa
  | 2, 11 => 0xffffffffffeeffeeffffcccccccccccceeeeeeeeeeeeeeeeffffffffffffff00ffffeeeeffffeeee3333333333330000ffffaaaaffffaaaaffffffffcccc0000
  | 2, 12 => 0xfefeccccfefeccccffccaa88ffccaa88fefefefeccccccccffccffccffcc0000ffffffffffffffaa000000000033003300000000000000ffffffffffffccffcc
  | 2, 13 => 0x3333ffffeeee00000000ffffffffffffaaaaffffffff33330000cccccccccccc0000ff00ff000000ff00333300003333000000ff000000ff0000
  | 2, 14 => 0xfffffa00fffffa0000ff00aa00ff00aaffff3333ffff00000000555500005555ff00aa00ff00aa00ccffccccccffcccc3333333300000000aaffaaaaaaffaaaa
  | 2, 15 => 0x5500000055ffffffffffffffccffff00ccffff00cc0000000011111111ffffffccffffcccc33333300333333003300330033003300fffffffffffffafa
  | 3, 0 => 0xfafac8c8fafac8c8fafafafac8c8c8c8ffeeaaaaffeeaaaa3333000000000000ccddccddccddccddffffff00ffccff00ffffffffffcc00000000111100001111
  | 3, 1 => 0x11001100110011ffffcc00ffffcc00ccccccffccccccffffffffeeffffffeeffff3300ffff3300ffccff0000000000000033ff000033ffffeeeeeeffeeeeee
  | 3, 2 => 0xffffccccffff0000fffffffffffafffaffffffffffffeeeeffffff00cccccc00fffafffafafafafaffffff00ffff0000ffffffffffccff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x280802044028080200401808020440180802004
  | 5, 0, 0 => 0x100083e1e05a858040005875412160e06c00a0902840261a504838060209a858041904041412020401c30a1701808100750b054040105a82428020804d40a020804c24a1101808101050483c1c030428081a0c05811404010002c14a09010200e065
  | 5, 0, 1 => 0x4808101016281404080081d4041f0f02c14a03010200228501020200a15a8a804010002d4121c0103400a090280800135048a404081428842c020401d44e020f89816a09010341625512024040d00282446020804d412030102044a210b00810105
  | 5, 0, 2 => 0xb07072010828e06e020f82d404010581014a03010200e1250480c04081b28242c350802d412020682c68a09188081a0b5048081a3305a824380219041412161886c16a1601004600b5018bc041009a824040d0002d42c02040a056a2e1687c200b5
  | 5, 0, 3 => 0x4858381b02282484020f82d412410104026a0901808104050b8083e3e1fa82406020400142e0e0107c7ca1600800161a50480810280328f406020401d478370107c16a0301020202b51d8583e3a05a82406080386942c020600016a09018080e135
  | 5, 0, 4 => 0x48141c0209a80c044800841412290104026a1102808101050480810280c282438020681142e030102050a092380810075230083e0b1428f0041f2282d412020002c88a24048081a0450b00816040ea8246e1f1d02d412050102086a0200834000b5
  | 5, 0, 5 => 0x278083e1e05a808100d080ad49c020684016a091687c162850481404081128849a0204041442160102050a0901020204c501808101025a8580410098ad4124a0180810a170107c4c0b510808101005285804012482d412020682c08a030100420135
  | 5, 0, 6 => 0x481404081b280c040814049442030102020a0901040260650b8081a0005a82406020401142c010581034a090f8e8160a51c0083e0b29a824a4020804d42c022882c7ea090a8081a0b50b038045105a858040c05811412160594034a050102002285
  | 5, 0, 7 => 0x880c041009a8241c022a02d412020804c30a09028200e1a50107c4c0b09285c06020804d47a030102050a0901820501a504814040709a8240602040fd40a020401c24a09040403406504808160422282406021404d404010682c08a1101034000b5
  | 5, 0, 8 => 0xb008b01005a95c041f0802d4121c1c83420a050112002105018bc040803a958041f0802d442160104026a550107c4c0b50b008a21005a8248e02040a1412050102000a0901034600b50487c4c0b0d282410100d061412230102020a0901150163f5
  | 5, 0, 9 => 0x10858045e0828580401059754120d0002c34a1701034160450480864102e285838020080140a020404096a0902928040852d8083e1005a8580401058954040d0002c24a462d07c200b51205804010029642c0204041442020403420a050100420135
  | 5, 0, 10 => 0x483804080328081a0c0002d412050102008a3d01808201350b008020b1a285862020082d412410102020a0901840261a523008101005a980041f1f0fd4120501020c2a60070083e3e50b008020005a80c0410098494121c06840bea0901150200b5
  | 5, 0, 11 => 0x483804080c28580408038ad42c020404056a0916820200b5230083e1032a990041f058a140602040040ea0902820501a50498c3e3a05a8248e020804d4120e3100810a0902808103f5048a4040803a8240a021404d412030100026a050102050125
  | 5, 0, 12 => 0x480c040834a824041f059a1412520102020a160100416045048b43e1032a80c5e02040a1442160700810a0901034166750483416040d2858380200811412160102ca0a1601178205c50103416040928902c0200811412023304016a110280820135
  | 6, 0, 0 => 0x48580408059c5876160f840161a60b0e404010802d8d61c01020200a60498c041f1f0fd8e0550107c8a0b604808100d3482d8041f081bc14126071b06e020402d8120e3707c160a6000240602040a145c160f840161a6048dc041f059b582c6c0107cca3f6358583e0b0d1a981263070083e3e6
  | 6, 0, 1 => 0xb0083e0b141f182e1c010201a10604934041f058a1800090280810075049ecf4020f82d8120e0107c16796048083e10059e182c020f840167760b008200b099d9812020f8401675604808e8100582989c1601020200b60b05c04081b02d812160d840167361202454020804d82c020402c50726
  | 6, 0, 2 => 0x1d8581c020402d82c170101c16136420081a100584982c830107c167660b038040b09849800460107c200b5410590208058a184809070dc040860885804100584d84e160f840161a60480c040808171812024004016796070dc041f059fd8120204000160a6048580408081f981216011f4200b6
  | 6, 0, 3 => 0x30058041f058fd822160101c161360b22404100584d800090102020185048081a1005a2182c0204004c20b61d8580408058fd81216010410e136048081a10059cd8001701808101050e00c0408080498121f081bc340a6048083e0b430298120e0107c168560b020200b0d1d98122a0e00820136
  | 6, 0, 4 => 0x48386e1c0102184809010202090604858048f0819582c170401c161a6470581c020f82d91a1601020162860498c041f0802d8d616460083e0b60485916020404182c0245040161260b0083e0b141d98221604040161a600024041f1302d4041f058fc141260487006020804d82e5a0107c16286
  | 6, 0, 5 => 0x4a5804100584d84e020f82c500a604a541c020f82d8121c018203610604834200b0d17d9281601004d20b615008101005849812020f914166d604808200b498298d6020401c160a6048582a020402d83e0b140681412604808101005a4989a170107c200b6488083e10059d5812840686c200b6
  | 6, 0, 6 => 0x8808100d0802d8d6160102016286048a804100584d8129b0107c200b60b808100b14029812020f82c50536018bc041f058a18121c01820201a60ba6804080802d812020f89816996108581c020f82d82c1c178081010604a101a1005869812160107d30656048581c9701021812160702c261a6
  | 6, 0, 7 => 0x4838040d0584d854a001040161360b0081022058498121645040161a60487d3e0b0d2798383d018081010604a58101005869812020fa74500a60487c161a1f829870020f840160a60b8083e0b142718121c01020209064a0580401058a182e02040340e0b60483804480682d81c020403416126
  | 6, 0, 8 => 0xb8083e1005a99812701b808100b6071b06e020f9958121601004000b60485804220584d812020f8414a7560b05c04080002d812025202cd40a6518242c020804d8122a04040161a65105804081102d8044800840160a604858041f328fd8122a0101c1613650838041f05829812160106c16046
  | 6, 0, 9 => 0x885804080002d812aa0f840161a604aa41c020402d8d6020f840de0a60b21004010382d8120e04034161a60b0083e65141c982c0254040167f604858040b099a9812160107cca7161d98c041f0802d812020f82ca67560480820a709829804010802c260a60b008100c058a18123701020163f6
  | 6, 0, 10 => 0x2a838041f0582982c0e0107c16b4604808101005a41800210b008101050485806020401d966160b808102860498c1c830f82d8044859004200b60107c200b052c582c02042c0200b604abc1c020682d82cae07008100b6048595a020401d82c020400416046560083e1005aad848090280810286
  | 6, 0, 11 => 0x4aec101005a71812160100016ba65c858041f0802d9701601020200b65b8083e0b14029812080829c340a604004200b0d0298124a01020160a6070083e0b298498d6160107c209d60498d061f058fd82c020404016b66358091e100582996a0e0107c160a60b8083e1005a798121604088161a6
  | 6, 0, 12 => 0x1d858041f328fd980160107c200b6560083e100582982c020f84016bf651824040806841804080802c144b6048581c020429d82c025f0401613604808100705a4182c1f08194347665e85c041f5e02d82c020082c501361d8581c020f9958d6020fa60160a6000245a1f0802d504164087cca286
  | 6, 0, 13 => 0x483804c6059d5958170107c200b6048a804080002d82c0204040b812604808100d059a98121f6282c7e0a66205804080802d8d60e0107c160a656009761f0802d8124a61808100b61205804100984982c0204004163f604b0804080802d82c020f82c50b1660838041f058498120204034440b6
  | 6, 0, 14 => 0x35808101005b2d8121601040265c6048083e1005b29992020f8401676635858048a0802d8120e0f82c345360b80914100582982cbe04040161a604b2004080802d8000501020021050483c1c030f82d8d6020f82c7e0a60491c38020404182c080082c501a60b0398e020402d91a160107cca286
  | 6, 0, 15 => 0x1020020d058a182e020433c200b6670083ecd059e1812c10707c161a604858101b08171812630107c203e635858041f328a182e020f994500a6048081a1005b3182c1c0104026126420081a0c0802d840020f840161260b8dc041f058a197a020f91416b160b008100b1412d8d61f058a0340a6
  | 6, 1, 0 => 0x48083e0b14351804d30802c141260b05c94020402d942c1070083e0b61202404480684182c0224040161d60480810610582981c6c01020160a604808100b141118000901034000b569058380204041812630107c16d160485838480d841812020f82cda0a6120242c10098699a0160f840161a6
  | 6, 1, 1 => 0x485804081435d812160e040261a61705804080802d812200f840161a6048dc041f328fd82cd6010200e0b612024040d0804d81216011206c0b60b00810360584982e0e0107c167560b0f4040808171812701b8083e6560b008200b0e84d8121601020600b66a85804100584d812160e06c20136
  | 6, 1, 2 => 0x12024100d080698120e0fb14165366d058041f059c582c020fb6416d860b0707a020804d8120e0180810106048700448068419441601040161360e008100d080498480907008100a6070083e0b051fd81216010d81613607008100d0602d8761601020200b604808100d0817186e020f840167f6
  | 6, 1, 3 => 0x120242c020004d9441604040161a61385804080802d81216040d8161a6048dc38020404191c160107c200b6100083ecd05b75812a40802c340a60b07c200b0d371800030102020125000242c1f1d02d412bb0f840ca9c61500802100584d8121c01034201360b0080e0b098499b60204040160a6
  | 6, 1, 4 => 0x268083e10058498120f028081010670858041f0802d8120f5d8201628662058041f0819582c080382c341261703d761f0802d842160107c200b604af46e1f058698000901808201353185c1c020f82d9c0160107c200b6048383802040298121c040343610604b7c041f05829812166f00810076
  | 6, 1, 5 => 0x4838041f05b8d812160382c261a604808100d1b02d8121601020209d60b05c04083082d8121602838040860b0398e020f995812020402c080a604abc38020684182c020802c267260493c04100584d8c6170107c163f604859081b3082d9c40e0107c16536070dc04080082d8121c04034201a6
  | 6, 1, 6 => 0x70dd8e020402d812290107c162861205804080081d812160139c161365e85dcc020f82d812020684016136358083e1032b2d8000901820201a5048081098058298383d010201a10601020162805049812160e0080013604859ca020402d812e40107c16ca6560083e1005b2d812160e0e410106
  | 6, 1, 7 => 0x48081a070584d8041f6682c14dd604ba41c020f82d812e801020d20b6000f406020404141e460107c200b60b8083e4505a6581202058a0260a60b0083e1e05b758121601200200b60107c200b050ad81202040414e90601020021005a419041640840161360493c101005869804080681c16126
  | 6, 1, 8 => 0x3587c161a35029812160102016ed60b07004080081d8d8370107c163f6048083e104e9e59460902808101060b0083e0b141c98e06c1b8083e0b60b0081000058498aa1601040161360b0083e1005bb1812020402c7e0a60483804087582d81c6c0107cca0a604ba8041f059d58128401034c20b6
  | 6, 1, 9 => 0x2a85810100586985c16070083e0b604abc040d0382d92216070083e0b60b0083e0b140ad85c160107c20656048201a07058698129601020c20b60485804000584d8120e012c8100b604ba00408058a189a3d0107c200b60482016280d02982c020f84016b464685804100584d85c1f0802c340a6
  | 6, 1, 10 => 0x4838041f05bc181216010200ea765a858041f058a18000902808102850485804ef0402d822020802c260a604858040105811812023e840160a61d858041f058fd8121604000161a60b05c040805811812ee02808101063585804100584d87616070083e0b60b808200b09829876160107c20656
  | 6, 1, 11 => 0xb0380408059d9812020f82c50786048083e0b141d581216073cc3e0b6138581c020f82d8d61604040161a6790581c020f82d82e080802c340a60487c200b0d14d82c0224030200b613858041f08195876160f82c501a63585906020f82d812161c84016f160ba0c041f05829812026304016756
  | 6, 1, 12 => 0x48091e103282983802040341810635a30041f058298048a0802c14126048580408083d18041f058a014766048083e10539e5928090180810106000248e020404141216070083ea560b00818100584d8120f5d87cca28604808100d0002d8120e0107cde0a60b05c040b1404d812160e020205f6
  | 6, 1, 13 => 0x48083e98328298041f328a0141261b8083e0b140498221607008100b6598582e020804d81263418083e0b604bd8041f058a1822160102c501360785c04080382d82c1701020163f635858041f058a18041f0802ce49e6048083e0b7a829812c10f840161a60b8083e0b14029848090280820136
  | 6, 1, 14 => 0xb8083e10059d58120f1687c200b6120240a080806981284070081a0b604bf004100584d82c020404016fb60493c3e10328699f41601020200b635808100b14029982f9070083e0b60b3e01c020082d89af70107c200b60b02018100586981c37638083e6560b05c100b140698120e0102016536
  | 6, 1, 15 => 0x107c200b051fd9080200840160a60480c04480404196e1f0802c340a60b808100d058a18122a01034200b6048083e651f82982c4800840161a60b128040805849812370107c163f604bf4041f059c58128a0802c340a6049c06e020f82d82e020f840167860498c041f058a18120e0e00c04086
  | 6, 2, 0 => 0xb07c200b0d2c58122001020200b6010201a0c0382d812020f91416ff6048a81c020402d812030102020136048a8040b1404d82c010802c261a60485894020584d9340204030200b60487cca280d029812370f82c501a60b8083e1005bf98129607008100b6070083e0b3a849812160107c7c3f6
  | 6, 2, 1 => 0x4aa81c020f82d813020f840161a6048089010059118121601020920b6018083e10058ad8130101040161360102160100582982c020802c264b65b858041f058fd8000901034160450485894080d82d8aa160f840ca1a60b038d8830f82d84809010200e0a601120020d0802d812020404017006
  | 6, 2, 2 => 0x4abc0602040418760e1b8083e0b6048383e0b0d1d58120805868d40a6048083e982282d8121656808102868185804080802d8d6020f8413a0a604808fa104e82982c020f82c507f60b2100401058a18040106840161365b8583e0b140698c6170107c200b60485894080586982c6c4187c163f6
  | 6, 2, 3 => 0x600083e10058298541701040161360b0083e0b14415876370107c163f6048083e0b140198d6160f840ca1a60b87c20650d029958160f840161a6048700408038298120e010214e0a6070081001058298c60e0107c161260b020200b0d12d82c020f84017046048580602040a1812020802c88136
  | 6, 2, 4 => 0x48580a020401d812163d0081613604858041009b5d82c0200800200b60b008106105849812020402c509066200810100582982cc70107c163f60b038041f329d98c6020f82c7e126049c1761f5e02d8100106840161a60492804080682d8d6160707c161a60487004b20404182c020404017066
  | 6, 2, 5 => 0x4838041f05c298121684808101060487c200b0d3518121601184161360b038d8020584da1017010200e0b604ba4041f0802d8d60245040160a60b00802000584d85cbb0f840169c60b05c041f328fd8040806840164b6088a804100584d812080802c881a604c1c041f0802d8124d0e00810106
  | 6, 2, 6 => 0x120442c02040419b416720083e0b604858040805c3182c020f840cafb6358083e6514029812160404034d760485804080842d8041f2282d321260498c1c1f0586982c0e012f8100b60b9683e1005a7182c170f994501a6048e4040d0802d8120e0107cca53623058041f0802d82e0e1b808100b6
  | 6, 2, 7 => 0x120242c0e0104d88c020f840169c6680581c020f82d8130d070083e0b60b808101005a4185c160107c200b648858041f0802d82c1c010202076635858041f059a9812160107c4c0b6048581061058698120f0b03838086120582e020401d8d8020f82c7e0a610858040808171812630f82c343f6
  | 6, 2, 8 => 0x485908021b02d822160e00810106048581c6e0402d8d60e0107c16756048083e0b14061840020f82c501260107c200b0543d958020f84016786048581c0204171842090b008101061d858041f0802d82e030107c16286048383ec5059d58130e02808101060483d76100584d84809420081a106
  | 6, 2, 9 => 0x79058041f0802d96e0e1b8083e0b60b008100b0204982d100107c200b6048581c1c0104d82cd60102016286048801c020f82d812200107c20656010401613050498d6160707d8a0b64225804010802d8120204034c20b60b05c38020401d838031780810106071b004080682d8121f2282c34996
  | 6, 2, 10 => 0x120241c0204035812630707d8a0b604040161a0504981314018081010604858041f08295812160102c081360487cca1a35029906020f82c1412604c4c040d0802d812020f82c5079604b04380204041a241601020200b60485805110584d812b30b008100761202454020404184e160107c200b6
  | 6, 2, 11 => 0x108083e10058298122a0e008101068a858041f058fd812e80104016136048083e1005c5d812020f82c508560498c3ec5058fd812100584c340a60b038041f05b719c0020f840160a60885804080802d813160107c167160b0081007059d982c02058a02612604859081b0382da2a16070083e0b6
  | 6, 2, 12 => 0x4a10040d0802d8127a0107c169e60b808101005a719c0170107c200b60485804080821d812166f008102860b008100b1f8498aa020f91416996048581d180f82d812160402c081a6048081a100597d82cf801004200b6048141c0204041812020fa60160a6510581c020402d988020f840ca0a6
  | 6, 2, 13 => 0x48585a1f0802d8121601020166760b8083e10059e5812160102c263f60001404080804942e0e1b8083e65604a0c3e0b0d02982c08058a0341260b8083e108c82d86ec70107c163f6048383802040358e037638083e0b61d8581c830f82d82216010200e0b60480810104e82981c6c0107c16536
  | 6, 2, 14 => 0x4809001005829800090700c0408510858041f058a18041f0802cf0126000240a020804d412bd01808101060107c200b3a8498120204040171a660838d8020f82d81216058a0261a604808100d05811812020f82c7e0a604a10040d0382d812160123c1628604ba0101005869876164187c163f6
  | 6, 2, 15 => 0x48703e108d82981296010200e0b60107c162839029812020f82ce20a6278083ecd05b75812160402c343f6048581c026302d8124f07008100b6048a804080802d804080682c501262705804100584d908d601034200b6120580408008a18380204004200a610934041f0802d8121c0180810076
  | 6, 3, 0 => 0x1d8dc041f0802d8120204034163f60487c200b0d1d59220e0107c160a60b0700408008a181216071b83e65600190041f0802d412020002c260a6048a804080382d854a001020200b61e8083e0b140298000902820201a5048081a0b1404d82c170107c206f6049341c020f82d8122d0f840169c6
  | 6, 3, 1 => 0xb8083e1005c818120e1ba0c3e0b6048201a0b1406983e10058681476635808200b0982982c020404016b161d838041f058298c6020f84016126412043e0b14029812020fc7c169e60485804088f02d82c170802c261a60b00a3a10058ad8121601020171c60b07004be040418121f0802c34786
  | 6, 3, 2 => 0xf840ca1a050498120277820160a62a8083e0b14029812374187c163f604838041f05c85822160802c261a6358083e0b142ad82c0204004d20b61d8083e0b1f82996a1607008100b60b808900d0802d8d6160f840161a6518242c020401d8aa1607008100b604abc040d058a18121601034000b6
  | 6, 3, 3 => 0x48083e9805a79812020f840170a6518248e020404182c6c010401613635820200b0d02982c020f82c7e766468083e0b1402982c8401030200b60b8081a100584d8120e010201675635a0c041f05829854020802c26126048582a020584d82c6c010206c0b604808100753829804080081c160a6
  | 6, 3, 4 => 0x49c0041f0594d972160107c166d604bd81c020402d82e020f840ca9c60b0083e651f8498d61607008100b604838041f528298132301808101060b8380408058298120e0107c165360498c3e10058698220206840161360b07c16280d1d981216010214e2860485a44020402d812160e1b810106
  | 6, 3, 5 => 0x48a8200b098698120e1b8081613604c34041f0802d8d6170107c162860b0080210059cd812160707c17276120242c02040d981216010424c1360b07cca280d0498d6025d87c1628692838041f05829812020f82ca63f604c9006020404182e0806840161a6358083e0b1402981c370102016126
  | 6, 3, 6 => 0x885804000584d8d6020f840167860485a5202040418d6020f8401675601020200b4804982c0e01020180b604ca03e1005b2d8121601808201365e85c3e45058698126307008100b604b04041f058fd81e0204030200b61205804080384981e1701020162860b05c04000584d812165680820136
  | 6, 3, 7 => 0x4a90161a3502981216010200e5c6048386e080586982c0e1c0083e0b6510583802040418122a01040172b6018083e0b14049812160e00810366120240a0e010218121601020166d69505804010802d848090b0080e136048583e650d0fd842030107c200b60498c0408058fd8124f070083e656
  | 6, 3, 8 => 0x487c200b0d019a5c160107c200b65b838041f05829812160584c346a6670240602040418121601020212d60000c5e02040415701601040161360b0700408038498121601820201a60b03804480082d8120e01228160a604808200b09a41813160107c200b604880041f0802d82c02040da580b6
  | 6, 3, 9 => 0x4a1004100591181331028081010604809a6100582981216074c03e0b60b0bc041f058a182e1f0802c349e60b0380408059fd8380301020021060b0083e1032ac5812080802c349060b038041f05cbd812030107c163f642008020d0802d812160e0080e1360b03804010584d848090b0200e1a6
  | 6, 3, 10 => 0xb8083e109902d812169807c163f60b0081007058758122a01000161360485804081b02d8124f0e00810106120240408140298120501120101065a8581c020f99587816070083e0b60485838080d81d8120252040160a62a8581c020f9958040806830162860480c3e0b1406982c0e0107c16b16
  | 6, 3, 11 => 0x70dc041f059d9812bb0f82c509c60b0700408080ad8540204004200b63587c20650d02981cc70107c160a65607c200b0d02987a030107c162860481404080804d8120e0107cca756319801c020f82d812160e0200e1a61e058041f058fd82ca10e008101061202404080681d81302070083e0b6
  | 6, 3, 12 => 0x3805c6e020f82d8121c01020500a6358581c020f995848090b008100060b838041f3282982c0204040173460b0707a020401d940160104016136048201a0b0d1a982c0e01020164b65105804080382d8d60e0f82c340a6011217c0d0802d82d33070083e0b604abc040d1102d8c6600107c163f6
  | 6, 3, 13 => 0x48580408084d582c0204004440b6048580a02040a18121601318200b6048380408059118aa160e0081010604abc0a0204041988160107c162860b35804100584d8041f0802cf2126070dc041f328498121c010201a0760b8dc041f058fd81c02040041a0b604858040805895812f6070083e656
  | 6, 3, 14 => 0x48581c020435d82c020401c16726358083e0b1432d812160707c740b60498c1c020f995812160e008100060b8083e4505bfda1017010201628604934041f0802d8120e0107c16d460785c041f328a1800090180810075048386e1f059a981202041a4160a60487c200b0d06181216014d816136
  | 6, 3, 15 => 0x48580408059758d6160e008101060487c200b0d1e58120e1b87cca1a60b8700408080298d6020404016906170083e100582982c020f840de126048583e3a058fd812169c008100b6488083e1005829812160107cca6d69b858041f0802d8d6020f82cd40a60498c041f328fd82c026984016766
  | 6, 4, 0 => 0x4c382c0204041812470107c162861e8083e10059e582c100584c34126048083e1005c8581216074e4100b604839061f0582987616418083e0b64105902080382d812166f0082013604858dc1f058fd876020f840160a60b008021005b3181316720083e0b6120582e02040a18d8370107c16286
  | 6, 4, 1 => 0xb05c3802040a184e020f840160a617058041f058a182e020f914163f60b038041f329fd804480684016126880083e10058298120204040167863805c041f2282d8120204040167560485804080002d84816011200210604a0c3e0b1f8298121f0802c348560005804010002d4d60e0fb14160a6
  | 6, 4, 2 => 0x4acc2c02040a1812f8070081a0b60b008100108171812020f8414a0a601034200b0984981c370107c172f64685804080382d8127b0107c166d61205804010804d876160107c16286071b0041f059d58125a0f82c50cb60731c041f0594d812840d840160a6048583e103786982c1c0102018106
  | 6, 4, 3 => 0x485a7a02040418d616010200e0b6048dc041f05cf182e020401c160a69d858041f0802d81c020402c1412608808101005829812020f8413a0a60b07004480084181237010206c0b60b05c04083482d812160e0e4201360b12a74020402d9a4160107c16286048083e9f059d5812167200816136
  | 6, 4, 4 => 0x4838040b0982982c020402c50766278083e0b14049812164206c162864a05804010382d8121601020660b60b07004010804d8124806840161a604034200b0d049812169f808100b613858041f058a1812160100016f16120242c4a01021812370104016136048083e109f029812160103416046
  | 6, 4, 5 => 0xb0e0041f0802d812fd0107c16286048083f4205829812024782c500a631838d8020f82d81237418083e0b6048083e1005d058d6020f840167960b008000b098498120d0802c261a61205804080812d8120277d00100b667080041f6682d8121601020163460485862020402d8126301020200b6
  | 6, 4, 6 => 0x4ba01c020402d8124f0107c163f604838100b0d02982c02040300e0b6319b0041f058fda10170107cca2860b05c1c830f82d84ebd0107c8a0b604858941c0102182216010201628604858041f4e8a182c1701020860b62c858041f0802d8e0170107d780b65e87c8a0b0d0498123704040161a6
  | 6, 4, 7 => 0x485839450404181216010414e136048700602040a182c020084016136598582e020401d812af06840161a60493c3e0b1406982c1c01020204b604a10040d058a18120e01318160a60b284041f058fd82c174187c163f6120240a020401da88160107c200b60b00810011b02d8121601022860b6
  | 6, 4, 8 => 0xb00802070584d81216013bc16136a30386e020f82d8121c010202044604a580408058a1812020fa60167561e058041f0802d99c160107c3c0b60b0083e1005ac5812160002c261a60002452020404143802040041a1060b0081010059fd8d6160107c206f62a87c200b0d02982e020f840de0a6
  | 6, 4, 9 => 0x48083e10329e18aa160107c163f6048083e10329d58122a01020162860885804010802d876160707c161a6048081a000802d8c6600107c200b604858101053869800030102002105048081022058298d6160123c200b6000240a0e0102142c8401004c20b604af40a02040419460901020200a6
  | 6, 4, 10 => 0xb0200207058698130101020200b62a8583e0b1406982e8401034200b60b00810100592d82c1707008161363587c200b0d029876160f82c343f6048081a000584d8120e0107c1678604858040005cad8d6160107d300b6048dc041f059d5812020402cd40a60785c04100584d96a160107c163f6
  | 6, 4, 11 => 0xb00810070592d812844b06c200b604d20041f0582982216070081613604870040808061946090b00810286000580408080ad42d47070083e0b6048581c02041f98d616070083e0b6048dc041f05a65972163d0083e0b604aa8041f058a182e1c0180810106070083e0b051d9812020f82c7e756
  | 6, 4, 12 => 0x5e9543e450586986e020f82c7e12604858041b0002d812f60107c163f60b31c041f058a18e0370107c1612604858393904041812020429c500a601020020b1402982c1701228200b60b51c041f058fd8121601020fc3f635858041f058fd81c020f9941412608858041005ae982e020f82c7e0a6
  | 6, 4, 13 => 0x48700408081e5812020401c164460107c200b053ed812bd0107c4c0b60498c041f081958120e0f82cd40a6011201a0c0802d800160107c3c0b50b0083e65141d98541701020200b6358583e0b1406982e1f058a0340a6710581c020f82d80408008340e0b63583804080582981202778201a0b6
  | 6, 4, 14 => 0x48383e650d0298120204040b80a604d2404080802d9b60204040169060b00810010002d812703707c8a0b612024041009829812370f840ca1a60498c041f058fd82e0e010201a0b60103418100584d8222a01020200b648838041f059d5812167c0086c0b60498c1c020f82d812631b8083e0b6
  | 6, 4, 15 => 0xbca0041f0802d8481601020501261d8583ec5058fd838020404014126048dc3e0b0d0fd82c6c01020163f6048083e45059d5812701b87c161a6600083e10059e58122a07008161360b05c04081102d8d8020f82c500a60498c3e0b1406981216010200ed761d8581c1f6282d848090b00810046
  | 6, 5, 0 => 0x4d30040d0802d8d8020f840167560483c0602040418134b01808101060485838020401182cd601020c20b6120242c021404d9a0160107c162860b0083e10329fd82e020f82c514a6048700410098298480904040340a6070e0041f0582982c020f82c50fb6040341810058699420e1b8083e0b6
  | 6, 5, 1 => 0x4838041f0581982c0204040174d60b03804a8059fd82c1c010205012604be0040d0802d87663070083e0b6120242c02040fd9b61601020200b610858380204041812160700c040860b0083e0b1f9fd81216028082013604870101b080298124d01020205c6048580408141718120e0107d4a756
  | 6, 5, 2 => 0x485838021404d82c0200840174e604880041f058a199c020fcc8160a65a8386e020f82d876630107c163f60498c041f2282d848090b020501a60483d76080382d80a020f82c501262a8386e020f82da1017010401613604ba0380204041812020f994d40a60b838041f0594d8121c04040340a6
  | 6, 5, 3 => 0x485838080d8a182ec1070083e0b60005804010581141216010429e1360480810367582d99c0902808101060485804088882d82c0e01022580b60e0f404080802982c02041a416126048580a08080698e0b51b8083e0b60b838041f05a798120e01020169060481508020404181202040d8160a6
  | 6, 5, 4 => 0x358386e020f82d812160e020501a6518240602040418c66c0107c200b6049c06e1f6282d82c1701020205c604814041f058fd84809010201a2860485804690584da660e0107c160a6048383f510582982c020402c501d6120582e020804d82c020f84017506010200e0b05049812160e008103f6
  | 6, 5, 5 => 0x510580408058a1812bb0f84016fe60485aa6020402d812025904016136048143e0b14069848110b008201360485804084c02d812830107c160a60b0083e0b143718d60e0107cca0a6048080e0b09829aa409028081010604838c4020f82d9580e0107c160a6048dc3ec5058fd82c0e0107c16bf6
  | 6, 5, 6 => 0x48580408058fd812e8010200e0b6048200e0b0d02984e020f91416996048700408068a18000901020200650b12804080082d82c0e4187c16126048581069058699c40e1b8083e0b60b05c38020804d8120263040160a61005c041f0802d82c1c1e808102861bb1c041f058a1988020f82c500a6
  | 6, 5, 7 => 0x120e0107c1618604acc2c020804d822160e0082013604ac810100586982c830f82c7e126
  | 7, 0, 0 => 0x48083e109902c14e6b0b0083e0b14029c2d540107c200b3b3824041f058a014997670582e020f82c50e090b390041f08195c000004814040808283c2e020f840169c704870041f0802cf2e0004858100b14069a10090b008200b09b9ac2c020f84016287048581c020f82ca6e09010201a1005869c2e020f84016280538243e1005868149e7
  | 7, 0, 1 => 0x241ebb0f840cac09078583e1032869eac160b8083e1005b8002c170104016136048083e100597014f550b0083e1005849c12200107c200b6ebc201216418083e0b72a858041f0802d32e095e8083e4505869c12169187004080838242cc1070083e0b700024041f0802cf0c00048083e10059d5812161c808101005ba08120204034200b7
  | 7, 0, 2 => 0xac8582e1f0802c34e8204af4041f2282dd9c090b038041f32b800d6160107c200b6005602e020f84016c000b8083e1005829812701b8083e1005b8241c370107c160a704c902c1c0102020e1c0107c200b05049c0009010201a0b143000041f0802c1476604838041f0819414e0907af5761f0802de10090b020200b0d38242d570107c200b7
  | 7, 0, 3 => 0x5e8083e100582824e090b038041f05b45c00020f840ca0a0930002c17418083e0b604838041f058fc14e2404859080204041c00370107c200b0930242ce40107c16717120243e100586814e0938038041f05829c00097b0083e1005b0002216010401613604858041f0819596e090b008100705849c48160107c16280938246e020f840163f7
  | 7, 0, 4 => 0x1085838020f84016e090b03806020f82dc135b0107c200b053d5412160f840161a704934041f0802cb8e090b0083e0b14171c12160107c163f68b8242c020f82c515a70483c06020f84016e090b00902100584dc006b01020200b05333848090b00810107048802c020f84016e00070083e0b0504982c1f08114161a0938002c1704040161a6
  | 7, 0, 5 => 0x48083e1005829bae1691838d8020f82dc2c020fd74200b3b389012160f82c501a7048583e100586a4ee000b808100d0802dab8090b0083e1032b8242c1f05868d40a7aa8249e020f84016e090e07c200b0d029ea424048580408083a50120204040160a70b070041f058a024e000498c041f0802d848090b0083e0b1fb8002c020f82c50766
  | 7, 0, 6 => 0x670240a020f84016e00048383e0b0d0298383d0107c200b05383d1a160107c206570002454020802c26c090b0143e1005869c12bd0f840161a0539ac041f0802c149e7000243e103286814c098985804080802dd7a160107c1628093b3812160e00810107000246e1f0802c34c000b1b004080802d800160107cca28093250121601020d20b7
  | 7, 0, 7 => 0x242c020f9947ec000bb98041f0802d8120e730dc041f05b8242c1c0f82c501a70485838020403420e09070083e4505829d4609018083e1005b8582e020f840165c74a0242c020402c50e09ac8386e020f82dc2c0e0107eba0b0938017a170107c8a0b6af0582e020404016ec40b0083e1005829c12160e0083e0b1fb82662160107c200b7
  | 7, 0, 8 => 0x242c1f328a034c0901120101005829cd6020f840160a65bd7c12160107c200b7aa9542c020f84016e00048595a02040418e00f0b8083e1005b8242c020f82c50dd70b05c1c370107c16e00048386e020402d800160107c200b3fb0002c8401004200b60485804080802cbee095e858041f058fdc2c17070083e1032bd4812050107c200b7
  | 7, 0, 9 => 0x485908020401c16e090b168041f058a1c002404858040803b038d8020f840160a7048386e020f82ca6e00048083e1005819ab2b70b038041f05b82404080802c260a704c901ebb0f84016e160b838041f058fdc2c1c1e8083e0b143d8012020f840160a7000242c030102020c095e8583e0b14069ce0160b838041f05b824f4020f840160a7
  | 7, 0, 10 => 0xb211ac020404016e006713c041f6682d928160b808101005b8242c020f84017617049342c020f84016e000b8083e1005a7981216abb90041f05bd6c2c170107c200b7840242c1f0819434e0004808101005a4181202242c8101005baf4aa020f840160a704d642c1f05868d4e090107c200b05271c12160707eba0b0d380012020f82cd40a6
  | 7, 0, 11 => 0x83e102282ce4c000485838020401d8041f0802c14126c38242c020402c500a7000581c020400416d6304858041f0802dc1216070083e0bb13af42c0204004200b704abc04080802c14e160b8083e1005b75ec0090b0083e0b1438242c9a01020200b735870041f0802c14e090b1e8041f058a1c00090b020161a35300012030107c16286
  | 7, 0, 12 => 0x4858041f4f82c50e0f0b8083e102282dc12160b808100b143af4aa160107c16287001ac1c020f82c14c090b0083e0b14271cd6bd0107c200b053800d6020f840ca0a60485804080681c16e090b0097608058a1d7a160b87c200b0d380158020f840160a60b038d8020f82c50e000b05c3e1032869800090707d8a0b0530242c020402c50137
  | 7, 0, 13 => 0x4c902c0e0107c16e000b1b0041f0819582c1701120101005bb38041f0802c141270005c06020f84016c09578580408058a1c38030107c200b0938242c02b2820200b70b07c200b0d02824e090107e3e1005829c4809070dc041f05b8582e0e0107c8a0b7048581d640107c16e09018083e1005971c12020fd7420a70538242c020f840fc0b7
  | 7, 0, 14 => 0x48386e1c0107c16e090b00802100584dc121f0802c35680538002c6c0107c163f60485916020f84016f5e0b05c041f08195c2c1701020200b09b8242c02b3820200b704859d40e0107c16e090b008101005a65c00090107c200b0c30241ebb0f84016287048581d660107c16ebd0b1b0041f0802dc121601120021005b8242d230107c163f7
  | 7, 0, 15 => 0x67058041f058a024e00048083e10059e580009070dc041f32b0386ec70107c200b7048581c020f82e78e090b0392e020f82dc221601020200b09b8242c020f84016b17048083e980802c14e020f840162805049c12160107c209d0538242c0e010206c0b700059ac020404016c160b8083e1005a71c2c0e01020200b093858041f058a2d2127
  | 7, 1, 0 => 0x358243e100586814e1c1e80c041f0802dc12700107c200b0538242c1f058a0356870005804100584c24c090793c041f0802dc12160104016135d383c2e020f841780b7578582e020404016e095b858041f058a1d9c090f840161a0538242c0e0107c1769704870061f0802c34e090b0083e9f05a65c12bd070dc041f05b8242c0e0104016137
  | 7, 1, 1 => 0x5906020f82c24d52048581c020f82dcd6090b038041f05b8243e10058a0340a704858048a0802c14e090b20c041f058fdc00090b37804080835642c1f0802c34127670242c020f82c7ee090b450041f0802dc121607020200b0d38242c1f058a2d21a7048589e0e0107c16e090b00810100592dc00090107c200b42b024041f0802c7e0a7
  | 7, 1, 2 => 0x483804080684016e160b8083e1005bfdd9c09278083e0b14389012050107c1628704858041f328a014e09078083e0b14029c12161b8083e0b143824540204040161370005810100586824c095e8583e0b0d1a9cd602b507c200b053b3812160f82c501a70480810100582996e090b3cc041f0802dc00090b07cca1a3530241e1607008100b7
  | 7, 1, 3 => 0xb21004080084016e00010201a10058498121f0829c161a05380048160102002106b60242c020f82c50e090b05c041f328a1c00210b0083e1005b2cc2c170107c16287000242c100584c34c16919b0041f0802dc12160107c16281fb8002e020f842d60b60485804086784016e090b009761f328a1c12700b0083e0b1438242c1f0802c354a7
  | 7, 1, 4 => 0xb038041f0802cecf6d048581c020f82dc1359070083e0b0538007a020f840160a604b986e020f84016e090b038041f059d5c000901034200b09b02650020f840160a7049c17a020f91416e090b038041f5382dd9c1601020021005b80012164187c161a6000083e10059c814c0004859c8020402daaa090b008101005b800120224034200b6
  | 7, 1, 5 => 0x241c020402c14c160107c200b2e049c12bd01020200b0538002c1c01020021066713c2e020f84016e090b0083e1032a65cd60f0b0083e1005b83c2e020f840160a700024f4370107c16d5bb7058041f0802dc00bd0107c8a0b093000123701020200b6671ac041f0802c14e0004858041f058fd81323070dc041f05b9ac2c1f0802c340a7
  | 7, 1, 6 => 0x242c020f82ce2c09070083e100594dc000904034200b0d30581c370107c1612704859ec0e0107c16e16011217c080802dc12af0b008102205b8001c6c1b8083e0b600209021f0802c14c16070083e1032849c2c170107c200b1fb8248e1c0107c200b704b91fa020f84016e700b05c041f0802dc2c17070083e0b0538242c0e0107c16997
  | 7, 1, 7 => 0x41024041f058a014e090b07c217005869c12160107c200bb7b800aa020f840160a6b0025ec0e0107c16e000b0f4041f058a18d6020f84016280538581c020f82c7e127001ac041f0802d56c700b038041f05849c135e0107c200b0538582e1f0802c501a7000255e020684016c000b0083e0b141c980009278083e0b143024041f058a0340a7
  | 7, 1, 8 => 0x498c2c020f82c7ee001d8581c020f82d812160fdc8200b0d380012160102020a7604858041f0802ec4e090107c1628b8829c00820b2043e0b14356c2c020f8401612704b041c020f84016e00468083e1005829812630b038041f05b80012bd0f914161a604838041f058293ce0f0b05c041f058a1c2c020fd74200b39380012160100016136
  | 7, 1, 9 => 0xb0083e1005849bae09ba858041f058a1d04164087eba1005b800d6020f840160a6000ec2c020f82c7ecce048386e020f82dc135e0b0083e0b1438242c0e1b87c161a704858041f6c84016e090107c20bc05829c12160107c1628ba38242c02b987c162870b00aca080084016e000b07c200b0d1d9812160707c20650d3a502c020404016127
  | 7, 1, 10 => 0x4af42ce60107c16e000b00810010382d800160f840ca1a093000d6025d87c200b635858041f0802c34e000485804ef0402d812160707c161a1fbc20121607008100b70013c2e020f84016c940485804100584dc12020f840ca0a65b800aa160107c162860483c2c0e0107ccae09380581c1f05869c12163d0083e0b36b8587a020f840165c7
  | 7, 1, 11 => 0x120241c020f82c14e8235858041f0802dc12160107c8a0b4cb8242c020402c5012704ddc2c020404016e275e858041f0802dc006b0b8083e1005b5642c17070083e0b7002342c020f82c50c090107c200b8d829e10090107c16280538242c1f0802c3576700024f4020f91416cbd0b07c200b0d049c12160107c16286bb83eb2170107c200b7
  | 7, 1, 12 => 0xaa8242c020f840cae0035858041f058a1800170107c16280530242c020404016f17002f4aa020f91416c090f840161a35029d28090b020200b0d3a342c020fd74200b70b038041f2282c24e000b05c1c020402d8120e1b8083e0b143af42c1701020200b704d6c2c1f0802c34e090700c041f0802dc48090785804080838001e1701020200b6
  | 7, 1, 13 => 0x4858041f0802e78e090b00890100584dc2c020404016130938249e020f84016dd70483c2c1c0102020e6b0b0083f5d0802dc120e0e0083e0b05385c041fae840160a70485804081b04016e095e859c8020f82dc12370e0083e1005b8242c1f0802c34dd7aa8242c0e0107c16e0004859c8020f99582c0224020200b09380006020f84016126
  | 7, 1, 14 => 0x4809021f058a014e090b0141c020f82dc12bd070083e0b0538242c020802c260a7bc0242c020404016e0004838041f3282982c020f840169c0938257a020f840ca0a704858b41f0802c34e6b0b0083e109902dce0b50b038041f05b8241e050107c200b704859f00e0102016e095e8dc041f0802dd2809010201a1005b80012370107c20656
  | 7, 1, 15 => 0xad9542c020f84016e090b120101005869c000204034181005b00012165202c346a600024061f0802c34c090b008dc080802dc2c170107c20bc05b8242c020f82c50ab7048083e102282d96e17070dc041f0802dc00091b8083e0b1fb0242c0e1b87d8a0b70485804bb0802c26ea3120242c0204041c0009380dc041f05b0242c0e0f914161a7
  | 7, 2, 0 => 0x88242c020802c26ece04808101005829e10160b8083e0b1438242c080802c261a70485838020f8414eeaf5105804080802dc121604040161a053af56e160107c200b70485906020f82c14e0942008101005829d5e1601020200b0939ac2c020f8418a0b7048581c1f6282c7ee0012024040808029812700b0383ec505b8242c170104016137
  | 7, 2, 1 => 0x9012160102050c090785804080382dc00090e008101005328c12050107c200b7048583e9f0802c34e0901120100d0802dd7a550b07c200b0d380012bb0f840169c6048583e100586938ea304858380204041c125a0107c1628053c91a4160107c200b704abc2c020802c26e090b52c04080802dec009278083e1005b8007a030107c200b6
  | 7, 2, 2 => 0x7af42e020f84016e090b0083e10059d5c01080b808101005b0001e170107c2065604858041f328a024e090b460041f0802dc12020f840177905380012160280810106049c02c6e0f84016e0957858101005869c1263070083e0b1fbc201216070083e65704858041f058a0ece090b2100408058a1c120204034200b09bd80121607008100b7
  | 7, 2, 3 => 0x240a020f82c50c0991838041f05829c12160107c200bbd38242c0204034162870485804080004016e090107c200b55a79c12e60107c200b0538255e0204034200b75e8582e0e0107c16e090107d3e0b14029c13231b8083e1005b80012160e00810286000582e0e0107ccac00358083e1005b2d97a160b8083e1032b8242c020f84016787
  | 7, 2, 4 => 0x840242c1c0102020e090b008101b0382dc000e360083e0b0533389e020f8401612704df42c1f0802c34e090b0083e1005df1d1a160107c200b4e383c041f0802c141270b05d08020404016e00120582e02040418121601020000b09b800d8370107c200b604dec2c020f84016e090b0083e1005bf9c00093d0083e0b0530242c020f84016997
  | 7, 2, 5 => 0xb07c200b1406824f245b858041f0802dc12e40107c200b053800120259020200b604858380204040b8e097705804080802dc1216010200e0b0d38242c020f841e80b7000248e020f84016d6004bd8041f0802dc12ea070083e0b053858041f0802c7e1270002404080382c14cce0b05c04080802dce0160107c200b0938581c020f82c14127
  | 7, 2, 6 => 0x670246e020f84016e090b07c20650d029c12163d0083f5d05b8241e1f0802c340a7048586e1f0802c34e000b87c204505869812170107c200b4f383c2c020f82c50127000ec2c020f84016c00049683e1005b2d904090b008100705b8242c023707c2065704809761f0802d3ce000b05c3802040418002e0b0083e1005b024c6160107c200b7
  | 7, 2, 7 => 0x4859c8020f82c50e0004859061f058fd812844b008101005b8581c6c0107eba0b7670241c020f82c14e090b07c200b0d0fdc124f070083e1005bdf81216070083e0b70483838030107c16e09380583e1005869c12160707c161a0538245416010401613767024041f0819414e0004acc2c020404199c092787c200b0d389012050f840161a7
  | 7, 2, 8 => 0x9203c2e020f84016e0004d78041f2282d81216070dc040805b8242c020f840177f70b05e460e0107c16f60048581c020f995c00090107c206f0534201216010200e0b70005804080802cecc6b04838041f05829c004f0107c200b09300012164206c200b60b05dcc020f84016e0907858041f058fdc00270b0083e1005b2b012020f840160a7
  | 7, 2, 9 => 0xae024041f0802c14e090b0083e0b1432dc001607008100b093000221601020200b65e85804080802c24f5504858041f0802dc00097e8083e1005b000120247840160a6048581c020402c7ee270b0083e1005a65c12700b038040805b8241c020f82c500a704858b41f0802d38f590b038041f05849c000907aec3e0b1430241e160f82c501a7
  | 7, 2, 10 => 0x381542c020f84016e090b008101005a41c12bd0b008200b09b8001c37638083e0b604858041f0802e4ee090b2b4041f058a1c1216070083e0ba538242c020f82cd40a700024041f4c02c14c000107c162805049a10bd0b8083e1005b826981601020200b7004202e020f840cac000b05c04080382d8120f5d87eba1005b8242c020f84017807
  | 7, 2, 11 => 0x4838041f5382c14e7046858041f0802dc12bd0107c200b0538083f5d0802c1412704c8d820e0107c16e00048700602040418120e0107c200b3ab8242c030107c16287000249e1f0802c34c00048dc041f0802d81e8d0107c200b0539c16a160107c200b70002508020684016c090b3e004080802dc2c170107c200b4f380012160700816136
  | 7, 2, 12 => 0x670582e020f840cae6b078083e1005829d58160107c200b053800129601020200b604af42c080802c34e6b0b038041f0802dc2e0e0107c200b053d7012160107c1628700024041f058fc14c090b0383ec505829c121601204100705b8242c020404016dd704838041f05828eae09ac8581c1f05869c137b0b390041f05b83c2c0204004200b7
  | 7, 2, 13 => 0x4e089e020f84016f81048581c020f82dc1216848083e1005b8242c1f0802c357470485804100584c24e0f46858041f058a1c000915008101005b0242c3901040161370b0083e105e02c24e000487c16280d0298d616070083e0b0538386e020f8401612704bd81c020f84016e0926870041f0802dc00090b038100b0d300012020fa7c169e6
  | 7, 2, 14 => 0xb00242c020404016e090b1e804080802dc2c17070083e0b143c20121f0802c340a75e858041f0802cf8e0931838041f0802dc12160107f061005b80012aa0107c200b6048583e1005869aee000483804080682da10160107c1628093826bc4f0107c200b704858041f0842c16e095e808100d0802dc1e170107c200b1438243f5d0802c340a7
  | 7, 2, 15 => 0xacadc2c020f82c50e090b07c20bc05869c00090102020a7053000040800840160a604858041fae82c7ee09070dc3e1005869c2c0e36008101005b85838020f8401676704858041f0802cdae09318083e10058fdc120f0b038381f05b824041f0802d969e70485a60020f84016e00518242c0204041842160107c200b2e38257a16071b83e0b7
  | 7, 3, 0 => 0x358083e100586814e000b038041f059d9812160107c200b3cb8242c020f82c51847048581c370107ccaebd0b0083e10059d9c120f070dc041f05b8002c020f840ca766048581c020f82cb8f0804858041f058fdc42090b0083e1005b800d6160f840161a60005c3e100586814cbd2a85804080802dc130e028083e1005b8242c0204040169c7
  | 7, 3, 1 => 0x5e8581c020f82c24e24048581c0204041d046b0107c200b0538002c0e0107cca126000582e020f82c7ec16070083e10059fdc121601514101005baf42c020f840ca1276702440020f84016e0004b91fa020f82d81216070083e651fb82646020f840160a7049c02c0e0107ccae1c018bc041f0802de10090b07c16280d3af42c170107c200b7
  | 7, 3, 2 => 0x48083e1005829b0e1642008101005849c00160107c200b7db02628030107c200b704d6c2c0e0107c16e001205804080804982c020f82c50126eb800d6020f82c500a64a025d0020404016e000b05c3e0b14069812c10e0083e1005b800d8020f840160a6000241c020f82ca6c000b0097c080802d813240107c200b0538002c020400416286
  | 7, 3, 3 => 0x485908020802c26e8d0b0083e105e02dc1216070083e0b6eb80048090b008201360485804080802ce6e0068058041f0802d812160707004080839ac041fae840160a76705804080802c24e090b0083e1032b75c000960838041f05b0002e020f840174a60b05c3f5d0802c34f5e0b8083e1005829d28090b038040805b8241ebb0f840169c7
  | 7, 3, 4 => 0x485908080d84016e090107c209d05829c00160e00810100930242c080802c35687670242c020802c26e000b1b0041f058a1812bd0b0383e0b0d38242cde0107c16287049683e100586814e6b0107c213205829c00090b0383e650d30240a0e0107c200b7000242c0204040b8c0992058041f058a1c12bd0b07c20650d38242c020404016887
  | 7, 3, 5 => 0x2440020f84016c3b048581c020f82dc1216014e4101005bd782c170107c162870009012160404034d2a0485804080802dc00050107c200b093024041f058a014ab7048580408c304016e090b020200b0d17dc121607168041f05b8242c0224034200b7bf0242c020f84016e090b6141c020f82deb0090b07c200b0d3858041f6c84016767
  | 7, 3, 6 => 0x49542c020f82c50f52048083e1005829c121c0107c20a7053d559c160107d9a0b7048581c022402016e090b1e8041f08195c00090700c041f05b0ec12160107c163f7670242c080802c34e095e80c041f0802dc12160107c1628b438242c0206840161378405c041f0802c50e6b0107c20c505829c00090b070041009b0242c8404040161a7
  | 7, 3, 7 => 0x48581c020402c26f240b05c041f0802dc002404808100d083024e01601020200b70b038d8020f840cae090b038040805829c121f0802c340a4e3800121f05868d40a60005804080802c3acce0493c04080802dc121601020020705b8241e0204040160a7000242c1c0406c20d81048386e020f82dc2c17918083e1005bd8012160107c20657
  | 7, 3, 8 => 0x48581c020f82d38e090b00811870802dc121604034200b0d38002c020f84016dc65e9542c020f840cae1691838041f05849c120e1b8083f5d05bd8012160107c163f704858041f0819538ebd0b0083e1005ac5c2c0e360dc041f05b8243e9f0802c340a7000242c1c0404034c0942008100d0802dc121601020200b1fb859cc020f84016127
  | 7, 3, 9 => 0x485c041f058a014e001bb1c041f0802d800c40107c200b0530242c0e0107d3e0b7840241c370107c16e005105804080802d82c0e360083e0b1fb8242d883d0083e0b70b0083e10059d9b0e000485804081b02d97a550b038041f05b9c02c0e360083e0b76702404080684016e09012ec3e0b14029c1216278083e0b14380012050f840161a6
  | 7, 3, 10 => 0x242c020382c26c160107c200b4f049c12020f840160a3c38002e0e1b8083e0b6048083e1005828eae09578581c020402dc12bd0b07c8a0b0d382646c10107c200b70002438020403420c000b0081007058498120f0b008100b1438b81e160107c200b7000257a370107c16c09ab058041f0802dcd6090b0083e0b1438002c1c1e80810106
  | 7, 3, 11 => 0x518248e020f84016e0e0107c200b05049c12020f82c51790538002c020404016726000249e020404016c0901020200b0d029c12020f840160a4cb824e00f5d87c200b70000012030102020ace0b0083e10059d9c1216918383e0b0d382404080d840160a70b0083e100584962e094d008100d0802dc0009732ec3e1005b0242ce60f840161a7
  | 7, 3, 12 => 0x48583e103286ad0e090b07c200b0d279c2c0e360083e4505b858041f0802c50767b68242c020f82c50e09ac8083e0b14029c2c0204040161225b83c2c1701020200b704c8c06020f84016e8204808101005829c0009268083e1005b5482c170107c200b704858041f5382c50e000485810070586982d2350838041f05bb382c020f840ca127
  | 7, 3, 13 => 0x48383e100586814e090b008101005b31c2c0e0107c1628093826bc1601020200b70480ace080684016e0004808100d0382d812160102016280d3b242c020f840161270b05c041f058a014e090b0083e0b14265c0009010201628053001041640820200b604858041f058a2f4f6e5e858041f0802dc1324018083e1005b8242c020406c16287
  | 7, 3, 14 => 0x4af4041f2282d32e0907838041f05829d9c09278083e1032b8011a1601020200b60005c1c020f91416c000b0083e10059d98120f0107c20650538242c020fdc8200b70483c6e020f84016e82048580408058a1c12160107c200bc4b8002e5a0107c200b64a0242c1c0102020ece048583e1032869c00550b008101005b0270a0e1b8083e0b7
  | 7, 3, 15 => 0xb00241c370107c16e09071e86e020f82dc120e1b808101005b8242c370107c163f7120242c022402020e09c5858041f058a1c2ce6c50083e1005b824e016070083e0b7049c02c370107c16e090b0083e10328fdc001f0802c340a093338124f070083e0b7120240a0e0107c16e000485804080002d812700b0083e1032b8242c0e0107cca0a7
  | 7, 4, 0 => 0x483c2c020f99450e004a05804010802d800160107c163f0930271816070083e0b7120242c020404026e090b0383e0b14069c006b0b008101005b33812030107c200b704858041f0802e5ae160b8083e1005a65c001701020200b05300012020f840165360000c5e020f84016c0938058041f058fdc12160187c200b0d3d5610170107c200b7
  | 7, 4, 1 => 0x4858041f0802dbaeee0b05c04080802deb2160b8083e0b1438242cbb0f840169c704cc40a020f84016e0004b04041f0802d800160f82c501a0930242c1c011201010700025c8020f82c14c090107c200b35029c12020f82c500a65b80012020f8413a0a6aa824041f0802c14e090b07c16280d0fde10090b008100b1438002e020f840169c6
  | 7, 4, 2 => 0x48083e103286814e160700810010802dc121f08114161a0538002c0204030200b6000582e020402c50c160fd74200b0d049d28090b008100705b89012af0b008101070485838020404026ece04c08041f0802dcd6160107c200b4f38242c1c01020200a70b8083e10058293ce0901020200b05241c124f0e0083e1005b89012020f82c500a7
  | 7, 4, 3 => 0x1d8242c020f84016e090b038041f05e3dea409810083e1005bd5412160107c1628704e38041f0802c14e00048583e0b0d0fd8000927838041f05b05838020f840162b70009012050102020cbd0b0083e10059c9c12bd278083e1005b8241ebb0f841780b704858041fc684016e2e04858041f0802dc00160107c2065393000124f0107c20656
  | 7, 4, 4 => 0xacadc2c1f0802c34e160107db21005849c12160107c8a0b1fb9ac2c020f84016cb704abc2c1c0102020e005b8083e1005829812700b0083e4505b8002c0224004200b604870041f058a014e0f0b05c041f08195c000901228200b05320812020f840ca0a735838041f0802c14e3b0b038041f058fdc00b30b05c04080832f42c3d0107c200b7
  | 7, 4, 5 => 0x48581c020f82ee8e09af058041f08195c4e090b0083e1005bd5412bd0107c8a0b704858041f084d416e090b0083e6514069c1216028083e0b1438257a020f82c500a70005804010802c26c825e859021f0802dc00090107cca2805300104164087c20656000246e020f82c50c090b390041fae82dc121601204100b1438257a1607008100b7
  | 7, 4, 6 => 0x92058041f0802c24e0f0b0083e1005bedc2c6c0107c200b1fbad57a160107c200b700338041f6682c14c09070083f5d05829d04090b0083e651439c02c6c0107c200b7048583e10b582c34e16071b0041f05829c12160107c200b4e3800aa160107c2065600058041f0802d62c16918083e1005849d9c090107c200b6a3802bc170107c8a0b6
  | 7, 4, 7 => 0x88242c020404016e6b0b070041f0802dc2e1c0107c200b0538242c025d8200e0b7840241c020f82c14e8d5e858041f0802dc121642008106105b8016e160107c162860005810010802c34c000485894020402d81216010200e0b09b8011a160107c20656048581c020f82daee0004c08041f0802d81216010200e0b053d542c170107c200b7
  | 7, 4, 8 => 0x5e85c041f0802c14e0035858041f08195812020f842a20b053824041f0802c147970485804100584de2e000b8083e10328298137d0b07c161a3538002e370107c200b6048083e108c82c14e090107c162805049c001601020200b25b000d61f0802c340a6048582e020401c16e09070dc041f08195c48160b8083e0b143800120e0107c16756
  | 7, 4, 9 => 0x386e020f82c24d0804858041f328a1c00097b038041f05b0255e16010200e0b70485a60020f82c50e0938058041f5e02dc120e1b8083e0b1fb800040800834200b604c382c020f84016e00048583ec5058fd8006b0b038041f05b0242d230f840161a70005c1c020f82c14c09380386e020f82dcd6bd0b0083e1005b8582e1f08114161a7
  | 7, 4, 10 => 0x4acc2c020f82c50ebd0b05c041f058a1c000931838041f05b0242c020f840de0a7000582e020f99450d240b0f4041f0802dc12160107c200b7fb8001e170107c1628600024041f0802da8c2e0b0083e1005a71c2d231e8083e1005b85a46a10107c200b70b05c38020f82c50e0004808101005911813240b07c200b0d38242c020fd7420a77
  | 7, 4, 11 => 0xb05c1c020fd7416e09011b83e1005829c0009070dc3e0b0d30242c1f0802ed21a7000581c6c0102016c090b0091e1005829c00090b0083e0b36b03c2c0204040161270785c041fae84016e000498c041f058fdabc4f0b8083e1005bd482c020f840161270483c2cbb0f82c50e0004858f4020402d800090b00810106bb5642c0e360083e0b7
  | 7, 4, 12 => 0x48589e1f0802c34e09078083e1005829c2c020f82c50123b38242c8401034200b704838b4020f82c14e090b39004080802dc120e1b8083e4505b8581c37638083e0b70485804810f99450e095e8581c020f995c12160107d300b053858041f058a0141270483c2c020802c26e000b009a61005849b20090b0083e1005bd6d6e160107c200b7
  | 7, 4, 13 => 0x9012160700810c093d0dc041f0802dea4090b07c200b0d389012bd0b00810107000581c020f82cfec090785906020f82dc12160107c200b1fb8242c020802c272b7358242c1f0802c34e940b00810010802dc12700b0083e1005bd601216070083e0b7922342c020f84016e09c8858041f058a1c00090107c8a0b4cb0242c1c0180810107
  | 7, 4, 14 => 0x670242c0e0102016e09c6058041f0802dc1c6c1b8083e1005b8242d880107c200b7b00241c020f82c14f520493c041f0802dc1216c9008101005b8241c0204040160a7048083e0b145a414e090b0083e0b1f829c121642038040805b800120f5d820200b604858046e0f82c50e0907858101005869ebe090b038041f05bd8012370107c200b7
  | 7, 4, 15 => 0x4af42c1c0102020e00048a4041f0802d8121601020020b143858041f0802d321270000810100582824cce048083e0b14029c00090b290200b0d3058041f0802c50727048a82c020404016e090b0083e10059c5cd616015a83e1005b82438030107c162870485804480d84016e090b07c16280d029c121601020200b65bb382c020fb3416dd7
  | 7, 5, 0 => 0x48583e105382c34e00048386e1f6282d812160104016130d38001205070083e0b60002404100584c14c095e814041f0802dd46090107c200b0539ac12020f82c500a7048581c020403416e090b008101005d39c121601000200b09b8257a023707c8a0b704858041b0802c26e09070083e9f05829c00090b03838020430241e0204034200b7
  | 7, 5, 1 => 0xb00810010802c26e820485804100584dc041f0802c149e093800124f0107c200b667024041f0802cf0f5c0485804080802dc120f5e8083e4505bdb412160f840161a704d643e100586814e3b0b038041f0802dc00170107c20bc05b2082c810f84016287000242c020402c08d590b0083e0b14049c2c0224020021005b82726160107c200b7
  | 7, 5, 2 => 0x48581c020f9f816ece35858041f0802dc1e8d0b008101005bb382e020f840160a7004202e020f82c50c090b009de080802dc000974008101005b03c2c020f840167670b87006020f84016e160b87c200b0d029c12160f840161a4cb80012080802c340a61d858041f0802c7ee0004a0c041f05829812160107c200bc7b8002c020402c50126
  | 7, 5, 3 => 0x4858041f3f02c7ee000b0083ecd05b75b2a090b008101005b8257a163d0083e0b746858041f0802c50e09ac858041f058fdd9c097b0083e1005b82438020f84016187000242c02058a026ca304858041f058a1c00090b1e8041f32b0002c020f840162b6048581c830f82c7ef9404858041f0802dc121607398041f05b8242c020f82c514a7
  | 7, 5, 4 => 0x5785804080084016e160b83804080802dc2c170107c1628b4b82704160107c200b75e8581c6c0107c16e00048580408058fd813590b07c16280d38002c0e360083e65604808100d0d84016e090107d4e0b14029e10170107eba1005b83c2c020f840ca127
  | 8, 0, 0 => 0x42012160107c162870485838030107c200b800000d6160107c200b600024041f08314160a7000002e020f840160a6000241c370107c200b7410242c020fd74200b8000242c020f82c51717000242c020404016127000011a160107c200b60042012020f840160a704858041fae840161a8000242c020f84016d770020812160107c1628700000aa160107c200b600024041fae840160a7
  | 8, 0, 1 => 0x4202c170107c200b7048582e020f84016288000242c0e0e0083e0b7000582e020fd74200b704af42c1c0107c200b80485804bb0f840162880483c2c020f840169c804858041f0802c500a8000002c170107c16286000242c1f0802c346a70002404810f840160a704c92b2160107c200b8840242c020fd74200b8000901216070083e0b7120257a160107c200b8670242c020f840160a8
  | 8, 0, 2 => 0x24041f4f840160a70000012160e0081010604af42c020f84016128000242c020f840ca12700338121601020200b7000242c020f84016767000242c8401020200b70485804810fd74200b80000048090b0081010667026b2160107c200b80056012160107c200b7000242c024087c16287000257a16070083e0b700024b4020f840160a7000001216070083e656000257a160107c20657
  | 8, 0, 3 => 0x242ce40107c200b7a909012160107c200b8000001216010200e0b6000002c0e360083e0b66709012160107c200b80003c2c020f840161270000012163d0083e0b6049c01e160107c200b8000242d23070083e0b7000242ce60107c200b70483c2c0e0107c200b804c902c1c0107c200b8000257a160107c8a0b70485a461c0107c200b80000012050107c200b6000242c0204034200b7
  | 8, 0, 4 => 0x121f0802c340a6000002c020f82c501260057012160107c200b7000242c0e0107c16287000242c030107c200b7000242cad0107c200b700000041f0802c141260483c2c020f8408a0b8003381216070083e0b7670257a160107c200b80033812160107c20657000241c020f840160a700000120f5d87c200b6000241e160f840161a704af4aa160107c200b8670242c1c0107c200b8
  | 8, 0, 5 => 0x5656e160107c200b70000012160f82c501a6410242c020f8408a0b804af42c020f84016998000242e020f8408a0b7000582e0e0107c200b70000012160107c163f60002404bb0f8408a0b704858041f08114161a80483c2c020f841780b8004202c020f8401612700024041f08114160a704858041f0802c5012800058041fae840161270003d1a160107c200b7840242c0e0107c200b8
  | 8, 0, 6 => 0x24041f0802c14ab7aa8257a160107c200b8a933812160107c200b8b00242c0e0107c200b8000002c6c0107c200b6000242cde0107c200b70002648160107c200b7670242c4f0107c200b80483c2c020f840160a8000242d230107c200b7000582e020f8408a0b700000d6020f840160a6000002c170f840161a6000002c0204004200b60042012160f840161a7000242c1fae840161a7
  | 8, 0, 7 => 0x242c025d87c16287000242c020f82c500a70000012160f82c346a6000241e1601020200b7410242c020f840160a80054812160107c200b7001ac12160107c200b7000242e020f840160a70483eb2160107c200b80002404bb0f840160a7000242c4f0107c200b704858041f0802c340a800000120e1b8083e0b6000242c020f84017697000242c020f84017687005782c170107c200b7
  | 8, 0, 8 => 0x48581c020f840163f804858041f08314160a8000582e020f840160a7000242c020f84016997049c02c0e0107c200b800000120204040160a6000242c020406c200b704d642c020f840161a8048581c370107c200b8005b412160107c200b700026b2020f840160a7048582e020fd74200b8000242c020f8414e0b70485804bb0fd74200b804858041fae840160a8000242c170107c16287
  | 8, 0, 9 => 0x420121601020200b7000241e160107c20657000242c0e0f840161a70483c2c1c0107c200b804af42c023707c200b8ae0241e160107c200b80000012160102016286aab3812160107c200b800024041f0802c149e700026b2160107c1628700208121601020200b7120241e160107c200b8000581c020f84016127000242c020f82c5179741026b2160107c200b8000242c0204040161a7
  | 8, 0, 10 => 0x242c0240820200b70009012160107c162870002438020f840160a7000001216720083e0b604d6eb2160107c200b80055412160107c200b7518242c1c0107c200b800058041f0811416127000002c1701020200b60009012020f840160a7005642c170107c200b7000002c1f0802c341265189012160107c200b800024041f0802c14cb7000241e16070083e0b70483d7a160107c200b8
  | 8, 0, 11 => 0x257a160107c16287000902c170107c200b70000012160107cca286000016e160107c200b6410257a160107c200b8000242c1c0107c162870020812160107c20657000271c160107c200b704af42c020f840161a8000242c020f840ca1a700000120e0107c160a6000242c1f08114161a7000242c050107c200b7000257a020f840160a70000012020f840ca0a60000012370107c200b6
  | 8, 0, 12 => 0x2566160107c200b7002f42c170107c200b7000002c170107c20656000001e170107c200b6000242c020f82c50127000582e1c0107c200b7004201216070083e0b7840257a160107c200b80042012160107c206570485838020f840165c8000019c160107d9a0b6000242c0e0107eba0b7840242c1c0107c200b800024041f0802c1412704c901e160107c200b8ae42012160107c200b8
  | 8, 0, 13 => 0x33812020f840160a70002438030107c200b7000242c1f0802c340a70002722160107c200b70483c2c020f8401628800058041f0802c2476704af42c024087c200b804d6d7a160107c200b8000242c024087c2065700058041f0802c14127000272c160107c200b7048581c020f840160a8670241e160107c200b804858041fae84016128000241e165d87c200b7000002c17070083e0b6
  | 8, 0, 14 => 0x121601040161360028c12160107c200b7000242c020f840174a7410242c020f840162880000210170107c200b6000002c0204040161260033812160107c1628704858041f0802c501a800024041f0802c500a7005642c020f84016127005801216070083e0b7000242c0e01020200b7000242c020f82c51697001ac12020f840160a704d642c0e0107c200b8000242c0204004200b7
  | 8, 0, 15 => 0x242c020f840165c7670242c020f84016dd80000012bd0107c8a0b6048581c1c0107c200b8000902c020f84016127000582e020f8401628700000120204034200b6120242c0e0107c200b8840242c020f84016288001ac2c020f840160a7003382c170107c200b700000121604040161a6000001216418083e0b600026b2160f840161a700024041f0829c160a78433812160107c200b8
  | 8, 1, 0 => 0x250121601020200b700026b6160107c200b7b033812160107c200b8000002c0e0107c16126002f42c020f84016127000002c020f840ca126000242c0e0107c163f70009012160f840161a700024e016070083e0b7049c17a160107c200b8000242c0e1b8083e0b70005838020f840161270485804810f8401628804af42c0e0107c200b8000002c020f84016766000242c0e0107c20657
  | 8, 1, 1 => 0x242c020404016137000242c0204040160a7aac2012160107c200b80058012160107c200b7000242c7a0107c200b70485a460e0107c200b8000242c0224020200b70000012030107c200b6000242c0e0107c8a0b7000242c5a0107c200b70000012160707c161a600058383d0107c200b7000257a160f840161a70000012160f840ca1a6000242c020f84016dd7000242c1c0f840161a7
  | 8, 1, 2 => 0x58041f0802c50127000242c1f0802c35687003382c020f8401612704858041f0802c14cb8670242c0e0107c200b80000012160707d8a0b600058041f0802c24d87000255e1601020200b704858041f0802c149e8000242c020fa7c200b7000242c1701020200b7002f4aa160107c200b7000242c020f840169c70000012160107c166a6000242c025d820200b7000581c6c0107c200b7
  | 8, 1, 3 => 0x4af42c025d87c200b8002cc2c170107c200b7000242c020f840163f7000242c025d87c2065700024e0160107c200b7000242c0e0107c160a704af42c020f840160a800338124f0107c200b70009012050107c200b7000242c020f840ca0a7000241e020f840160a7000242c370107c200b7000002e020f8408a0b60033812160f840161a70485838020f840160a800024041f08334160a7
  | 8, 1, 4 => 0x121607008100b6000257a1601020200b70003c2c170107c200b70020812020f840160a700026b216070083e0b7000002c3d0107c200b604af6b2160107c200b8000002c020f8401672600000124f0107c200b600024041f0802c340a7840241e160107c200b80483c2c020fd74200b8000241e160107c16287000242c1f0802c501a704af42c170107c200b8000242c170107c20657
  | 8, 1, 5 => 0x26bc160107c200b7000242c020f82c501a7000242c020f840177470000012020f82c500a60000104164087c200b6
  | 9, 0, 0 => 0x24041f0802c14c0907858041f0802dc12160107c20cd05b8242c020f84016287670242c020f84016e090b0083e1005849c00090b038041f05b0257a160107c200b7000242c020f840cac090b070041f0802dc48090b0083e1005b800121601020200b604d642c020f84016e090b05c041f0802dc1216012ec3e1005b8242c020f840160a7
  | 9, 0, 1 => 0x4858041f0811416e00048583e1005869800160107c200b0930242c0e0107c200b70485804810f84016e090b0083e106282dc00160b8083e1005b42012160107c200b704858041fae84016e0004858041f058a1904090b0083e1005b8242c020f840161a7
  | 10, 0, 0 => 0x12160107c200b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0x32c832ea3980000ffff51567bffffc0002baa61003db34cb344318bfcf40003fef6103c24ff34fd146340f6fffac0000003c24cb34cbbce74
  | 0, 1 => 0xfffffcd3ffff9d3c24ff34ffbce740f6c0003ffae1003db000000000000c66baa6baa75a4000ffff00007bffffffffc00000003dbffebffebfeb
  | 0, 2 => 0xfffc00000000003fff0000ffff840f093fcd3fef39d3fff0014aea9840f090005000500500000000ffffffffffffffc0050053020cb30cbb8e70
  | 0, 3 => 0xf0bcf0bcf0be0b020cb30344718ff0900053ffffffff3dffbdffbdf7d0003fc83f4018803db00cb02eb9cb0f6fffac01082080c2ffff00427bf
  | 0, 4 => 0xfffffffc000063f02034cfcbb89cf0f6c032c010c62ffffffffaea9d69fcf40053fef6153020cb20cbb8e60fffffffc010820bfff0000ffff9cf
  | 0, 5 => 0xfcf400000000003fffffff000018bf090032ff45062c0c2ffeb00427ab00000003fef7df7fff0014ffff854fcf40002baa6100fdf34cf344718f
  | 0, 6 => 0xf0900003fef2100000ff20ffa8e600003fc83f401880fdf34cf344718fc0832cd32ee39d03db0042ffeb8c2fffffffff55deff020cb30cbb8e70
  | 0, 7 => 0xf6c032c010c62c3190089aea9949fcf7fef40000003fff00cb004318bfffffffc010c62f3fbcbfbc9537bbf093fcd3f4518d3c24ff340000634
  | 0, 8 => 0xfffc0003fef6103fff00cb000018bc08000032ee2103c24ffff00147bfc0832c832ea3983c2400cbffbc9cbfcf40053fef6153020cb20cbb8e60
  | 0, 9 => 0xfffc00032ee2103fff00140014014fffc010bfffe308000ffeb51427ab00000003ffaffafc24ff34ffbce74c0832cc32ef39d33fbfffbfffbffb
  | 0, 10 => 0xfffc00000000003fff00000000630ffff2cc000000003db00cbffeb9cb0f6ffffc010defffff0014aebd8540f6fffac010c62fc24001402bc854
  | 0, 11 => 0xf6c032c0bae72c3dbffeb00420823f7cd33cd10c62c0c200420042082fffc032c010c62fc24fffffd147bffffc010801082083dbffeb0014014
  | 0, 12 => 0x3f7cd32cd11c62c3db0014ffeb854f39945594558a5bfff000000007bffffc032ffffe72fc240000aea8840c0832cc32ee39c3fff00cb0000000
  | 0, 13 => 0xc67bee6baa7de7c24cb30fd146300f6cd33c010c63fc24ff340000000fffffffc0001efc000000002a8840c0832cc32ea39803dbff340043634
  | 0, 14 => 0x3fef39d00000000ffff8400003fcd000018d03c2fff6ffc2fb6000000000000000000fffffffffff0f6c032cd11c63ffffff34ffffe74
  | 0, 15 => 0x3fef39d03dbaeebaeebdeb0f6fffffffafffc00034cfffffffffffcd33ffffe73fc24cb30ffbce700003fef40001cf4000ffff0000630
  | 1, 0 => 0xfcf6baf6baf75f4fdfffff34477bf0003fffc00014a7fffffffffffffffffffffff55deffffffffffd14634f093fcd000000003c2fffff3c2fbf
  | 1, 1 => 0xf0bffdbcf0bedbfffffff0042082fffffcd00000003c24ff34cbb8e74fcf72cc3fef79c03c2fbf2f3c2fb2fffc0000005000000000140000014
  | 1, 2 => 0xf093fcd2baa3183fff0000ffff840fffc0003fef6103fffffffffebfebf0f4002430f4124000ffff00007bffffffffc00018d0000ffeb00007ab
  | 1, 3 => 0xc083ffff2ee3ffc000cb3000006300c67fef6baa7df400000cb000018bfffc0003fffe30bfffff34ffffe740000d33c000063f020ff34cbb8e74
  | 1, 4 => 0xc67fffebaa7ffc000000000000000c67fef6baa7df43c2f3c2f3eafc2fffffffffef7df7fffffeb0000000fcf7fef40000003fff00140000000
  | 1, 5 => 0xffffffaffffffaffffffff0000000fcf7fef6baa75a7fffffff00006300003fffc0000003fff0000ffffad6fffc0003fffe1003c2f3c2fffeff6
  | 1, 6 => 0xfffebaa400000000000000fffbffbfffffcd000000000000000ffbdf7dfffebaa6baa75a73fb0000fffb84000000003ffff9c03dbffeb00007ab
  | 1, 7 => 0x3ffff9d33fbfffb0000000ffff2cc3ffff9c3020cb30cbb8e70f0900003f450003c2400140000000fffffffc010c63ffffffff0014014
  | 1, 8 => 0xf090000000000003c2fff6f3c2fb6c0832cc324418c3fffffff0000634f0900003fef2103fff0000ffff854fcf40003fef6103fffffff000073d
  | 1, 9 => 0xf6ffc83ffaf983fffffffcbb8e70c0832cc00000000c04000400040040003fcd000018d0000ff340000630fffc0003ffff9c3fff0004ffff844
  | 1, 10 => 0x14558a5bfffffff0000000fffffffc0050000000ffff34477bf0f0bcf0befebfcbfffffbd00000000f6c0000010c003fffffff0000296
  | 1, 11 => 0xfffffffcd11c63ff3daea9ffbdd6900000000d11c63c0000000ffffd69fffffffc0001eaffffffff344718fc0832cc3ffff9c00000000cbb8e70
  | 1, 12 => 0xf0932cc32ef39c3c24ff34ffbce74f093fc83fef3983c24ff34cbb8e700003fffc010defffffffff00437bffffffffc000063ffffcb300000630
  | 1, 13 => 0xc083fcc3fee39c3fffffebffebfeb3f7c033c011c63c0000000fffff7900000003fea2103c24ffffffbcffffffc0003fffe72ffff0000ffeb840
  | 1, 14 => 0xfffc01080000003fff0000ffbc8403f7c032cd11c62c319aeebaea9debf093fffff451efffffffff000018bf090005000500500c2ffff00427bf
  | 1, 15 => 0xd33cd11c63c3db00cb004318bf09000032ee2103fff0014ffff84000000003ffff9d3fffffff0004004fcf400000000003ffffffffffffff
  | 2, 0 => 0xfffc0003fffe3180000000fffffeb0001455bffffffc000cb30ffffe70fffffffc0000003fff0000efb9840fffc0053fffe150000ffff00007ab
  | 2, 1 => 0x3fffe73ffffff34ffbde74fffc010bfffe3083db00cb004318b0c66baa6fbbf7bc000ffbd000073dfcf7fef72ee39c3fffffffffff840
  | 2, 2 => 0x3fffc0001cf7fff00cbffff9cffffffffc010c003f3dcb30ffbde70ffffffeffffffeffffffff0000014f0932cd32ef39d3f3dffbd000073d
  | 2, 3 => 0xc083ffff2ee39c0000cb20ffa8e600f0bcf0bffffffffff00df005719f0003fcd2b0018d0000fffb00007bbc0832cc324418c3c24ff34fd577bf
  | 2, 4 => 0xf6c00000bae103f3daea9aebdd69f093fffc0000003fffffbdfffff7dfcf7fef7fef7df7c24cb20ffbce600003fffc00018d000000000000630
  | 2, 5 => 0x3fef2103fffffff004318b000000000108208000ff200000000f09000000050003ffffffffffbffbfcf7fea7fef7da7c24ff34fd14634
  | 2, 6 => 0xfffcd33c000063fc24cb34cbb8e700c66fbbebaa77bc000ffebffebfebf093fffc0001eff020cb300000630ffff2cc3bee79c3fffff34fd57634
  | 2, 7 => 0xf093fcd3fea3983ce600425156082fcf7bee7fef7de400000cb000018bfffffffc000020bc24ff340000000c083fcc3f4418c3c24ff34cba8e60
  | 2, 8 => 0xfffc0000010c003f3daea90000000f093fc83f451883fffffff00000860003fc832ea3983020ff34efb8e740003fffc0001ce70200000ffb8840
  | 2, 9 => 0xfcf6baf6baa75a40000000001401400000003fffffffffffffffffffffffffffaffffffac000000000007bffffc0003fffe103fff34cffd5718f
  | 2, 10 => 0xfcf7fef7bee7de7fffefb9efb9f79ffffffffffff9c3c24ff34ffffe74f093fcc3fef39c3fffffffefb9f79c083fcd324418d00000000fffff7d
  | 2, 11 => 0xfffffffffef7df7fffcb30cbb8e70cce7bee7bee7de7fffffffffffe74ffffbee7ffffde4fdf34cf3447000fffebaa7ffff5a7fffffffcbb8840
  | 2, 12 => 0xcfef2cc3ffef9c3c24ae20ffbcc60cfefffef2ee39c3c24ff34ffbc840ffffffffffffdf40000000004318b00000000000062ffffffffffbce74
  | 2, 13 => 0x63ffffefb90000000ffffffffffff5a7fffffff3447000c0832cc32ee2103c24ff3400006343f7c0000d11c0003db000002eb840
  | 2, 14 => 0xfffffc83ffff9803db008902eb949fffcd33ffffe10000051560000296f092b883f4510833fbcb30cbfbe703f7cd33c00000003dbaea9aeebd69
  | 2, 15 => 0x108000020bfffffffffffe74fffc0003fffe10000000001046086fffffcd3ffff9c0fdf340434470043010d010d010013ffffffffffffeb
  | 3, 0 => 0xf6f2c83ffaf9803dbffebcba8e60fcf6baa7fef75a4fdf00000000000c38b2dcb2febbcbfffff34ffbce74fffffffffef210000010460000086
  | 3, 1 => 0x3080108010820bfffcb30ffffe70c0832fef2ee3feffffffbdfffff7dfffcd013fffe113c24ff3400000000000d33c000063ff3defb9ffbdf79
  | 3, 2 => 0x3fffcb30ffff840fffffffffffffffffffffffffff79fffffcd32ee39c3fffffffffebfebfffffcd3fffe103fffffffffbce74
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc5232fa32f83fa000003ff01dfffffffff003f880000e9034003400000fe63f003f880003e90fc00fc00000ff63ffa3f88000316fcbffcbfffff
  | 0, 1 => 0xfffff003fffc003ff8fff8fff8ff8ff63f003ff80003fd8fc00fe200005c62baa2b8835a000003ff0000ffffffffffff880003fd8ffe8ffe0fe8
  | 0, 2 => 0xfffff003f880003ffffc00ffff000fffffffffffffffffffc17fe20000009c005c007c05c000000001dfffffffffffff8fc05f168cbf8cbf8ff8
  | 0, 3 => 0xaf03cf03cf03e03168cbf8ca27007009c005c077fffff98fea8fe20d68fa43f003f00000016f03ff03ffffffffffffffffca5c06703ff01dffff
  | 0, 4 => 0xfffffffff88001f168c807cbf8007000000000000003ffffffffe20d68fefff05ff8fc05f168cbe8cbf8fe8fffffffffffca5fffffc00ffff007
  | 0, 5 => 0xfe63f003f880003ffffffffe20ffffa43fffff003ffc04003e801c0fe80000000000035a3ffffc17ffff017fe63f003f880000e9734073407007
  | 0, 6 => 0xffe3f003ffe0003fd8ffe8ffe0fe8fadff05ff07c05ce9034003400000c5a32fff2fe3ffffd8fd40ffe0280fa43f003f00000316fcbffcbfffff
  | 0, 7 => 0x1c001c001c01d718ac00ae20000fe63faa3f880003ffffc07fe27007fffffffff89c01f007c807c807007fadff05ff07c05fff8fff8fe20ff8
  | 0, 8 => 0xfffff003f880003ffffffffe20fffc5a320032fe000002703ff001ffffc5a32fa32f83fa3ff8fc07fff8007fe63f003f880003148cbe8cbe0fe8
  | 0, 9 => 0xfffff003ffe0003ffffc17fe3f017fffff55ffffca5c00003e801c0fe8000000000703fa3fd8ffe8ffe0fe8c5a32fe32ffffffff8fff8fff8ff8
  | 0, 10 => 0xffffffe3f883fe3ffffc00fe20ff8ffffffe3f880003fd8fc00ffe0000001c0ffc001ffffffffc17fe3f017ff63ffa3f88000016f03ff03fffff
  | 0, 11 => 0x5200fa00f83fa3fd8ffe8ffe02803a5cd01cd000000067015701df297fffffffff89ffffe90fffffc00ffffffff55ffffca5ffd8ffe8fe3f017
  | 0, 12 => 0x3a5cd000d01c003fd8fc17ffe0017a39d455d477ca5fffffc00fe20ffffffff01ffffc01fff8fc00fe20000c5232fa32f83fa3ffffc07fe20000
  | 0, 13 => 0x5c62bfe2b883fe3e90fc00fc00000001c001c001c01fff8fff8fe20000fffffffff883ffc16803f803f8ff8c5a32fe32f83fa000703f80007ff8
  | 0, 14 => 0x760000000000001df00000000fe00003fe3fd0ffc0ffc0f80009c005c007c05c00003ff01dffff001c001c001c01fffffff8ffffff8
  | 0, 15 => 0x763fe171faeafae27d6fff63ffa3ff83fa0000000701dfffffffff01ffffc01fff8fff8fff8ff800000aa000035a000003ff0000ff8
  | 1, 0 => 0x5c62baa2b8835a0e973407340700700000ffc00035a3fd8ffe8ffe0fe8fa5ff01ff01c01fffffffffe20000fa43f003f000002bc0f3e8f3c0fe8
  | 1, 1 => 0xaf03cf03cf03e03ffffffffe27007fffff003f880003ff8fff8fff8ff8fe63faa3f8835a2bc0f3f8f3c0ff8fffff003f8fc00000000170000017
  | 1, 2 => 0xffe3ffe3f8835a3fd8fc00ffe0000fffff003ffe0003fffffffffe0fe850fc30fc30fc1fc00003e80000fe8fffffffff883fe000003e80000fe8
  | 1, 3 => 0xc5a32fff2fe3ffc00003f80000ff85c62baa2b8835a000003ff0000ffffffff003fffca5ffd8fc00ffe00000000001c000001f168cbf8cbf8ff8
  | 1, 4 => 0x5c62bffeb883ffc00003f80000ff85c62bfe2b883fe2be8f3f8f3f8ff8fffffffff8835a3fffffe8fe20000ffe3ffe3f880003ffffc17fe20000
  | 1, 5 => 0xffffffa3fffffa3ff8fff8fe20000fe63faa3f8835a3ffffffffe20ff800000ffc0000003ffffc00ffff297ffe3f003ffe0002bc0f3c0f3d8ff8
  | 1, 6 => 0xfffffaa3f880000000000001d8ff8ffffffe3f880000000000001d8ff8fffffaa3f8835a3ff8fc00fff800000000000077ffe3fd8ffe8fe20fe8
  | 1, 7 => 0x77ffe3ff8fff8fe20000ffffffe3fffffe3168c800cbf8000fa43f003f00000002700170000000fffffffff89c01fffffffffe20000
  | 1, 8 => 0xffe3f003f880002bc0f3f8f3c0ff8c00320032000003ffffffffe20000ff63f003ff80003ffffc00ffff017ffe3f003ffe0003ffffffffe20d68
  | 1, 9 => 0xff63f003ff80003ffffffffff8ff8c5a32fe328800000070007000700700000000000000000003f80000ff8fffff003fffffe3ffffc07ffff007
  | 1, 10 => 0x77ca5ffd8ffe8fe20000fffffffff8fc00000003ff0007fffaf03cf03cf63fe3ffffea8fe20000001c0000001c003ffffffffe20297
  | 1, 11 => 0xfa5ff01ff01c01ff98fea8fe20d6800000000001c01c000000001dfd68fffffffff883fa3ffffffffe27007c5a32fe32ffffe0000000001d8ff8
  | 1, 12 => 0xc5bf2fe32ffffe3ff8fc00fff8000ffe3ffa3ffe3fa3ff8fff8fff8ff800000ffc001ffffffffffffe27ffffffffffff883fffffffff8fe20ff8
  | 1, 13 => 0xffe3ffe3ffe3fe3fffffe8ffe0fe8001c001c001c01c000000001dfff8ff63f003ff80003ff8fffffff8ffffffff003fffc01fffffc00ffe0000
  | 1, 14 => 0xfffff55ff880003ffffc00fff80003a5cd01cd01c01d718afffae20ffffa43f01ff00001fffffffffe2000700000000000000000703ff0007fff
  | 1, 15 => 0x1c001c01c00703ff0007fffffe3f003ffe0003ffffc17ffff00000000000077c003ffffffffe27007ffe3f003f880003ff8fff8fff8ff8
  | 2, 0 => 0xfffff003fffc01c000000001dffe80000055c077fffc00003f801dfff8fffffffff8fc05fffffc00fff8000fffff003fffc00000003ff0000fe8
  | 2, 1 => 0x77c01fffffc00fe20000fffff01ffffc01c0270017001f0175c62baa2b89f5bc00003f80000ff8fe63faa3f8835a3fffffffffff000
  | 2, 2 => 0xffc00035a3ffffc07ffff007fffffffff89c003ff8fff8fff8ff8ffffffe3fffffe3ffffffffe20017c5a32fe32fe3fe3f98fea8fe20d68
  | 2, 3 => 0xc5a32fff2fe3fe3fd8ffe8ffe0fe8af03cf03cf03fa00270017001f0175842b002b00000000003f80000ff8c0032fe32003fe3e90fc00fc07007
  | 2, 4 => 0x5bc0fe00ffffe173faea8ae3fd68ffe3fffff880003ffffea8ffffd68ffe3ffe3ffe3fe3fd8ffe8ffe0fe800000ffc0003fe000000000000ff8
  | 2, 5 => 0x760003ffffffffe27fff00000000077ca5ffd8ffe8fe20000009c0000007c003ffffffffff8ff8fe63faa3f8835a3e90fff8fc00ff8
  | 2, 6 => 0xfffff01ff88001f16fcbffcbf8ff85c62babeb8835bc00003e801c0fe8ffe3fffff883fff168cbf8ca20ff8ffffffe3ffe3fe3e97fc00fc07000
  | 2, 7 => 0xffe3ffe3ff83fa28e7515751df297fe63faa3f8835a000000070000007fffffffff880a5ffd8ffe8fe20000fa43f003f000003fd8ffe8ffe0fe8
  | 2, 8 => 0xfffff003f89c003ff8fea8fe20000fa43f003f000003ffffffffe20007ff63ffa3ff83fa3778eff8eff8ff800000ffc0003fe3ff8fc00fff8000
  | 2, 9 => 0x5cfebafeb8835a00000000001f017000000000703fa3fffffe8fffffe8ff63ffa3ff83fa000000000000ffffffff05ffffc05fe97fc07fc07007
  | 2, 10 => 0xffe3ffe3ffe3fe3ffffff8fff8ff8fffffffffffffe3e90fc00fddf000ffe3ffe3ffe3fe3ffffffffff8ff8c00320032000000000000001dfd68
  | 2, 11 => 0xffffffffffe3fe3ffffff8fff8ff8dde3bfe3bfe3fe3fffffffffff000ffffffe3fffffe0e9734073407000fffffaa3ffff5a3ffffffffff8000
  | 2, 12 => 0xffe3ffe3ffe3fe3ff8fea8fff8d68ffe3ffe3ffe3fe3ff8fff8fff8000ffffffffffff5a000000000007007000000000003fffffffffffff8ff8
  | 2, 13 => 0x1fffffff8fe20000ffffffffffff5a3ffffffffe27000c5a32fe32fe0003e90fc00fc000003a5cd000d01c00016f000003ff000
  | 2, 14 => 0xfffff003fffc00016f02a803ffd68fffff01ffffc00000001570000297fa43f003f00000316fcbf8cbffff83a5cd01cd00000177faea8afffd68
  | 2, 15 => 0x55c0000a5ffffffffffffff8ffffffe3fffffe000000000007007ffffffe3fffffe0e97340034070003a40d000d000003ffffffffffffe8
  | 3, 0 => 0xff63ffa3ff83fa3fd8ffe8ffe0fe8ffe3faa3ffe35a0e9734003400000c5bf2fff2ffffffffffc00fff8000ffffffffffe000000000070000007
  | 3, 1 => 0x1c001c001c01fffffc00ffff000c5a32fff2fe3fffffffff8ffffff8fffff003fffc003ff8fc00fe2000000000ffc0003fffff8fff8fff8ff8
  | 3, 2 => 0x3ffffff8ffff000ffffffffff83fa3fffffffffffff8fffff003ffe0003fd8ffe8ffe0fe8fffff003fffc003ffffffffff8000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 407 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 407 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 407 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 407 then wireAt i else 0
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
  | 4 => 6
  | 5 => 272
  | 6 => 2777
  | 7 => 4562
  | 8 => 994
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe003cc3f962dca9a8eea210460c6414d598297b7156b558c
  | 5, 0 => 0x3f88faa03eecf1e83cb3ae8d3b8fe40e3a9e16cc3a9079863a22ebc3392a3a19377d550c372093f6354f898932ea08ac32df422d32dec1333166629430ba56b52e3b920c2cdb3c2c2a55084f29a26a03281350ad276169f426e5f3722668510c253ac24124ca70e023dff96223946afc2382339b223d2d7b21f8c88c21908db2217db4a41e702e831d9b0f2f1cc1550b1c97f8991c47210b1bc771ce1aa1e67d196ec4c0190c45d3164d34971579dc7d127eb6061255bc0e1236940211439bd910be63a00d7657e90c3dfa730be0205e0943695608f227b007da386b0543436204b391eb045aba13033e2f5202786d8901b90aa90176446a0148b08a00e84128
  | 5, 1 => 0x73cb24217311fa63730a853672f54b0871abb704714df13d70fd8fb170ebdc066f73ef6c6f05ebc86eff9cef6eb321426e4656d36cd396626c877a8b6c29b4c46a32638669b9e61b695a168466cdebe1666300b965d84a4d6582907865069d34648eec566403262863fd40ad63c16600639bc847638cbd9662e0478261d0710d613c2bfb5edc43215d2a6bf95c436a865bbde16c596ec1cf5938a767584ae5af58462e135739b133570acb4055ef596955c9977953dd438552c7a39951aab1a35117aa0c4f2fcaab4d643a154d0bc2944cd75e004ca569c74c6ec7534c1da9414c0f48834a97180d4a3ecd134866e07a4389ce974334a8e241ae0cf1416c16f2
  | 5, 2 => 0xb0b1b65eb03d9bfeadce17bcac8ba44fabf64f94ab271ba3aaf6299baadd6aa9aaca10f0aa7b5761a9d673bda94a8ae8a7fed1d9a68db796a6640d94a62ff1cfa4a48c63a42313aaa394ebb0a22682d79f5a76c79f36a4059d30248a9d1824499bf884cc9aecf34a9adb6edc98dea1909737fa5a970e6fe496b4dd2394e6487894b660fa922ee965908126cb906296e28ed64b1c8e7c72258acc4db589d76d9188e5a04f88d80309887ea01287d0f5b08771c39c86aaa7648649d687853822c38397130c81a108b9803eb80e803771dc7d4655af7c2934127bd115bd78ef609a78b779dc77cb72c477223d0376f1f14f76344c047556124474f083ed74afda8f
  | 5, 3 => 0xf036647af02966f8ecc434c3eca0b8d8ec6dd1d9eb77ae0deae10c5feaa1ab4ce8f2bae4e8b39b8ae79a4bafe791b7e3e5dbf610e4fc66a6e4c7f625e3f5a7f3e1f32d9ce1e2ea60e0688106e0633e9de01f9af9dff40889dfd82a2dde2573dedcde5649dc4be71eda1fe091d9cbc72ad995ac52d85fba09d5cac72dd5c8ad5ad561f525d25a99c2cfcd1a6dcb703d58cb09ef68caeb8d36ca4e8b8bca1dea47c94d64efc7eb8390c4372c83c2a71798c257b09ec22e8c00c13cd48bbfd8927dbedd9049bc15ba26bc1230b1bbfec185baeae26ab9bf5c9bb998c4bfb96076b5b8c82133b856f62eb7f55ff4b6fbb9dfb6eed59cb3718eecb32ebae7b2d675d9
  | 5, 4 => 0xff15730bfc5e0c1bfc15a13ffbf74390fbbf54e2fb322109fa3dd917f9ebae8cf990673af82ceb8cf4a99b9ef4355501f308af13f1dc7533f043aec0f03b1aa3
  | 6, 0 => 0x4d0ca2204bb5b24049adb4c048f8a150488104004873eb00445876c043ef0c7042597eb0419b5a00403632103d88c7403c5cdf703bac2f603ac249f0378cd9b0343d313032bdace0311772c0306fda902f1b20a02ed76e002e6b9e502e63e8d02e2a54e02c2733002bea37102bb12c0025e71050258faf4023a4e09021712c401fd8ed101e342d901df7fda01bd430801a7162b01a46669017834fd01766d810176446a01630815014ef8ac01409db50126fbe1011f0e9a010382b301034b7500f8abef00f364b800cf2ea900c2068600a71413009985800099314e0082b3b20069f7d3005d983400598859001b13f200145b8c00142a83000bb0b00002d830
  | 6, 1 => 0x9ec1c5b09e65c4b09d61b6709cf345709b1a1e209a7e2cd096185f40958fe96092816c209134cc8090cd9e309005ba408f3810808f1e8d708eb11d108d7f62e08cd65db08cae44608b9655b08a2a726089d0a14088b9c3708811ef4087cd2c8087ab52b085aea7b083ba9940835a9290826e6870822e6db081b4e4f080bdd5107f7b28f07bbe51c07a181a00799410f07793dee07759451076383fb073b4383072b1e9807294c5e071ee5b707077f13070241b206eddb5806df1bdc06d5175d06c8a2e2069d73710694323e0687c99b0676a099064fcace061eefb105bb804e057a2f1c056c71eb053f3f98052d226f0503661e04e6bdd804e437fd04d31968
  | 6, 2 => 0xfe2d1760fcd3f8d0fc003200fb71aff0fb28dd10f7e87850f73c2440f67088f0f4b7f560f3f6eb50f31d3dc0f0b03a70f0160370ed2411b0eaf2ddb0ea5c4310e8ccaab0e5079650e49fc2e0e2d86a70e29a8150e2146200e20ac420df3ef020d9aa39b0d8e464c0d8b37800d8687440d7451cc0d587b960d29d7000d0155ae0cf95bb80cee65510cbf84090cbedfb80caca7190ca7ad520ca580520ca55d590c8b94d40c87c0740c7725a40c55d67a0c3852ed0bf576830be6965e0bdf82cd0bd83bfb0b9cfd680b7fb6cf0b72d2ac0b5ac57d0b515c210b4757a70b353d160aae0caa0a76b0f00a6ac8e10a5c7f880a47ad900a27a2970a05566809f1c03a
  | 6, 3 => 0x153ee1961515303f14f2d1bf14d82ea014d1db2a14bded7d14a0d4e9149afe81148c08011480ffbb147f94e714759d3e146e894814230f88141724b914157e5114017e2d13ec920213c1c6fe13ace8e213a081fc137c1ddb13699e00135745221342992d132a059c1324e9aa1313fcff13117ea012e7ed5712c859ef12b9010f1296c386127fe028127a37cb12754aec124dcb991245095d1228076c11f0590d11dea56211ab04f011a55280119e2e2a1187f1221181d475116e330e116923371161712e113b00c01124883710ee966510ed63b710d770d910bf090910a741c410a2e9fe106d4135105ba4c11049445f1042e5c1102f83ab10266b6f0ffbfffe
  | 6, 4 => 0x1add2a551adc68a31ad7abcd1acbde831a9a86021a8cf6ee1a8610df1a187ebd19ff4afc19fd5c2919e229f619e11b7719d7a2dc198d410e198b7ea3197e5ef6197ac36d19725aa5196ca7cb194e63cb1931ff7b1916829d18e5a51618e3578118d0a2391859d84e1832614f182c55cd1828957a1827b0fe17ef42ec17e1af3c17ba9f9317b62f2117a5ac88175b1268175a149117400e65173fcca6173ef35d1723d02f1707b12416dff9e116ca05c016c91e4016904f3f1685f60a1682102616597d2316579b5c165701d01648a753162e87fb161aca911618a74b15f038be15ec3cf415d3fd2b15bfd4ee157f8bc9157d505d156c4b451568f11a154ed36d
  | 6, 5 => 0x2036c2d320061bfa1fe10dfc1fdc792b1fd528dc1fbbaa661fbb13fe1fb8b8111f9da2b31f8534131f76f1bd1f601c511f39906b1f2fcc8b1f1dd3f01ef3aed21ef01d151ee6060f1ed2190f1ece09b31e91c8781e737ab11e702e831e5e47d91e5d01b71e5841ce1e257ce41e09a0891df863071de5862d1de39fda1ddf4a2d1dca59811dba7b791d6df58f1d4eb5461d4cc50c1d3d1da41d3ce4651d3900271d2c53601d2a5f891d203c581d06144f1cff4af21cf85d101cdbcbe31cc416881cbd6dcc1caa6c561ca4597d1c93516e1c7cb5f41c70d18a1c6528f71c4eba051c23e8ea1bd820c51bd0f8731bb9f6c01ba812e01b9421a41b6f4a6c1b63e238
  | 6, 6 => 0x27d244b1275461f5273b9265272d413d26ebfa1426cecda526c2811a26c17df626bef43726a1805b26526b5425f0a57c25ea6bbc25e47bcf25d3fa6025be06ea258e498025429c00253e0ff1252fd65e252f0270251f9655250efb8525079e1024df4e5224d028ce2496d6022475a134243918342431c1ad24268b8924268427241e6f7a240b84792404ea1523ef121023e9ac8523ccb1c223be652f239d206323946afc2383269a2373e1a2232e6ac823224911230641c422f3a41122e5baf622c34837229d69d222585eb222518a72223cdded2209a91121f01ece21dd18952177cca0214700c72140dd30211d0bb72118e80f210140762062e19320518371
  | 6, 7 => 0x2e0503122de4adbc2dd139c52db3a71d2d99d1ef2d8527902d7fb9172d32178e2d2193672d05745c2d0029642cfe31bd2cd2b7a12cd20f822c7464542c62ffd32c53ff082c4d67b02c42b0bd2bedc5d12be24b9e2bdb71332bd415912bc5b03b2bbcb39a2bb6f38a2b97558d2b86667e2b82e5772b8091ff2b602fd02b36f6762af728a52ac4733f2ac418472ab3b9702a9dfd1a2a8a9e5e2a812d2b2a5cb8c42a4f350e2a46f32f2a39253d2a3635652a1eaa6a29ca817a29c9f84529b0d19329a096762997fc2a2956deea293f63c5292f796e2905ddce29050fa02901240a28ae1e2428a847bc2896ff532872b720285ed3c8285367de28449c7a2813a490
  | 6, 8 => 0x34702ab8346a71f83458327334402fea342a908c341e62d83405dbf233d3d4ba33c51a8c33bf6f8233a13f113363b4643347b3653330f37a32fc7e7c32eec14b32e176c532d7e39632cb6c4532c5ac3532bd4a7f32bbe85c32af71cf328ac7f43285b57e327df90c3273a20a3261c0093260d70e32603d5832405f8a32124cbd3202528031b164a931af4e2a3180a615315dee023156f6dc3140b3313114f91f3113049d30cf836230b17a1b30ae2a2e30688ded30307e612fa8204f2f9d4e842f7da2d22f28a87a2f2847752f16dd022f0df2ea2ef81d512ef46c092eef713d2eee73662ec2ed152eb2df0a2ea15dfa2ea0de132e84b0d42e628add2e30e2a0
  | 6, 9 => 0x3a38742e3a30f8f23a2616b03a1c360d3a08190f3a0458bc39ec9a3e39da469639baa24d399e07e6399880e93972d437395acc26390f39d938fdc96838e0e40938c77d3638b1aec23898c40a387a39803860a14c384a892f380a523e37f9807b37c8392437c03a9a37a9f1f7379a7acf3793bcd93782646c377b881b3776c27437589ca737391e293726ef2f371992e83703880536f61dba36db4df636cba51c36bcef6336a4e28e3682ab04366e59d63664e1943660cb9f3642b2e7362953ee35f2a6ae35e3426635dd39db359271c3358eb9ea3586dd803567d5103567b64c356469203550e9d934e8e62c34d13a8834bd92e334b92f4434b49b2d3479442b
  | 6, 10 => 0x3eba6e693eb098023ea6d7973e95fe9e3e9595b03e7976a53e4c90fc3e42b8cb3de0be6f3dd5d5d13dbaf50b3dba45a43db3e4073d8f486b3d8e88493d83f72b3d66353d3d6089e83d5352743d482b173d4075f73d33f2403d2ea99b3d128a903d0907753d00d6e53ce2c1c13cd427143ccc59643cc117773cbe4f9a3cacffe23ca9f1eb3c9a73003c79b9743c635dcc3c5556783c120d283c0c4d183bfbc77c3be16e673bdc05d83bda3af93bd5ac933bcfa0093bcc4b8e3ba4c3a53b4643563b2d1b833b1971d53b03d50d3af9d0a13af356a83ad552cd3ad3a6513ac107243abb4e0e3ab63c553ab2f6633a893a123a841de13a7dbf433a58daff3a393188
  | 6, 11 => 0x42f52b5542f3b38f42e97f4e42de58b442c12b8842b448c74272e4f142713be04258771c4254fc01424b102242427e1b423378d2422ec186421e5f3741db520441c86d4241c4469841c2ec8841c0cc4b419db0f84195ebea41861fb24183cd8d4182607841817bd44179ccdf416c0b824126cadd411e727e411ad36340fba89340d8297c40d5ed2540d363d540c4fcf340bbb04540a9db2e40a741a8409d019840964c5f4064933740410a5a402b5e284019218e40156fc04009db5140093130400493843ffd5c943fe01f003fda6fd23fcc12b13fc8975e3f80e36a3f66a3863f5575473f27a1e03f25fd303f1714483f082ffe3efc9d943ec89ba53ebecbf0
  | 6, 12 => 0x48e631984899d0f3486f852848605666485db52b485b31aa484d8f0d483ee036482a4f6748213b174802432547f5c41a47eabee647e89c4247ddfff847aaa1d747a37985478c41ea4763c2dd476239784719d17646fef00a46f019ef46e5253646aa5c2b46a72acb4688cade467a2eb6462a3eb14612fa47460355af45ff5bd845fd289445f71b6645f3083745ead13045d4a7ed45ce203a45c9a08d45c4616d45aa23ee4586fa034562eae245543e72454834ec45391b7e45045b7944def1dc44c3dd5d449ce6384473bc66446d6f09446b4568446afa2a445f6a6a445787bc443ad7a3442f2b6e4418a12f43cfd0224337a35d432bb4624311746f42ffb33b
  | 6, 13 => 0x4dd5ec2e4dc695d34dc0279a4db5e3764db04cc14dadb2e14d438bad4d37b91e4d2dbb9b4d1ff2134d1671054d04786a4d0259704cff4b794cfc15214cef8cc94cef8be14cba495e4cb8dc994ca8ef1b4c9a2a094c95892d4c810b1c4c5cf06d4c42d4bc4c2ece484c2af8504c2569f34c0141194bed3e8f4bda912e4bcf86524bc8c95b4bbc58b94bb2b6074b9cc1a64b97d5bd4b94a9374b695baa4b65ef3a4b63d9cf4b5979614b0b95e34b0b3cb04b0b17e04ad104a64ac5524f4a8a82404a7fc91b4a4645164a15ee6c49f996db49f837f949c1349849b67c1249b1cb3f49b1493849875221495a70254943a541493ea2b0491f433a4909fa4648fafa8b
  | 6, 14 => 0x5321809252dc833052d4893a52add0aa52ad0540529833e2528ddd74528d92955289ed705288d2605281d93e5252782e524632ad522d35715216040d52112e4c520d8882520d1e3351fe82d451f7f09451f0ff2851a5bc0a5193fd47518cbe39515f8138515df4b9514f01225148f8735142bba1512d735450fc577850fbe2dd50ea399450e865ee50d3e09350cba38750c31e4750c083ea507e37c6506d52fe503d6a1b5039de7b5002dc924fe790584fd722104fc049044fafada74f49d5074f48b5aa4f281bae4f258e044f1143934f0b02504ec08c694eb4a4ea4eb232304e99ffba4e838fd64e7e6afe4e240b844e1f899b4e11638e4df93eb14dda06b2
  | 6, 15 => 0x5a6fd5565a55fcc25a545ee25a2dc1cb596596d559574b5d592a4abf58f8992f58e8295058e0c73858d16ea458b5dffd58a633f558a3698a588f37135880abdd58766b8e5833681e582b6e28581531cf57b219ed57af2afa57aa591457a4f5ad5769d69f57607186574d6d5956e966b156e19d0356c6aaa8568c060d5689e4ed56836e915656c10d56520c82564c74f4564852af5629f48555fe0b1e55cac03a55c6ebda55b4101f55b3970b55b1e73d55975e2d55760ba0553e2b87552f2e6d552f1a9254fb75e554fa941254f9274b54e2294c54b81d9a54990dc1543154da54090eda540309d153de15c25391b86c536973ce5366cdfd533ed8dc5339b144
  | 6, 16 => 0x61da81d3618d97cd61608ba8615ca6ac6142f1be611e80c9610fe3726103c84660f1e75e60cb384460ae891c607f6cc5606e353160637a2a605049c7602f9d57601d283b600751da5fcf7aa55fa4174a5f99207d5f97e4d85f8bc35b5f6bb3125eeecb475ed604015ec38b485e788f4a5e4e0e225e4a50b35e191b0b5df90cf75de150925dca706e5dc85d705db1f2985d9f279c5d97b4845d95d38d5d690fee5d4a40a05d0d74665d08fedb5cfa48d65ca61be05c7350b15c6821755c67e9835c2afb945c0700345bfa90675bf99e595be15e5a5b9b02705b94bbda5b8ff2aa5b7735b25b5b0ef55b0208775afe46525ac54d5c5ac4467d5aaa7fde5a9d8674
  | 6, 17 => 0x67c0e1d667b9e42867ae2a06676b80e5670452c566f9291c66df1c1b66d3900e66cba68e668aeb6966830422667ec257667b5ff366702241666677fc6657e15c6640782b66324421661b136a6618789f661467a165fc01ce65f8a16b65ec587d65e384e3653d59ad64e165af64dc587464d792ef64d04a7a64b32a6d64816ebd644ea8336424ceda640b09e963e80e3c63e730f463c7703863c18f1763addcde63ad93c963aba34e63a03fda638a208d6376da20636fcc07636231f3635e23ba6350b78e6343cd856338a2ea6321555c631b7cec6310ef4162f5742f62d3393962cde81b62b51302628562b1625a84cc6257e37662179c9c61f8ad8c61db8c15
  | 6, 18 => 0x6d6919516d686cfc6d3a8cbd6d19a2926ce5b5e76cdb474a6cd396626cd28a5c6cd0faa16caf0d1f6c7688216c73a4a36c70ea4b6c6de4936baf27e26ba6f0746b999b646b6a6b4a6b565c8f6b4e11fc6b3633676b2ab4ec6af689c76af5b13a6addc9426ada45316ad9e3686ad6bdcd6aaf6e946aaefc7d6a8f41ae6a5676746a406bdc6a3a4e436a2df6f86a1cc26069f9206a69eacd2869b6077069b1b6f769a6912569a6103369a17d0869945c8869904ec9698e9c7869866519696dd5726952af2c691afb716913680668e207eb68da05d368c2c63268a775fa689bc1356880eff46875a608686f55bb686ef7f1685c71f96828a4fa67eebd8967e5835c
  | 6, 19 => 0x72ef6dca72aa5eaa72a2136b7285f460726d3b177261413c7259fb0872443b06722598687223c01c722375c4722046f47207bf7171fcea2971f60bc671ed498a71e9d8e071e7732271e57b5971c71b6c7197e11c7192210c7165043d7161940071415c38713f83dd71194ce971060cd070fa02a470df26e770d0199e709f45c97076f7fd7075260d707281c97065cd797052c54c7048b6c8702be287702583e0701d61637001ac806fde7bff6f86280f6f7a23ee6f75772a6f5bdfcb6f4a7ffe6f447bc96f2d851d6f2471a86f1f4eef6f0d190b6f0181f36efe35746ef44d246eb8e4fd6ea8488b6e9faa416e2657906e130b706dba5af76d96c7aa6d7530a7
  | 6, 20 => 0x78d6f97c78a44247788de543788954947864f5c0784c3d1078401125783a65af7808bb4f7802187b77497b317736c0a777365ae177227f4e76eec60a76e905fa76d4e5f8769b81927696ad8a76855b3776775da2766f12637634bd967611647b760cee1f75f62ab775f2976075e7b93675e0048b75d00f8a7589a6c575843e36752d4076752cf137752a4a727525a40874d553e174ce016774c93bc074bff6b474ade6a6747725a7747621dc746a687a745e74b3743ee12774297a2b740798f57403366c73fef70173f2e4d673cc60fd73bf5a69739549a7737de842737cdd187347cfc17346e4227340b9477335d40d7324517f7312237a730a2a9f72fca853
  | 6, 21 => 0x7ef6d6377ee1d0987ebfb6277ea394867e82d4d47e7a2bfb7e4315897dec21387dd684707dbdc68a7db7144e7db70c837da01d7a7d9652217d869d4a7d63f0eb7d4597e47d38048b7d3075cb7d302ffa7d21a6577d19276c7d0445f27d02a9027ce17ca07cd24dd57cc00cb57cb62eca7c8d51b07c64ed247c406c957c2cfebf7c170efc7c140b6d7bb292357b9f68be7b98ce3b7b6d2d5e7b3832d67b2355f17ab6d2f37ab303347a98c0657a86c7ca7a84a8d07a819ad97a7c9a757a666c3c7a353b0d7a27523079f9905a79f3a32c79f0ce1e79c55aac79a7b953798f6d9e798aee3c798a9fc47982b12c797a02c4791b3a247912eac178f247ad78f07cb7
  | 6, 22 => 0x840a5ad383f9a41783e7b68c83cec45483c86578839806658390ac28836c685f83695b0f834744758343842283422f4a833eee73833bb76a832dfa39832ab07582ea69db82e5003082882d64825abf028243cd6982435b528228a214821388128212448d820cfc2381ea047c81dfed2e81bf665f81ab3de781910bb18185a02e817b3618817ace0a8176957d816ea677816845138108d78d80ff660080ed631c80ea52a480e91d5d80d8bfd180ca1f6980c1283c80b98fb080ad4d1480a7c6db809169d78068832680647b208038e4a08030200a800b21c080059d0f8003b4907ff33fb47fec12527fc55e3d7fa43c8f7f5540ab7f5075487f2603e27f170ce5
  | 6, 23 => 0x88db829f88c4acd088a7607c8895813b888b41718888e7a4887b825e88733ad888652896885b1cdf883745848833a49e8825b57d88233f9a881c3b6d880ea65487f4bc1f87df125287cbb67287c55afe878bb46f876d6f4f87613d99875579988743ee6b8726edca871fe9d5871a86e487191cef86dc8ca986d4e79f86c6288a86c1e3f286b8d07d86ae0c6f868a2d36867178018641fb3a863569e9861e3eed861c37dc860042dd85f926da85e84ec585cacc2c85b2a1f28599e76f854063468503b10d84fccbd184e4d4e084cac8a184b3ce4184a87f4a84959beb8490d644848fdbe084885a48847cbeaf847c2d9c84689b4d844cd8a08443baf484379e82
  | 6, 24 => 0x8eaaf9548e953daa8e9369d88e8f081c8e60c7e98e52b8d08e4386df8e2b0c5f8e1b91be8e19ba0c8dfc68998df1b0048d8ff2cc8d658b428d20a1288d1c941c8d0e12bb8d0c7df48ced2a428ce974d68ccb64bb8c95c6238c941a7f8c848aed8c82584d8c810a2e8c67c4d38c5455898c3b31938c0b847c8bee30768be3e9148bd248e88ba10faa8b605bbb8b5047138b085cc28b0217ee8ae82fdc8adf42ad8ac648cd8a9e89748a9a8fa08a7fa06c8a7a9a9d8a2f0bc18a04285989fea0e289fc87c789f9db3b89f5a01189ea70d589d80aba89c02fa4898c49198989ed48897d7f0d897c50e589521f458941628189376fb68923a0ab88eca1f188e87135
  | 6, 25 => 0x94f5fdb894dfcd9694c1fdf894b1da4d9498a4c7947b39099474301b946e2da19466acaa94605e66944a68169405793f93c59c2293c2d27193c13e9b9346f10a933fea2b92ff38fb92fd9fb492f6f0f692ec425692e7abfe92caba4b92c2f1c892b098ab92a9d17392a0dc8b92478f3c922684489203fc3191f1cd7391f050db91d86f8f91818a0c913b3d1291292dd691184a549118111190fbd24a90f9298090dfaee790df22ef90da6dba90b9d7df90a464719077c38f90672e7e90535221902d5b0c900280a78fe987918fe3a2af8fa1bc188f7d3f358f7338528f65da888f5631728f4f722b8f37c9248f346e288f2eefa88f0b547d8f0b23fc8ee8e5cb
  | 6, 26 => 0x9c1bae969c0db1799bd9fc039b98b1a59b302d969b256ec29b18378a9adb6edc9a855bec9a74d7f19a3c86029a130bf999f842c699f7358b99ef1dd799db168099c67b2a99c2fd0c99c114d899af8a389999a91399683dfd993d8019992a439299256a86990f94ed98ff2c0898c46dbc9896130e9881a2f8987b0f0b986db46a98272c9697c2bb3c97b31d1c97a14782977c49c29754d74d970e6fe49708b47996fd2b8296ef5b8096e1f5c896b8194796b5839f96ae59c69696a46896559c6b962d1d4d9602e23c95f974c495f3ca5195def9ae95d741889595bcd495805ebf95710ce9956a23b69561717b9552255f951cf88b9511974f950d5b6094f8fa52
  | 6, 27 => 0xa2300daaa1c3cabea1861719a18585cca15b4286a14b3eada120a7eea10fbf7aa1045cc5a0ff2c78a0f14553a0d7918aa0af3d1ea0af2121a096c204a07ef7b3a07cfdbba0475c74a038fc3da006d5af9fdb4a1b9fc63fd09f8ae0a09f607d8a9f3c8fad9f1cde219f1cbe9e9f197d2b9f15086d9efdaaf79ee9d86d9ed3c6b19ecdf1f09ec5ed839eb0fb5e9e69a7589e62a20d9e57f6da9e577c6e9e496e4b9e3bfb879df4d1299ddf7d289dc434839da12bba9d8eef8d9d5f2b019d4c094a9d4504219d1de3049d1d41289d1ba2079cef168b9ced4c889ce633969cd4c21b9cc488919c9c0c059c8f176a9c7f14889c78dcaa9c5a41159c4091979c21f9a1
  | 6, 28 => 0xa926e8ffa9032beca902b10ca8de6e08a8cb6b76a8c24efda8827c47a87aa6aea86e7cbba84661b0a8436620a82e277ea7e64a35a7bb43cea7b7e78ba716c0d0a702c0aca6e3d100a6e28d4da69db951a66877f9a65b791fa65948dca651e87ea62d89c2a624fe92a62038eba61ba4a0a6153f7ea6069ca6a5e717a5a5e48862a5873b83a529d75ea527f719a4f0cf67a4edaf5ea4e0dc78a4da2dd6a4b5cc3ea4a694ffa454ee3da43c2a39a42aab9fa4257e35a407aa97a3c5c7bea3aa5aa8a3a9cb47a3850381a3706f0ca3645f01a350e976a34362caa32d20c4a2e42796a2b48313a2b342f0a2a7f368a29ce8caa29be90fa29676c3a2807f86a27633d6
  | 6, 29 => 0xad6fdaafad2a1ba9ad0a00ecacf5d050acdf8047acd99b96acd7bf6eacb91e98acb5dc7facb5a665ac9cff8dac96c713ac77abfaac6e7e6eac5aa852ac47d5a5ac470c15ac463922ac44b871ac420587ac39cd83ac2d5146ac2bb3aaac2b0910ac1ef04fac14e59dabf523deab99d814ab8765cdab87260aab860ecdab6e7098ab573146ab4f9e0fab4f3aabab42051eab4015eaab3a7603ab35e676ab2de287ab05a790aafdb8a3aac7e744aaab77fcaa9397d0aa939139aa8b4fcbaa6b6b76aa3c941aaa1ee776a9d0e200a9d0c5fca9a4c34ea9985b06a997d23ca98abf13a9890a60a9862c48a98398f3a97c6323a971e89aa96d4844a964a63fa952674a
  | 6, 30 => 0xb3096afcb2f3534db2ef3fddb29ee532b295deb5b258d772b252936cb24db15bb2366535b2361da1b219bac1b2147c4cb2144498b20c714eb2051776b2012a25b2003480b1ec5cfdb1d03df2b1c8c65db1a27f24b199da77b17bf377b13cfdb2b12de8efb11c5b68b0e4e259b0dfd5deb0a20e4fb092519eb0735eeab06e9943b065b1a7b0461cb7b02a71e3b0235196b018c14cb0025ceaaff8a1dbafd7e638afcd5967af8a7b41af6d8c5faf5a9fbdaf0e09aeaef0f5d7aed96344aecbdfe5aeab261aae9050f2ae6fe540ae6c4ac7ae6524b7ae64b1beae4c6ec9ae2cfb4bae1f5e05ae16f4d5ae033efaade2f753ad8dd399ad821df7ad8196d3ad7e5da4
  | 6, 31 => 0xb98589d5b98347cab97f780bb9695cedb95c6a06b9552c40b91da765b91a75eeb9052ac1b8ff8fb4b8dafa23b8d6cb31b8ce435ab8c390f2b8a685d3b89a7f6cb88aac22b86c91e5b8689b28b841e606b82c8986b82706a8b81e383bb808e08fb7fd90f3b7d16b4db7b2aa92b75a5a1ab73e953ab7312a59b721c593b71e6cceb6f47a6bb6d53026b6c87977b67c6a8bb67a7f46b65dd52eb65a4c58b630f5a5b5da9890b550a142b5497802b5382bc9b527c24fb520d265b51c0cbeb50e03cfb4f894bcb4f847cbb4ee5348b4d962f6b49f4ec0b49eb50ab45c0315b4458a1bb44333b8b42669e2b410b094b3b67547b371f52cb3439a7eb331a1e3b32ebae7
  | 6, 32 => 0xbf9f019abf908723bf641216bf27ec29befe736dbebfadcabeba0b4cbeb88729bea3be1ebe854198be6c6bdcbe54573abe43ac27be3fdc68be29dec8be25fc8cbe0d09ffbe09dd81bdd60437bdbc8493bd68f4d0bd53642bbd338bb6bd15572dbd118863bcfa001fbcc2f2b3bcbd1fb4bcb13f08bcab09cdbc66a996bc64b817bc4b5f59bc2ca6f5bc2b2a5dbc2381c6bbaf59a7bba68f4ebb9c096cbb6abbc0bb5e2d01bb45def9bb19fc71bb178ad4bb01fc30baf57116bae9aebdbad70c82bad14c72bacc0f15baa0bf66ba89a681ba880c0bba39a235ba3142cdba246113ba20e343ba181583ba04a7adb9f40cddb9e25cb3b9c36c71b9b53a26b9a78e7f
  | 6, 33 => 0xc646bd1cc63a690dc62d9f2ec61f3d79c618626ec603f258c5fd5e6bc5b8ecd4c5afc3fbc5adf92ac56c2a25c4b4c39cc4a68e8bc4a2e4eec48a6f80c481979bc46cf1a7c4689420c463bb14c4515030c44de57bc44c7515c419c9b6c3d7ebcbc3d48295c3a3f136c394d8f7c37d1b6bc361490ec338bbc0c325b4b4c3180c34c30f4e53c3030592c2e7d6b7c2d474bfc2ced4d8c2c1dc92c2a07a2ac21b9a17c1f2fb84c1bf03ffc1a42126c15a5e91c12c3111c12a5d94c0f9730bc0f05d21c0d42c5bc0920075c09075edc08e30b6c063e4ebc05fca4bc05b99acc0454128c03ce470c023438ec0182f3bbfdf1ea9bfdcfc05bfd6f555bfc607babfa4fd38
  | 6, 34 => 0xcc16fa15cbdb705fcbdb2f12cbc758cacbb8f387cba50f69cb5932c0cb4ad41ccb45c636cb406981cb3ecad5cb1b90c8caec19dfcaeb9b70cae26c18cad7f953cad2adadcac600b8cab7d73dca9df167ca609c3eca4b3dedca1e5b65c9fc222dc9e6f241c9e0277bc9d4d199c9a23a8fc98bdb0dc95d2532c9326b1ac92bec25c91dc7dbc910f38ac905ddf7c8c74290c8b3e8d7c89d7b8fc89798d3c8652f48c8522c58c848c5bcc8416a76c819d741c81312a9c80b99cdc7dd52f9c7d01ba0c7cef2d8c7c04ba4c7b7b06bc7727f05c761b83cc75974f2c71d2860c704002ec703ba5bc6f3f95ec6b3b62cc6ac92f2c6965063c6960f4ac6864f33c66e9dcd
  | 6, 35 => 0xd203d836d1ea9032d1c5a1a2d1a1674bd199e042d1934c55d15b66d3d15b557ad159f698d14dd1bad142ceeed1192c84d11892ced1148372d0b52686d09a93b8d0765a1bd07275b6d061b108d057efc7d0501900d04cc792d02bffecd0284ca3d01f382ad00fe0e1d000cddecfc21505cfa9126ecf9142a8cf360389cf210986cf1aace8cf150758cf0f81b0cef91dcdcec1abb6ceb01786ce9a6940ce97b4d6ce8d9acace5cc2e5ce4a41b0ce364cb6ce2773e5ce0776eccde9df1bcdd4c751cdd001aacdc5547acdbb4b9dcd867dfdcd324706cd2f9a87cce2cceaccd97be5cccf6d8fcccc8a9ecccc2427cca88675cc9bf2bccc75070bcc5ef87ccc2e43a4
  | 6, 36 => 0xd801b1cad7d9a38dd7c3da68d7a207e4d785cd71d78489b0d76c3ca9d73b93ffd705c0e0d6f08363d6eff21ed6ec225fd6ca5257d69581d4d67f91f3d67136fcd64d8f7ad6381cf3d637c657d634f9aed6302644d5ede292d5d1e85ed5c8ad5ad5c183b3d5bed031d5ba5b61d5ace93ed5a0c19dd57d77e0d56b2780d5304d7cd50157d3d4efc982d4ee2adcd4e6517ed4d6ab94d4c47cd6d4bc6a48d44bb4ded3f8fee4d3e83490d3e5d716d3c23c5cd3c105cad3afd922d3813353d37e4266d3707be3d35bd898d3432346d33935d3d33582d4d3225edfd3173620d3162ab7d30731a2d2dd7551d2d5e1d7d27c2160d273ddb6d24f222cd222218ed221dff9
  | 6, 37 => 0xdd463bb0dd3abacfdd04c788dd006a01dcf91cccdcf34e16dcd70201dcc76830dc9b820edc715342dc68ff01dc6779cfdc3aed60dc3743c3dc09e5b1dc03e3fadc01507cdbff69acdbfcf2f5dbd676e1dbd5380cdbcfd01fdbc78eb0dbb35db6db90fd68db7879f5db6ccb8edb68c271db38500bdb324affdb2d20cfdb2c04c2db1626c4db15b51fdb117a40dafa17bbdaf82ab4dade35a6daac6b09daabe456daa0977bda96eeedda7d49bcda4c90ebda3d366cda214b14da126220d9ff920dd9f9fb5ad9e1349bd9e0a6c1d9c33733d9ac0421d99ed88bd995793fd9852fb3d9549f09d9143cc6d890dd89d8842ca9d840ff80d835bab9d83420ded8160ffc
  | 6, 38 => 0xe2bb9a1de2afef9de29953d7e279bda6e24eeb9de234cb9fe229e74ce2219e20e221046ae20c44cfe1fd7feee1d4cd41e1bbc53ae1a83cb4e1989ce6e14201c5e10d3ee6e0b558c8e0addab3e0a20321e0418885e0130b93e008e820e005bae9e0008df8dfddc932dfd62c36dfa787a0df9face3df64ba70df489b65df378bafdf26ac72df193160df16440adf057114df0422f5defe976adefd2283dec6d7dadebf4d12debe4a5adeb0384fde93194bde8ea111de67adecde6164bdde50c2b5de3ad394de3480bcde1aae08ddffa301ddd9c60bddb87facddacc143dda8563fdd825290dd810b9add79a1acdd791d07dd5896b8dd580b4fdd4d4ba9dd467f02
  | 6, 39 => 0xea108035e9dbd2e5e981d5b3e94b9c8ee947b660e9153832e8dee4fce8d924ece8d72dc3e8ad13d5e886b51de880bc46e85bea04e847e381e829bc25e812f217e7c538c9e7c35f42e7b0bbcce7a75576e75af60fe7378986e7373cd6e71e8589e707d935e705d5e9e6f748e2e6dbe8dee6a1e33ce6842f87e668107ce64a994be62c13abe5dba990e5d55b77e5ab20a7e5a8788de59a4bdce58f2f40e580b87be5460a8fe538e8c2e525bbece51bfb23e510a412e50c25f4e4dba6cbe4db98e8e4c7f625e4c686b5e489e546e4855ccbe45c5602e44faba1e429a269e4194ab1e3fd2ba6e3e6d3d7e3ccca34e35483dee2d96384e2d6b549e2d5c112e2d2f0a2
  | 6, 40 => 0xf1cec475f1c1a7adf1a24112f1a146baf1750596f17035e9f140943af118609cf0ecc01ff0d26fd9f0c9b50cf0c1e3e6f00d22cbefca198eefabf9a0ef9cc95aef8eaf36ef893b9eef7e6c4fef786e30ef597c83ef3b0e1aef2b5663ef12d323eec68136eeb525d1ee9a88e0ee748c03ee676a8eee27e826ee2007deedf17c4bededc79bedc4b2a9edc2abadedc19cceedb6f254ed7d3dbeed64a99bed2f4065ed2150faed04f324ece8f6adecc5bc33eca5a9abec696582ec4582deec442d9fec3c5aacec1cc1daebf3ae79ebe57fa1ebbe2cc1eb9e1ad9eb476736eb32ee0feb28c479eaf0376deaeb6526eae31c76ea8ef016ea7ff3b3ea462639ea11ced7
  | 6, 41 => 0xf80fa0d3f80adb2cf80590edf7b59f11f7ab0fe0f79d46f5f77c84dff75720f9f756203bf7560a7bf7340bb8f72489eff6e7e6aef6e35ff7f6e23235f6ca05caf69881caf68ce74bf67d1b63f652a92ff64991f0f6486229f6277820f61eabadf6046c7ef602324cf5c99623f5a2243ff5885003f57154b1f55cc843f5566b7cf524d58ef4f4f309f4d7c8e1f4ae0c90f49b75c0f446e385f40b6ebff4089e93f3b49f14f3a470abf3a20100f393c881f3803ce8f36996e1f363ec2ef36073fbf34bcd0cf34194a9f33a76e5f2d68140f28d05daf272947bf252d97cf24fb067f23f7728f2365c83f21ab2e2f2193e2ef20af522f1f4e71ef1ef7e8ff1ecd2b4
  | 6, 42 => 0xfdf4a2a0fddde070fdd49245fdc0d074fda5b50cfd80d16afd76da79fd5ba043fd41ae5bfd3b5006fd08e7b6fd03f230fcda6964fcb6ca51fc9756b8fc87a798fc82c5e4fc6696edfc396943fc155547fc0c2327fc0a973efc07ad5dfbfc1191fbe7bf06fbb6d47bfbada986fb964055fb59c84afb536ffefb40180ffb3b3221fb2c7a28fb2bcec4fb0d44f9fb033c92faf7192dfaf00008fac82e30fa8e9598fa861961fa5f5a14fa433b09fa1cc2c2fa0c1d49f9f6e82bf9d24909f9c0409cf9b8c6fcf9aeaa1ff9a8b337f996c42ef9963cc4f9875707f9393ff2f8f3c5c3f8b52b37f8b5277ef8a8906cf8a1eea1f8966042f867a129f84d177af82b2ae2
  | 6, 43 => 0xffdd78bdffb9bac1ff3bb44bff3059c2ff2a9fb8ff240698ff144998ff10e480feff5658fef214f4fef19735fec51e4efeab9380fea970dcfe92ad66fe8ba7b7fe6b7671fe4d1684fe32e112fe319870fe2c9778fe26a5a7fe2195f3fe188e5cfdfcf324
  | 7, 0 => 0x3ea890303ddb4b703d42f3f03ca6f5b03afd081038433e40371beab036a90620335143e0331cac60330b353032ca92b0306fda902db817802d02f2d02c57eb202b9842102b1ce0c02b05e9c02aba4e802a36d9d028c367e02714fc40262b71c02596bcb02590893024b5a41024211510229321f021a30de02137a50020a349501e806dd01e7038d01e36a0e01c3b20001be086c01b60d1501a5ef4301a5002c019f51af019520ef01766d8101608235015f4010015c994401271ba70118105d00ffd44100fb7f9100f8abef00d64fc300d58c6d00cb0f8c00c5aea200bcc88900a8eff1009d282a0095b9cd008025c00078af31006e76c6002424080005b198
  | 7, 1 => 0x7850d3207759451076f88b2076d5b7e073f3580073ef3d50735b008073325e007318e470719ce8206ee887a06a947f10699720b068d4b130682030e0676a0990675b1230674bcee0672c3e8066e67c6065b88aa064f8899064b238c0648b01b06487f4b06465de50644efc80644bf330631fbd40626d89105eb878605eabb9705d2cb9505b2eac505af9a3a05ab6a77058c8cb80585a7d7057fb0bc0567fa510544cdf605406a46053850ae0532d2370512b2b405085d7004f6544a04f5e95404f49b1c04e13ce004d4175504bfe65604b63f170499b2c104715e160451e863043d33b9043502bc04297839041cbc310406a80e0400d1a603faeced03f28e3f
  | 7, 2 => 0xb53118e0b51b6a80b4e81820b2744d30b2284d00b1c948a0b0d46330b0ab8450afaed940ae8e6460ad3b3c10abdb32f0a9cd3050a96e8980a61674a0a5c8d270a4b0a760a3643350a2d480b0a2c0fb60a2632930a1bf75d0a17f4570a0f27a80a0699c10a01adfb0a0147c609f47b1309d41c9d09baeccb099ec7cf099238a4098a34cd0975e90a0951d1db094b711c0945fced092816c20918ed40091660de090b2c3008fdf28908f2644d08f222b908f0fa8708cb9ce108cacfa108c4ca8c08be319b08b89cc7089aa0f8087d4564086df8bb0869cb9a085fbb5f0858d4330841f8a2083591010814753608028ac807f8a01807e435f007a0920907983db6
  | 7, 3 => 0xf342ea80f2b53b30f27162b0f232de10ef98ba80edaafd50eabbbcd0ea36c260e87e5a90e79731a0e61175a0e5684bd0e4dee2b0e4468b30e41de8b0e2bde830e0383940dfa82c30def0c1a0dee402b0de053a40dde4b6f0dd6cf3b0dccdd400db8a9780db766cd0db6ae630daeef0b0dabd4840d8687440d82bf320d6a41550d4b6ee40d47c3920d4180e80d2f75e70d152e4a0d0593ff0d04490e0cf96de80cc68fdc0c9328990c8c5abe0c7d955a0c76b2fc0c7515ce0c58bb520c3025590c2d1daa0c1de1fe0c10da480c0600430bd79f820bcb627f0bb355150bac83940ba8a9e60ba2b5cf0ba04a110b9e8c080b8caf690b7770420b66943c0b5e54bb
  | 7, 4 => 0x133723d7132b161a131b1844130e3cd912e4a74a12dd98a112b621211296c3861288b046128628ed124dcb991238c39c1231c29f1230bb6c1221f70f121e9cbe1205328f11b4999e119a20571194d57e118205e0117ddf40117d4039116a643911514c771149f22211428062113fcc38112d3dbb112ba951112b6c901105c7e31100bba210d730f710c9a57610c7913810c657ce10bdfdb610bc215b10acc783107aeb041064dfc5106203981056c74b104dd56b10391595101cf31010104974100ce5bc0fdf85b10fdb96d80fd15e4f0fc62c4c0fb89c5c0fb372150fa701a80fa21c940fa1b6220fa110ce0f7d0cdf0f5358790f52f7e70f4449ac0f418cd0
  | 7, 5 => 0x16c7550716c4ecbb16bdefe116a0d74d16a0a62f168319a41682538b16803829167ebc1d166f10fc1664b132163d204d1635ced61619d68b161306491603bf0115f52af115e78dfc15c5698315befc2915bd53df15b4c0a715b46e78159dc5ad1599514b15930133158e7f8e1585b9881576c63c15653d6815613a2615522f70154ef378154ed0c314f979f214de37be14c1c47914b895aa14b7c4bd14afea85149a4ea1147387c8142d93f51425a5261419704e140984d714061e1d13fda56313cdc2de13c5bdb513c54b9e13ad7a4213ac2e7a138eec7e138bc72e1383ce79137227ea136abd3a136786d4135f1b8e1357233a1345f108134044b8133bd655
  | 7, 6 => 0x1a2448241a23412a1a181d6d1a12b0e31a0fd8341a0a201f1a0397ba19f8581619f1854419f1274919ed676819d6702619bfab7f196f6736196c97d419657ed5195e4838195708111924cda4191c88071915a6ab19109cc118fae06a18f4e10a18e0f11418b26e22189d877918889a7a1882894118786d7f186b8f5c185ae16018569815184e84e31843d43e1835b139182891b2182077a4181b6ec817fc1a5217ebe64817c0c8c917bee38a17bd685317bc20f017a485a0179a106d17970b6317948f0e178c789d1783d36c17803e9d176707ad175242cc174bd3bc1747ce40173b2b29172babbb172661fd170095b516ec8eb016eb050816d2cca716c879a3
  | 7, 7 => 0x1daf8ff81dabda541daa88951d9a46a41d8c16091d6d20af1d57bc371d4144f21d3526381d2f26441d2535041d1d84151d1a31a91d14779f1d134ea11d030f481ce0dc011cca6f5c1cc80f721cbc6c011cb356241ca711891c9f7e3f1c9e7def1c9436e11c92106b1c857ee71c8277381c7c854d1c7962b61c54452b1c34b3cf1c1b70571c166f5f1c0377111bfc812f1baafe811b9b06e31b8f8cf31b8f4bc21b7ca3d31b7bcb871b77905d1b5aa7ce1b5236211b30be7f1b2d95681b0cee2b1b070ec61b01564c1af306af1af0de741adb9ef91aa0a2381a8dde0a1a82a1991a812e9f1a76b50e1a700ee01a6b10fc1a5d2a9c1a506ed41a4e16741a3f9345
  | 7, 8 => 0x20b14afe20ada890208e6f23206d00e32059852f2051b98a204cfb9c2048e283202d9691202b40b22016bee32011cf641ff8840e1ff483da1fd5f0941fd4e8051fd17d591fcef5c61fce16b31fc1b3651fbbaa661fa9b9161fa3ca1c1f9f1d5b1f9a60091f90ee121f865e5b1f7a48501f72fc451f601c511f3e23d61f2f304f1f2a759c1f1d1a3c1f1b3a151f11e3181f0666bb1ecad99b1eca847c1ec8714f1ec2001f1eb906901eabde4b1e9a33da1e90f7041e85d81f1e835d671e82e74f1e78bd001e73f7591e6e6ef41e6835c61e56cbc31e257ce41e0c97d61e0ab7b81e05f2111dfbcee61df5c4f81df4fadf1df400891dc7c5df1dbf2e791db7b0c8
  | 7, 9 => 0x24924c07247e0a25247d5066245dbecd2452fef1244ffd9d244f7a0a242a74e02422aaa323f2b0f923efb98523e95a4623dff6a623a558352399309c237e86ba237b121b23777eea2371f15e2343ced9233614b0232fdfb72305e8be2304dae022f2103122eebb1f22e36ade22db978322c3e59722c0e07d22b667a622b1a1ff22b12ef022b0f35f228611c72284b33322739374226708832252a77222340de7222a6a2d22272e9b21f0ebfc21da3c2021d8db4c21cfe53d219c09a221701c682165c8ae216307a32161cccc213f76a1212bd532211a35ef2118d8ca21125065210940e420fb4f1320eba2fb20e5768320e1a6c420d26cd220c54d0f20b6d828
  | 7, 10 => 0x2831857728288f9f2821f566281e7a94281da14c28117a7e2802931327db997c27d27a5a27c003a927bf8f0327bc613b27b0b5e32775d9e92773e4862761c81c273c4f3c2737a5c42717c4422709b68a26f630db26f3c2d426ebfa1426dbc0be26d06c1026bd9f6626bbad5026b3ea2a269d04852692df3626893acd2686e1fb267f36832664b321264570c02622312926144d362610be6e25f87f7325f31f3b25c7bf3b25c57f8825c5372925c4c87525a5bd0325a172b72597e269258e4980258b9986257d279f25720095256a0f8e25613c15254ab6f825271dcb25171e072510bf5f24efa82f24e19c2324c8e15624bff09524bc32c924a4de90249ba4b6
  | 7, 11 => 0x2b6d142c2b5964802b411ce62b1b995f2b1859872b08aee72b0375402aff1c0f2afbe5a92ae6ef722ae3339f2ad45f022ad101ba2aca669f2ac5b9242abf74ef2aac33de2aa75ad22a9871b62a967f002a9185392a8bbb892a8037e02a7a04d92a71ab6e2a71985b2a6e7f532a58f1482a4f350e2a3e98622a20277c29ecb9ad29ebfa5729e3d32f29c7eca729c42b6f29bfe79b29836bb1297400f8297019d62956deea294aec2529449d64293af78029354f5d292d555f291f14fd290c46622902148e28ec52fa28e0de6528e07b2128c54331289b7f93289b69732898a3ce287632fc2875d13228708577285eadc5285080302841347c2841265828346bd9
  | 7, 12 => 0x2ebb4bb12e9119ab2e90327d2e8cc1e52e8223a12e80ed852e57191c2e56b2672e4c44592e457ca82e3973762e1f778a2e170da32e1488072e1313d52e11824d2dfd8d012de25a1b2dca65fb2db8ca292db3a71d2dadc47c2da5bfe92da45fb02d9d3db82d9b9f0a2d969e802d7eac952d7454d32d528c3d2d4fa5152d48cd4d2d365a682d0f62852d0b08af2cfd4cb22cf97cf32cf45da32cf0b91d2ceb381e2ce9906f2ce31b062cd20f822cc710002cc6b4a22cbfb75d2cbb319d2cba42b42ca863242ca651be2c9c3fd02c98e8d32c7944152c6a0b732c3a514c2c35d6762c12ac102c002f4b2bd1fd612bc930302bc4046a2bc2ebfb2b9f72c22b93415e
  | 7, 13 => 0x32328c11322c2be6322004c13217679231f3ad7631e20a5631da2d1d31c427d731b52cbf3192b64b316e3c87315708a13146060b31411d09312efe5b311656bb3107d3ae3106a48c30ec4ec230e462f930dc869e30dae18130cc7bd630c5a98230b5147d308f3f3f308ead5a308b8d4b308a8d7e307d59fa307c5741306bc8b9306461c730640fb230563133304e44793044b91030388b12302a880b300226232ff39f242ff0c8502ff00c9c2fe8cc2c2fcef3112fc460222fb4080e2fa75c792f9ebac62f8464912f7c7bea2f5c13f82f2d333f2f14219e2f114bbe2f0e601e2efc30ab2ef501342ef118992ee6a1a12ee11b4d2ed9a60d2ec4ef602ec3c882
  | 7, 14 => 0x3564cd08354c0f9d3545db6c3528cb4435277ccd3512e719350e8d4335017f8434ff8d1634c9d1c834c730bd34c3851934b3dda734b3185b348ee9a3348d354d3488c8fc34824e4b34779434346be80d345c55333445131334417343343baa9e3434cfff34323c71342f5495341479b4340c055d3408359e3403b3df33f8bf9833d9a15133d9204b33d3feb033c385f433b919ce33b3dc6c33addc9633a9acd5337cc8dd33536a9733513a60334a6f3b3344a17a333fecef331102a833102a5c330c30de3306887e32dfd22e32d7e39632d4864e32cc696532c4c0d932c2068732ac8e8132a2983a329a94e1328aacd0327cd224327c88293276ea7c3247800a
  | 7, 15 => 0x39ad638a397c92923977cb6c3967a2a2395f96ae3946c71738f0c30138edfd5c38de45a838db74c438d450d138d2815e38a9e04d3893beba388ed174387cf5323872f208386105133857eca13849e4bb38495668382ec88437f723b837e2cda037d7a33a37cb551837c36f5d379261a3378ac5323776ca73376a4f69376907f1375cfd24375c328c37410a953720ad3f371be021371bd76236f8386a36d40a5d3685a83536817d763666efa4366071743647e8c636434058363b47e73622fc1e361c3936361a875c3612463f3603042235db239335d91ad335d7765e35cfe19435c6fc2535c4726635ac22d835937adb358f846f358d21f8358231293572de9c
  | 7, 16 => 0x3dccbcab3dc8296e3dc651123db743a33da22b0c3d99f5103d71fd593d52ecef3d4ed6813d35d18c3d2434913d1bc8603cfdbc0b3cf600ea3cf4fcd73cdd86b93cd921923ca233863c9e943e3c7eb0e93c7bdb083c771e663c5fea2a3c56aaf93c43a1fe3c1f130b3c0d40173c0964e83c0771773c026b2a3bfbc27a3bcdea913bc2caa43ba453603b9777a23b8ba3563b62a3043b5fe5fb3b5e08753b388d2d3b22fa393b1a4b523b1437703b050e923b02a7df3aefec363ac921463a9deb413a9cdd1a3a8e31643a8916763a8040e63a7a6f103a75749a3a6c909a3a5372933a48df3c3a46f6ad3a4153e53a16705a39e6f2cc39c4a5c539bb472c39ae918a
  | 7, 17 => 0x4171117d415d2d3c41588a44412ac180411842af4115e7f8410ec54a410c628041055e2c40f9245d40e6327b40e406e840bd4a3540b04b7940a9f1ec40a741a840a1669c4087a18d407d3646407c203440765b4d405e5f2140300473400633023fe11e263fd7ff193fd339723fc6f07c3fbcee743fbb12fc3faa646c3fa0ec1e3f9c311d3f96f1e83f7c71933f5fe1ad3f5575473f4ac1ab3f36e8fe3f12e7d53f02c1643efbbcfe3ef2c9303ed033b73ece77203eca76ba3eadf8b13e8c7c4f3e6bc00f3e5e03e83e51fe3b3e4848ff3e41d5433e4191e33e4085f23e3b5b583e3948983e2a98cc3e2548743e209aba3df6acf93df657a43de6cc3b3de456ad
  | 7, 18 => 0x4591ff1b457fa7564566e491455b33364559b20f453113c345256a4c451996ad4514c0b444e4a4f844bd407344b8a58c44b0da5c44b026eb44a79587448795ff447f5f9c4469d34244699b1c44637b7c444b242a442c5ec643ff470e43fd036b43fb9b2c43c7363a43bdd24743b8558143b8204c43a70ae5437e915243665c36436627984347ad1e433fa33f432efcf84313a39c430893264301e80f42fd434042f9159c42f4046d42d10cac42c943f74281d55142708abb425f791b425c01504258c7cf424c63d0424b72b2424092b3422a1c6e4222f01b41fc9b6941eec1fc41c7521f41c52d2841be98b941ac622f4183d824417e42e3417ae7e74173da3e
  | 7, 19 => 0x495faea74943a5414938d5194909972048ed8a9548c22d9b48c10a3548ae4b2648a98b88488b4d574887d501486376754860daab48605666485f7814485e935b485c36034859eb60483de49e48076a214804f0f947e748c447dc3ca447c2ddf347be979047a7eb3a4798a982478a6e5d478a55b4475fa35b4758bef7474faf68473a6d9247124188470c4fde470bb1be4702e8f446f9c00946f898cb46e6672e46da15bd46d9577146c5dd0646c1b2c846b676c446b17d4546a5aa934697f60b468b2a3e465ee988463362bc462e7461462101e5460067fd45f648fd45f3d85945de9edc45d63c9845c9387e45c90f8645b5059c45a85a2e45a49808459b34fa
  | 7, 20 => 0x4e0c143f4df6d1214defa2b84dc1872e4d7b070d4d677ab94d6207e44d5aaba94d5516414d5415874d3a18534d20604a4d1a63024d194e6b4d121f5c4ced57874ce710f94cc0f5cc4cacc4fc4caa099a4c9cd07f4c87034d4c45f4264c35789e4c2e2dab4bddeb9a4bce85a34b9c124d4b7bb6b24b6fa6144b6990fe4b685d854b5a26174b5100e64b2460544b1bef754b167eb04afc9a304ae809a44acf5bef4acd49174acace284ac781234ab175a44a9c663a4a97a0934a6005a64a4cd7ba4a4cbebc4a07ce474a06e3244a058ddf4a04c69849f996db49f1948249e27c2d49d9a00e49c6855349c137dd49bcfc3049b6faac49a0cb71499c20a54975db0d
  | 7, 21 => 0x52345c9d521c2316520b52db5209225152084b2c51d54e5151ccfdab51b23da851affe5e51a7318a5192c0e751750ba651701364514eb2885141b62e51004d2d50fc017750f4e59f50e1299250d022c950cb4eac50c1a5e050af841c509f8ca35073a025506e87d65067d0f3505de6e3504b97f05047705c5046459e5040d64c5008758d4fec4b764fe884164fd1cb214fc4b6674fc12e744fbffb174fbcfe8d4fb750c94fa4e9104f69f5e04f5dc3294f51f5cf4f4280084f28937c4f25ad804f23cdd54f09552f4f03a1c94ef6e5544ed591294eb3ed5b4eabf50f4ea7c3e84ea2fe414e7f95ac4e68e09d4e42b01a4e2ff7f04e1ca4aa4e1a56484e10be83
  | 7, 22 => 0x5529dc495522f610550d9549550bb445550a21da55055c3354f2807b54e0433154c16f6c54bc06ad54b57d0354abc921548cc5b55478803b5466d4b054661f555456a21a545424d35450c5245431b23f542a9fec54226a7654132bd5540efd8e53fda5bd53f6003c53e05ed253aebe02539fb7ea539bb88d5391b86c53857156537f76e6537c49aa53763c0d53756e9b5359b3fb534055d2533d603a532c08b8532862f053272c7c530f7a3a530f681b530dd69552bc8da352bb126f52b8d9aa52b64cc852b2351452ae215d52a0cc4052996d675292b283528cf084527f75fc5271f78f5270ec6c526f455b52631c12525ccee852504350524b30b652368d01
  | 7, 23 => 0x57d412c657c41e7d57a91715579bcc905790cf04578e7901578a7e975789f01b578258d0574a3c07572f6f4b572e378057213a14571a9648571999785718f8f75710d06857106ce856f73cc156f5d9c956f51c3656f3747f56ee1a7156e7a14f56df208056d3c25556cd3b8556cabbf056b41d9756b1551d56ac910056a3343e569fd4f856951586567f370c5648dc9b563a36375638994e563813515633f86a56337c845626438a5618a1c656167a0156125a74560a5f2a560989cd55fdc57d55f8209255f262bd55eaa36555e758a955e3586255e2aca655ca845455c913fe5593c9de5593c310558362095582580355784b9c557784d6555672e1553eb09b
  | 7, 24 => 0x5af3e0e15af33ad65aef23a75aedd26d5aca5d735ab8a9c85a9cf1fb5a96d7c95a7d937a5a757c235a6bdfcf5a656b815a545ee25a3cffa55a2dc1cb5a2cc3f45a2b544f5a24f22f5a1ff0525a1b567d5a06035559fb4cc159f624ff59d8d2e559d36fc359d2e09259cdfada59cb464e59c808ea59c5ddbf59bf3e13599f20be597840fb595af48459544cc15943b1655917dafc58fc5c9c58f9f4ac58f7d5b558e3a88858e0007b58dd2e8f58c7437a58c2ef5958c0f65358bd7e3858b8d00358a7c81058a0143c58871ddb5874c9ef5842b2e6583bc62158304ff0582edf4d582e833e58224c1558119e98580aba22580558f458039e4a57e0996b57db40a8
  | 7, 25 => 0x5e3d32e05e35d72c5e2b0c335e1f89135e1161035e02f9755dfc82eb5df835fb5df32cf65df298bb5dee6b6b5dd366985db7a25f5db26f455da06ebb5d7e13575d58c5305d55ebf85d4b27ea5d48b03d5d470a605d42352f5d2de73a5d1f820d5d0903b75d05a0265d017f515ceb59e05cc7a5405cc5a5c95cc5a1765cb2738c5c90af7e5c8e9f345c8c99095c8704475c7c04cf5c634e8c5c5f8e3d5c4d683f5c4617e25c4539315c2c90b25bf745775bdf82ff5bcd8fcd5bb9c0fe5ba41d8b5b99d9e55b96d7675b8e44f75b78f32f5b7860305b7034a45b5840ee5b4c7f215b445df55b3f064e5b2bfa3b5b26af105b212d615b18ede05b11e29c5b06cf32
  | 7, 26 => 0x60fb4c5660e23c4860df033c60dd8b7660c8f9b360b848de60b6159e60ab036f60a817b660a2f9d2608f820d608a602b6088d7de607f8486606d0e49605c2bfe6059e802603fd012603fc11b603c2675602bde88601d50b9601407686013f4556006332e60017eb05ffed7895ff2ebbb5fdec53c5fc7fb7a5fae7b465faaa4325f83829a5f6e0ace5f6459b65f63a4c65f4dc09b5f3c4a0f5f165cf25f0fe0325f0b51575f084a655f04ab4a5f014e9d5ee0352e5ed1d7c75ed0c0195ebfc50c5ebaaa545eba33625eb798db5eb14dbb5eb0a15f5e8e1ede5e88f3ec5e86d97f5e7b8a525e7132cc5e6d15f35e656a0e5e54362c5e53b0bd5e4e7aea5e3f5ca4
  | 7, 27 => 0x64b3ca60649f79ed6499d334649434126473bef56452eb0d64499c766445143a643c9fe56438425e6435c48a6417ee4563e9d65163d45e7463b72ebb63a5592a63609ad263494b85633cbe4b6336422f633450fe632a33a4631c7274630a53c662d8cb5d62c0cceb62bc2e5c62b9d8a962b5130262adb27b62a89ff7629b960b626f6463625e7bdf6257e3766254d2116245d4796241b5f762415fa3623567bb6231af6862266e7c6224af8a621f90ba621ca6ad61eea8e661e6b51f61cd3b2561c7627361b1a3f561a59074617ef17b616dfee361618e6e615fa30a61597ca76157d15561515b05615159d7614a3f2d613ba4ef613477c2610989e160fd5a82
  | 7, 28 => 0x679b211f67967091677c92b9677670876773c1ad6772a0c867712c076767de4a676629f6675e66dd6756ee6f6742a7d3672e598167287a976722c0136722ad00670425a966f3d22d66e496a666c18c7966aeb64366ae5133668c78806680be2a6678e449667443166673126166704cbc66595d0f664bccff66484c30662141df661f5eb76608fa686603f64965ec5be765dc2b3565da3c0165d9faca65cda52a65ccde6465b9e4e56596e10665949f4b658fd5736588ecc06582d9bf657bce9e6575a416657066836562eed7655c4e5a654e154f65448fd7650bc90d650a3aca6503aab864f1c4cb64ef0a7e64e21f4364dc587464ce772864b7656c64b6d587
  | 7, 29 => 0x6aa4f4146aa0f8326a9e878f6a80edbd6a698cb76a5e2e496a5db3226a440ab26a38ec4f6a3271ef6a30f65d6a2102706a18a62f6a161b426a0822086a03c48169f45ddb69d7167669cd9a8969cae70769bc6b2669b6484569b46fdc69aad33969904ec9698f8f776986998d6985d50269859b2d697e6e456977216c69506ea26930df5d690950a268f56dca68e6746468e24a6468e057d568ca237d68badc8d68b9841c68a3fc9b689eda76689e793d688509b668735762686ef7f16869a10268694484686138b4685a657b6857cbb4684f224c683ff35c6831759e6821124f6802b2e768025c1d67f8c41b67ea980167e8562f67c6495167c5038567a5dec4
  | 7, 30 => 0x6da3d86c6d8340c86d7ee3416d72199c6d60d6bf6d5eb7c06d4c4df16d4297ae6d041d796cfd717f6cf2fd896cee2f236cdf4af96cdc10756cd020406ccddb9f6cca26066cba40576cb455396c936a8c6c9328576c873f416c6b07056c5e9d666c55ce416c453e1d6c4406466c2842a76c1b55e06c0ecbaf6bc3de996bc2830b6bb6c94b6bb1a9576bab9a0f6ba70ca76ba2e3c56b9ca6a46b9b9cb66b73aeec6b6f4ef26b69aeb66b5d55aa6b5844706b447d356b391fdf6b35c0426b3586e96b3017626b298e046b21f2666b1fb7016b145dbd6afd64966aec31576ad963c86ad8b4476ad125e16accd4e26ac5e7666ac4e77d6ac103f16ac0678d6aaf47ce
  | 7, 31 => 0x70e4db9b70e3dc6970ddc82b70cf873f70cbec1270be612170b1858c708c39527084376f707653cd707543f17072aa4770694de3703f2dc37036c48e7032d0ab70176ec06fea62536fe1c87b6fe06a1c6fdad70f6fceca7b6fc727d96fc2e55f6fc2e2136f9d17036f997bbd6f93c2616f926de26f8f93f16f8af9066f86280f6f7dd52e6f7696206f6bb6806f4eac076f43ea976f37aad96f2eb18f6f1b4ff26ef51a1f6eec8df16ee55b736edf7c9c6ecf3bf56ec26f816ebe9f316eb4585a6e85fdac6e77cd116e7696f56e73d1506e69dea16e6656486e3433cd6e09f0ed6dff1bfb6df1abd96de2735a6dddc0956dbdca856db9340f6db48a826db1357f
  | 7, 32 => 0x746d4f6b7450cb7a744f9155744c271274261ad8741f226974125043740c884973e4978d73d1733373c4e75773b0c3c173a9b87d73a86ee773a026d8739f2b39739d6ef2738b1b16737f8d32736b23c9735fe3877334a583732b86d673286417732528477322a3cc731d845a731d798f731187ea72d87a3472d86db472d4aa7572c7a5f272ba3b1172b32c5e72aa5eaa72a64171729b2e07727e079d724243a3722c800d72259868722375c47209e55f71fe46de71f2bb8171ece1b871ec22a271ebea7c71e57b5971d3a02871b4fc9871afb5527194fbdf718fab96717845627162f43971541dde7152b6dd7150a5e4711f3d3071187a807111a5c070e8ab96
  | 7, 33 => 0x7956335e7933923e792e45c27920175378f708f978f4340478ec302a78ebe05e78da634478d2b4a078cad25778b94480789e7b0c789627c6788cb79c7862d6897860e639785ddb12785978f0784d1d8878401125783a65af782bfc56780e15a17806e96477f91bf477ee46d777bd37d877af7d44776e799377496a09773f4b90773f493b77397528771e700576e3013076d617b876d0c1e3768d3e1e76883f0f76790efa766a83c47669dadc766667f97660437575fee2c375f83f6675e78e8a75e68e4475de464e75c014537579e848755f4484753c1a0575374540751e3365751809fa74fd500874e27ce574d9759b74d36e2274bf559d748d27b17480d247
  | 7, 34 => 0x7d6e9ad67d541a817d4a419d7d42df457cf70da37cde0bb17cd8a32e7cb6f0107ca340437ca259337ca027e27c98098d7c85f1297c83cce07c5a9d587c37e6097c34289a7c2e85b57c25b1c47c22252a7c1ebfe47c170efc7c13b1b47bf200327be3a4517bb462e57bb448557bac4d1a7ba229a77b9bcbda7b8f5f297b8055d47b7c8fb07b3302567b2a9c047b2108ee7b07922d7acca4a27aba2e2f7aade3e47a9eb29b7a6bf5b27a591e0f7a578be17a5716df7a552bc07a42a7ca7a3f234f7a2c5ad27a238e5f7a1e93ab7a15a3c97a0d69f37a0b8ded79fc07f679fad49979ef6f1079c81d3079b5a23179af51a7798ccf517984da577983e4767978bf7b
  | 7, 35 => 0x8079bf36806fd193806d496580576af3805199b4805153838050a21c803d6fd2803bcb2f803576818033629c8032d812803070bd8028d8b0802347c380231ba08001c55c7ff270917fef01ff7fb551547f89bf0c7f7cb5047f6c93bd7f68fc7a7f6227847f4a638f7f4922517f42d0247f348d087f2cc9a57f21f4997f1dbf9e7f1a8fd67f189ac07eeda02d7ee26c7b7ede64a67ec15c8f7eb5102b7eada61a7e9e811e7e5eb0787e580d187e54dba47e387f3f7e37c5be7e151cff7e0700227e04ecbd7dec21387debd82b7debcb257de629e77ddb6c327dc7732a7dc1b8877dc1594a7db8330f7db5a8e77da1a77f7d9b80997d87c3987d841d297d80ec7b
  | 7, 36 => 0x8402508683e67b1b83e61f3583dbb22d83cd5cca83c7372483b99a7683b647ca83b377ea83a64b1983a07057839db7c2839af12683996f828394a9d48392ebcb838cae8a8369a809835f03da833e3f828315c732830a5b7d8309165483079e2782f7c97582f711c782e90e8982e10d7782e013dd82cf156e82c9e5be82ba226182b0af5c829ec214829a5eec828b485b826d7433824020ed823fe56f8236f38f8232e664821c9d5a81ac816981a9776c81a2966481976bb081957b3581691102816845138153887f814c09da8130b34b812d517a81227ad18119fa0280fcaa6180fac72880f77d7180f16ac480df4c168096ddf8808a579e8086b7e68084d4d2
  | 7, 37 => 0x87bb51d987b1a13f87ad23a387a9686c87a85dfc878389bf8778745f874a584a87499d308741d9e18738119c87276c6e871dd38d871d0e9a871a86e4870fa2f2870c4c6286dad20986cf65c7869ca762865f7def86515ff186453eb9864345b3863b1f63862eae4f861a5c81860c2be685fefde185e8258b85d0d59085cf5b4385c3ded685c3ca7585b1d8b385aac05485a9993285a3bc0f8598a1a68575445085721f6a856a8c2985579f1585437c8085360ffa8518cbad850c1a6a84f3169584eb872d84d4889e84cdc56e84c8f40284b1beab84ab56d78499b51284959beb846cdc09846480f18449779b84366cf7842aef148428a1a9841ff6a4841a0738
  | 7, 38 => 0x8b34a47b8b33bd8c8b226ac38b04dcb88af91e358af60acf8af2be0a8ae2f1388addff2e8adbd77e8abd6e498aae84038aac706d8a7a9a9d8a6689f98a63458a8a5ac2328a5161848a2f0bc18a1656d28a0a542789fb74e689dea0d689dd480289c6ccf389c21aea89bf680789bf368e8998ffc9896dabdf895dfe568951e6ab894e9e1a8949da1a89469bc48946360789295ab489284873891c2945891a677e89148cd388ea086b88e5caa588ddb23a88c3bb4f88c0ffa388b6d63c888b0dc6887021cd8869664f8852fa5b8850fe1e883ae8648838fbc38833f5518826a0348820d241880549f087f2185f87db306f87d4a50f87d4997b87cfd3d487c24f3f
  | 7, 39 => 0x8f69047f8f2f8aec8f295bc48f1d7bc08edf64cb8ed6728c8ed3aa658ecc8e8d8e902fad8e6a768d8e5c59b08e4b49138e46ca478e45e36b8e3ea3f78e3d634f8e33487d8e24afd38e032ec18de98ab48dbe8b028db99b488db72a9c8d9225708d8425078d7ea7078d7aed198d6006dd8d5c2ede8d3e72748d3bd3218d145d498d11a7158d0a84aa8cfeaa498ce6acb38cd297818ccad26d8cbb13f68cb5433f8ca552fe8c8982288c89107e8c86d0e28c839dfd8c47be8c8c3afb688c39f18b8bf875f98bf16b828bdc7e198bd8adc78bd6858c8bd1e93e8bbf8e4a8bb9cc5e8bb2b8e58ba664528ba432de8b8b8f368b6d2c9d8b5cebb78b55b5f88b52631d
  | 7, 40 => 0x92cbf65192c0135a92a9d17392a4807992a41e06928e55a49289fbce9281b4d39270e19092646ea3923924e7923619c0922d8188922628d2921a90359218c5af91ecb7d991dab36f91d7069f91d39d7891c1f52191b813ea91b629f4919d043e919631ea91869cbe917efa97915985fb91248d7d911fadd9911906419111ab42910eeaf790fdc2f690f7e00c90dc117490cd29dd90bda49790962ebf909436919091e73c908d554b908ca32690830544907998f8907751c8906c0e75906c0573905bb37c9026892b90211671901c386b900d98038fe0cb3f8fd721718fb464b68fa4fb548fa3c7cc8fa1e01a8f9f0b0e8f8cf8c18f86db7a8f7bf8f38f6f7fe2
  | 7, 41 => 0x9644366c96305e10961833bc961568a5960ecfe295feb81b95ebf06295e3881495cdd5a695c7433b95c62ad9959ee858958003e09575de8b9556175c954c1bfa954a07bc954675039540ad16953b899794e8795694e19c7794dfcd9694bebddf94b701b294a73823949a11839493f2d89492ddb29487229194825339947cc7b2947b455e94726a869462e6349441b180943bc5969432b9a0941fa722941f7fc4940116c093da0a2093c41c0193a98caf939588e5938d5b4793603403935cf7b593593a8c9350940a934ff48a934f2dc493479e15933d1cb193384e8a9323bdfe931cfb56930f7bef92ff38fb92fb6e8992f74da592e7667292e53e3792ddd806
  | 7, 42 => 0x99ba47d099a91c4299a4bb02998e521e998dc66d9972845b996bf0539947a0f39944d26b9937be1a9933b1f79926052d991a12f1990e95b298f5fe4c98c6cc9598b61d5698a2066198a0d984989a6e7d98762bcf986e80b79859555f9851bf22984f0df3982605ae98199ee997fd6b5a97e9fd5897e859e297e44fd397daa60597d8f9d597d1cea797c94c8c97b4d8af9781008d977abe1e977147d6976c8913974fe9e9973e369697302b97972ece1e972d529c971c53999716c0be970e6fe49705120b970499b297003c2b96fce5c696f98cc796d8c65396d72ef996d0132196b019989677bd2a96732c7b96598e6896517699964ecda7964d7ec8964c72dd
  | 7, 43 => 0x9cf5bd929cee05e09cebfdea9ceadadd9ce83a339cd5fbe69caed7489c9eca5f9c8009d79c6d66999c6cacbb9c4f282c9c44bee19c420f6c9c3918189c2ced709c27b13a9c224ca49c18686f9c13384c9c0e1c8d9c0945a09bea9eb89bde27cc9bd8f2ff9bd4a9df9bc290909bb3769b9bab3d6d9ba8ca2e9ba41e079b8f6eb69b89171a9b65def89b5bb1f19b5b43f49b5a16b29b53791e9b52b2589b4776929b2dce579b0590289b045d659b0132a19ae939cd9ae8c2cb9adaaa209ad9e68b9ab8455a9aa9e49c9aa006b19a67f3379a5e5fd59a56ee569a4707359a43ff869a399e549a2a447c9a171eaa99eaa6cd99c5d28899c3190699bb987e99baf76b
  | 7, 44 => 0xa072054ba06a0ba9a05bb1f0a057b4f4a04acc1ea03392daa028cb9ca022680c9fbed9729fa9b2ac9fa3366c9f8844ec9f75beff9f72a7ea9f6f4fdb9f67cab99f56ae149f536e7d9f374bf89f31eb719f0c24059efa02b19ee5893b9ed42a8b9ed2f5449ec621529eb0fb5e9ea0fd9b9e99574a9e98d0a69e8fb9389e7bfcdb9e7b41be9e7268429e712d8d9e68ddc59e672afb9e6365479e60f45a9e5912e49e54cbe69e4ff7719e4e53079e469a269e33d4ec9e249b249e1083e89e0ef4d69df4f9a79def74f69deb9d439de77efe9de491ff9ddb005a9daa7bcd9d70dda59d6001c99d4e037f9d3f16bb9d3e30579d3b34c19d17c8749d15405a9d14bd42
  | 7, 45 => 0xa44248d6a43fb11da4234630a4232d48a41a8a26a41104aea403f25ca3f6f2dea3f3bc78a3ecffaaa3dc1d61a3bd8ff3a3b4a789a3ae941aa3a3d1d9a38da818a383bf56a36095aea350c817a34e6e53a32c9765a31b504fa317fe4ba304b735a2ed7ad8a2ceacc7a2b0c866a29fd1a3a28a69a4a2785d63a26fa34ca2669696a25bbc2ea2553695a241a4fda21667e8a20a3765a2066a62a1faa13aa1f62011a1e7ef97a1d18e73a1d11e04a1c22db6a1bcf586a1b60c82a18ed7a9a181de4ca165b6a6a1631c33a14a8c27a14856ffa13bd84ba101dc92a0e18795a0cfbfc5a0ca5129a0c15f01a0b0d0eba0a63845a0a58af5a09c7f18a093d74aa07e6740
  | 7, 46 => 0xa7c1e2a1a7bcea0ea76b4f4da76aa530a7635bf8a73f1f74a73ad08ca737af33a73369e3a72b3a68a721479da7147ac5a6eae166a6ea9da8a6e8ab3aa6d679d8a697208ba685b79ea6768364a672bf8ba66aaf8fa65cb2a4a651e87ea6434759a6375980a623d7aaa6213dcda61f1203a61e7dd3a61c9cc9a60e8feca5f8fc39a5f87e3ba5f380a3a5ef21d7a5da4240a5cc6a95a5ca07faa5bb3035a5ae4bb6a59d7b87a596fabaa54b1580a54714f0a53f8738a51841d6a4fe0e27a4fda607a4f94880a4f18a74a4d4300ea4bc2e99a4b9a5c8a4b7b929a4abf4eea4a4bbf0a4923716a4911f24a49090eca4626ff5a4586718a4490adba4484375a445b28d
  | 7, 47 => 0xab23f6dfab1e8c8bab1d5ce9aad3b057aad1b77aaaaaab15aaaa4cddaa96fcbbaa9397d0aa939139aa7f9e0aaa6547cdaa63b232aa2c2fdcaa29db81aa1ee776aa0163e3a9c2e99ca9c1e05da99fc019a99b873ca9984c37a99385afa9925c3da98ae791a987160ea9818b2da9744f92a9536d8da949e67ca9247907a9212de6a91df0a2a9105c9aa8dc245ca8d0e661a8cf7d20a894d850a88cec01a88ca294a86dbc2ca8697853a862bd1da852c4e8a84a90f6a8442ce6a836e0efa82101fba810672ba80feb7fa807e656a7e878c9a7e5ecf5a7e3b322a7df1306a7de7870a7db6d6fa7d98ba8a7d65a1ba7d19474a7d16140a7d049eda7ca4bdba7c571c6
  | 7, 48 => 0xae43e66cae3d2a08ae2cfb4bae1098f9ae033efaadf763e5adf473f8ade71943add35f78adcd7a96adc571b9adb1d04aad88c7dcad8298d1ad81abe0ad7f7421ad74bff1ad4fc582ad4fb26fad444677ad400959ad1aed5fad13ee5aad09eef0ad0430d6acfdeca1acf6fa26acf4fbe3acebc603acb62436acb391a9aca5b365ac8550d0ac77f2fbac6a27a0ac695f0aac5f1aa1ac5e9f2eac5bebacac5b9ddaac584a90ac497f2cac3db7aeac2bb3aaac139c47ac0f0be6ac0816faabfb59c2abf523deabdb87ebabd61055abd01660abbb3886abae8fc9ab9c9261ab94a992ab6e7098ab65e7feab49c28aab460820ab3a3f82ab36f3b8ab3462c5ab286270
  | 7, 49 => 0xb177d426b165918ab15ac357b158ad0fb1498684b146c193b146b474b1418783b1251953b1200722b11b3480b10a3f49b104e2a9b0e3b6cab0d183e5b0c810ccb0c5e4e0b0c4a235b0bf6537b0a709b0b09a7092b09a21d1b08e7f29b08c3973b08687b5b085131bb081d339b07c25b4b075b182b03b1c5fb0316723b00c731faff56afdaff2652aafedb434afcba3e6afc80178afbef88aafb5dacfaf8ad50eaf8744ffaf81c9c5af7e5c2daf4f6175af2bc6ccaf2514f9af1ec88daf0f6220af0ce2c6aefd9f21aefb6134aedbeef0aec445a1aeba08ffaeb1faadaea402e0ae8e3c58ae843760ae7a07f8ae619b76ae603738ae5232a3ae49084eae448bcf
  | 7, 50 => 0xb54ea20eb54a1540b533f09fb52bb7ccb5216170b51da41cb50eff56b50d9741b4fddd0cb4e4a8ddb4d93367b4d28f2cb4b7c983b49e1f0cb46a87eeb467ab42b466e83ab4603763b448d8a7b442d94eb43f01dbb426fbacb41f3c63b4122ae2b40748eeb403b48eb401a675b3fa7eaeb3c24a54b3aebd22b3a27b62b38cc02db371f52cb34d471eb34c3be7b341a868b33dffa7b3277b73b31af106b3129c5ab30f35e5b2e2d239b2dfd59fb2cdb6f1b2a9c6eab2a50143b2a22d15b2a00218b299699db275c1e6b274a0a9b25c76edb258d772b2466a4cb22e5d43b2178744b1f7210bb1d56b86b1cb87d8b1b2d09ab1af7eb6b1a60c98b196ba77b19131d9
  | 7, 51 => 0xb8db4ad6b8d3c4d2b8ce435ab8b97ddfb8b56134b87e6061b8750d6ab85f75c8b82ebfcdb8110090b80431b8b7da88b1b7d3b0e4b7c0a8dbb7b2fcb6b7acd4f3b7a648a8b7a54ad1b7a1a87bb79ae05fb791c31db791368db760e134b75215e4b749d50ab7491c53b73ff736b72f4b60b72842d2b727b69fb725ea9bb71cebfbb714a43db7141b79b6f40975b6e903efb6e2d1dcb6e02c80b6d603d4b6c4937ab6b0f2bcb6af85aab6967739b6897ce4b67884bcb66db2f5b6547e81b63e8ff7b6355c70b62871f1b611047db5df9bc7b5dcda02b5ca4c10b5b94823b59cf503b58d74c5b58c339ab58b1f69b581834bb57ac8adb5784485b558942eb54f7a5a
  | 7, 52 => 0xbc55a6dcbc50b350bc4e049dbc3b9256bc3788a3bc25d36ebc1d1430bc17a59abc1697e7bc13d5dbbbfb3c7abbf2c5fdbbecc5edbbe6e79bbbdea910bbbb418cbbbb2494bbb9d419bbb4f983bbb129c4bba81d9ebba2f3c3bb92d206bb5f66ffbb49c479bb48e9c3bb389c78bb151e4fbb07f5a8bb07baebbaffa66bbadae47bbad421dfbad23f71bac15411baa52b5cba729db3ba606b29ba5a3a37ba506113ba47a138ba35e8acba246113ba2307cfba0bd188b9f78960b9f6f76eb9a8c71bb9a82248b972cae8b9695cedb9580a9ab954389eb94d0b18b941dd1bb93a9098b9244151b9238bb6b91f90c3b91b911cb906533fb8f461bab8f0068bb8db78a7
  | 7, 53 => 0xc0741789c0716189c06f00ecc05095c6c04efcebc0324461c0290e88c0234e78c0222c96c0210169c019e591c00f909ec00b345dc005c2cebff53263bfd73578bfccba17bfb0bb14bf869469bf851e63bf74493ebf6dea7dbf653cc4bf4ca0e7bf1f539ebf0a5808bef99761bee9f73abed37e49beb8ab0abe9f0fa5be9e61dcbe991505be952dc2be937088be652655be5e60d4be54e56bbe3bf042be29aebcbe22d424be1fbf6bbe16890ebde3f013bdb59ca2bda123c0bd943759bd89ccf5bd5c98c4bd5c6ceabd569d44bd517ba9bd4a5571bd266794bd16353ebd08eb37bd035512bd015709bce0ee17bcc92f26bcbeb898bc878051bc6121e3bc5e3305
  | 7, 54 => 0xc43040dac40ed679c40a10d2c4085248c3f59256c3f04a81c3ebcccbc3e97801c3ddde01c3bd1bebc397b805c39701f6c36b8638c360deafc35a0575c354292ec3379c0fc33155b1c32e9a76c3101f35c2f3dd45c2cd7e57c2c405bdc2a56d3fc29fa425c2680f2cc2491e4dc23da4f7c23b429cc22b5b90c22b236ac2136405c20f561cc2034a76c1fd94bec1fb6626c1d5699ac1c7035ec1c6e769c1c08eb1c1b903c7c1637e35c15e556dc158b17ac157bd32c14e36e8c1489010c1358a15c124aa0ac1212994c11afbe6c0fc633ec0df4715c0b58cbbc0ad9bb0c0aa5d7fc0a94172c0a7fd53c0945a2bc091cb4fc09075edc088956fc086c0b1c07672c3
  | 7, 55 => 0xc8611fffc834c0afc813de98c8122111c7eb9b5dc7b9162ac791c312c77496fac76e594cc76c65d0c75b499bc75ad77fc7309714c72fa268c722d832c71e4066c7147b79c708d5a6c6f6232cc6e378b6c6d9a3e1c6d1766dc69c512dc691b632c673f56fc66cede4c66c1ee5c661e568c654fc98c64e8e22c64c00a3c6363909c61fa59ec5f87b2fc5e58297c5d82793c5b9e35fc5b84604c5aeb032c5a8550ec5a1bf72c58624d0c5712f04c532c1fdc52d6e65c524134fc52094e9c50d9204c50cd850c4f8863fc4f17c22c4e571b1c4d7f9a1c4cf2a05c4b27af7c4a909ccc4a3ff90c49419dcc492aefdc4828b8bc4815fa5c465bac4c45b15b3c43bc065
  | 7, 56 => 0xcc67d89bcc5ef87ccc5e9a47cc4e89a5cc414862cc32a41fcc30f993cc2a050dcc06253ecbdf3f38cbceb250cbcb3c7fcbbcb7cecbaa415bcb9f0c58cb914436cb879ef1cb82d94acb70f0cecb69ce5ecb50d9e6cb4bff35cb349801cb2c1ed5caec2a8ccaea07e8cae3ff00cae0f3d9cadcbb49cac05273caac0d7dca867fc3ca809efaca6a6ab8ca4dfbccca30e3fcca2e9058ca2828fbca23a56aca1ff028ca17292dca06b25cca011952c9f93bf4c9f8ee7ac9c45eccc9c03996c98fcd82c98447d1c96fe6b4c93f10aac939a81bc93615f1c930a359c928a34fc90b667ac8f98b0cc8f8b2c0c8e2cba9c8c83ea4c8954fe3c88abdc6c881fb8ac87c4895
  | 7, 57 => 0xd0d31777d0b92cb0d087aa70d07fa50ed0773d02d06fa9abd04a8bf1d033d5bbd00843b7cff10397cfd785f5cfba9652cf6dd9b5cf5e5c13cf5b6342cf5420d8cf38f447cf26d599cf229743cf1a6defcf0b150dcf06334fceea398ccee27a34cedf9572ceb2842cceb14ad0ce9d354ace96ca7bce846d20ce8368cace7518f9ce6a62a9ce43ae61ce41eb94ce3a6270ce2cf911cdfbffc3cde07ff1cdd4c751cdd100f8cdc8ba32cdc8a123cdc18071cdabf6d2cdabd9a2cd9cafd3cd8134c1cd745328cd4ee83fcd43454dcd3787ddcd359d45cd330f57cd2585cccd20b155cd021b4cccf7e195cce6455eccb5ff8bcca35e2bcc804884cc7a28d9cc6e980b
  | 7, 58 => 0xd3c51035d3b06a41d3ac0cbad39eec29d394c8cad38fedafd3787394d36f0100d36d52f2d36a3b59d35f5289d34828d0d342b7c3d33a7929d338bdb8d32eacd9d313bffed30cb086d30c0f25d30aaa4cd305e4a5d2d82b2fd2d4b27bd2c7c583d2bab13fd2824f4dd27cb6d4d25fdb2ad24ac501d24a5da8d2467e2cd242f8e3d2136e84d20ce479d2098388d1f4f67fd1ecf0c1d1e29601d1c7e360d1bac628d1b3db49d1a0d865d17fd6a4d16ca0bed165cb9ad157b305d1447556d130e37ad130c16fd11efea4d1195ad0d1192c84d11892ced116d8b0d10ff778d10eeb0ed106b24ad106a349d0ffb70dd0ff6571d0fc2f1ad0eed897d0e893d2d0e1c93f
  | 7, 59 => 0xd68847bdd687bc3ad67f91f3d67efbc7d66839a3d65b2656d656c907d64d8f7ad62d8121d61a4d78d616616dd5fe0fffd5d51448d5d1e85ed5cae496d5c9a059d5b41e40d5a576d8d598dff9d57f7a4cd5791cf1d571cd3ad558a97bd553e3d4d5512cccd54ddfcdd54ca6ced546449fd5443201d53d1000d51fedbcd51b0240d519df72d5081364d50030ebd4f8f7c4d4f194c2d4f171c4d4f0f799d4e7b833d4e60e6fd4dfb9a3d4d6b933d4c47cd6d4c1dfabd4b85a33d4b5b732d4b5a9d7d4ada4aed4ac5803d4a7688bd4a3bcb0d470aa0dd441c802d430d163d41a74ead41890d1d4138bfad40806fed3fe55dfd3f580b8d3f50a7ad3da6768d3cbe778
  | 7, 60 => 0xd96bf2c9d95b6233d95402cdd94804e8d9400c93d93d87e6d92fb6e0d9176245d9137c0cd8efac19d8ed43cdd8e5b329d8df48fdd8d87467d8d69c0bd8d63aa6d8cc2427d8c85780d8c438fed8c1f39fd8bf10e2d8bb2459d8b7b395d8af5abbd88137bcd871e3f2d8693826d8686c37d853ee57d8316a54d8291b17d825c4b2d80abb2ad808765ed801ed6ad8006828d7f5b952d7e5e446d7db0a89d7d7b214d7d25a00d7ad4458d7899138d788d87ed7853a34d7806269d77dcf5dd77399f4d76b15c1d755da3cd73f0427d73b93ffd71e836ad71460e3d6f560b4d6e2b88bd6c4d20ad6bdd26dd6b2b35cd6a4d1c7d69eb6ddd6968a6fd69581d4d690360a
  | 7, 61 => 0xdd4c907edd4a50d8dd29ad5edd1a83a5dd193586dd09945fdcff9e45dcb3f3d5dcab9081dca985b1dca82bdcdca3e333dc990143dc9865f2dc8e32f7dc8d6ceedc7f5e9bdc580c1cdc56894adc47429bdc15be7adc13b6afdc0dd699dc0b8b92dc06615adbff3966dbf3b568dbebff0fdba270bddb94eee6db818df6db79602cdb655438db5cce65db5796e8db364d67db31ed0cdb00be62daf13c0cdaec7f16dae88803dae3d806dac79741dabcacbbdab341a1da95588ada868036da803c01da637654da61dd2cda53f26ada50817dda4f6143da1d92b7d9fa4268d9e0ee8ed9cbce8cd9c6cb2fd9c3afa4d9bfdfe5d9b2d1c7d98f9349d984ba31d982c8fb
  | 7, 62 => 0xe1431b74e1410c7ae12ddecce1237b39e112bdb2e0ec0fbee0e4dfe5e0e2a67ce0addcd6e0abb479e08a5211e0864788e0854f94e07f22d5e0783363e057fc0ce04ec53ee01d51f1e017b384e0165a5fe010dfbae00f3e87e00571fedffb16f0dfc91f84dfb96348df99d6a4df8df90ddf541587df4022ffdf292ccadf140ce9df138139df130c3cdef54073dee4c313dee0cbf0decffaf8dec27663deba57b5dea768b3de83b0e3de665dd6de62c61ade4dbcd2de498400de49688cde49630fde41b497de3eec65de3e9d1bde3480bcde265a86de1dfab1de165839de020722ddff65f2dde9042cddc18e54ddafdfa1dd9fe76fdd8af6d3dd8868e5dd82ff5f
  | 7, 63 => 0xe492a484e48f5f95e4844c2be473c616e458c67ce41a242ee414a759e40d6b17e3a9d5d6e3a24f90e398d376e39203bee38f2d78e37e735ae37bd4e1e378c9bae35880e7e356b114e348e351e3412cc1e33a18afe32f3b3ce32ad76de32a2005e3106e12e30df211e2fac3e4e2f59de5e2d89e1be2d1c9bae2d0f16ee2ced7b3e2ba2073e2b50a36e2a3a791e29f5132e29aa3b0e29557f5e2914eb6e28aff25e28a04cae283c095e27b5cc0e278fb6ee2785dd5e27552aee2744767e26c0d58e23a18e3e2364cfce1fa81cde1f74cd8e1f1d1f9e1e47322e1e1222ae1d29937e1c1fa4ce1b9431ae1938d46e187d3eee186202be166b11de1631c54e1476a84
  | 7, 64 => 0xe9430aa7e9429d5be93dfe96e93d90ece935373ae9060583e900042be8e261d2e8d36004e8c7fbc5e881f5cbe8538ae5e82734c3e7e58adae7e40de4e7deeac6e7bc1e00e79d5b38e78f22d7e78ddb80e7751ba4e76c92fde75621b1e731742de72c0a9ce72b167be71705cde7079fc2e6e489dbe6da59fae6d3c175e6c57e21e6b9fac2e67c845ee64c55b1e645392be6343ff9e6341ff9e6318b73e62b2950e60e1965e60977cee6047c7ee5fd94e7e5e6dcd9e5d66b20e5d4d3dae5a0141de59a4bdce57096d1e54da510e542f83be5260c39e524c475e5181e65e511e604e50d18f3e50c25f4e50bc1f0e4db98e8e4c24696e4be9cf9e4a63fcce4966ad9
  | 7, 65 => 0xec83f7cfec7772b1ec6b1808ec6a819fec563e80ec5256e7ec43e29bec3e49e4ec20b13cec19f343ec15bfe8ec127ce9ec0e5227ec01c0ebebf8c03febea4874ebe3e6b7ebdefaa8ebdbf8d8ebda613febcbbe03eba52384eb9e1840eb9304d6eb80d15beb7c0bb4eb77f0abeb706397eb5f51f7eb4ba032eb44c916eb406b8feb3d04aceb2fc48eeb222eefeb093577eadc87a5ead8cca8ead54e4eeacca4d1eab44034eaac3b0bea94d34aea8b3a97ea8af7dbea8706daea50b532ea4e9f6fea4bc40bea4107f8ea3d9d77ea21ae40ea181b8be9fa5532e9e4b65be9e08265e9d302b0e9cb449be9c3c2e1e9b130b1e9a95c5be97362d4e964c3aee94505a7
  | 7, 66 => 0xefa703a7ef95b2abef956c91ef8b3f32ef7db586ef7ab892ef7684e6ef57b8faef444d6bef3a1ca1ef37a9a1ef348db4ef335fc1ef2e9b0fef2e4d3def2c4c96ef19a4d0ef12d323ef015542eef07f60eeeb003aeee8ad45eea09446ee94a449ee8127b1ee7eb29eee576d3cee30b5daee2ae944ee28865dee27e826ee227f97ee1a46c4ee12c54dee1085c6ee0d2566ee091011edf540fdedf34286ed8d83bded7f06eced739542ed6e8f14ed69ac1eed64f41ded59b58ced503014ed3e43f6ed2d3eceed27dc13ed26731fed1fdb70ed19e3bfed148f40ed06602fecfedf3fecfcb614ecf958ccecf6989eecedbf80ecc3d8bcec99ef6dec8da021ec87d0bf
  | 7, 67 => 0xf3501d72f34d028ff32a4c71f3087430f303c3f4f3031826f2f600f9f2eb2fbaf2eab183f2d81a6ff2d802c3f2d2b8d4f2d187a3f2d02965f2ce76d1f2caac3cf2c10465f2bdc7aff2b6aba1f280ddebf25bf616f24ca666f2448c8cf22dc195f21cdc1ef21bf636f21939acf20fcb3bf1ff12b7f1f56646f1e406f9f1da4e9df1d68744f1cfaefdf195bf85f1784439f17420e8f1602d61f15a53caf148351cf1411580f1232c5af1195156f1160c4cf1010e07f100029ef0e4d49bf0d47c63f0c8e2a3f0c49457f0bfb9bef0ba83bff0b9eb6ff0aa7ab3f0857a5ff075dfa9f072ab7ff05897d3f04df3e5f047ce9cefebb838efd50208efb37568efa9daf5
  | 7, 68 => 0xf6b5bc52f689d404f68924aaf6823732f67bfea6f67ab570f6782e31f656d538f642186cf635a2a4f61649e1f602324cf5ff2455f5e47d6ff5c50b11f5b7100ff5a8e5e4f59b1712f58fe05cf5611b7ef5561490f54a0a26f541ce0bf5332badf524d273f517e2e5f50dc04cf5034a54f4fa1d32f4eeb530f4e8dec8f4e4b923f4d2a7daf4b893baf4a1f9dcf49f418ef49b75c0f4898329f488d54ef4782ca3f46ab02bf469dc77f46969daf440ca70f42bd9dcf42435d0f421cbc3f41c0488f416578cf40b6ebff4081177f3e6b4a2f3de57a4f3baeb76f3b28541f3a8a818f3a1f4fef3a1c7bcf39fce9cf396896af3733036f37209e4f36d449cf367d1f7
  | 7, 69 => 0xfb266293fb236d54fb155584fb038421fafd96fafad792e2fac39fa2fabf7c7efabee51cfab6ff8cfa8559f5fa63f832fa5b25cafa33b007fa2bdd19fa25ad8bfa2135b8fa11d0d1fa10fd1df9f2d9eef9df4065f9ac0c94f9a8b337f9963cc4f98630cef964d1c6f9554771f9502422f93ca568f9333263f9208f7cf91f3fb8f91c22e6f8fffeabf8ec24adf8deade5f8dbc959f8bd7003f8b97696f88b2efaf8864311f8806e93f87cc516f84d5190f82e5cddf81aa65df80fa0d3f8037aa5f7f54a0af7c43d1bf79f629ef795dc08f781aefbf7778d82f75eaf5ff75a4c44f7568747f739e369f7228f30f713a9b3f6f63604f6f4507cf6f0fbb0f6da13f8
  | 7, 70 => 0xfeff5658fef2921bfee73185fed6b074feb76febfeb27b25fea4321afe82066dfe8189d5fe7e7e7afe7ddfebfe6ae332fe547aa8fe532f27fe24198cfdfce37afdf17d70fdeac4ccfdccdb51fdcab952fdbecd86fdba94a3fd8afa16fd6ada13fd520fa2fd4eb25afd3ce5b2fd2d65a4fcff4c17fcef48fbfccfd197fccedd08fcbd4b15fcb0afc1fca924f9fc9ea2f5fc8c7284fc7614e9fc71364efc66a6d9fc4b3ca4fc3eb1b8fc3b048bfc38425bfc24ab7bfc03fac2fbf76859fbe92245fbccff43fbcc1debfbbf59a1fbbcb1d0fba57992fba0428cfb9c1d90fb88fb78fb88ab3cfb70adb3fb6b568bfb6ae381fb62f4eefb5e8f05fb504875fb2e4632
  | 7, 71 => 0xffff0634fffc5d35ffed18c5ffdc7f40ffbea528ffb3f673ffa8b529ff8d1325ff8a056cff88b94fff6b706aff640b3dff4da10aff4c4dd0ff4a5af6ff3d1588ff123350ff0402b5
  | 8, 0 => 0x1101c9f510eee49c10dfc44d10af5719108a8de8106602d20f88aeee0f52f7e70f1c517e0ed133ec0ecd7e060eccb7400eb2ba8a0e62c7b30e532e160de1f81f0dbed9ef0d359d660d2e3d660cda57470cc838990c9500f20c11c00d0c0c577e0c041eab0b8bbf6b0b5e54bb0b203b970b15b6280b0770120ae68dfb0a9f6c030a5133e10a4a180909c8d28f093db6800907828d08cb2a3508719fb80858d4330801277907f0d02407a389060790ca2a07852a5a075d3abb06d33f7406940e550626d89105a02dba0451cc9a0426a54103edab4903e572760346c6ec0327c54502f5fddb01b8a8df019bcd0d0193adbd01737d88011dc737009cec3f002f4827
  | 8, 1 => 0x1c9e7def1c91f0b51c7f660e1c1160c61c02e4e51b96e8611b54b30e1b3be7891ae554351ab4d5741a52295d1a51558f1a507ec01a4426601a3039c419edd2a919e4b47719b15e6819959b0d19728323196939d2196926bf194eea6e1917953718ed5c0818b98c20189246be180f157b17c2485d17a9689617948f0e178b09961742223f1741648717289902172371541703b38d16c885cc169f5cd9167ebc1d167506e1161ad833155b070714f312d4147be17a144456111439cce4141f8fdd140ddc3213ec0a33133606d912fd05a512d88d1712cd736512c7ac7e12b53745128177ed126ac74e11f546a611c9fc5911afac1a117fcfcb116093e1111d5c61
  | 8, 2 => 0x2dbb214e2d7c3bfb2d6782ad2d2b64b72cfda1512cf45da32c9d909e2c33b3742b7a0cc62b5379482b3aadc32b384c952aa950482a5066c529ac839628f2496d280d857f27d93e0027928aca26c74c0626b6092926a1805b2639e61125e00859259565192563fe1924f1d90e24c4815c24ba3ed6248349f2244d7067241a19e7240356ad23fc0e4423f62a9c23bebf2123937e852238b79e220a9a9b2205790021f40ce021da3c2021d460ea21b44742219525c6214b2741212bd53220bd10b42085ba6f204508b51fd5f0941fbe639e1f505e561eb180c41e21c84f1e08fcca1da3c2791da0f8bb1d9a46a41d8af6f41d43fbd41d42c60e1d3ebfa81d0c6125
  | 8, 3 => 0x412582f040f62fdf408d4406403004733fd89f2f3fc0243e3f9ad3953f521ef63f1911403e22f7d83e0da1cd3e0800243da3a9703da141243d9f9c853d9cd9ed3d88f5423d7b1e3a3d0bb5b13cf2ea2c3ce7d84a3c79d3023c5cd0913c0f54cb3c05e1c63b9517d93b8c25f93b6b92a33a97ffb83a4a87f939dbea50392a12193889bf72387f886f3860df7e380b1a5e37fc88ca376a4f6936fa74a836aa1577368f6cac36209e1535e8537e35db2393352b3a5934d1c21a34bca48e33c0c90033ac494933833edf33740dd13354954533513a6032c96d1e327c9e7a3265f79931b30d7c3116eaad30a6803d307f0a6530797d6f3069bd2d2ff1212a2ea7d59d
  | 8, 4 => 0x5046c442502df8bd4fed6a864f85907a4f4e6d214f2308104f1c75a54f01e97c4ef5be6c4ed13bb34def43ed4dcff4e94d90f8004d2f3c8a4d2e4be94cfebf194cae6cf64c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc54a1cb69d4a0c99e049e5240849dfd61949d837ae49c137dd4937a4af490e14d748be36e9482cc71147e5621747aec13b479295b94749554c470ecdb246e757da46d9577146ce9687465f78f845c57163458b6160455fb1d04541e848452de031452bb7f644aae8624488eff64433319843fdcee443cb072843a4cbbe438a0115436b49e5424b4c7341cd32dd41a234a6417604ab414c6349
  | 8, 5 => 0x61318505611f665760c081b760bf4dc96091d258604bbc7e603ddda460364b426013f4555f6ce3e65eec2d245e0ed8325db7a25f5c5597f65c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac5b1760205a910ab55a5fb99559bf3e1358c7da5458bcfd2358652e3d56cff38d56cdce4e56a65876564fc878564cc3ef563d6c9d563a36375619d07f560409b255b00d5b559741d6555e780a5516b86d5514da2a54bb11625400b90d53fc1e2653e9ff7853e3298153ad13b6538ed0be533d435d532569085310cae852e2f8d752d41b94526f455b52377d0751f0701b51a2f1b551529dc45123e01950d632f750c1bb7d50ba5f8b50a840dd506e3a1a50596092
  | 8, 6 => 0x749f06a7745985b3740279ad73f742fa73793d2472f58c2c72970f857278be20724ff73c71801e44712a2db970e422b070821968706ffaba70694de3705b213270519bba6fef2b266f1f7e7a6ebd78496ea4acc46e3ca8b56d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26bf5ec266bee9c076be3cd786b3d020a6a75398c6a314b076a20792e69fc3c1a69da45856999900369904ec9690b8184690b0d396874221a67e36ec2679e3ab86722ad006716b473664b1a33664a2e4d6640f86d6608c41365be9174655be55d65508c2c64ede01564d6e24c64bb1a6863ff7f4763e033f763e020e463ce023662a89ff7621b7fc5620d6f8d619f6a45
  | 8, 7 => 0x8513d73f84d0ab2d841693fa8402ce3784013fe783b31a7d838f9fac836cb1a6836a9b7e8319913682fc96368260f229824ebd76821d710e81a2fbbd816c4ed881691102813745fe8130b34b8129707a8128f3f38124f5e7807372d0805efbd880067e947fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e4db8a97e2a903d7dd6920f7dcefbd27db0481d7d57e2b57c40e7c27c1b05047bdc910e7b7c8fb07b4367897ac297f57ab727867a7938dc7a5bb7ea7a51c30479ff8fe9795af53878ba6f2e78a93579779b444e7774f1d576e1ad9c76cf8eee76b73a4776abcfae76a6ae137673e45e76518918764401fc75b7bbb075a33707751d0c7d74e1c74f
  | 8, 8 => 0x9452b81d94213f909408740b9406f9df93080b4c9301e1e192e1305c92bd460992a9353792953efd928a05769244de8392427637923c767591ffdd0791869cbe915051969097011990943691903af60b8faa1b9f8f9730f68f95124e8f87e3d58f66a91b8f0950aa8f0252678ef8c9ee8ed4acb68ea1b5b78e5c135a8dbf9f568d4f66ca8cb80d3c8ca877188c90870c8c5ba5cf8c53b6888c27a7848b9a7c8c8b659dc48b3625d88b1d15ca8ac1d3288a3f96dd89cc6f6c8911bc2488f2ca4188c3fb8588a3b6dc8899f1fd881c49d687a84624877f470c87263362871dd38d868acfaf868841c1867440dc8646d6de861b4d8585b3ccb185823cea857f3777
  | 8, 9 => 0xa156df12a12b7e51a0bdc985a08ce91fa05927dda04f7c21a039bc45a022680c9ee8568d9df24a1a9deb9d439de491ff9ddb52d89dd97e959d717a869cf9c3bc9ccdfc249c4ff64e9c4dfd449c26fc249c0a3ca09c08a19f9befd61a9bed4a379bea8a5f9ba44aeb9b8b7f669b4c7f429b0e75849a8d182a9a80d3c49a7af97c9a00e6e399f9d8c399d4553f999e3acc99661cd8991cda3d98e639c898c8770b98a7fe43989ed4679839f57d97de4ccf97b7adba97941ecf977c745d97181da9967edfc8966e67f096608734964fc4fc960bbbd995f9626495ed985c95b97c5095a70165958aec45956af0e495546bd09542aab194ea215094dbd1b494acc952
  | 8, 10 => 0xb3ef6d88b3c7f7b0b399a266b35ff266b275c1e6b25ec8e9b1f1f8aeb19f34c8b1838f47b158ad0fb14a7c74b141b29aaff87daeafabcd08af7aafbbaf1d0a4eae5dd3faadf473f8adb8d1c0ad70b361ad48081dacab5189ac584a90aba98afbab8e1314ab858806ab7128a0aaea7c7ea9ffad1da99d0106a92e1f67a91c00b9a8fc3611a8f48ae1a888922ba7d65a1ba77db8c7a7787976a7697e48a7420870a70cc526a6bea662a651e87ea64e8b36a648124ca643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da5937c4ea57263d1a558841ea549f6c7a5312b42a4c9dd97a451de4ea42a80b8a3dc3944a3d3d878a3bebdf8a26835d3a203df1fa184c90d
  | 8, 11 => 0xc77d5d96c76b3ee8c74aa3c2c6dc9e7ac6579413c6457565c613a061c5ca4838c5af49adc58557c3c5825014c5547d17c52d073fc4cca2acc492f2f4c3827a75c33bcbb0c3101f35c242cba7c18ac36bc169a7a0c09467eac08ae272c088584abfd6d0e9bfb0bb14bfa320febf942fc8bebd2cbbbe769f18be2c3e52bd95ab3dbd880469bd541193bc64b401bc41653bbbb7e986bb5f66ffbb553d6fbb389c78bab4727aba7a062eba53eca2ba2b822db9fc0058b9c192a0b9a45e1db981579cb940c30cb93140c9b9046fc8b8b93da7b806c79fb800f691b7f96484b7acf0edb7794bf6b750509fb6e02c80b682980eb5c668b8b536f93db4f847cbb41a71fa
  | 8, 12 => 0xd6a4388cd69e5019d696775cd676da41d6494dafd6363344d5e9694bd58f793dd544585fd50030ebd4b4a79ed45c4130d45050ead4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2b37aa2d271ba71d23eabb7d175aa0ed118e234d111535ad0c3bd27d0bc3a17d0ab1f49cff609b7cf7791e2cf54f589cef2f817cee4c42bcecbf8a6ceca0d03ceb7c1d8ce904c00ce16f6e3cdef810bcddc3d11cd79adfbcd52d7cdcccd458fcb884e68cb694c08cb5da1a9cb41d630cacb121cca965058ca94fea2ca8c625dca5896e9ca1e5d15c9ad816cc98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c88323f1c87c4895c7fd48dcc7abb727
  | 8, 13 => 0xe7125d9fe6f9921ae6c3db03e6a45857e68b8cd2e68136c5e6527f1ce64eaf5de5856fa9e5685c65e5563db7e4ee680be45de151e4386609e3cc9162e3a3bb46e3412cc1e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee173acfee157c57de0b0bd65e07b3ab3e042b81de010dfbadfcb65f5df5c7d15df0b1436dee0cbf0deae0fc1de9c7c68de7c5035ddf5fcc6ddb2f137dd44ebefdc851221dc5b1b28dc06615adbff73e2dbe0235adb7c6105db747efcdae1e332dab6ff36da70651bda5e734eda1ba67fda067d68da02dafada025fd3d982c8fbd963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7c1c93cd7a6873cd753c3f4d6d37c15
  | 8, 14 => 0xf6a010b9f63e7977f5b49804f4ed8e48f4b6683ef46969daf452118af3caa704f3c7c4c5f36e4cfcf303e5cdf303c3f4f2bcd50cf29f8f19f29bf981f28c5bebf26d989ff24622c7f2084b3af1de1c4af1af9c79f198da04f179c596f0715766f071128bf029aa86efb5a3deef2e4d3def1c2e8feee8ad45eecba126ee9b0dd6ee9a4055eda65fbaed876edbed71f1d3ed69ac1eed6973f8ed03ec8beccf062fecc677f9ec9f0221ec01c0ebebf3dd49ebeba476ebc5bbfbeb8687baeb7d2b56eb6b0ca8eb5bd121eb5881baeb500845eb373cc0eb1c83beeac36ef1ea5d0618e9f6ba3be9e3dfc4e9b88a37e9a376e3e95ac8b5e8f3ed30e8a9e5dbe76e1fb8
  | 8, 15 => 0xfffdfc59ff89d50dff33d146ff257e59fee73185feceb7ccfe5a0e72fdf7bd66fddc089cfd1304b1fc4e4806fc453af5fbd97b37fbcfa734fbadfa39fba0a51cfb8cf931fb7f4ed8fb3c38d9fb1f7172fabb6945f8efc2edf8ec2452f8d1a3fdf87f3071f8437cc5f8350b36f7fa7a3ef7e5a0b6f7e1aeb9f7af6be0f7a272fef779aaaaf6b22f67
  | 9, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc68acfd0c43bc065c02871de9437159c8ff96af68f8b65ae8302b3d677cbd18269904ec94e31041e44efaef6448b58423d084ce7196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x32a800046000000000018414008618001180001954300630200218a21026040000816430c080000000070828000043012202001800a00c6000000081030814006c102801800000020410206000000810240c0020514300c000000102601028000000006104001b040900600000000c2048140000218201010000000000003e01b20b10a8000000081300828002a980011800018c404123000030062a1860400000c8008808aa4098001200404c0050064008e1800a00c80055404c0009000aa8c18001200204c005006400
  | 1 => 0x2808610a6040001816430c0800000000000200000000811050000086004404000008132080bb28202c82a0000000000c81040012a8608060400460d5018c08004090a601800001541006302002306a1026040000000210410000019003101001013000630000000000000120031054008c080000180409028011830006300000000000000c000550c018c0800001028610100015310063020021a860046040043040028c0800c622a0318100095450c43020021860014600003250c008c080086080031810000000081101
  | 2 => 0x1aa8600c6040020500300c00004002803180764c8058c9400000008600c404000010143080800408280918000101050123000020260014601d93101631500000c0a126018000104150023020020260004601d943016325000008c180051800010c0080a302002020298060000204c0010c00008602c4098100085430c030000230600046000043002018c080002a28601800010c15002302000000000000e00000d02108100086a18031810005540002300001928600c6040015480008c0000001028010300000450c8202
  | 3 => 0x32a86014604000010c0288080086180031800010d430403020030082a18604003250c100c08008628064980000400590c302000b00b2186040000000028410000019042102000003510820200102861806000040485300c0000002186410100085450c0300000000000001000204c0018c0000002180710480101204c030000000640804040036081048c000000292861010010c0180a302000000b21840400001150288080000000000050011835081300ec9080b10a80000000000384100086180021800010005006300
  | 4 => 0x8a81c4140000114214808000000006082800003250c20200000000042080000000430408000000040082000d821402300002306281c6000000000310414000018207101000003050c20200000408244040000000430424000022a031010000000812202000000000420a00214d4048c0000000000000080000010022000023040980601d943016435000004098005180000814300630200102600046000020405300c000080980021800008130012300002186a1026040000000000014008c18002180001805150c302
  | 5 => 0x2180b21a6000000000018428000010205101000000004c105000008a01c404000010c00880000001a8429010000045081202000000000420c00000020488000000000090830019432412300000000010220c0045406038c00008600c05180001182140e300000000000000400068d4214c0000002100110100000310122020000000180208000009403880800001026010000000204062020010a010246000043016214c00008c19207180000002040e2020010a0101c6000036145420c00000022a011000000000104106
  | 6 => 0x6402440400000d404880800002028010000000104c4202001928600460000214d4204c000000190401020000000012109002320b10a6000000000028424000021862101000000080a200001b20b20a60000000c9320810008600c0718000000214c0200000002081c41200000d5028808000000062085000000500a202000000001c214000000a048808008c10a03180000000008110a0010a01014600000011503880800001aa0310100000205002000000064a084040000000038424008c82c60980000d850485300
  | 7 => 0xc402880800c0192861810000045041202000000019020400314d4214c000000208011010000043081202002306a10a6000046494038c000000004051010000005901200000006a10a400000008541080800c6202051800000035081202000008000840000650c1048c000000000030830000035402200000000b102404000010c10482400002100710100000300022000000084a184040000000310410000010264901000580280e30000000a0a10404006550c038c080042a18011800000035412202
  | 8 => 0x32886824600004350c008c00004aa18071800000005904202000000001421600614c8038c0000c622a071810000041040202000008a1024000000141210808000002c86104800d90588530000132030246000036416204c0000001028210100000400022000000086a184120000141430808000021064101000005008520000000408244000000000320424000008286104800001500e202000002a804400000000a038808004a990621800010c3508530000000629884040000141410808006002c86181000003200a202
  | 9 => 0x1b04a882600000180a048c00000018005100000002000620000000648044040061508038c00000000c0910100000450c4202000324a01c6000000040018808008602c64980000c8058c93000003442824600000010d430808000029884901000000000210a000002002440400000c8008810004c82c42980000000000a1020022a861806040000114314808000501c091800000051081202000004001c40000000c903880800c021a8618100000000c010500000860144120006854028c0000000080910000085430c4300
  | 10 => 0x8a1824040036141420c00000100c0718000000324c820200212840046000036085018c000000202071010000235012300000008610240000000c0010800008c182071800000603812300000008000c4000000081200800000000407101000000180a2020000084a10404000010d0088080000128071000000a058853000010aa620a6000000105430808000102c861800018c4140230000000200144040006454038c0000002286010000000058c0200000008081c400000510c038c0800001900310200000000c010a
  | 11 => 0x22a4281c600002150c038c0000001a820901001150080e30000000608144040043002038c0000ca102091800000000010106000002001c4040000105410808008a81407180000003250c2090000080a184000065085038c00008a1a842980000000080e200002306080c60000460c9008c0000c622a209800000043041202000006080c4040041504038c0000001a80510100000054062020023062804600002154c404c000000000070810019431412300000006200c404000011432480800c2a18621800000030412202
  | 12 => 0x4a8804040031016314c000000082051048000041006202000002a0144000036085028c00000010a421010018c4540e300000004a0244040006945320c0000000828210100195430c4300002180100c60000000161048240064a18031800000053101202002180501c60000000d4204800000d2988298000000504c4202000000a81c4000000100038800000008209104800003150c202000000a0144000000006008800008602c64981000d821412300003188a90a6000000000214414004202c42980000000000000d
  | 13 => 0x1b04080c6000000005200800000019209101001182140230000000000242040041016414c000000208071010018532002300000000000c216000694c404c000086a18031800000015012200001320301c6000000081310808000012a01100001843250c300001b04290860000000d020081000001a884104800003548120200000a0990404006540e048c080000200601000011905881300000008601c40400000d404882800000a80910100000214c4202000004280440000000d41048240000208051010019421412300
  | 14 => 0x20020c00000c0200800000012a621010000045481202000002a004404002140e048c00000d1a8409800000001812200000000301c404000080e048c00004aa18031800010c0080e302000008680c40400430d4204c0000000280910000000430c0200002320b21a600000000540080000002020910000115430c4300000004081440000000c9028808004aa1807181000000100e2000001c6a02460000324c8008c00008618005181001944140e30000000070244000000080008800000019203101000000500e200
  | 15 => 0x218010146000021484038c00006202c86180000004301220900000070244040063105410c00000000000005800001500e200000008610a404001510c038c0000002026210100000300062000000403014600000010102880800002180210000002058853000012a861886000000101300800000002c64101000c5430c4300000008601c4000000101018808000010202100000850280e300000040501c6000000002018808000100c0918000000404122020000080814400000014c414808000021a051010000635012300
  | 16 => 0x2304080c6000045514038c00000302c861800018c4140630000034a2a106000042508038c0000002020210000185350853000018a620246000065006028c00008a1a8409800000043002209002304081c6000000014018800004aa18601810019503812300001b040814600000000042040800c221a861800000053101200000042a0146000000000420424000019005102000004000a200003288081c6000065081038c000000082409048011405885300000006208040400000c12048080042a2a07180001191500e300
  | 17 => 0x1aa6a10a60000000c1300800008602c8698100000215012000000040a1a4040061508008c00008c18a6218000000014c0200003188a9026000000114320824008c1920318000185320c430000000429024000000140314800000101409180001153200e3000000020a0241200460c5018c000040a186018100000404812000032a8601c60000000c004880000c620203180000000100a200000146a0246000042508018c0000629880518000000058c42020000042990408000000a0488000000208621010010c0280e302
  | 18 => 0xa020a400000180a038c00002a8a8071800001a2140e30000000868804040063105028c0000ca99062180000592500e300000008a08241200324c8018c0000001000210000000324402020000042a004000063105048c0000002284290000119058c530000000a01924000000000204408000028a861010010c3100a3000012a4a01c60000000c1410808008c82c6498000000048c820400000620044040045494038c00000021005101000005050c2000000080902404000000003842c000000000006000d405885300
  | 19 => 0x100c400000010c02880000001a8091000000025406200000008400440000000164308000000298829000000000104102000006480c40000000000104000000182051000000041406200000006aa084000000000048400000021860101000004350c20000000002122040000000324408000010a0710000000514c8200000000020821400000c9320800000010a42100000002150c2000000082a0840000000c5430800000028a8410000095430023020000042824400002050c038c08006c82c8098000195430c0302
  | 20 => 0x8a90a400000000030440800001a803100000000180a200000000021a204000011432480000000000108480000430c4200000008a01c400000000020440000002286290000000000401020000064a184000000105430800000020a0710000000254c42000000084a104000000095008808000012a07100000002040e200000000301c400000010d038800000022a07100000000001210a000000501c4000000000400400000010a0510000000000c4102000000b10240000000d54208000000000010810000000006102
  | 21 => 0x10020000000851048000000218429000000030402202000004a0044040000000104424000010807100000003500a200000004a00c40000001040388000000192011000000000006100000006280c400000010c018800000010a0310000000450c1200000000020220400001152048000000000868830000000085102000000b21a40000000c130080800001900710000000000c5106000006281c400000001621480000002280110100000314c4200000004080c40000000c10488000000000600800000043406200
  | 22 => 0x8a9884000000000414408000019205100000004140a200000000018220c00000004304280000000800850000000084102000000b19240000000c9048800000020a091000000040500202000006201c40000000c8300808000010a62100000003000e20200000868044000000080038808000018a051000000020480202000002a81c400000001641480000000000708300000454c920000000a0a1040000000d51048000000212011000000035002202000006282440000000d521480000001900310000000214c9200
  | 23 => 0x628044000000015038808000019007101000004200e200000006202440000000c0048808000018286100000000000a100000008480c400000010c10480000001820310000000058c1200000006a9084000000109038800000018207100000004000e20200000808044040000000008400000022803100000001040e200000000018a2040000000434428000020203100000003200220000000000a020c00000c9038800000028a86100000004340a2000000000082204000010d038808000010a609000000043412200
  | 24 => 0x212200000000043040000000006208000000000c9100000000a0244040000109008808000022a62900000004240e202000000b18a4000000000038400000022a2090000000204c0202000004a81c40400000d5204800000012a209000000000101100000004080440400000c831080000000820510000000504c8200000008a9824000000085434800000008209100000004341220200000a090a4000000105214800000020a01100000000500e20200000620144000000108018800000018a42900000003000a202
  | 25 => 0x100102000000020a200000000032040000000008408000000000c110000000001002040000000210400000000060081000000010d100000000018a20000000001044000000000428800000000104100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x140400c0200400
  | 5, 0 => 0x781d0301c06c1a0640c0601105c0a0581505013048110400c0300f0380d0300b028090240801c06
  | 5, 1 => 0xd033030320c8310c00c0bc2e0b4110b02b0a80c0a42809c16050260440c0940a09023088210801f
  | 5, 2 => 0x281110c0d05842104400300e0fc3e0f4160443c0303b0e82f0e411030130580c0e0370d80c04435
  | 5, 3 => 0x14c38148111445013c14138111341e0384c12c4a0f0490444804447118190440c114160303c03044
  | 5, 4 => 0x110321780c1741e170380e05b1680c050440302d04c20028590301116057058560640c1540c1500c
  | 5, 5 => 0x48690b4090283a1a01119c0a19860194131903b0641c054631882f0440c03016184381805f04419
  | 5, 6 => 0xe8780443c1dc361d8541d4740447303072058340cc711801e1c06f0646e0a86d1b06b1883c1a816
  | 5, 7 => 0x2148420c2d208160800c204162007f0e87e1f41605c761f0161ec1116c190300b02c321e81603079
  | 5, 8 => 0x300c0383222c190588a104890408821c0e0e086
  | 6, 0 => 0x789e2749c0f09b0302b268990303c2600d0f08d25c9625465250932480c244292408f2388d23019
  | 6, 1 => 0x30a00f0ad064ac2080c0303c2acaa0e8a9290a829ca6080a50e01e0f07e208a428ca2284a027c6d
  | 6, 2 => 0xa43c2dc8d234822d8b5208b42bc190cc380303b0409d2ccb21948d0e00c2c48d2083816cb02bcae
  | 6, 3 => 0x310c3308aa234c12741e0acbc300960f00c258bf0308d2d4be2f4bc2ec20078ba2e48d2e0b62443c
  | 6, 4 => 0x33c8d338cd3300c27c0c32cca030a00e0c90bc3806462234a13200c31cc620cc50ac960287e2080c
  | 6, 5 => 0x2f0962cc90358d5258d434cd2190cb2bc0c0301902038344380308f310d00c8a40f02f0788d0300c
  | 6, 6 => 0x1b40c378d73743c314dc2b038208db368d90acd82580c250cd208322cc0a2e03c270d72588235066
  | 6, 7 => 0x248e90bc0c378e80f0e739896064e5234c229c920a48d030e40400c264e33888d198e13809637c3c
  | 6, 8 => 0x3d49f3d0f3320bd208f00f0f23c020258f1030c8188f00c80c258ef0643c3b8ed030ec3a0eb2dcea
  | 6, 9 => 0x40d02405000c8b80e01e3fc2b3f832258fd3f0d8100fb3582b080fa3e40c0ac3c3e0f73d89d2901e
  | 6, 10 => 0x3c10b429093080c421072cd062ccaf23419188d7065050f0a0390650308d2b5042340c0302b0648d
  | 6, 11 => 0xf03c32c0c3282b26c0c234c80640803082258af35c0c0190f4380c16d0d040194303c41cab3e096
  | 6, 12 => 0x45c0c0f11645438450b31f81e0e03c2089644c0c32c8d2ac8d4483c208203fc8d444964407e2aceb
  | 6, 13 => 0xf0b70f48d4689c06419234af030f0450bb1d80c464a00e0c80c88f27c1e308963349a3d42b3b518
  | 6, 14 => 0x4883d0301903121480df47c3b030992f019234990f11e2c0384749c208af0f07e0f11c428b70a51b
  | 6, 15 => 0x309a078e84b4191f90e2cc9e0e12c248920f03d4ad2a25929335280309649d260308d0792549123
  | 6, 16 => 0x4dc3d259364d40c20882030114d13327420284ed2ccbc4c8aa2b8644c4984c03c1f92f4b8382582b
  | 6, 17 => 0x189440782b0a5432b5425040c189404fc0c4f88d3ed3d4f13b4e8b3188824e40c4e0b80410048ced
  | 6, 18 => 0x603d3393003124078e32514725946030d833038434922d8c826ced0303d0f09620c674a5452dc38
  | 6, 19 => 0x53c1a3589c258cb234af0308f5380c5340c3c0af0514c2354b0e0cb0f0af5287e3288f0408d52548
  | 6, 20 => 0x1d8922cd583c1572715624006194af555540401954c3c0e020031520309f03151041503fc920f032
  | 6, 21 => 0x2d42b5800c0f0e3030b33508d2a55f258100ed5e0315d5700c27c19264dc1b4ac56c1e5692920959
  | 6, 22 => 0x78af2494127d680ac0c29d672348f0c83c265665956458c820f1625848f0bc82328d62d4ed4c8a0
  | 6, 23 => 0xf0325c16f331405b8e60301e3083c1d96d2343b0accd0f0af5b0325ac935a9333c022545693c099
  | 6, 24 => 0x5e17703176234cb194920642b0c9750308d3f83c199745cd7216c3c0f03d319713393e3a00c29111
  | 6, 25 => 0x234c724d0c6096832c271008d605800a57f2357e2d49d5f4ad030d70597c5ed7a4c579321041d903
  | 6, 26 => 0x32ce041d8b6288d514933c1410ec1936189031880f09b4558761892614192bcbd61082058b30f183
  | 6, 27 => 0x65470659364896645903988d63c96168380f48d3fc3c0780c638b5030966341620829630160641e
  | 6, 28 => 0x789c4900c65ced6590a45065030650f195258193bc10065166508225892030ca2088d235143fc3c
  | 6, 29 => 0x5443c6748f080386703d0783838cbc3219b4c80c2083c1d80c2703d3795f0319a0303c664406608d
  | 6, 30 => 0x30a12080d6788f334cb24cc23fc9f2840c0308d0788d030920f48232cc20ec2032cb02f4f82e819
  | 6, 31 => 0xf0bc3618468c8f0c98a6903d0f08d68c8d0e03d2680c68819685a067c0c0308f0f0b83b40c234b3
  | 6, 32 => 0x540bd27d4566c764e0b9579aa6a5a83188f69da63188d0f4cb2083c030f02640c3288d2cc0c6948d
  | 6, 33 => 0x79b02bc963ec8d0603c030af6bc190f4ec1b43c03153598ec6b924258a0050be6b4e66b00c1b5ab
  | 6, 34 => 0x23db40e892030a9209b36ac622080c0ecb308019380823c1b248c32044bc2099432c32390676c48d
  | 6, 35 => 0x3209a6e88f6e4820f4f60f49b0f52d2340c065b85e5b7234b85448d69db60f1b53782b66ca42088d
  | 6, 36 => 0xa4a05d0d8275326fc67249be23d0b3fdbd06482270181f83c235bc1943c235bb378823f838258af
  | 6, 37 => 0xf1c34443b031320a40c078920f5c2251c1040a90306d2bc3a2583d27c0c259c00f4bc030c84901e
  | 6, 38 => 0x803d0308f0411c30932718b07143d4480c335153ac320f01e7108d030823f1722cc763e40c2341e
  | 6, 39 => 0x31d12657d0f43c2f8827400c73cd6738a07343c730296609d72dca2cc827243d7209971c1e458c8
  | 6, 40 => 0x609da45c2944149520ce765d82483c75cff7583c754060640c3198454819750cb74d833c0820f1d2
  | 6, 41 => 0x641824190785142092d7803c0f45b291df779dd770a00303c4bc99101db3980c0343c6080c4e431
  | 6, 42 => 0x340920303a669e6794a95455d4a49679062454d656cbc78de20f08d2740c208b5418be0801e42923
  | 6, 43 => 0x7b40c7b03c588743ac82249eb321674709627dea1c5e97a0cd26c760e0923100c0f4de28199031e7
  | 6, 44 => 0x1012a209f14e9280a5f04b0937bc8d2d8911947e3d4960f09623c62320de4183b5b98e4c1ee50014
  | 6, 45 => 0x6917a0592f2a03c2cc46258f732c82235f30300c26c3c7c8e6031300f49f280966803d2349d0308d
  | 6, 46 => 0xc88f230a0234962bda8209da235f43c1b60300c2f1d62681e16cff2089627c0c6400c611242a97c
  | 6, 47 => 0x208d4031f72e4af2d48d24df643d30418bc208100f5f5244cd0a48c0303c490e468c3d078be0f482
  | 6, 48 => 0x51ce62f0ff64c3c2640c3148f1d85a5542b0e0670799023dfb1f8a10f01e195bf7e83d6edf92f5f8
  | 6, 49 => 0x208d68040c3b5a76c80c3a08f2083c5f09932e002f0dd2704d0f03c080657fdfe5d0ce7f5e57f08d
  | 6, 50 => 0x314bc0e2030e0960e090455244380c41811198b86e8b3809513fcce2494f32032140f57400c29115
  | 6, 51 => 0x589350bd900e03b764bc030ab06476259090640c2359b6f03c3115f209d20302b0318b6e4380f096
  | 6, 52 => 0xe0933d6050306d74019078f0738f23e0eb41d7e8108d0f08d079072cce9258820ed7a208bc18838
  | 6, 53 => 0xf0112349b234c85d80d0403c2d524030b3398fc2cc0c81910260c62d5a703040268960301e1f88d
  | 6, 54 => 0x300c1b6073c1fc0f08d0e00c358ab0315c3c0670f0fb32c0c2cd083080c248ed2b4820641e258b3
  | 6, 55 => 0x8320b2cd130f20a23caf03019444cb0300c4e06a20a090ec3d0f0bd234f80f0ab48ccc0f40c23e08
  | 6, 56 => 0x2a03d834c8655060f18e2087627da93203c209b80f00c0643c31a0c3343d2594f24c200308f7443c
  | 6, 57 => 0x265003900c1d91c83d107e4ff588c22f91083a0a2e03219cb516892064af0f0b30303d6f08d69da8
  | 6, 58 => 0x850d60300c70cc80f0bc42a1337cbd82c6523e12235560402f19c384240c4888f0640c844d6840a0
  | 6, 59 => 0x718b70303b684bf67cb3278c64a83d69e18248960c9902f6170f15c859280ee151c4760bc1932082
  | 6, 60 => 0x2f21b0303d0c9b2195a51d016064f0031215c61a2a9658648d234202343d2d8965a03c23c9603019
  | 6, 61 => 0x32c320788d079130a49788539040198821f248aa4289b2303c8783c7589a4103c2e09c0e01e8761c
  | 6, 62 => 0x8a2270e09635d0d030768980c0643823067640930f0710f48f609242962507a2488c3c196220c8fb
  | 6, 63 => 0x650679c2b8b9fb8b4b70e22c6ac9d8ad9735e2a794827b80c0f0192cc1e8a4bc4c8ca3743c0807e
  | 6, 64 => 0x5583c8d89f20a2b23e352ccb8492342343c702333940c2080653d5018a320303c8c6302362f6503c
  | 6, 65 => 0x344e8236390300c2687e03019608823adf038cb32595f064761883c2ae172f40c8e0b38aa37030f0
  | 6, 66 => 0x309c0bdd64c0a4570c80e0828ec92850a05a0298e8f5661f3240762646a515155883b2c896081c7
  | 6, 67 => 0x25976258100301e3280c8f81928d3d0303c31a3d0e00c23523491a70edda260c80f40c07a3c030b3
  | 6, 68 => 0x303a0f12419c32209402f20f904820656803114030660f40c1d01e16a4025931065fb321450e23f
  | 6, 69 => 0x31e8856434e2232bc8f2f01976cc8032425f231308320ac0c209703b5140a5407fc0c5c08f2909f
  | 6, 70 => 0xf24420918459062343c19c0c334cb1a61643082258762400c0313424c19258380f0960ec6f2083c
  | 6, 71 => 0x68ca91889c07a45209506183d0e19b1a90f259862580c321976f00c2ac1908195078a843c3d0f1e2
  | 6, 72 => 0xf0960f0bd2488226cdb2ac1e0f08d23c3c0f0193ac380e00c2708d0a40c2ad9c268c86dc1e428be
  | 6, 73 => 0x684f08a43d234380f0820641e3c0982ac9261c2f0ac0c065104555c3909c384f52dcb5918cd07892
  | 6, 74 => 0x32247031a507a092dcb02e8ff235476c974030717ecba041720308d3c019065710f496468670ec3d
  | 6, 75 => 0x515a625819284cd3b4334ca37234cb0308f2088d0e006030fe0e09f0bcc8258961d8964c020291fe
  | 6, 76 => 0x2746d82c7e1da4a9243c052486103c3fc0c031830302f0e038310a10301e0643c0803d884d60301e
  | 6, 77 => 0x69d30078eb0643b03182490bc4180c3c0962364c248d792c0c234c60f0963983c2340c1d80c89099
  | 6, 78 => 0x23c0c1d0aa3182f030b81c496515b34b64f3202b0ee4e7b83d355a60300c6ac920f48d48e4d3480c
  | 6, 79 => 0x4c03b0308208256956540e0960f161248967f2533b1462ad092be521d43c064ec7b4bc912512e250
  | 6, 80 => 0x30d6570b34908d32258551a00f08288dee478aa080f0258f2920c28300c95c381f8a21b432259fd
  | 6, 81 => 0x7ecda2cc650401e3be0a2ecbc5dc0c2cc6796c962580c031a70e25a032590200c234ab235d1290f7
  | 6, 82 => 0x978821d9d70accc7d062234960340697438030c60e8761965c2f2091f80c2d57d420194512f1ac0c
  | 6, 83 => 0x842525c0323488f27e31258b51d80c26c96258f11d83c0f6482749223d110665f1d81e19dd5309ae
  | 6, 84 => 0x2343c3089902896234380640c788cb4e4824188267c3b84c200ac5b9843b07a60028190e0662f810
  | 6, 85 => 0x551242ce64044e9868922e0ed0ecd81c4c82cc1998cde031990403a3c0190303c03082686627e4be
  | 6, 86 => 0x9442a14328110ad865602b0f00c1887e5d4eb7b58f274196acaf8e8386f00c
  | 7, 0 => 0x839ab596512083d9acb39aa690acb35c0fb9a48d9a2670ad65358f32bc0c912663088d66e4e99438
  | 7, 1 => 0x6ec2b4ca0e6ee719c0b89bcf50ac820ae6e98c650bc3b9382b2086524a6d0ac629b09a0400c0accb
  | 7, 2 => 0x9a677269c33ce76031652be7526e74320820e1cd24a0a2bcb39442f234b83d0829aa739c89a4b082
  | 7, 3 => 0x4c8822348230a7c69cb5234c60f48d0f0be32c650f27b2f8652d49a9e8969a6790642b9e02f6ec2b
  | 7, 4 => 0x3fc92a102fa0c2b2f865a08d62be819f270a003d030b30ac2b9fc323ce7e335c3595062bd171967d
  | 7, 5 => 0xca0a1940c0ac3c3610b99cafa148223ca4208c883a221d9bb23482838653c1bb3fc969c0b5208cd
  | 7, 6 => 0x23c19a3c3d03038a39e30e0650ae8da068c9128ba28fb9a882236894b15c734afa20826ae876ee86
  | 7, 7 => 0xa56942d681a4c922348226a920ae910bc3b3b40c2cc824b0650ac2b63a4e2be9035a872342f0e0ed
  | 7, 8 => 0x9b8653b4b70ac3d320fba6065208baa668770e0ea626e3ccbe031fb2651723482938659f29776296
  | 7, 9 => 0xa7c0c839cb0f69e19492a769ca189a234cc938824b0ba3fe8919c9a640820be9ba68cb2349a1da65
  | 7, 10 => 0x23c65a9a4e1da98a948d5c08d4283d0bc653ce8b2088d196a478d2c6eea319cb30f482a8aa193aa0
  | 7, 11 => 0x241d820aa745c2f70c3870e6520a7d3b4c803082938320ac6526a890326d32c9a0f02f7ae740315c
  | 7, 12 => 0x9e8be236a8ab287aae65032aa32cd641aa90e27824aa89c0825443d0669c939d80f482030cd0f42b
  | 7, 13 => 0x9a40cac2afa90195c2a83c03d1889a078f32d8c67edeb0ac192080c0f0b7502ae2588dab4389f565
  | 7, 14 => 0x6acaf2d58e32cb64912c0300c20a752342b0f6709b4d893a8862c65234380ad6598d5f208deac438
  | 7, 15 => 0xace781959b1940caa1651940c9a82b329240be7ca995720862209309f6631d92caca703ad622de7c
  | 7, 16 => 0x208b39fa890f4f507a9ca1095a48af0ae8724c3d9ea79a28826ee4e1967a9e43da7c2b208cb236af
  | 7, 17 => 0x595a79f8909e0652dc6532c1e5c1171940cad27d208b6234e90ad2c45e6e2082b0bc191949a3ce9c
  | 7, 18 => 0x648f2bc82a148268eb83fc764c02f268fba24d4208924182fade6d07a7fad88d31a6ead6630f42b
  | 7, 19 => 0xae82ba4e8baca8145ea220a78a2c0ca3c8d0bc2fa90afa3d8b4b287ae4d6234820ac82aa0fb9ea79
  | 7, 20 => 0x2ce4e3eceb350b820abdaf2bb358c820aba2dda732ea00be51939a3aa4382bcba68c8d041cd2080c
  | 7, 21 => 0x5029b20819a3c7e594b335281a903b63a4e9ba952f8ffa165199a951940c2b4ff32d659ba780bcbd
  | 7, 22 => 0x2342f208c807a8920a9a944821968f2488231a83a68822ccff2082fa2ea73627e3d4824c1bb3ec82
  | 7, 23 => 0x2348270cf307a91208b70f465309bb42e6fad40c0308d268cc236bfaf892208ca9d8ba9f69c68e0e
  | 7, 24 => 0x7ac8298d655c1f89e8af0e0ff20865031e3832c2194ff3fea62099b0e2c10f4620f2c03ec19a56aa
  | 7, 25 => 0x9f140208b898c0c2088d1949c20ac33508d6382f20a892f882a029a3cdeb2820c268b6a258ea980c
  | 7, 26 => 0x194de93aa94b2860bc823628f2be89abc3cb12b32d482194920782ba04940314f9443d23482a9a70
  | 7, 27 => 0x26882a2674235eb25a69b1c8270c8d32ce30aec65949aabc3c8cc2b1dac52088f594af208cc0ac82
  | 7, 28 => 0xae810f4af032af9ec0c0bc0c53465a1ec80300c938820ad2c72d9b3188d064823cc823343836065
  | 7, 29 => 0x196af308f09b082a140c2e8f0a200c236b26ee9325aca03065b26b23c08230a6d258cba067f0408d
  | 7, 30 => 0xb04fb2be8970c8d360afa14af45ece24a0c032cd3e09a9ba68888a4b319b0648db2cc23d0f3352a4
  | 7, 31 => 0x2f89aa916520ad0aca6620acf2349a5942b209d8a35f8268922bea135a440ac9232251208969fc8d
  | 7, 32 => 0x6390b2bc820ac1ea4892a2c8d418622d8af2486520882b51a335ad3b489a188ff268f366ed1078c2
  | 7, 33 => 0x3508d0319b0ae9aa7ccc2ea990ac8d9120c9b0af2482f2342bb5a709fc3d0f671208829f40cb5465
  | 7, 34 => 0x259655965198c3c2da0e030d6b0e853c08d6ecb5a6c3d2d965194820aceb0bdd893882ac12c0ac9b
  | 7, 35 => 0xb649a4c0922089283a71a56d81949a0bcb6a602bb5c823099ba05abafed4938822f08da6dbbab882
  | 7, 36 => 0x2092c6eed40bc102082b70eda268b82f02b2686530810b4c0c594f5320820ad0ab2c8d3587e4b03d
  | 7, 37 => 0x308d6d20c3fc920bc2fac03d9c49c0f4aba2668b76da7ac82320afb7294b6e7b1d80cae83d4288f
  | 7, 38 => 0x3502fa62de0ac3c33082309c32349a0f52ca0482a043c0bc29aaa9e9be7930a69830be5940c0ac92
  | 7, 39 => 0x9b882a048da7c382083d2bcff031651d8af264c220adfa164e188fb2348d4b09a0ac822827c23ea4
  | 7, 40 => 0x2360e0bd0e282874b2da20a980f40c0ac8d8382f42dd88308db80af30a6c0f4cb0bc9a0f5269c4b3
  | 7, 41 => 0xa6e694b1bb6382b0ac3d9b08d9382f3588d4c82f9b0f420a0a0327032c2bb542f268c29e02b1f83d
  | 7, 42 => 0x409a7ac9a938cb946a6ae2512342f9467d20aa42480c064b3838c81da7a9e6e1ade7d7ee7b23622
  | 7, 43 => 0x66ea4a7165b91d8030190e01e9b1b4a68652902f59543b8c653eed94ee4eb88be030822e08d58917
  | 7, 44 => 0x3ec65b96633b5654c09aa342b195a3a05fb19c2f6426e24a981882ba249a2da0e838380adcb236b6
  | 7, 45 => 0x2343d3083d9ea7993a650f29838e7da2ec30bcfb2360e196dcb180c0e28f9441e0be80030c80ac2b
  | 7, 46 => 0xf52c3599b6d23c0ac9241a79268820780c830b58883d5c0822bd173b4823282bb9c2fb99653cc90
  | 7, 47 => 0xf4af9108da5669a98655388224a4e83a6a0acaa596e8ac82fb08d89b4f023ea6208afb95789a917
  | 7, 48 => 0x9b43d0f26fa042b2be0e236ea032b82e81e0309a19551ae170208af1d80c0314f24a8130ae93ccb6
  | 7, 49 => 0x3aeeda2c82bb1c304159ae8d41889a2082b3cc6566e9db680c234c82729c2ce9ebac90234060ae9a
  | 7, 50 => 0x5809a20a77b34e3a2633b803d0ac2b4c02b2355f3b48d032850ecd69aa999382f9d9c36edbb0f0b3
  | 7, 51 => 0x209a706681a2432b5eeea56b0595eb0bd62ae865ae88226c652bcf52343c3ec65b2a3c994190ad32
  | 7, 52 => 0x9fc3c70cf02089a234650ad693c0380acde194af3fea8bb82ba748f6ec0c1942b9b49a06496234b5
  | 7, 53 => 0x29285208324c82f638ccaa00ca2eaf20ada2f9703ec8d208822bc76065702829a1882b350f3208af
  | 7, 54 => 0x409a66c82030190f5d8a38de3181e0f02b69e5176096bbc650f6c99b69b3209ab317320a6e2bdf8
  | 7, 55 => 0x2d42fb857ba2517b90cb0be8b7ac0c2081ebc6679e419bc0af322874b03c208b3a1e7a9e6877603d
  | 7, 56 => 0x638e319482031bbac29326af30bc2b0bc0c322b12680c24af22483b0f6782cc8d0f6b20ae4e32c82
  | 7, 57 => 0x2bcc6a9a4e031a33fe8726a952e8829e49d07a7f9fc82a4d70030824b07623698762c324e814c019
  | 7, 58 => 0x318f00ec6526ad52e8d8a002fa2eba30a84208823cc0c9a293944b50f28f208650aea60f4999b43d
  | 7, 59 => 0x208a4030bc32ee53fe0ca700caa02f276c50bc8d0bc9d9a29ca7082bd10a3fc82596950f0ff6381e
  | 7, 60 => 0x308d594afa56ec3fc8d32c2b2483dac83c24a6f4c08d3fef6a195c168ff66cb60bef506482269a3
  | 7, 61 => 0x3fc8d7ae8a06565594cd2e14f0f6aabb48d3eccb360652bc8d268f4bdc6523e0e0bea6b60b5208ed
  | 7, 62 => 0x3795f0acedbb4822349a25aab0bdbb236bd0f465be0c8a72cd4b1bb0f4820bc65a252c0bc822829a
  | 7, 63 => 0xacadc2082fb14d62ea0a20a880bc382ea933ce692683c0302b2703d2088d031519382f2682f3cc3d
  | 7, 64 => 0x19465209bb23cb72fa4e0bc9aa2663ae4ff2368870deb07abd0300c4c0be195650bcf89ae6f68c8f
  | 7, 65 => 0x9e4bb0be9819689066f98382b0bc93194763c0c23fcff9f8d8236840bcff9440c362719f92c9e4d4
  | 7, 66 => 0x32c9abe92c0e08d66c2b0e02f4b08226a3c830653200c0bec90bcaf208b33208d0bc2b3208da26a0
  | 7, 67 => 0xa5482a6e780beb24c0ca2481ea242b234af3228166efcadefb2082f20a6e3fced3ee7e0f6e7889bb
  | 7, 68 => 0x594c8268d60f4822082f23d4d234a0a2cb70f40c2083ca002ba149a32e51a1c822ce989448293882
  | 7, 69 => 0x6edbb68c3d888b35e03d93afd0f4b70666d831ac0309aab6982be4e8cef620a9e2f40c208b34b170
  | 7, 70 => 0x9aa982089a9c1a32bcb3596ff0f5a7944651d88d19482bf82b2082b9c0b33fcaf2cc9aaa0af9b10a
  | 7, 71 => 0xa9a6bb1c3d9c02bc0cb393892a0299360f320afb6ec3b944923583dc08afc04af9952c064fbc028d
  | 7, 72 => 0x2d48220951ba98e7acc2030823ec9a0f5ab18aa1196932359bb7cf023c100c89a3ed243cc0c594af
  | 7, 73 => 0x2e26c196892082b0bcd80302fbb9eb6ee9e0783803082268829f66cb61659f4652ceee3aec29bca4
  | 7, 74 => 0x5942f2dccc6ec9a2088d4b2da4b12ca50c83ad65234f30642f3600ca10820f4650782b2088dab60e
  | 7, 75 => 0xbc829e8829e42f6f48d9a83d0643da16ad0f465269659ac0c6ee512d81e6ec82351300bc3c9f0af
  | 7, 76 => 0xac8be3ed17030af3b6800f60eae82b0bd9b3580c20acb66c820be7035b035952c9bcaf4c88d248c8
  | 7, 77 => 0xa068b0f6cc2680c20a0a2d4c80a684ac89a268f3250820ae81830820acbb20b043b698040e69a482
  | 7, 78 => 0x9e48d66c2fa042bad4d62082b3ee6c1883dc1482078650bd65065a7030d63ec2b0303d1955c70e89
  | 7, 79 => 0x7ee810f42b428ff6edcd32c3823708078fb4b0b50ac82a9281b00c26ee8b70c824c307a13062368f
  | 7, 80 => 0xc1e4e0f49a0bc92a55bb24aa40f01968e670f48d1949b4c290235bb2088d0ae650783c20a9e7298b
  | 7, 81 => 0x236800ae9a3cc829443d209d8208b5322c90ac3d3b4fb0f42f4b1c3194829b065258651941e32c3c
  | 7, 82 => 0x268b7ba00c9b49aa782b944cb234b5a103d0f09aa1cbeb59bb031705c12c9f4290f68b30a81361b4
  | 7, 83 => 0x2bd70334ba0f09a2080c1d9700f4be030652dced2dcb30acaf6ec2b209dc0bcc8064d676010938ff
  | 7, 84 => 0xab0b72482f2d42f9950698c8d26a4e1942ba249a23492234c2a39eb4b1e34b0906402f0f5e1aa0b6
  | 7, 85 => 0x64d6ac0d43a42f1943d3b6890f0f30668b235d8ac309a54be269e40f42f2a896a9a871882b4b082
  | 7, 86 => 0xacaec9a83c9aedd4b30aa788d9f5c3a98d638c2f3b42f37a9c2369e9fecf32c0c0f2713feafa1cc8
  | 7, 87 => 0x25a7d4b0652d67fb9b07a270558a7898debb78eb2089a2582f3226d596a12088d8302f0bc1e0ae33
  | 7, 88 => 0x3d6a19f2677630c1943d0bcd40ac8d2d80c33092188652dab2194f0c2f06944b59fcc8a10fba99bb
  | 7, 89 => 0x7c88d594650aec7078652d49a2089a030a4209c34c28598c8da70beb692c24e8e2483c0bc2b3b6a6
  | 7, 90 => 0x249eb234ff2098e938cd1949d0f68c0beaaa8882a050aa5cbe59622ad88da708d23465c34ad88a0e
  | 7, 91 => 0x9e08db5b0cb247e208ed0bc9a0f67768e7e0acba0300caca6c63a93ac6870bc9a2acc8030190bd90
  | 7, 92 => 0x4092350fb9382fc04829aafc032c88892c2348d2348220a891daff0e09623668638c2188e6a14de
  | 7, 93 => 0x1fad9a1c3d99438a149b23c3d6ec3d0ac8d7acbd234ba760afa70d8a8678350822ccbc0acbab8e4e
  | 7, 94 => 0x68cb3bbaa331865a7c9a5945a3627ea069aa208f0646523467195909ba9d2340c9e8a0994820be4e
  | 7, 95 => 0x6ee890303c3ce0ab4cc80f4652088d3cc9a94694208b54c2d4bb82b3ee753981e83b09a2d9b208c8
  | 7, 96 => 0xb3d8ea766d032bd0424e0ac3c0bea63ee6520a6d268820330ebd83d2342b20970b809a26aa80bc3d
  | 7, 97 => 0xf4b80f43ba02b20bc8d8095135865c2a981943d2408253c8d194af9aac2a4cb50aca470cfb32f02
  | 7, 98 => 0x2340c0f64e0a6b0a1c3d2082b1889a6ec380f4f320a0cbae9b43ab80be6941ac2a71243589ca2c0c
  | 7, 99 => 0xc367d3fe870acd433465235c3b6a6b0beb057c8f3ce6a0ae6d0302f0be510beb6208bdac1c362caf
  | 7, 100 => 0x196e4208cbba12c208fb040385882b0300c265bb70c2f9fc8d0be8dabd5720865194999380c4b09a
  | 7, 101 => 0x2348d20882ac20e2cc2b0bc823c130248f362c8d830651960e0e0650bc0cbcb0f0add82f8824c082
  | 7, 102 => 0x235a71949a2beed83a9c236ff99e6c0308d234c223e670e065208763ecf52342b0bc2fa0cf591019
  | 7, 103 => 0xae865a242b2be8420b107600c2082f20a7ec040c33465030ff9bcaf0acc6760822352c3ce0aa5a4e
  | 7, 104 => 0x99c65234653300c030bec26cb2bf060ad24362b2763100ac827ec65064650e287c149a20a5166e9d
  | 7, 105 => 0x9f6681d82f59438aae4ea61a31966c18965234ba5950aa7aff2340c03065c46932be70334fba6293
  | 7, 106 => 0x30b326ae86eccc9470c0ed65236a62dc0c66e98aeb12544193e0820aeda330af3ec829a2ca3201e
  | 7, 107 => 0x320f33181e9aa9c3fcaf9389a8302f9fafc03065b302ba4cb62480cbc482209bb2bc820e08d93ab2
  | 7, 108 => 0x1967d6ec0c0303d1949a1960eb94c2418820bc82360920f2686ed3019565ae6979f0937ae632348d
  | 7, 109 => 0xac2b030ff030100f00c23c192dada208f34b03d0f2b89b42b0bcb320aa66388f68c2f0f5305c00c
  | 7, 110 => 0xadbb079650f26a3fc968383ca60b6208ffa24829c66dc482b3ce9d6ec9ab940cac08d1da4e70caf
  | 7, 111 => 0xc503c594d64b281a008da68b3b78a025b1320943c0afc2be4ec443d57ebabd59ba792c196ba4ca63
  | 7, 112 => 0xbc2b208322f48220882570924b02fa05c39f6d1938652bcfb54465bd1d8aa6794b0192f4ff939bb
  | 7, 113 => 0xa2082a1c8d3fc2f33565208653228e45c824b0d89ea796edd8a902bc567826a890400c0ac827ae89
  | 7, 114 => 0x8388d2e082ba52c9f48250c8d32e9e0eccd0f43c2740c3582b30a8c2091766c2b0f52c2dc0c594c2
  | 7, 115 => 0x762c983065066990324eb064e70ef920896208652689aa042f2bc2b0be8b25a719382f939652089a
  | 7, 116 => 0x98e842080c23697a1eb24b00c0ae8bb44a093a22b8ea62bc2f3ec2b2da9c638822698e0668f20a9e
  | 7, 117 => 0x2bc3dc58b6359650327aa72798883c9c00ca049a3ec82a68676402f9c082318af69c8d194659b882
  | 7, 118 => 0xf5179b02f0ac8da64653fee90e0822cc9a3ee51234650ae0ea56a362eeeb24822da804c02b23565
  | 7, 119 => 0xa9aaa4b29a26a952342b2698b0af178899b030825970b032f12082b0aee73626866e0e3282f0c882
  | 7, 120 => 0x2353020a6520acca1c8d45c2f0325103270939739acff7ec821948d234af6ac822082b6ec3c248f3
  | 7, 121 => 0xac03da2c2b7af092e0de35151a2c0c20865a728f209bb0f27c3fce51948f1954f2682b9f0cb7af17
  | 7, 122 => 0xaa0abae4b3268f3a240c0f48d320d87ac3cb58b5a50b71948d2beeb26a630f08dabf05baab7b252c
  | 7, 123 => 0xabc933088f32c829f27e6400cb689a3fe6dbd49a26a951888d1d8e3258d4196f257c2f35170428af
  | 7, 124 => 0x6ecbe20876994922cd9b23482a6a6524273839f80ac192482f5ceda99d622e88da248d2349255c92
  | 7, 125 => 0x20b0d20a4eac0c89ba44030a45703d0ad652082fac88d20a4e1963c194ff23e8b42e3b638be0f4f0
  | 7, 126 => 0xaef29fc3d7ad512ce0cb74199bcaf0400c31a0c361a72bd703228533482acb180e0fb0309a3cc3c
  | 7, 127 => 0xb00192d42f0ac8d0319b320822364ead6a4194cb9c60aa4c9a20a51a2492a92f79b42ba24192359b
  | 7, 128 => 0xf48d83882194cb1964e9f49a2f0ffb68c2be67d0bc9b07a2226a94208ffae0af2342b23482535fb
  | 7, 129 => 0x2beb2a24b60327f7ac825371abec82030620ac0ca91cb68e81ac082c642f0bdd84b00c50c82c5667
  | 7, 130 => 0x23517c640c23ed432c9398c8d042883eefda08199f6633583d20882af81e98cf3bde43acaaf0bc3b
  | 7, 131 => 0x68c670e0922dced9b4b5760c66ee650be0eb68baab4af69c9cb6090078ed0ae79a4c2b8300c0f570
  | 7, 132 => 0x4b1c36386523482ba622248ffb6865a1aa80a41003267360820acffab2445968c362689f90620819
  | 7, 133 => 0x5c0be0f49c0329a68c0c330380bcf39b69c68f1b234f3b2eaf0302f2bc8d2d6639388223c762bcfb
  | 7, 134 => 0xa148201a812688f3ac1e35092a202b0a40c0bc9a9bcd42688d0f26dc0e890ac8f832a72649aa9ab1
  | 7, 135 => 0x9a20a0bc3c0bc190bc820ee0c1968fb84bd030b73980c8380c4c0baa16f3358c20f40c2bd9b2fa93
  | 7, 136 => 0x302f208c20acfb20a8b0ac2b4b0820429c2688d33681a8c8d1969f270f50ac8da101eb15655941e
  | 7, 137 => 0x9fe9419685aa02f0acb7ac476888af196da4283c9e43d3b42b20865064b3ac0650bcf3358b326882
  | 7, 138 => 0x23465aba9b23cc8ae820031302e29870c3d0ae8732c0c0bc8d6389266edaacd732098e0acb51941e
  | 7, 139 => 0x9388262c3c0ae672ae0c26abe4ca6c2683d938b72f81e248af1943c8382b4c082bee6e938b33082f
  | 7, 140 => 0x4b0825e294c2ae51da4e030ff66c8d0329e6ec3d66d0a638820402f0aecf0f6782f8820bcb30f490
  | 7, 141 => 0xac2b3ee80c3c82b99bb334190e08223432a44c62488d032657ac3c2342f26957a88762347e07a51
  | 7, 142 => 0x7ecba0f4920302b0bc82a4ebd194cb19694209d8a70be
  | 8, 0 => 0x2bf102bf1ec40af194820f6f82bf1d6eeafc58820bc2bbe24e208820bc652bcaf194650331c0ac2f
  | 8, 1 => 0xc7f10c8b212bcaf4b02ba5865c70af9bc2fbe2b426b16236af0aef82bcfb4b3202bc65208825971f
  | 8, 2 => 0xc8b26c783da5a9b2bf1623482c84af9cab40f7229c8af20ab40af21c9724a0723a06eec80650bf21
  | 8, 3 => 0x208afbe2f8be082c9c9ac5b21c8e729382f2be9e3feee0ac2f20aee0af2420a722bf243fc820ac9a
  | 8, 4 => 0xca71d93865a7a72a042fad02f6ee0e0ac65196f8c70af0f71dc771f1942bc9b291971ec803d20b28
  | 8, 5 => 0xbe08220a960f42fc583d6ef26c782b2bf24c84af19465c7b24208af0bf2a0302bc8865c5882be082
  | 8, 6 => 0x20b24cac2fabc3d0332283ab4c8082208af0f71cad02bc9b281949a19728ca4fb0bf20caf1f5943d
  | 8, 7 => 0xc5af8208afc5b1e1971e2bc2fcaab4a06b4ca8af9b8afc9b1ec5b162be4e0acff0bc3d0bc2b2bf1c
  | 8, 8 => 0x9cb1f6ec65197210ae810beb49cb27be02b0be4ec58af20a72ad02bc7b10c7e72ca72a0beaf2bf21
  | 8, 9 => 0xc9b1ec76eec883dbb8af20b281948dc8465c8c2bbe2eead08dc902bc5a72ca3280bc2fc8a962082f
  | 8, 10 => 0xbc2f3ff26c7b212be723ff259b882cb3161942fc42f88383d0ac653ec0cbe3240ad2ccb02b0bc2f
  | 8, 11 => 0x4b082be065209bbc7b10594653fc3d0be9bca7100af100f6962bc2f0ae4e9ca9e0bc8dca71d0bc2b
  | 8, 12 => 0x9c8822bf21c83233fc8dbe02f2beb4a0721a58af3fc65c8723c8723c8aeec74829bc2bad065a5a96
  | 8, 13 => 0xcab202688dc583d20af83ee72596b4c9c822682b26b1e0ac6520b2a9cb160ae7219465a6e720af2b
  | 8, 14 => 0xf42f9c882c8281cb1650f7282342f0af212bf293fc65c70af8382b0328120aafc782fc743d194af
  | 8, 15 => 0x20af80bc8dc7b16c7465cae72caf25ca882030822bc650bc2fc5b28c406520b21c70af9b8afc842b
  | 8, 16 => 0xad2f80f72a2bd2cc4316c7565be2b419482ad31d9bab42080ccaf1f3fc650be960bcaf20af8cb0af
  | 8, 17 => 0xbf26c7b2a0ac65c5865ad31ec4281ad296c58650af1c6ecaf0f42fc9065c7caf9bc2fca082c7722
  | 8, 18 => 0x9382f2be9e0ac65c84659be960be96ca82bc929b0bc65208af0bd2cc871ec8b230f71f2beee59726
  | 8, 19 => 0xf720a6f280ac65c40652bc826ec650302b9c82b19721234823ff26c7b23a072726aee2be4eca482
  | 8, 20 => 0xbbb1ec842b0f4822372a0bcff2be960bc8dc592c2082b0af22c8f27268820ac652be722bf29839bb
  | 8, 21 => 0xf728cac2f0bf1cc402f9caf81943d0bd2c0af20c782f0f69e1972a0ae0e0bf160bf2bc8723c948d
  | 8, 22 => 0x3281ca48dc8465c8cafbb82bcb0afcac2f0300cad328c7865a5882c72afcaf230ac3d0f42f2682f
  | 8, 23 => 0x3ec82c83205948dc84ff93ab4c903dc42f82343d9c82bc7e722bc2f2bc2b0f42bad2f82bf16c866e
  | 8, 24 => 0xc9b1ec702fc8c3dbb80c9beb4c77200f42ba592cc4065c7324c7165be2722683d6ec65c882b20b2b
  | 8, 25 => 0xc588d2be72c43160f69bca465c7721c94afc8c0c2bc82bb9bb2080cbe00c4b02fa0696c8c8293b21
  | 8, 26 => 0x1971f0bcffc96b4ad0ff3fc65be27219482c592cc7cffc9caf26b1f1972b2bcafcacffbe328be329
  | 8, 27 => 0xc9b1ec9326c7b1f2beee9bcaf0af223fc2f0bc820af2403324ad0ff594822bf2283b221971f196b4
  | 8, 28 => 0x20882c872919716ca71e0bf2b19465197260f4af20b1e0af26c7b2a9c8afc58af1972a6ec2b20a4e
  | 8, 29 => 0xacaf0ac82c792c26b1d2342bca82f2bcfb2bf1c0beb4caf16ca42f594829c8af2be4e2082fa782f
  | 8, 30 => 0xbcaf1966e0ac9ac802f9c8fb194650bcffcb0af19565c73212bcaf20b160f42f0bc2bad328c81bb
  | 8, 31 => 0x23728
  | 9, 0 => 0x3fcff3fcff3fcaf3fcff3fcff2bcff3fcaf3fcaf3fcaf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 5 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 7 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 8 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 9 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 10 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 11 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 12 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 13 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 208 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1397 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1392 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1397 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 (range_split z6_1280 z6_1296))) (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split z6_1360 (range_split z6_1376 z6_1392)))))))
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
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1356 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1344 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1356 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split z7_1136 (range_split z7_1152 z7_1168)))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 341 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 341 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18072101760180486349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130180__k11_aux

theorem PEqualNP.Outside.V_meta_130180__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18072101760180486349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18072101760180486349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130180__k11_aux.upper, PEqualNP.Outside.V_meta_130180__k11_aux.lower⟩
