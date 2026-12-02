import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130543__k11_aux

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
def goal_11 : Nat := 0x55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc55cc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x55f055f055f055f055f055f055f055f055f055f055f055f055f055f055f055f0
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc55fc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xffcc55ccffcc55ccffcc55ccffcc55ccffcc55ccffcc55ccffcc55ccffcc55cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3c3cfcfcfcfcfcfc3c3cfcfcfcfcfcfc3c3cfcfcfcfcfcfc3c3cfcfcfcfcfcfc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfff055f0fff055f0fff055f0fff055f0fff055f0fff055f0fff055f0fff055f0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x7ffc55fc7ffc55fc7ffc55fc7ffc55fc7ffc55fc7ffc55fc7ffc55fc7ffc55fc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3f3cfffcfffcfffc3f3cfffcfffcfffc3f3cfffcfffcfffc3f3cfffcfffcfffc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3f3c55fc7ffc55fc3f3c55fc7ffc55fc3f3c55fc7ffc55fc3f3c55fc7ffc55fc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (11, 3), (9, 8), (11, 10)]
def r1sG : List Nat := [0, 0, 1, 11, 9, 11]
def r2sG : List Nat := [2, 8, 3, 3, 8, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057226754]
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
  | 0, 0 => 0x38a3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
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

def isoMv_13 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_13

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000, 9, 25)] (by decide +kernel) (by decide +kernel) low_11

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (16, 18), (16, 20), (54, 22), (32, 34), (32, 36), (54, 38), (48, 50), (48, 52), (54, 50), (54, 52)]
def r1sG : List Nat := [0, 0, 16, 16, 54, 32, 32, 54, 48, 48, 54, 54]
def r2sG : List Nat := [2, 4, 18, 20, 22, 34, 36, 38, 50, 52, 50, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x790115f47176961907e5386a033e2d7b
  | 4, 0 => 0xcc6fe53986e9c2f8359d7af40ee9ea8c05db203b033e2d7b
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00000001100000011000000002a802a802a85000500050005a000000000000154000000000002800280028002844004400440044
  | 0, 1 => 0x44004400440046a8000002a800000000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1053204313032103
  | 4, 0, 0 => 0x9210479104791a4910847106402103
  | 5, 0, 0 => 0x79104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0c9006f36fc90f90c90c90
  | 0, 1 => 0x36ff9c00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe05140ff525a00f00ada5b5
  | 0, 1 => 0xa4af1c01f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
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

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (1, 3), (1, 5), (11, 3), (13, 5), (15, 7), (9, 8), (9, 25), (11, 10), (11, 27), (13, 12), (13, 29), (15, 14), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (17, 25), (31, 23), (31, 27), (31, 29), (31, 30)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 11, 13, 15, 9, 9, 11, 11, 13, 13, 15, 16, 16, 16, 17, 17, 17, 31, 31, 31, 31]
def r2sG : List Nat := [2, 4, 8, 3, 5, 3, 5, 7, 8, 25, 10, 27, 12, 29, 14, 18, 20, 24, 19, 21, 25, 23, 27, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 17
  | 5 => 267
  | 6 => 242
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc91f183c2b00334c1fc036fbb553c26a39dffd89511b84094670e8f65c6e9d263ec75bd567b1d0e418cc2ee3e3c296e33ba7dc211bca67c080a0a08052d491703b677c9
  | 5, 0 => 0x29ceb8ff28febe8f27e4556627da0fa9277b6ed1274be11b273501e126b547922515df9724b66a9d2467c2952346a7b021bab6962149d6592011e0171f8d22171eb483321e33f1491d85073f1cc7a9991c65de221ae126f519e0f13419db30fb19d47043190788a318b6b8fb17b3b25b16ac27f0156a6feb152b8e7e14f56a8b14f3645614e17f6b12fcbeaf12a81bdc12a62c3e114b02f711031c0010a60fa20eb8ff550e0ae49e0dc07dda0db364b70cc6ae510c3ac9150b657c0c0b5728090ac1b0090920612508beeedb07a9883906f84af306c4ba3d0660b5d70654025305d5cf5e05cd3a8905b819630522db5703d62bfc03881fa203397cbb033350e5
  | 5, 1 => 0x5b6821f75a80babe59ab6db558c557f958a222a757eef644577e12ac574d5b3e5640c0b155cfe074554f6acd550d7fce54132c3250b6b57e5051f0284faf070a4fae1eea4f6731104eb590ae4d88db244b25339e4ac2208648fdad4348909643488542c2478954714653ee7344ae6f08433f09704290eeb9420c5b4c416be7384052ec2e3fe204e33e8d0a053df3d68c3d4e10283cf96d553c015ab73bcced543b2730aa3b12b7d23957f9433951ba4e38fed88a385c361737d7a2aa36872eec3513018233bf1dea326f0c58321cf2b231499c6c31347ec8302b49ed2e1985aa2da2906d2cfc09c52cd467172ccd43642c9b0f0c2ae9b5832ad551212a000418
  | 5, 2 => 0x9c78908d9a15847998b3bfd5989ce8d7982f01d597c79bce97b8fe7d9785e30f96f16c4c95b6fd7c942dc0fb922f5a4b905592198f1d9bd78e98ddd78e6344938e22da7f8d50f82d8d1fcca98c4efcb68c1936e089f9085989de0aa788c0f0ca84cd2095826b7676812406dc7f95d5887dc4bb157d8c90767d16a05e7cc8963c7ad110fb79fc1c397934792378ee2b607735e7c576e8c13775dc9ba175611ce67378b7ed7225db9b718c9959708764d26dd7c4696d0202236c37d5ca68fd7e7865ca473e65ba88e365b0c45f658f7a5e623f718661bab3866144b02e60464a4b5eed743a5e69be675e54c31a5db60aa25da950305c3d6f005be8f3495b85d041
  | 5, 3 => 0xea902df2ea366073e87c6c5ee8419f7ee80848bee71f719be5ac35bbe42ed18de05b7550e001a7d1dc94fcacdb59c1c8da6fb8e6d9344328d8d3ab21d844b106d6c55152d51ff41ed42532c6d3237e1ed201ca2dd042eeffd03b0044cd39c9f0cc3f0898cacf78dcc8b3cb16c5d31da2c455e448c41e0c58c305114ec2e94eaec1e36d3bc1da0eadc11b2d1fbe7f1274be6414c2be2b1ae5ba9beb08ba1b872db78ef1a0b5aa10f7b2d295d4b216e013afa8c772af81fc54ae97774cacf5d981ac73ffd9a9e72701a9034382a89ddd32a86e819ea719e7b5a612a374a5e9aecba527ea89a50050a8a46ad70ea23f4737a0831305a0403a889fadc5fc9da91c28
  | 5, 4 => 0xffe4ba7ffd88be30fd7aa6f6f6f65b19f2aef7c6f2765820efe1b87aee4e50c9ec14fbbbeb1ca717ead5880a
  | 6, 0 => 0x320ec84b315e8b562e71161b2d3640172d2c60c42ca7a2c42c4f21532b00d0ed2a7c12ed2956f30827b9bfe1273501e126fc623b25bdec56251e67732515df972467c2952216817521c99be521c6893b1fe940211f16380d1e69702e1e50a10f1e3bac671de4b22e1cc7a9991b7fbb991b578f6c1b2ce8521aa82a521a491668162a946a15fb06b415402638151f252714e17f6b1495c97613f52d3d1288ee2a11c8e5eb117fcf9b10f398e210e6bb040eeeef0e0e0ae49e0d59fc0a0c43f69f0ae759fb0a629bfb09e2bbbd0974d4bb090d6eb40752e6ef0708096905cda1ae05cd3a89055409fa042f0bce0325436802ee6cc5019d2ee600dfd255002ac174
  | 6, 1 => 0x6f92c96d6f367d346ec079dc6d5a53076caf61d76b6a73f666bb133665ba88e3656abff2648bc13a6432baff63f4caac62c36fa2618213e0610083b86011f9b35f9423af5f84236f5da950305c56672d5b4f406c5ab570fb5aa3dacd599be9b2592d4ba458c267945865448155cfe0745582268854132c3253b9c92352b9fb64522a38b64f6731104e9ea6914e94281c4c6898454c67d2ee4c17dab448f0c50c47dfadaf47bdfd5c4782c8ca472e25f744686d6243e3189343932059433f09704290eeb9420845544188c1e53fd137863f47ba243c96f5bd3b7e550e3b1e5a1b3a490d1239a9873237f60e7236fa6d043623390134b0cb8f340a509433337731
  | 6, 2 => 0xbce62531b9e3b15eb9ac9224b98e8086b762f0afb58372c9b41bdfa3b2b1ba1eb14ea057b127d7c9b066581eafa8c772af59c7e4ade2fa2fac73ffd9ac6d0390ab95585aaacb8ff0a9e72701a99b710ca2ce3168a25fa3a0a15198b3a096d74e9f2fa3eb9ee863539e13164a9d5a4f729d2afa179a158479989ce8d797c79bce974979bd9407bc969348e19492b47f70922f5a4b90d2f4fd8f5b40ab8d14c11b894af97986b042d186981ddb863508a885a091e58508766b82dce69480731e488033d1dc7f95d5887f482aa17f2d989a7cfbddfb7c2690f27b72526d7a04c1c17946c296778f0ba9770f4e3f764585d575ff193a75d434127308fdf9712a8d65
  | 6, 3 => 0xffae031bf85151b8f6949d76f2b12500f2765820f269d9c2f16c2f4ceba9b53bea902df2e8ed5650e73aa1c6e6a1530fe5c07ab4e42ed18de0fa09f4e05b7550de17f42add7da8b0dc6c9a6dda6fb8e6d8f0e129d8d3f1efd6d54d44d6c55152d6104274d55cb1a2d4876499d36f260fd3430328cf3dcdf1ceef2316ce52c4facd39c9f0cc3f0898cbc68da4cba2ea2ccb3a316acaf1409bca3a6bcec9b67325c965b594c8b3cb16c6e933d9c4ba6a74c2e94eaec174aab4bf491addbe7f1274bd699cf7bd3d2f9a
  | 7, 0 => 0xea902df2e0fa09f4d5d7a2ceceef2316c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd922f5a4b8fd54a8762f72036599be9b2569c8b90564c935634b0cb8f26fc623b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa5555ff005500cccccccc55ff55ffffff0000f0f0f0f0cfcccfccaa00aa00
  | 0, 1 => 0xff0000ff99999999cc33cc33aaaaaaaa0f0f0f0f5500ff00f5f0f5f0ff00ff00
  | 0, 2 => 0xaa55aa5555aa55aafffcfffcc0c0c0c0f0f0fff0ccccffccc3c3c3c3ddccddcc
  | 0, 3 => 0x5555555500ff00fffff00000ffff5555fafafafaa0a0a0a033333333aaff00ff
  | 0, 4 => 0xf0f000f0ffff00f0ffccffcccc00cc00aa88aa88aaaa0000aaa0aaa0ffff00ff
  | 0, 5 => 0xeecc0000eeee0000fff0fff000550055aaffaaff5555ffff55005500aa80aa80
  | 0, 6 => 0xffffcccccccc0000a0f0a0f0aaffaaaaaaeeaaeeff000000aa880000ffaaffaa
  | 0, 7 => 0xffff000fc0ccc0cc55775577ffff5050ffff1111a000a0000000aaaaffffc0c0
  | 0, 8 => 0x8888888800005555ff00aa00aa000000ffff00aafcfcfcfc0000ffffffff55ff
  | 0, 9 => 0xfffff0f0f0f000000000ff00f0fff0ff0000ffaaffcc000000ffffff50505050
  | 0, 10 => 0xf0fcf0fcaaff0000ffa0ffa00000eeee3300330055ffffffaaaaaa00ffff5500
  | 0, 11 => 0xf5f5f5f5050505050000aa000000fff0eeeeeeeeff55ff55dcdcdcdcffffff00
  | 0, 12 => 0xffaa0000f3f0f3f0ccffccff00cc00cc55505550f000f000000f000ffaf0faf0
  | 0, 13 => 0xffffaa0088cc88ccfff0ff0000aaaaaaaaafaaafff50ff50fafa0000ff550000
  | 0, 14 => 0xffffaaaa555555ff55550000aaaaaaffffff005500aa00aaaaaa00aa00ff0000
  | 0, 15 => 0xff5555550303030355555500fffafffaaaaaaaa0aaa8aaa8ffaaff00aa88aa00
  | 1, 0 => 0xfffffff011111111ffccff00eaeaeaeaffffffaa00330033000000ffffc0ffc0
  | 1, 1 => 0xfefefefe0a0a0a0aeeaaeeaafcccfcccffffeeee22222222f8f8f8f80f000f00
  | 1, 2 => 0xeeeeaaaadddddddd30303030ffaaaaaafffffcfca8a8a8a8fa00fa00fc00fc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302051740302051640315140040813120c40308110c40302100440f02050c40308020e403020d0c40602050040301000b40205000a4030905004080205074060205044030201004
  | 4, 0, 1 => 0x20518004
  | 5, 0, 0 => 0x22e050c1e52d1d0205005030205002c5200802052b502050c2a1e5030805290b5030802052850327050c1e52602050c1e50308020019503250224235080205222152002051f1e51d0802050051c08050c0b503081b1a195
  | 5, 0, 1 => 0x203202050c5030802051f53802050c1e53702360c1e50308052b3550805221f0b5030205341e5030205331e5030205211e52002050c1e50325240c0b5083202001950802052331503300200195032d020019508022f05005
  | 5, 0, 2 => 0x308052b0b50342140c1e508021f19415083202051f54008020504503051f0b1e53f0802050c503023e0c1e5030802053d503050c351e53c0802051f5080205220453b0802050c50302052b005032d05003a508050c0b395
  | 5, 0, 3 => 0x2027050c1e54a0802051f5032502001950802051f4951c0802054851c080205475080205004150802052246503050c0b1e5084502052250802050044503022b191e54302050c1e5030205041e5020c22191e5020522001e5
  | 5, 0, 4 => 0x8022e051f5500802051f54f084e050051c08021f1950802052a1f502050c1e4d503080905295034c02050053002050041532050c0b1e5030802120c52d020500415031508140c50802050c4b5300205004452d020500445
  | 5, 0, 5 => 0x30800190b5032d05140050357050c1e5500802050c5380802051f5370802361f502052b561e51c080205005035502050050802050c545030205005350205180c1e508020500525200802051f5030802101f503080251195
  | 5, 0, 6 => 0x80205005d50308051f0b50802050c5c5080205003950832020521503025b471e5035a020529520050c0b1e5030842141f5030802591f50325022400502052b1e41503080205215200802050c5030802100c558320205005
  | 5, 0, 7 => 0x32d0205045300205220052d020522005400802050050302650c64508020551415030802056350832051f0b5430802050c503080205045032d62051f50362050c61508020522005030860053a503085f054850308051a5e5
  | 5, 0, 8 => 0x670802050050802050c4d54a080205235320205001e5080c190b4150805000b41508020529415030866050c5080500440b5032d4e05005200827050c508320205045030205001e5033002050451d02050c1e50802051f4d5
  | 5, 0, 9 => 0x36d02050050802050c6c50802052b415030802056b5036a02051f50205560c1e51c08020529502051f1e4150802120c4d55832020551502052b221e50802052b565080205180c50869020500530670205005680802051f5
  | 5, 0, 10 => 0x802052229503020500615730802050c50302052b725030805230b51c02051f1e502050c711e52002050c705080205512256f080205445200205001e502050c1e415030805210b503022b6e1e52008050c0b502050c441e5
  | 5, 0, 11 => 0x308020576508320205005030c190b1e5033002050050305000b1e5032d0205005030205291e51c0802057551c080205225030802057451c02050c1e503080205005030805040b5080c22190b5080522000b5030205511e5
  | 5, 0, 12 => 0x2050c221e50802051f41579020522005080602051f503080205785080205441f50802052b22502050c1e395080205004950802050c0a5770205221e50205221f1e53032020500508050c0b4d52d320205005032d05001a5
  | 5, 0, 13 => 0x30802057a50802120c415030205042951c0802051f50802050c7156702050c1e538080205005050c0b1e4153202052b1e520080205005080602050c56f0802052250302052b1e50308010c0b5080205002a503020019535
  | 5, 0, 14 => 0x80205221f508320c190b5083202052952002052b1e5030802057d5037c02050050802051f39503080c190b503080205295083202055151c0802050c503084214005030802057b5583202051f503081f190b503080205515
  | 5, 0, 15 => 0x302050c1e57f0802050c5670802051f53202051f1e50802054404503790205005400802050c5030802052b50302051f1e57f0802051f50802050c5d50308140c7e50802050c395030860051a5080205004d508020521415
  | 5, 1, 0 => 0x315020500502050c491e5030205002953202050c8150205001e4153202050c1e5020500441e503800205005083202052b55008020529508020504415
  | 6, 0, 0 => 0x30842020c196030842020500603300802050c60308050c0b1e6032d0802050c6030802050c466081b6902050c66f03080205006000308020019503084502050c683030802050c60308025b051f60308020522006030265050c1e6030802050c8260302050c001e6
  | 6, 0, 1 => 0x30802051f48603080205471f60832025b050c60302050c1e70600030802051f5030802050c4d603080205361f603850802050c630083202050c603080284050c62d083202050c60308020524006032d08050c1a6002002050c1e50308025b050c603080205003a6
  | 6, 0, 2 => 0x8020500445030262050c1e60308025b0c4760302050c0b1e6030802050c7e600030802050c5580308020c1960802050c413960308020c19536580308020500600083202051f50008050c220b503250802051f64f0308020c1964f03080205006790802050c226
  | 6, 0, 3 => 0x802050c495030802050c8860302050c1e416032d080205216770308020c1967703080205006084202050c4160308020c1f19603080205001f603084202240c60008020c19415000802050041500083202050c587030802050c6030802050c8660003050c0b1e5
  | 6, 0, 4 => 0x200802050c503080205001e6037c0802050c6580802050c4160008022e050c5083202050c006000802050c2a5033002050c006032d02050c006254a0802050c603250802360c6030802051400603080265050c6030802050c00603088902050c6004a0802050c5
  | 6, 0, 5 => 0x302052b0c1e6000308051f0b55803080205516770802050c4160802050c1f41603080262051f6030802051f0b6030832020500603085b050c0b60308020c198a600380802050c500370802360c5033008050c0b6032d0862050c6032d08050c0b60003080205215
  | 6, 0, 6 => 0x3800802050c600032d62050c500030205001e50308028d050c60302050c221e60308050c470b603088c02050c6000308050c0b5084202050c226030802051f41603790802050c600030802050450308024e0500600080205220058b030802050c600030842140c5
  | 6, 0, 7 => 0x3088f02050c60308050c000b6030802050c2961c030802051f6580802050c226030802050004603081b050c0b6000802050c4d5030802050c516030802051f296030802050c8e60802050c1e416034202050c1e6000832050c0b51c0802050c1f6032508050c0b6
  | 6, 0, 8 => 0x35a0802050c60002050c1e415000308025b47503089002050c60330080205006032d080205006770802050c226030802050c2c60802050c221f61c030802050c60302050c1e726580302050c1e6035a0802051f603086002050c64f0302050c1e603150802050c6
  | 6, 0, 9 => 0x3084202050c6030802052b1e603080205004766f030802050c600030802050050802050c221e6030205140c1e603084202051f6030802050c396030802052b0c603089102050c6030802051f75603080205221f6770302050c1e60302050c1f1e60308025b05006
  | 6, 0, 10 => 0x30802050c72658030802050c6000802051f4150802050c414d6030802050c92608025b050c416033202050c1e658030802051f608324202050c6300802050c4162d0802050c4164f030802051f6030842050c1a60008320205005000330020500500032d0205005
  | 6, 0, 11 => 0x200302050c1e60308050c190b603080205141f677030802050c6030802050c1f603940802050c6000802050c41558083202050c6000802050c445032d0805140c693030802050c6000302052b1e577030802051f603024e050c1e60002050c221e503550802050c6
  | 6, 0, 12 => 0x300802050c22603083202051f60308020c199562d0802050c226030802620c1960802050c0041603080205000b6001c0802050c50802050c00446030802051f1e6000308020551577083202050c6083202050c1f6001c0802051f594083202050c64f370802050c6
  | 6, 0, 13 => 0x3080296051f6000802050c395007708020522503025b050c1e6083202050c1e600080205221f50308020500416033002050c1e6032d02050c1e6030802050c816030802050044608025b050c226030802050c1e600583202050c50003080c190b50003080205295
  | 6, 0, 14 => 0x802050c2200600670802050c5003202050c1e5200802050c1e620030802050c60302050c471e6000302050c1e5030860020500603080297050c603080296050c6030802050c21600030802052b5000802050c225000302051f1e50302050c1e64630670802050c6
  | 6, 0, 15 => 0x3300802051f6030802050c046
  | 7, 0, 0 => 0x3084202050c60003080205005030802050c226030802050c416000308050c0b503080262050c6030802050c0b6030802050c00600083202050c5030802050c47600030802050c503080205360c600030802051f50308025b050c603300802050c6032d0802050c6
  | 7, 0, 1 => 0x302050c1e5000802050c22503083202050c6030802050c1e603080205140c677030802050c6030802050c1f6000802050c41558030802050c64f030802050c6
  | 8, 0, 0 => 0x30802050c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0003f800003c099401f801fffc000781c303c09f41e07fe0
  | 0, 1 => 0xf0000ff8f329fff997ffc7ff80fc79f801ff83c0e181e07fe0
  | 0, 2 => 0xf1fff38700063c0ffc1e04080f03ff0781ff83ff873fe04ca0
  | 0, 3 => 0x1c00387e007fc00001ff8007fe3ffc781c3003f66bfff801f
  | 0, 4 => 0xf000007fe0003c0ffc1e04ca0f03ff07f00003c0ffc1ff801f
  | 0, 5 => 0xf000007f00003c0ffc0038007ffffff80ffffc000001e07fe0
  | 0, 6 => 0xffe6507800003c0e181fffff8fe3ffc7800003c00001fc7ff8
  | 0, 7 => 0xffc00ff8102003f003fff8000ffc003f81c30000fff1ffc080
  | 0, 8 => 0xf02650000001fc0ffc1e00000ffc00c781f38000ffffff801f
  | 0, 9 => 0xfff860780000000ffc1fff0df003ffc78000003ffffe000000
  | 0, 10 => 0xf038607fe0003c0ffc0007ff80019a007ffffff8ffc1ff8000
  | 0, 11 => 0xf1f86380e001c00ffc0007fe0fe3ffc78fff9fc09941ffffe0
  | 0, 12 => 0xfe0000781cf03ff997e000000000000781c3003f003fe07fe0
  | 0, 13 => 0xfffff07813283c0ffc01c7ff8fffffff81ff83f80001e38000
  | 0, 14 => 0xfffffc00e007c070001fc7fffffc0038700063f800301f8000
  | 0, 15 => 0xf1c00387e0c7c070001fc7ff8fe3ff0781ff83f8ffc1e07fe0
  | 1, 0 => 0xfffff000e001fc0ffc1fc7ff8fffffc07e007c00003fe07fe0
  | 1, 1 => 0xfe3ffc0703ce3f8fff1e07ce0fffffc070cd63c0f9c0000f20
  | 1, 2 => 0xfe3ffc78f329c006081fc7ff8fffe70781f383c0ffc1e07ce0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e3f83f49fc12c999532fd5ffffd5006a5c34aed9f5ad02a00
  | 0, 1 => 0xe9157d99c66ba9298a4fc2af82b4796c09541356ebadd27f04
  | 0, 2 => 0x68d501cb957f3ffffff204080d4baeb59376b664870966ddad
  | 0, 3 => 0x81ea838b603eff65401ffff07febd7d2a083413666acfdaafb
  | 0, 4 => 0xd490697feab4bedff5b404c007a15543f0a801f055a1ffaafb
  | 0, 5 => 0xfa55007f2a803f6ffac0180037ed57dc0f57fe04aa08f02a80
  | 0, 6 => 0xfff754d9220015241a4fdaaf87e557cf48a801e85401fe7ffc
  | 0, 7 => 0xffd514c9302a617aaaffffa02ffdd8320080000001f1ffea80
  | 0, 8 => 0x320454001541fa45400d02a00ffd57c7b7f3ec00abffffffff
  | 0, 9 => 0xfffd696a4800000aa09adf0fb002afe7daa8005babff015002
  | 0, 10 => 0xd6f87dbf6a803f4ffa80044f94919824bf57fdf85401ffff04
  | 0, 11 => 0xd5faeb80a14140000000055d6fe777cf4ffc1ecbb957ffff04
  | 0, 12 => 0xff15006edcf5adb99f62480a981aa83601c000090053f97ad2
  | 0, 13 => 0xffd50019222a7f6fe082c00f87e557cf4dfc1bfa5401d3aa00
  | 0, 14 => 0xffd57c40f57fe070000fc2afbffd5018b003e1f855f02d8000
  | 0, 15 => 0xe9ff838480c1207aa09ff7ffe7e15683f0abe3fcfe08f42a00
  | 1, 0 => 0xffffeb00c441bedfe09fc6af8fffffe02401480001f7f27f84
  | 1, 1 => 0xfeff7d95028a3f8ddf1e4fca9fff77ca608943daf1f4520f04
  | 1, 2 => 0xfe557c59f76bd1260a5fe2af8ffff7dbb0a3e3a0f401c07c00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 152 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 152 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 152 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 152 then wireAt i else 0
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
  | 5 => 95
  | 6 => 112
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7bec798b7b268c21760406b37368a1d67332371a70e143926d86c0236c9479f06a68187f68753722684073cb676a4d9d66dd1aa5618213e0612db6235f84236f5aa02592599be9b258f770b15851987e5493a5435304520852b9fb644e613b164d8d92be4d0c84074d067d404782c8ca452bf8d5432f64904182401c412bfc883f47ba243ce6122a3b7e550e3ada0c6e3907ceeb381cfe80346e918a33752c433333773132f3ca58320ec84b2d36d6a527b9bfe126fc623b2550066224ec80952467f9322167f5561f8c67e91f16380d1b7fbb99149dcd4b144dd237137692ce0f9e18eb09d43ae408d8769f069d0269063eb7a7040cdda20331a536002a5a39
  | 5, 1 => 0xf4b1b404f2b12500e7bfa2fae0fa09f4e0a06497d9652b0ad8f0e129d6ba86dbd4e5d36cd2ecae5fd0dce8c6ce52c4facb139658c5e5b64cc35f3f25b41bdfa3b14ea057b0b0bd70ab6ecb52a945778ca8ad5a1ca7e2a114a6d1576fa53a69cfa2126c409ff28ba3922dcfdc872e54cf82087a6f8070fc6a7f482aa1
  | 6, 0 => 0x62446dd561b03f6d6029e0ea5e82b5be5e32bd845deb9c565cc09c6d5c34cd135c2e13b058e6f25c57f58c90579c512c57647bd9573d8064569c8b9056832b8c564c93565606e488547a4f5e50ce08e549a52f4247e1d63d46fe5109431deb013f63e2d23f4a3df73f1826db3e4f75373c94afaa377f2b0434868e8733d80d6532d3405c2fe39c9c2eb518e42cde55712c56ab2729d57b0529bbdef92815e9842610100d24daf21d220db2d1205f4d0c202fbf561e2ba0b81e29e5df1ceeb5ef1c27b8bd1949af1518805d771830653d1826968b1463a74f129dfe45116b79041070a54c105d54730d9b2fd10a03e2b5090f69180728aace03732ac5001d64ce
  | 6, 1 => 0xf65e095df62828bdec4ddb83ea5995a1e8d0330ce67ee6c5e213913de0ea08ded5d7a2cecbc774f4c3e14ac6b53566ecb331484eaf753242ac3d6788aabbcf99a8c42078a78f0814a784e577a44cd631a18c65939ff48b659f9ebb499d7cd1db9d4bf3ff992ad46197d8addb97bb74b592967d7790b3b74b9069c14a8fd54a878bf7695e87cc21bc85c51cad81788a9180abcf997d2e058d776eabe0736c0bfb6e312aad6bf2120f6b17bd386add4a646972d9fb68100b1865d9036662f72036
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x49109a4130a04e460351a412
  | 5, 1 => 0x51a4837034c104a8a4294890
  | 5, 2 => 0x110412893414492480454054
  | 6, 0 => 0x624084918a191b0248d0282
  | 6, 1 => 0x2d362122180b203501884724
  | 6, 2 => 0x4d24232521122832935126a2
  | 6, 3 => 0x624424204d4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 267 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 267 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 242 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 242 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 0, 8)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (1, 3), (1, 5), (11, 3), (13, 5), (15, 7), (9, 8), (9, 25), (11, 10), (11, 27), (13, 12), (13, 29), (15, 14), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (17, 25), (54, 22), (31, 23), (55, 23), (31, 27), (31, 29), (31, 30), (62, 30), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (43, 35), (45, 37), (54, 38), (47, 39), (55, 39), (41, 40), (41, 57), (43, 42), (43, 59), (45, 44), (45, 61), (47, 46), (62, 46), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57), (54, 50), (55, 51), (54, 52), (55, 53), (62, 58), (63, 59), (62, 60), (63, 61)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 11, 13, 15, 9, 9, 11, 11, 13, 13, 15, 16, 16, 16, 17, 17, 17, 54, 31, 55, 31, 31, 31, 62, 32, 32, 32, 33, 33, 43, 45, 54, 47, 55, 41, 41, 43, 43, 45, 45, 47, 62, 48, 48, 48, 49, 49, 49, 54, 55, 54, 55, 62, 63, 62, 63]
def r2sG : List Nat := [2, 4, 8, 3, 5, 3, 5, 7, 8, 25, 10, 27, 12, 29, 14, 18, 20, 24, 19, 21, 25, 22, 23, 23, 27, 29, 30, 30, 34, 36, 40, 35, 37, 35, 37, 38, 39, 39, 40, 57, 42, 59, 44, 61, 46, 46, 50, 52, 56, 51, 53, 57, 50, 51, 52, 53, 58, 59, 60, 61]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 103
  | 6 => 891
  | 7 => 1143
  | 8 => 313
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6cc6aebb4b8495263f7bc597204efbde
  | 5, 0 => 0x7786f27c7420be3b71219ebe706621046fb45cd06f5bec956ea892226e36cd626c7a9d6c6c27554b6b3f7d3468f5a7fc66ddeb5e660ef60164cfa30d63b905f963a437876195ace1603699435c5b4ca85c4a574d5c3fc2465440301c4fea88f14f5c1aca4a2b12dd46de7244452187a544e2b79543d2234f41668747414504243ff632493f37b09e3dc00eb43b3a2e8f3a422c683a1e8dde39be926038987e6837cba050364b556b3303d89530b843d92eff6e292b865c9329ca3bb8290bba0d27732ce7259ce6cd2590a194226c87d71fa52ad519d8ec8616ad6441161be3ab152010c90edbcd650e3f14ef0c2e06160beca8820b4cf90606e15b9e068901af
  | 5, 1 => 0xfc37558ef7ba3e38f77969bef70e797cf55af5afe4332a4ee13366abe117afe0d46c6fd9d06e8dbcc61360f2c5d05959c3d78eb0c27bfb77c0c35d9fbd2fbbc9bc57dc68b79161eab63a9173b5611401b19d29f1a6f3af28a64d4eeca5e33da3a1acf1699b9a93fa90e728c38a6956528878d971883f6fbc86d1e7b1846eff1e829b409880833e1c7ced1df17cd953cc7c9ece337a9bae6e79c91d8f
  | 6, 0 => 0x9d212b8099f7de00948f1b609465b430945f009094053250930cbf209231de70919acd60901743808fa7e2308be16ec08b010e008a4f2b6085a1db5081ed3d7080234f207f8930507ec941a07e8013c076ada1007650b9a07568db3074d2c02074c8ee007437d55073b1a74071abd4906a196df0681912a0654cdc3063f25660628851305e577db05b94a9a05a5f0b3059f8c3d0553193105499bf80513682004e46cb5040ae3e7040324a903f4a7bb03b6ba99036d2c3f0359313d02834294026398dc022ed8ad020aebb601f07c1701e8cbe701e16b23018bcb6401389bbf0126bbf700cfabdf007cc1fc004d584e0045994e003e0dc1002bc8e800067995
  | 6, 1 => 0x15a8e97a159685391584e53e152b510e14c7c26e145829d8140ff0cd13f37b9313ccfd40132fdf75131d84851303352912c9a84012a70b701297a0721293209d127cbb8712634c1f123aedd0123a7377122c172f1210f2e411f817e011f0306911d16c2f11ad6ec2119c0c3d118ec0e11189d03810f3e4bc10eb1dff10d19295107540fb1047139b0fdd12be0fd4da240f7150430e54902a0d55f9fb0d3e5b280d3d3cfa0d128b790d0f4ad10cd708ef0cd67b7d0cc478410cc44fae0c2d40a90c26595a0bcd710c0b7e8c700b73179b0b6199d40b4861930b4648410b43b21f0b3dff270abe76310aa772810a6567a10a1552050a134f4009d6020909d4cb20
  | 6, 2 => 0x2169f5b8214af2df20f6afe9202a73871ff5affa1fea47141fe759571fe600d71fd2cdaf1fb76f9c1f71e69a1f6feed11e8deb9e1e2489961ddab6eb1db975301d70a0901ceb96bf1ce9e0f61ccd8d701c9a1b3d1c36ab041c1bc0dd1bf61d281beaba821bc7124f1b3d65a91b1cc2c71b0a05251af0da061aeb098a1aa986f71a953aef1a827b591a4329991a3da5761a2f081d19fb31d019cf05a119c1974519972c13198d9dcf198527ce194de44a192a8dd618e0de5d18b0467e18a26f07188f629f1889a5761873c8c31863f5f31826b74e17e93f2e17e2ced8178d9c8816a8b88d169a02b41691795f16656866164dbdd41646329e1603d82515d784ec
  | 6, 3 => 0x2d9698c62d7dea642d71527b2d5dff532cbe062e2cb8be652cb139f62c74a9fd2c6c86402c6632c52c261c0c2bfc699a2bd207602bb7b6522bb60d7c2b865c932b57cdeb2b4c4a882b48ea732b4485bd2b13263b2b08aee32adfa46d2a7c65ca2a532ef329bc067929b847cd29ac03432973bbbf2964e40d29199d2a28f567a728e67986287378fe281c26fa27cf0d4d274f48e22732666426efd71926c9545426122e6526070cad25b7b7a925a28d4c2568a573255c8fbe2552c0582547c8d924e8663d24e35953247716c32461103a23f09bf123b8246423704f822336a13d22c7283322a29ddd226fb2742223259121c3a27a21aa830121aa7c84216c4a5f
  | 6, 4 => 0x3b26a5253b253bde3b0aec723a8622643a83742c3a82b6b43a80b86e3a1fae423a1b418639d0c7a6394c5ebd393c103d39252692390b435a38f7a20438b45e52388cd0b83843aff93843146838127940380816b337cf7e3d37a1db9d3778b53e377380843767c92b374db51b37316bb63720de7b366e4f6f364cdd4336134fe835f116913591660d35872b2734a9c28c34a5303734365ee33419f378334c1a963300116d32fc8bd132eca30e32c6896832bf1bc53252ad52320fcd3c31f19bc531a3dfe531a1c693317bd3e031379c5d30ef640230e3d1023070d057304547e83008350b2fed8dd62fc9caed2f79dadb2edcccff2ebb59302e5db3442da4ad8f
  | 6, 5 => 0x4b822eac4afdd5ca4a84a28d4a725bb44a1e0ace4a1c63364a079c5149f713e949b8735649a6c89a492729c5490dd62a48b7958848b461c1487ea3e347d1635e47c7c8b147c5740a47a7ca71471b5a9345b9f63d45b6836145b40cb2459be8ae4562f0c544e969f044c4a82244a425da44a02fe34436353d4424ab3243fca34543773d7b42af1fcc427948a84211f0924188de3741784119415034c7412941df410de03740d94c6240707e6f4066e20e40346ad8400dc9853fd4ab643fc448533f36defe3f20f8703f121c973ee3068f3eb374763da0da3c3d8d80593d7db4893cf4f47d3c70704f3c52dc283c0467cc3bd5fe693bc8dd5e3ba60e7f3b3850df
  | 6, 6 => 0x5a90ab2a5a69978359af707459ac4b14592a13d158c1a896589adebe5712cff556dcd0125663b35d55e3947355b85216558d7498556da86a556168745551d29e553cb326551f73ff550efd2054e9ec6754a9094c54a6b9d354534b9f53d5ae8b53ccd0cd53ca298a539d19c05396e30e5370e9dc536ac8e15347dc0952c191d05281b6ab527ca19d5264f4035229d98051cd7ff351c27a8e51c1a4a251b7df1b51345fe950cddbae50aead45502eb0574fc8825b4f751b7c4f3c39424f3739eb4ed1a8ca4e2a8b9f4e0186e94dd970a24dd0c00d4ce3886e4cc6b84d4c96f8294c66df574c5969ee4c2ee3dd4c12dfe04bec1fe64bcc82cd4bacb6244b8c0095
  | 6, 7 => 0x6aa336016a8b27426a42307a6a41b3786a3cb62a69c3a55a69198a1a685f849d67fd3ad367d8989b67abb3196789aeed676c6ff4674313c46708b1eb66d5e3b56655b8eb6601f605654bd77764e80dc864cfa30d64c90abf6429543e6427c96c640e749a63b7da9c637d2ac6635f64e76317b35f62b754cc62317cbb61f74c2c619f2cce6182237760e8301860e2a2cc60c0394b600fae615f7546be5f6a2d015f39ccbb5eb8dfb75e939de05e6466c15e3d2a0b5df340db5dcba21a5d9f10d85d29bd175cfdcef25cc71d0c5cc67fea5cabdcec5c94f3415c734db15c62eb735c2986f35c140edf5c06e69e5bf203615b3785015b1f8cef5af09eb35aecff0f
  | 6, 8 => 0x7f1d455c7f0c67e37ea751b07e9bea507db891467d48fe577c43455e7bc88a617b8c763c7af6f7a67a11a6167924362578fc085e78e88534788d5277784263ff783e2f0377c3184e77877735774e602c77457b3a77418a23770549a47665a191755b3fbd7503d12774d4d3bc7434eef4741e79f473f2a7b0731767da72ea919a72cba81472978e5d726574ff7228011f7226d3ed72140c477205c77f718f141a7156cba170b4c42970b087fb7006e6ae700246ec6ff7fdb86fe13db36edf31ed6e67e0b06dfb29db6d7769006d4274906d277ac76d10b15a6ce7ddd66c242e706be6941e6bdb55716b857d4d6b7dc92f6b4bd2956b43edb46b3540b96ad18360
  | 6, 9 => 0x8e738f958daf0dd68d16c40f8ccc565b8cc7a6258c3137018c14bd928bc885638b0709ec8a7a40358a56121789de744089dc162789a9ba7d897331b189086c4b8906b40188eae6f688e07a0388b0900a8897aaf9885ca78f8852ca7e876b8ccf872eaec38727a74b8721bf4c871bb79d86ecf775869217958627217b85c5ab5385800cc38568460d849f1de58447b9e6842fb3d98400d54f83eabc8e83543696835371588332a6418309ce8b82c7161e82c2ed05829b40988268770c81e6703c81ba3a3081b173de819be12b8186f08481865362816d269e80806e178035d3d08034371f7fef9beb7fdfc5677f7bacc17f513cf37f4eeaaf7f4a68a17f3eea27
  | 6, 10 => 0xa7de7211a756fa7fa7150a7ca6b7e250a6799b3aa5b08292a4bbaf6ca4b74072a406658da3ba68dba3a47ca9a32196cda2c56d3da208d1cfa18d4dcda12b1b9ca0b5e9efa05b766da051397ca01b9dd29ff17c2b9f6b3c529f35da3a9f304b0e9eddc95a9e68aa859e6455279dbc6bcf9daf7aac9d7ea34c9d03afa39c6bd50d9c345e139ae8df439aa110099a4e260299f9fb58997f28289975f33097c73d2197aa6512976247bb9710341895e524819566e63594d835ff94924bb493814e129349246292cac4c492b731d8925a7b999245e71892066a67907ac82690702906902e3ee38ffd65368f4ab8b08f0f2d348f0186f08eea8dd58eba39cf8e8b49e1
  | 6, 11 => 0xbe530c36be49c4bebe2a1028bda2a9adbccca002bcbfea57bc79457dbb57a18bbb35de19bacaf38db9a1ba76b9907908b8a1656ab8550e4db7eb2484b7547ecab7545486b6b2df39b5ce7089b5ac16d1b5721561b541380fb4f5e316b4e6c833b4bd38aeb40a8c28b3c696b6b36d31e5b34425e2b28c18e8b1b8c56fb14ca787b14a588db0d0bdafb0b7f7dab0aba489afb78ef5af6b1efdaefe6106ae7258afae5b4ca7ae5b05afade94622ada1d861ad84be37ad266d7aace2fe60ac702e7bac2b6047abe540ebabdb8b15abc3c45fabc2972daba04ee2ab0765a2aadb597eaabdec13aab6a430aa74836faa63dd71aa3d5241a9daf962a868d95ba81dce2d
  | 6, 12 => 0xd8410728d82d055dd8001867d7a5d6dfd72b64e8d6eed3c3d6b04234d5a47458d50274c0d4c459abd43e79d7d3a76128d3a297e8d3a179bad1fbe308d1892645d111a510d047a2dad039a303d0140307cfcdd7cfcfc252cecf9b2cf6cf7677a8cf23b0e9cf0e3cc7cea1eecbce5237c1cdbaca73cdaaae5ecd9810b2cd434642ccf435d9cb7cbedfc9b41d3fc90949a8c8f2c5fec8f0af1bc8270d21c8117f67c7be26cec78699eec6e3ee6bc65ff42fc63539ecc623a6aec5cb4455c597158ec5535f07c4fd1a7cc450c406c38aaefac3790df0c342c729c2c4ade5c2a5a6e9c2501560c1445d95c1112beec0ff6e57c0eb775cc0c35d9fc07e5b80bf414a6c
  | 6, 13 => 0xffb7434bfeffe5c5fe817e68fd31779ffc5763e9fc407699fb2a739cfb1f1563fb15a38ef9cfce67f9842d23f61dd120f5d56777f3a96fb2f3296bb6f24e0e86f21e64b5f1c20470f107dd61ed80b19ded5413d9ec6edf44ec1bf469e9d48c42e8e86937e8bd73fae844823be7f07109e7a379b7e749ee4de692220ee5bf41cfe5179949e4f3d766e4a007e9e4891e3ee3994870e38b3a1be2590dc6e23eadf6e1b9916de03c6cb1dfed0e4ddfebf75adfb448c3df823465deae1f25de618deedde8db7ddda7a657dc4db7afdc25c69adc113219db56fa4adac44b79d9ecd963d9c1aaf0d89cdda3d85694e2
  | 7, 0 => 0x9131dd2091146610853dc2e08093a3907e50ff007949da20778c6660766776a06f2dbe106c72e6106bb8d3f06a1f8ad062301cf061b9d200619d2470607cbd405d86d8405d4874705a58364053b82fc0538e569052c920c051264b60503ac4f04e139b704d39ccd04bd0c4004a283ff044a13140440cd2803b773f203a6969003800a6a03772425036821d6031fde9b030d8bcf02dd562b02bd146a02a936010247eafa021b4904021b397f01f4cf2d01d8c5ee01bf04c401be96620163c796015514c10146c41401434579013fbce0011e34fd0111184f00f5da9b00dc087600d278ab00cd71fc00c025df0091665a00875c0f003a73680034e68c00268dd8
  | 7, 1 => 0x11f36a7211b9fe8811a531461192de7a114dbcbe110722d010f5531b10d87be310b0a746106ad1941069c028105620fb0fba9ad80fadef420f79f2ef0f69a9690f69a6a60f5ab30a0f117d300efc38db0ef721000ef58f2c0ee7403f0ebd99d00eb5c1990ea0008d0e58c3580e3dc2ca0e233a890e1c16120e0de90a0de8509c0dc973d40d9324240d755e450d6d93070d49aa2c0d3d3cfa0d0e36260ceba0970ceb723c0c9b37420c89c96a0c6e20a60c00e5c00bd7d0c10ba9c88f0b8739940b7585b70b3d2c450afaf8040adce1b80ad0aa590a9fdf250a7b02fd0a7482980a6567a10a4adf600a0e1db50a0623eb09d7af86097ac802096919b40965a8aa
  | 7, 2 => 0x1c46b15f1c392fa11c007dd81bf02ed21bcecba91ba50d781b94211c1b7339e01b6b0ddf1b5edb131b39b60e1b31df371b0a05251acc93051a87d95a1a6cc3b91a4bcf3119f8acb819d6d785199922d0198527ce197e73c7196bcfcb194d85a41942a593187e6a6418791039186a22181815ff9017c3d2c217b02a5217a45a1e179dd7861792695a178cde1a178bab3e1754a5ba16e0add716ca60b616a8b88d1681503316507ae51637539515bcf182159b76ab159983a3155fd27015511011154f0362153b603b1532fc3014f8c2b314b92f5f14ae204f148a894e14649943145620bb13f95cbf13b48ad0138851d0132cd131128fbb2e124ad0c511f3cf78
  | 7, 3 => 0x283182ea280ac80827f51e6e27e3004827dfb2132779b34f276e922627470d4e26eb24fc26e24f3a26b5144826a4870d2687473a263ceb2425b7c02d25a61f232540a2a7250ad3b924fa46e024b0c94b2430b9d72422ba3123bbc18f23ba07752381f08c2375a0bd2367684b233a6abc22d20e4122cfc3282246b6b221ff20ee21e9864921aa8301218f07e1217e3c8c216be9c020fca0ea20ad4b91208c7f8a204d12ea20414896203bc8101ffccf421fea22991f5af9561eef4dd41ea9ae951e9c47b31e9255231e64f2221e6249be1e1106811debd72b1de6214d1ddbdcfd1dae2ec61d7a13491d7885711d30ca461d2856211d0311521cad87bb1c547ba4
  | 7, 4 => 0x311907543114ba523102f0d330f738a630f10d5930eb6ba830bcd6a4309a882c3083301230812611304c78393035e5782fecd04c2fe6e4882fe142bf2fa0449f2f9172172f84cf1d2f74b9e92f5853f62f2ddd0d2f0cd4ee2eb59c072e9abc912e9782fe2e5db3442e52addf2e48126c2e3d19ca2e257c222ded50bc2d880d742d80eafb2d64c91b2d4e2e792cdd0f7c2c68b7622c33ebd62bfa98a12bc76d3c2b88105e2b6de3082b5c351a2b59faa82b59a6fb2ae15df72adb70982abbf9712ab7611b2ab67fdf2a12d5c42a065f4629fb567429a06270296061ff295dbdaf29401d97293d080928d8319728bf172e28a8b2182889cd9c2860d4e128391e08
  | 7, 5 => 0x3c79196b3c5173f83c33033e3c2eedb53c195ffb3bb20b843b8b80543b6902e43b502b5f3b38a5633ac472693a817e5c3a6b6f1f3a0ed79539c52b94397902d7394a5cc6392ca0243925269238f31ec438beca7138a2c8df3881b09d3872b5a2385bbd07381e305c38183988380b410937a632ac37973c1537270d4336feb0a536b3a2f036b34f9d36ad877d368ec1d535cfa91b35ba17273596a2cc353fbefe351f914034c83e4434be4bb434bce7cb34af8545345c27223433d5ef33f03aa733d98cd733d0dc9733be83a33399d97a33804bd7337f51393301960232e620c1326212a7323a18863232c85e322d667f31d104093160689d314f64df314e15d1
  | 7, 6 => 0x47d5ba6d47c5740a4775d09746d05aae46c8776b46aaea8346a4965f469ca250469243934661dc094650fc0246326829461bbebe461380d4456d1f0945611a1a44e23fbb442a626543ab94bf4389f5e44352289b4345e21e4309060d42f9b96142f4926e42cb135042ad56ae42922956423e042b4239e6c141f2155841ef9f6e41e89c9541c8055541784119416da1de415ba3da411ed07140b7fcbd409ea7eb40912b17408e9f21408d116b405cfecc40529190403255d7401d15973f9ee0b03f6fe0013f6c14283ee9472a3ee0916e3eaa852b3e3e473f3e2abc593db137653d852f7b3d7e42793cee7cf53cdb9c7a3cbfb7953cbba1db3cb33dcb3ca94f0f
  | 7, 7 => 0x52074fad51fc4b5351d841da51c5ef0e51b5254d519fd756517af4be513d6c4c513520cc512803ef50aead45508f787f50379d704fce68714fc67bf04fa1316f4f81250c4f7653574f6563ec4f008a0a4eedd5934e962a0f4e6035e84e509cc04e49059c4d79abac4d4fd0384d4b556b4d49a1144d40ddbd4d30cd2a4cd2df254cad65a94c8898f74c1335fb4c07f8fb4bf99a4b4bf8adba4be694054bbc0ef24ba3472b4b6c341a4b0c717c4b0100674ae97ffe4aa9accd4a716fcb4a70a7a14a2064184a1453bc4a05be6949ad5e9949ac54ec4979c7144978112748adbc63487ea3e3487b95074848a8e5484551284810ad1c480d354347fa3e3447e69a4a
  | 7, 8 => 0x5e0d2e655e01b0fe5dfd59ef5de55ac75dddf1255d5a1f405ce96d4c5ce183695ccb14815cac80d95c96d7885c7688cd5c6b86685c44ec3e5bea250c5be5ecce5b8549895ae99f3c5ae4abd55ae3c6f95acf7b275ac796465ab7a5745a8c55c05a5676445a552bf25a3edd6c5a2842ca5a26de935a17e7b659fe8e845985e5d9597e1f2c594e08c7593e579c593164fc5915a3b258f314f858d60d7058708322577038a45752b6f856f0188656e142a856bc7f4d56aa2c8156484e9e560f385755b70c1e54534b9f540a54db53ccd0cd53c69ef553b97da553a2cf7d538905a8537569df53632a38535a90095338063052de68d352832f3e527ed2b95257e7ec
  | 7, 9 => 0x69eb0bb669aff37f68db256468c16a52686905946855964668274d4b67dd711467ac0cf567a4052a67a23da467749b65676d2a2667458512670b1fc76709e8ad66f9df5f66c81f8366a742326688f236664bcb0b661a29c166047aa266024eec65add0da659a2e20656d9ae96553ad48651cd244645eb42864587c4e6456a32c641d768a63d2b46263a2228662fed5b662882730626591a16254bee8624f50a6624e2d44621538b061f8795e61aba9b161aa7c7f619c914d617d1605617b7553616922876162311a60d9337360b22af96087cebc6071defc6065099f5fe469e75fc140a75fb8e9b75f64cea45f5320565ef4dfd45e73b7da5e6416cf5e282caf
  | 7, 10 => 0x7848d9207846486b78353d577822fdb0781df8e07803709f77e0502177d6731077d38ceb77c887de76b25755768a2ea97592b83d758f708f75684f1d754953e574ebee9f748e3be973c227c673a76a1f73a73bd972f2767b72de2588726e5e32726347177200b13571ec1f9e71e790d771d3c7d0713b3c60712e52ce711f89bd71052b1f70bf9ce770b96dc3707be26a706dfb3e70631aa3705ba8727043736e6fbf76a26fa8dc006f674a696f3709906f35dbce6f2389026f1313da6ee5c0d56ec591e16e232b0d6d43a38a6ceb87646c9d59426c2d6a726c2bbe426c0f8b046bfb413d6bb875946b24e7b36b1374ad6b0170ba6a9e245a6a973c6469f29586
  | 7, 11 => 0x845de4c48427206c8395ceb18304f6a48289677f8264ac838240b5e381e3848981c98faa81a3b43a81717dad81463bbc811d68718117fab380e7d41280e70bee80c02d5b809a72e080333e517fb1e7757fa4b7377f4c29387f2b14507f186e1e7e3de2617e2772237e2324aa7e0ef2737df138747ddd98b87dd3aa417db5a57e7d7e614b7d6f0f787d63b9f17c81af7c7c61fe497c26f1c67c128a707c0563877b8167bf7b2bb39e7b0def907a53c8817a53bffd7a4c9f207a3937bc7a36974a79fe4dcf79fc98f479f8981279e3d12d79a990077970712b79621cd2792d630f791d102278ec3dd178d81fef78bd97ae788a5c93787c3ef278678b56784bff4b
  | 7, 12 => 0x939df2e2938a0e1f9369f67693435c2892a53f5f91cb650291b6104d91a88da0918a85499110f65f9105715e90c8b13290bb14b5909536a6904e13d88fd733b08fd459338fd348258fb888d08f9d37218f88c89f8eeee4e48ddf17608dc6e1a18db25df08d3ab8a48d01b5a28cb9175f8ca7495d8c78a1af8c6d43768ac0e0b18aa8914a8a92db098a6c87d58a69ac0e8a68bf7d8a585c6c8a3f17a98a2c20b58a2ab2ff8a24b89b8a1ddc9189df658089c84f19896a2bb1895ecd78889287da887b870c885ad51f8852ca7e8817d16187e174fd878d9c218747faa8866b2cb386440f24863fe83985f7f3df85c5ab5385c48b9785bf849984a7ce17848bc33f
  | 7, 13 => 0xa242c625a22ee2f0a0b0af36a0866286a0581746a0546641a02ab8cfa0044a2e9f7e2b999ea1c6bd9e81e4179e1e478b9dc299ef9da9de7e9d87264d9d7665d09d6413049d539ddc9d0bd2c39c4a4bb89bfac5c29be872f69bcaed0c9b476cf19b463fbf9b409eb39b2e4be79af7b7ad9ac6440c9a78891799bf983d9942916c98fc678398f30caf98c356a898befc2298b9209498b55e109875e83797a176bf97495f029736249b9733a5ee972d9de29700d9b796e792e896e5951d96cd5e4e96c70c6d96bb8e9996b8744696619633965b67349631edc7962b0625961c5c7995e1e6e195792bc9954f581b953ab03f94bb4b0093e487d793d2e75293aa57dc
  | 7, 14 => 0xb4904bb8b48c608ab4815d06b480c30eb45dbe7cb4489c17b4123351b401a413b3ebb7a0b3d5d50fb3bde087b2e3b5e5b2763e3bb2608f6fb1a30e02b16f502bb1632560b1387527b0c80627b0be1ce4b0a1ac16b0379479b017160cb0020412afaf22fbaec431b8ae29ff29adf333b2adcd6d50ada5ed91ad474eeead3b5a84ad26523fabdb72adab2711adaac0825eaa87d6e5a9a1964fa9838670a91cc087a9030da9a841ee8ea8250dfca80cf230a71dbeffa6f6942ea6b37d90a6797f21a63687cba5ff7a9ea5a7a78aa59ebf3ba580e26ca567e635a4f0fed0a4b74072a472d20da46a70c5a41123d0a3fb5e6ba3ca8dcaa3c684d2a357dbbaa2f8a158
  | 7, 15 => 0xc4153cb3c3da219ec3c7e3f5c3a1dc7ec2826d67c246f9c5c241f9d7c2359abfc20e86a7c1f1b0c6c132669ec10a1f30c045b16dc02f06bbc02afb12bfbd4b95bfafd455bf97ab99bf57e5d5bf45fb60bf29e489bf24e73bbf0ebc11bef2dba2beddbbccbecfeae8be52d5f1be49c4bebe3961adbe2c77cabdc952a1bcf5a37ebcbf761cbbdf213bbbd91ee7bbcb2effbba76660bba4ba3fbb8ec0f8baf1c13fbab92bb1baa5d78aba84c626b9aa4d42b985084bb8b5f9ebb8a1656ab84f7ebfb7d9fd95b7aab5b3b77a59acb741cf60b7242f84b6bc110eb68b387ab67d300db66601fbb653af2fb5c544d6b5911aabb53b31b1b4e6c833b4debfaeb4c284f4
  | 7, 16 => 0xe23a9f8de18eafa7e17f4994e0efbe6ae01cb1c2de14e660ddafd2d8dccc0ed6dc4efd32dbd47577db9f9cfbdb49ca44daba5d7bda93fc33d9fb0529d9b6a58bd9b63dfdd99e9326d9587863d86c11c9d8411c8cd7baa6edd7a5d6dfd7546372d6a0d272d6847982d5fdd8eed5f253edd56a56f2d4a38d32d49b41dbd462074cd4267166d31eefaad2cf72d4d272ddc6d13d39ffd039c4e7cfcdb107cf783ed9cf37f155ced64473ce570e40cdb278d1cd2b4ee9cbd16041cbc7b04fcb94daabcb12bec4c991427bc981085fc8f65f51c88a6142c8565bc3c800223fc7da3d74c78699eec6e941f4c6848231c6686e07c64cfa7dc5ca5b22c536919ac5281cea
  | 7, 17 => 0xff52ac84ff218520feffe5c5feb877eafe5b96b9fe0f149efc7a7a65fbb0e93bf96da59df89fe2e6f8851ccaf7b5accef6295621f61dd120f5ee50d0f48bcd5ff41bde8ff3144877f2ed5ae1ed3365a4ed134399ece30bcbec357fa3ebb7c596eb0c3f96eafd9e87eadf9060eaa2bdf5ea688aeeea486523e9e2a082e9ce8e79e95d4d84e949769ae9261536e901253be8725de4e83b9320e72f5e05e69f6ef1e6381a7ae62fc7f4e5f23a16e5a179b2e54e4a3de4e51121e4996d8ae424d0f3e3e9b801e3b59ffae39ed36ae32d1844e31f49b0e2d4c3cfe2914fff
  | 8, 0 => 0x1dcdd8a51d1ed2721d0bb6061cb741531b7b714d1b1b247d1ae902d11ace7a901a75b23f1a6cc3b91a1ec2ab194bd52c1939826019094cbc18e92241174b272d16b352a01698ca5f166ecd8e15ce6ef2153ae111148bdd1a14276f6613c5ecdd138ee3f61363f8a41358c9d4124a4a781219f7d411816c64115b7e701138adb510c4094010806df8102a0ccb100c404f0e72f6660d50ac880bca59f10bb097a30b94d6830b45cf580a111e4c09d73a05097ac80209603fc107adf39f072802b0068b89c50610c146056864e8054f7abc04479fc504374fd60424fd0a0255d9940211d02401fb1b4d01d0d5f801a5eaa60128d9d80116870c005e47fc001223dd
  | 8, 1 => 0x477a0c624720150145ffbdb1453c074c44c2e31c44256f0f43d5919b4390bfac4309060d4294adf340e357ac40d187f7403255d73f0428283f02a57b3e99ceac3e0ba8a43df955d83dccae2e3d25df083bf501f53bd604f83b96de8d3b7c564c3b099ea13a704e9b39ed532839ea529139e78a6339d5f87339c3a5a7392ffd7e38fbb9b9381d1d4738157cda36cf10bd36b8761b3616192a347eb8db334619ea31d104093037a3ec2f6e9c242ec10c452dabc80f2c9d6dd52c8b1b092c7550992c56af412bb2964729db88bc28a3694c2876c7562779b34f26d038c4269d862e2695f1ba2469b95b244f311a2414472d22f6bbb321fb1446203bc8101de02b71
  | 8, 2 => 0x7857c9e377d6731077d4ea4976db318275d9bfd9754953e5732e5d777270e2cf72161b9d706ad3fd6fd38f796e35b6b56e1a7c1b6d9d2b456d61414a6c8de67b6c46323969ba3fdc69a16070695537b3692691a26908d5006895651366e88fbd66d439de66ae0fe265fa5f02645fb4e262099b5b60ff363b5eb984605ea731945e73b7da5e01b0fe5c0d5af15ab7a5745a64835a5a350b2959bd030f589596d857bbe6ef57272a4456e3f34e56b907fc5568534054d67bbc54ae2c31548cdb1a53aa390a5222eb8e517e651c517c21f05100be9750e5d9ac4e3e7e9a4ceef5854cdf462e4c1a801a4b55c532492d8c934876bd8a4869e7e0485a9f40478c5f2e
  | 8, 3 => 0xabeebf4caae74191a8250dfca7ff328ca7e16d6ba5e9aa8da5d757c1a46a70c5a3a666efa3941423a2e50df0a2dd2dcea2675e77a1dce611a137c52aa0d7965ea0af3e4fa095a29fa06b0e3aa0581746a03f4f7f9ea77d9d9ea1c6bd9e39a04f9db992b29ac994fe97c807b497495f0294f90720943ae904916ef2ff9157aa2f9145576390b5684f904e13d88f9c67bc8e8fb9ee8dff837c8dc8a8788ca7495d8aba327a8ab2217e8a32ab208992f847894340cf879bb13c8684824985eb6d33859340fa84fcd45b82c704ba82b990bd82ac7c798257b4d38083c11c806938db7e5c15517e3c6ac47d25d5f07c5a6da97bf0ec087a744349794bf7ab78e2760a
  | 8, 4 => 0xfabd859ef6292f59f5a6aa61f36366c3f27941d8f25ea243f2232ea1eea52db2ee5ba091ed44c046ecc3ec59ec4e28ffeb839b3ceacdf61bea70bb05e8911911e784ddb3e6676d56e65adeace5a179b2e424d0f3e114aa03de063405daebca0ad583dc66d44eb204d18c6ba6d11db7d0d11c00b0d07366fcce30235ecc22ffd4cb12bec4c7811059c5d9a9ebc3bf9156c3af1c2ec29c43e4c1c46c90c1b219c4c0974991bfaf7d01be3ed2c0bbacd8fdba400629b7242f84b62ec677b25046eab1f91646b1e3cdcfb0f23a9db012ebe6af285e14ae768434adcd6d50ac7225e8ac5de458
  | 9, 0 => 0xf7793622e60afb53d74db8efd2b962aac4151104bda4dd54ba966756a8b33325987199ef7d3f71a07d14864e7b31fa0e6de7dd806dd58ab45f57380b5d13f46d4cfb074e4ac537ad4aaaaf6c3667bea11b945b79182711de00f9ecac
  | 10, 0 => 0x27556afe
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c080008000ffffffff00000000ffff0000ffff0000c0c3c0c3c0c3c0c3ffff0000aa000000fffcfffcfffcfffcc0c0c0c0c0c0c0c0aa00aa00aa00aa00
  | 0, 1 => 0xffccffcc0f0c0f0cff00ff00ff00ff00f0f00f0ff0f00f0fccccccccccccccccf0f0f0f0f0f0f0f0cc33cc33cc33cc33aabbaabbaabbaabb3f3c3f3c3f3c3f3c
  | 0, 2 => 0xffccffccffccffcccccccccc88008800fff0fff0fff0fff0f0f00000a00000003333cccc3333cccc000f000f000f000fcccc3333cccc33335555555555555555
  | 0, 3 => 0xcfcccfcccfcccfcc0f0f0f0f0f0f0f0f0000ffff0000ffff0f0f0f0f5fff5ffff0f0f0f0a000a000c3c3c3c3c3c3c3c333333333333333330c0f0c0f0c0f0c0f
  | 0, 4 => 0x9999999999999999ffffaa00ffffaa00f3f0f3f0f3f0f3f0ffffffff0f0f0f0ffff0fff00f000f003c3c3c3c3c3c3c3cf00ff00ff00ff00faaaaaaaaaaaaaaaa
  | 0, 5 => 0xaf00af00af00af00fcfcfcfcfcfcfcfcffffaa00bb33aa000000555500005555cccccccc8c0c8c0c3f3f3f3f3f3f3f3f0000ffff55ffffffeeee0000eeee0000
  | 0, 6 => 0xffffcccceecccccccccc000088000000cfcfcfcfcfcfcfcf0f0c0f0c0f0c0f0cff0000ffff0000ffaaaaaaffaaaaaaffffccff00ffccff00ffff0505ffff0505
  | 0, 7 => 0xffcc0000aa000000c3c30303c3c30303ffff00003f3f0000ffffffff000f000f00ff00ff00ff00ffffff0000bb330000ffffffff11111111a5a5a5a5a5a5a5a5
  | 0, 8 => 0xffff0033ffff0033faf0aa00faf0aa00fff0fff033303330ffcc0000ffcc0000cccc0000cccc0000aa05aa05aa05aa05ffc0ffc0ffc0ffc0fff00000fff00000
  | 0, 9 => 0xffffffff03030303bbbb5555bbbb555555ff55ff55ff55ffaaaa5555aaaa5555c0c00000c0c00000000055ff000055fffffc0000fffc0000ffffffff000000ff
  | 0, 10 => 0xaaffaafaaaffaafacccccccc0c0c0c0ca0a0a0a0a0a0a0a00505050505050505ffffffffaa00aa00ffffffff3c3c3c3c0003000300030003ffffffff00005555
  | 0, 11 => 0xaaa0aa00aaa0aa00aaaaaabbaaaaaabbf0f00000f0f00000ffffffff0000f0f0ffffffff0000ff00ffff1111ffff1111ffffffff3333ffffffffffff0c0c0c0c
  | 0, 12 => 0xf0f03030f0f03030ffffccccffffccccffff00000f0f0000ffffffff0000ffffaaafaaafaaafaaaffff0fff00000fff0ff50ff00ff50ff007777555577775555
  | 0, 13 => 0xaaa8aaa8aaa8aaa8fff0ffa0fff0ffa05544554455445544aa80aa80aa80aa80aaffaaffaaffaafffffff0f0fffff0f0fff0ff00fff0ff00ffffffff33333333
  | 0, 14 => 0xfafafafa0000fafaffc00000ffc00000fafafafafafafafaffffffff0f0f00005511551155115511aa88aa88aa88aa88cc00cc00cc00cc000033003300330033
  | 0, 15 => 0xffffffff15151515ffffff000f0f0f00aaa0aaa0aaa0aaa0fafafafa0a0a0a0affffaaaaffffaaaaffffaaaa0000aaaaffeeffeeffeeffeeffee0000ffee0000
  | 1, 0 => 0xf0f0fff0f0f0fff0ff00ff000f000f0000000000f0fff0fffffff0f0aa00a0000c0c0c0c0c0c0c0cfffcff00fffcff0088888888888888881111111111111111
  | 1, 1 => 0xffffffff30303030ffff000033330000ffffffff0f000f00ffffffff33003300bb00bb00bb00bb00f0f0a0a0f0f0a0a00011001100110011aaaaaaa0aaaaaaa0
  | 1, 2 => 0xfffa0000fffa0000ccccffccccccffccc8c0c8c0c8c0c8c0fefefefefefefefee0e0e0e0e0e0e0e0ffaaffaaffaaffaaffffffff05050505ff30ff30ff30ff30
  | 1, 3 => 0x8888aaaa8888aaaaffffffff3f3f3f3ffffff0f03333303000000f0f00000f0ffffaff00fffaff00bbbbbbbbbbbbbbbbeecc0000eecc0000ffffffff11331133
  | 1, 4 => 0xf3f3f3f3f3f3f3f3ffff000fffff000ff000f000f000f0000f0fffff0f0fffffffff0000eecc0000ffffffff00330033cccccccc0000ccccffffff00ffffff00
  | 1, 5 => 0xffcc0000ffccffff003fffff003f55005500550055005f5f55555f5f5555ffffffff0e0e0e0e0000faf00000faf00033ffff0033ffffcccc0c0ccccc0c0c
  | 1, 6 => 0xffffffff00001111fafa0000fafa0000ffffffff13131313eaea0000eaea0000fffaffaafffaffaaaafaaafaaafaaafaffffffff0000eeeeaa0aaa0aaa0aaa0a
  | 1, 7 => 0x303030303030303ffffffff33333300ffffffff0000cccc0000fff00000fff0f0f0a000f0f0a0001111ffff1111ffffff50ff50ff50ff500000ffff0000aa00
  | 1, 8 => 0xeeee0000eeeeffff3333ffff333333330000333300000505ffff0505ffffffffffff05055555ffffffffbb33bb33ffffffff32323232aaeeaaeeaaeeaaee
  | 1, 9 => 0xf0f0f0f030303030ccccffffccccffffaaaaaa00aaaaaa003030303030303030ffffffff00000f0fffffffff01010101000000ff000000ffffffffff22222222
  | 1, 10 => 0xffff1515ffff15150000cccc0000ccccff54ff54ff54ff54ffffffffaa00ffffffffffffeecceeccffffffff33330000000fffff000fffffffffffff0a0a0a0a
  | 1, 11 => 0xaa08aa08aa08aa08ccc0ccc0ccc0ccc0f0f0f0f00000f0f050505555505055550000000055ff55ff00000000f3f3f3f3ffccffc0ffccffc000000000ffff5555
  | 1, 12 => 0xffffffff050f050f5505550555055505fafaaaaafafaaaaaeeeeeeee0000eeeeffffffff00030003aabfaabfaabfaabfffff0101ffff0101ffffffff030f030f
  | 1, 13 => 0xcccccccc080808080000eecc0000eecc5500555555005555ff000000ff000000003300ff003300fffefcfefcfefcfefc00bb00bb00bb00bbaafeaafeaafeaafe
  | 1, 14 => 0xf0f00030f0f00030ffffffffffffaa003330333033303330aa33aa33aa33aa33ffffffff33332222ffffffff33333030ffffffff000055ffccccfcfcccccfcfc
  | 1, 15 => 0xf0f0c0c0f0f0c0c0ffff0f0fffff0f0f0f0f00000f0f0000af0faa00af0faa00fffff0f0faf0f0f0fcfcfcfc30303030aaafaaffaaafaaffaaaaaa88aaaaaa88
  | 2, 0 => 0xffffffff000500053300330033003300ffffffff00003333eecceecceecceeccafafaaaaafafaaaaffffffff0000fcfceeeeeeeeeeeeeeee5550555055505550
  | 2, 1 => 0xf0f0fffff0f0ffff0000f0f00000f0f0a8a8a8a8a8a8a8a8afafafafafafafaf0a0a0a0a0a0a0a0affffffff0f0fffffff003300ff0033005555550055555500
  | 2, 2 => 0xffff00fffaf00000faf00000ccccfffcccccfffcaa0faa0faa0faa0fffffffff0000fff03f333f333f333f33ffe0ffe0ffe0ffe00000fafa0000fafa
  | 2, 3 => 0xffc00000ffc05540554055405540ffffaaaa0f0f0a0affff0000ffff55ffffffffff0000fafa0f0f03030f0f0303ff03ff03ff03ff03aa0aaa00aa0aaa00
  | 2, 4 => 0xf0f3f0f3f0f3f0f3ffccffcc0000ffccaaaaeeeeaaaaeeee0000aaaa0000aaaaffff050fffff050f55f055f055f055f0ff0fff0fff0fff0f0f000f000f000f00
  | 2, 5 => 0xaaaa0000aaaa00000505555505055555eac00000eac00000050fffff050fffff003f003f003f003f8800aa008800aa000000fffc0000fffcffffffff0000ffcc
  | 2, 6 => 0xffffffff003300ff00fc00fc00fc00fcaa00aa88aa00aa88ff44ff44ff44ff44f0f0fafaf0f0fafafefc0000fefc0000fefe0000fefe0000ffff00f0ffff00f0
  | 2, 7 => 0x5555554455555544fffcfff0fffcfff0fc00fc00fc00fc00ffeaffeaffeaffeaaaffaaaaaaffaaaafffefffefffefffecccccccc0c000c005550550055505500
  | 2, 8 => 0x50f050f0aafaaaaaaafaaaaaffff0011ffff0011af00aa00af00aa00fffafffafffafffaaa00aaffaa00aaff0000eaea0000eaeafcfcfcfca800a800
  | 2, 9 => 0xf0fcf0fcf0fcf0fc0000000055ff0000f300f300f300f300cf00cf00cf00cf000f0f000f0f0f000f0f0fcfcf0f0fcfcffffffff0fffffff0ffffffff0000aaaa
  | 2, 10 => 0xffffffff00000033ffffff000000ff00ffffffff003f003fffffff003333330000000000f5f5f5f5eeeeeeee0e0e0e0eaaabaaabaaabaaabfcfcfcfc0000fcfc
  | 2, 11 => 0xffc0ff00ffc0ff00ffff0003ffff0003ffffffff00000303ff40ff40ff40ff400000ffee0000ffee0f0f0f0fcfcfcfcfcccccc00cccccc00ffffffff33303330
  | 2, 12 => 0xff0cff0cff0cff0caaeaaaeaaaeaaaea0000fefe0000fefeffffffff00000055ff00fff0ff00fff00000ff000000ff00f000ff00f000ff005554555455545554
  | 2, 13 => 0xfff0aaa0fff0aaa0ff33ff33ff33ff33ffffeeeeffffeeeec8c8c8c8c8c8c8c8ffffececffffececff00ffffff00ffffeeeeaaaaeeeeaaaa0005000500050005
  | 2, 14 => 0xff00cc00ff00cc00ffff5050ffff5050aa00aaaaaa00aaaaffffeeccffffeeccfcf0fcf0fcf0fcf02222222222222222fffffcccfffffccceaeaeaeaeaeaeaea
  | 2, 15 => 0xccccc0c0ccccc0c0faf0faf0faf0faf0ff0fff00ff0fff0000f000f000f000f0ccccccffccccccfff030f030f030f030ccccddddccccdddd5050505050505050
  | 3, 0 => 0xfafafaaafafafaaa4444444444444444babababababababacccceeeecccceeeeeeeeeaeaeeeeeaeaf0c0f0c0f0c0f0c03333330033333300fffffafafffffafa
  | 3, 1 => 0xaaaaaaaa0a0a0a0afffaaaaafffaaaaafffffefefffffefeffffffc0ffffffc0af0faf0faf0faf0ffcfcf0f0fcfcf0f0aaaafafaaaaafafaeeeaeeeaeeeaeeea
  | 3, 2 => 0xffffffaaffffffaaf5f5f0f0f5f5f0f0f0f0f000f0f0f0005555000055550000ffff2222ffff2222eeeecccceeeeccccfcfc0000fcfc000000cc00cc00cc00cc
  | 3, 3 => 0xffffcc00ffffcc00aaaaffffaaaafffffffcfcfcfffcfcfcfffffcfcfffffcfcaaaa2222aaaa2222f8f8f8f8f8f8f8f8ffffc0c0ffffc0c04040404040404040
  | 3, 4 => 0xfefefafafefefafa0000333300003333fcfcccccfcfcccccffff00ccffff00cc0000005500000055fcfca8a8fcfca8a8fffffffcfffffffcfcfcececfcfcecec
  | 3, 5 => 0xf1f1f1f1f1f1f1f10f0f0f000f0f0f00030f030f030f030fff00ff0033003300ffff3300ffff330000ff00f000ff00f0cccc8888cccc8888ffffffccffffffcc
  | 3, 6 => 0xf0fff0f0f0fff0f01515151515151515ff00ff000000ff00ffffffeeffffffee000000330000003311331133113311335454545454545454fefefcfcfefefcfc
  | 3, 7 => 0xeac0eac0eac0eac0ffff0c0cffff0c0c44440000444400003333222233332222cfcfcccccfcfcccca2a2a2a2a2a2a2a20000050500000505ffffeaeaffffeaea
  | 3, 8 => 0x5555444455554444ececececececececaaaaa0a0aaaaa0a00f0f0a0a0f0f0a0affccccccffccccccdcdcdcdcdcdcdcdcfac8fac8fac8fac8ff11ff11ff11ff11
  | 3, 9 => 0x1010101010101010707070707070707eeeeee00eeeeee00fcfcfc00fcfcfc0000ff000000ff0000aaaaaaaa0000aaaaffccff88ffccff883333303033333030
  | 3, 10 => 0xe0c0e0c0e0c0e0c0ffff0303ffff0303ababababababababaa00ffffaa00ffff3232323232323232ff33ff00ff33ff008c8c8c8c8c8c8c8cff00ff55ff00ff55
  | 3, 11 => 0xc000c000c000c00e0e0e0e0e0e0e0eeaeaaaaaeaeaaaaaffffa0a0ffffa0a0fcfcfcccfcfcfccc000003030000030300cc000000cc00000000fcfc0000fcfc
  | 3, 12 => 0xffeeff00ffeeff00fefeaaaafefeaaaaf2f2f2f2f2f2f2f2fff0f0f0fff0f0f0aeaeaeaeaeaeaeae
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x301400084028080e00403014080040180802004
  | 5, 0, 0 => 0x30141c001128181c111007940c051088032a060f8003c1d50285418000e28142a1b0006540c050706800a0602800321850185c16160028142a140600140c0e0580026a0305830001250303816110828141e0b0600140c0e0683000a060282c14095
  | 5, 0, 1 => 0x12014161f002814460b060014060e1700400a2d02838161951300c2a0b06280c1c0b060b140a0e158003ca060587c001d50301404001528981c0b060a540c0e058a04ea260285c16165030141c041028180a2500065448050f8003ca0511830001e5
  | 5, 0, 2 => 0xa86c18000ea8b40a0e05831406150580032a0606830403b5030141c2004283816000c8a54740e0580032a050702c560051c8141c0b13a818600e060e146e0e058d800a06028d400345030cc160c19280c620b0600140c30058305ea030a83002005
  | 5, 0, 3 => 0x3014160c21280c820b0600142a400d83000a030a830001e50b8fc160c002818420c1007540c05070f840a061982c401950285418070028180a1a100ed40a020d83000a05070b80e0051e838160c0028f00a210608140c050100400a0605880263b5
  | 5, 0, 4 => 0x300892010028180a0e08089490330583040a0602838341050311c160a1028181c0b0804d40c02008003aa0307118160c50291416000ca838160c000a540c022200400a0602880443b503100420c1028180a0e138794740e0583000a030b82c86005
  | 5, 0, 5 => 0x1e838160c0828f41c200c87942a0b0600052a2601838161950286c18000928181c0b0613940c05010049aa06028383420503038164c0ca8f4160c100ed40c050112c00a060702c4e1d501838160c25280c040b06001406150a03000a0307080321e5
  | 5, 0, 6 => 0xc1c000c8794a6050100400a52028384022503014020028a9401c0b0613140c0e0d0803aa4f0283834205
  | 6, 0, 0 => 0x30142a0b2686580c053082c18106031001c0b0806580c050702cc019602838161b1006580c050702cbe196030141c0b0617980c0501174180062e038160c080758b60507030401e6031681c0c100798b2050702c180062c0141c0b0600180c0505830ae3b602838ac200c87980c3007030aa546
  | 6, 0, 1 => 0x3014e2200f1c180c0501038026f6120141c0b0613580c053702c18006030141c200c86180c440702c186d6030141c2e009b180c0517004d63b60305c16010007580c6a3497418006340142a0b0600180c050719c18106331941c0c100798c80e060003c1d6030141c0c318798c40e05830401d6
  | 6, 0, 2 => 0x240141c0b1006580a0e3e030401e6299ec0a0e058658f4050702c18206031e4f00b0600181c7705830401d61c838160c1007580c760702c1800603038500c0007980c050706802206340141c752a86580c1520174180063a0141c0c0007980c4407080321e6030141c0b061cd8c80e05830e41d6
  | 6, 0, 3 => 0x3014160c0022580c050702d10196280141c0b0604180c0e43880321d6120150c0c0007980a0e060803c856420141c0b0600180c050a83000836030c01c0b0600180c054102c1800603038162840a018d00b10064761d63f8141c0b060818fc050702c1820603038167d0c87580c470b82c18006
  | 6, 0, 4 => 0x31242a0b0600180c050702c4e806488141c0c1007980c054802c180060301418010004991e0505880323b602a381c0b0006591a050702c40196278141c200c8799180507080321e62e03816200c87580c1705830001d60301516200c87980c050aa281800603014160c3180180c400702c186f6
  | 6, 0, 5 => 0x3015360b0600180c05070b8027d6031681c0b0626980c1505a64180064c0141c0b0608180c970a82c1800603030d61e1d8758a60e05800321d60303816961007580c6a0a9741800603038160c3687580a0e05830ac106030142e0b4a80180c050703034206030141c9449a058c89205830001d6
  | 6, 0, 6 => 0x703142200f075800030702c0019503280880b0600180c4007030201e60302c189f1d87580c0507030be1e62980c2e0b0600180c0e0f8803c1d603008880b060018a62602854160c61e0141c0b0604193c050702c18006298141c0b060b18003d0702c182054e8141c0b1006580c5d06080769c6
  | 6, 0, 7 => 0x30142aa70006580ca60aa9418206030141c350820d8a605070b802006031a81c0c002918a6a30702c182062d83816200c87580c050105c0200603124160c100ed944050702c18096031a81c5d0806584c050702c18166280141c0b100658d005059ac323b603014f20b0006580c050a8309a1e6
  | 6, 0, 8 => 0x288c1c0c1007980c0e061f43c1d6030154a0c3184980c050b82c14206030141c6b0c87989e050702c18106031002e0b0600180c0e05831581d6031681c0b060819560507030401e603038160c102a980c0b0608076a9603014820b061358060e0586c18006030141c0b5400180c400702cfa196
  | 6, 0, 9 => 0x303816b40604180c055982c180060301416b20c8ed8d00507030201e658838160c1007580c490702c186f6030141c0c4407980c05072c0321e603038160c392bd80c0205830001d6030141c0b0618d848050707c401e6032b81c0b0608180c05072b4321e6298142a0c0080180c470702c18106
  | 6, 0, 10 => 0x3038160c002f180c6a07174184d6030142abb060018e8050702c1800603038160c002e980c055c82c2019629838160c102e180c050b82c864d65b8141c0b060818c80505830203b629814620b06001878050702c40196030141c251006580c9b5b02c180065a8141c0b0608180c0e05830982c6
  | 6, 0, 11 => 0x278141c0b100659440505830403b61202c18201d875982050702c182060301416c00c8ed80c0e17004201d6120141c0c3e8798d0050b82c180060311c1c0b2188180c053482c184d6120150c0b0600189e050700440bf65f0141c0b1006580a0e3e02c18206340141c0b3e86597a0505830403b6
  | 6, 0, 12 => 0x31981c0b219ad994050702c1820603014040e0084180c330583040c9603038160c0831d80c0e05830d81d664038160c100759620e0583040c7603014f20c0007980cc60702c20c560303802205f87580c470702c4019603038160c08311922050702c18206618141c0b06081984050702c00196
  | 6, 0, 13 => 0x3054160c003459a00e060803c1d603038161f1007580a0e05b3c0019603014040e100a980c0e05b3840af60303816cd0c87580c050729c00cc602838160c1b00180c4007030fa1e60302c00191d87580c660702c86ad61e0141c0b061f59960505830403b61c8141c0b40a018c80505880323b6
  | 6, 0, 14 => 0x3d038160c100758780507030401e6030142a930600180cd70702c18206031681c0b0620580c0b6708076d6612014160c358ed80c051712c403b60301416000c84980c050706840bf603014160c5804980c056a82c182066a0141c0b060019a6050702c2c2066901416200c8ed80c6a0b97418006
  | 6, 0, 15 => 0x340141c75061558d00e05840321d60303816200cb1d80c05071c8321e63d8141c0b0636d8a00e05830201d600038160c100a540a0e060803cda603015b20b0600180c055c830201e6488396c0b060818a6030702c401960702c18200eb6180c1705a6418006030142a0c00291800060289400195
  | 6, 1, 0 => 0x47814160c100ed80a8e0702c180060329818200f0ed80c050702c184c6030141c0c6e079890050702c18cd603014188b1007980a0e2b1c4401e6478141c0b0806580c050702d60196478141ca710331848050702c3e206030141c2e00b3580a230702c18206240141c0b0608180c0517004003b6
  | 6, 1, 1 => 0x283816e40608180c0e2e830209c6510142e0b060019c6050702c18206030141c35100d180c050b82c96006030141c0b0638980c0549000321e6033841c0b060819c0050702c18206030141c0c6f87980a0e1706c182060301404a56f08180c4707030401e60702c18000eb6d80a0e05b7418006
  | 6, 1, 2 => 0x31241c0b0604180c0501038027d6030141cea0080180c050b82ce2096031101671101c180c050583020e96298142a0b0006580c0505831d03b6738141c0b0600180c7b0702c184c6031981c430007980c022482c18006030142e0b6700180c0507031cc1e6298141ce505831848050702c187d6
  | 6, 1, 3 => 0x798141c0b1006580c0e0583020a96790141c0b100659e2050702c18206030141c0b7800180c05060003c1260283818ef1007980c660702c8672613014060e05831872050702c1800603038160c003b980c050702c18ed6280141c0b060818480e100643c1d60283816160006580cec0583040eb6
  | 6, 1, 4 => 0x3202c18101d87580c050b82c024d603038ba200ca7191a0e060803c1d60311c1cf70608180c0e060803cc767b00c1c0b0600180c47059c44070603038160c318758d0050702d9a196033181c206287980c050aa9c180060301416000cbd5800060702c22205030142e0b063d18d00505800323b6
  | 6, 1, 5 => 0x2839f40b1006580c413b02c180065e8141c0b0604180c6a2e830d63b6030141c0b063e5878050702c182060301416200cba597a0b06080761d6031981c0b21be180c155283040bc632038160c102f1878055283040126000142a1b0600140c664902c86006030141643001c180c0b38880e01d6
  | 6, 1, 6 => 0x610141c0b0600189e050702c1820603298160c100ed80c050702c18dc60303a0228408798480e05830201d6030141c0b8006580c050abfc18006033f818207e8ed97c050702c18206030141c0c7e07980c0501004400067d80c1c0b060018d0050702c187d603014160c179518c8050a82c18006
  | 6, 1, 7 => 0x828141c0b0600180c050f830001e6030142b040080180c400702c18636030141c0b060e1996050702c18106320141c0b0806581c0c2b0803c1d6478141c200c87980c0505824323b60283818160007980c050640c3c3b63202c40191d875a04050702c182060311c1c0b060818a6050a830001e6
  | 6, 1, 8 => 0x6980c1c0b0608180a0e05b3c18006030142e0b6f0019a4050702c20196030141c550c9519a80e05830001d6278141c2e0088180c0b14080323b6838141c0b0608180c490702c187d603054160c2687580c055c82c40196000180a210608140c05000660c1e603038160c2f8758a6052082c18006
  | 6, 1, 9 => 0x85014160c100ed80c0e05ab4321d603016120b000658a66a071741800624038160c1007580c0e059ac321d6030141c4b102fd8a67b0702c181d6298142e0b218018060e0583040db603014160c0004980c050702e101960303816ce083599a40505830403b6030141c2e258418480e05880321d6
  | 6, 1, 10 => 0x30141c2e000a980c0e87830010e646838160c1007580c050700400bf6120141c0b0633580c792202c1800603014040e008818c8050702c184d603038160c1031d80c050102c184d6658141c0b1006580c0507250030d612014160c000ed80c0e05831101d603280660b0608180c0507430330b6
  | 6, 1, 11 => 0x305c16ce0007580c05070b802ad6030141c2e009ad80c152002c184d603016220b0600180c050a830002a6030390e0c1043980c05070b834206001ec060e0583151e050702c18106030141c0c8007980cec0583064c9603038160c0044180c0e43974182060702dba0c0007580c05540803c3b6
  | 6, 1, 12 => 0x3014040b6f00180c0e05c5440bc6031d8160c100ed80c28060803c3b603038160c768758a00e05830401d602854160c0036d80c7905830001d65e8141c0c100798060e058308600603014160c8a0498a62601838160c6898141c0b0608180c0507082241e6030141c0b063f180c050583000eb6
  | 6, 1, 13 => 0x3016320e008819e6050702c18206031001c0b0622180c0507032301e602a3816200c8ed80a030702c001960702c18200ec5d80c050a8040019603014160c818ed80c050702e02276030c0160c100ed8060e0583000196298141c460583180c0e05bc0001d60303a2c0b0006580a0e05830001c6
  | 6, 1, 14 => 0x301420190f0ed80cb905830201d68e038160c1036d8780e05830401d6000180a020080140c0510830401268d8141c0b0608180c0e000643c1d60302c18b21d8758c80507080321e62e0141c0b0600180c050719c00196030141c200cc698c8050702d2c20603014160c003d580c051882c00196
  | 6, 1, 15 => 0x31a8ba0c000ed80c0e05831b81d629a8c1c0b0600180c6a06081483b6031a81c5d0617da3a0507030401e603038160c3eb458060e0583000296340141c0b5686580c05070b84022603014160c103a59a40507080321e632054160c000758d0050702cd61964f014160c100ed8a71c0702c18206
  | 6, 2, 0 => 0x30142a0b0648980c0e8b030001e63203816100c87580c059088033206030c01c0c0807980c0e05830411f60324816000c875a040e05830401d6030141c0b0647980c6a0717418cd6120141c000c87980c0505aa0403b60305416280600180c150583000bc627838160c10075878050583000126
  | 6, 2, 1 => 0x30164e0b0600180c440702c001961e1001c0b0608180c05060020c1e603014620c0007980c0b06081743b629838160c002e180c0e5b030001e60303816280806580b260702c1820603038160c92c9180c02220380220603014160c048ed80a0e67880aa1960348c1c0b0608180c050702d64196
  | 6, 2, 2 => 0x1c8141c0b80a0580c0207004401d6030144a0c0006580c050740c321e632038160c26875a14050702c1810603014160c004ad80c0e05832541d603038160c104a5a500e0583040af603015242e008019a4050702c181060302c18000907580a450702c40196031981643080ed80c0b0608076bc6
  | 6, 2, 3 => 0x4f0141c200c87980cec0588032c9689838160c1007580d302e830403b6298141c200c87980a0b67880323b6030154e20660ed80c0e058325f2e603038172d0600180c0e05830012c6030141ca8080798060e1702c1820632014160c358ed80c05058322800632038160c1044180c050729c6a206
  | 6, 2, 4 => 0x303a660c10439848050702c0019603100160c0004980c760702c1810603038500c080798a61505830001d6030c01c7506155848050702c18ad6032981c0b061f5a3a050702c182060303a640b06001848050702c186b63300c1c0b060019a6050702c2c0060303a620b060018060e0583002006
  | 6, 2, 5 => 0x2a381c0b0806580c0b000660c1d603281d80b060c9890050702c18006320141c0b061f580c05008807736603038160c9a87591e0e05880321d6030c01c0b0604180c059a02c186d603014160c190ed80c4407030001e60702c1816000758000e058300029534015240b000658a6030702c00196
  | 6, 2, 6 => 0x3016740b0600180a0e064e4401e6030141c0b064e180a0e1706c18006030141c0b0645180c05058300051603014620b0600180a0b6e830403b60305c1628060018c80e100643c1d69b8141c0b0608180a8e05830403b62e038160c00075800030a82c180053203816961007580c050a83002006
  | 6, 2, 7 => 0x32981c0b0618d872050702c2019603014053d008818a6050702c184a60319886200f0ed80c0e05a05001d6030141c0b063a193c050702c181060303850200c8798a6660702c86206031d81c0b061b180c059e02c1800603014173b0c8ed80c470583000706030141c0c104698a6050102c18006
  | 6, 2, 8 => 0x30141c0b0650980006028381627503038160c1050580a0e0588032db603014820b0006580a0ea002c18206030141c0b064fd9e2050702c18006030167c0b0600180c0505bc0403b61c814160c100ed8a0050702c18006031a81c0c082918a6152002c18006030142e0b0031580c050a800321e6
  | 6, 2, 9 => 0x29838160c100a58d005058003306612015240b0600180a450702c1820603038160c8407580c0e05a5840af603014160ca30ed80ca076080321e603038160c082f1878050702c180065111c1c0b0608180d450702c1820603008920e0088180c0507032881e600018660b0608140d435b02c18006
  | 6, 2, 10 => 0x30381820a587580c0e05ad0180060305c88711007980c0507080334a60302c20191d87580d492002c18006a40141c0b1006580a8e07080321e602838160c0051d80c470702c18006030141c4d0c87980c1552880321d6278141c0b060018a6260283816196030c01c0c100798c80b061ac761d6
  | 6, 2, 11 => 0x30145c01080ed80c0e05cbc322c603014040e258818060e0583000db60302c18321d87580c0e17004001d66980c1c0b0600180c050a82c00196030c4880b0600180c050ad34401960282d9e0c100ed80c05a6030001e6320141c0b0633580a0e05b3c2019632014160c000ed80c0e0588032bc6
  | 6, 2, 12 => 0x283816dd0604180c6a071741872602a381c0b0604180c0b060020c1d6030c4160c0007580c05a7804403b60302c18201dc41816dd06080761d602838160c0053980c0517080543b602838160c0380180c05008817e3b603014040e008018060e05830001d6033181c0b0031580c050b90c001e6
  | 6, 2, 13 => 0x30141c0b1906580c0501030020060283aa40c1007980c0e0588032af6298142a1b06001848050b9c4401e6030141c0b0654580c0507030121e6030381643102bd80c05058309a126031ec1d2f0c87980a0ea802c18206488c01c0b0608180a15058302c0060303818208d075890ec0583040c96
  | 6, 2, 14 => 0x2983816200c87580c152003002006478141c0b0006580a0e05b74401963401416100c8ed80c050583014206aa8141c0b0608180c050a830001e6030141c0b78041872050702c18106aa0141c0b1006580c0b78080761d63403816000c87580c050702cde19603014160c398ed80a0e060803d536
  | 6, 2, 15 => 0x31241c0b0600180c050b82c8600601838160c1b00180c05208b802006030141c0b8a8818a71c0702c180060000c1c0b1006540c0e2e830009c68e038160c0036d878050aa941820603080321e1d875ab0050702c4019603014820b06001800060702c40135ab8141c0b06081aac050702c18206
  | 6, 3, 0 => 0x29814620b060818c80b06000761d6ae8141c0b0608180c05358643c3b6640141c200c87980c05ae02c1810603038160c1056da900e05880321d6130141c0b0636d8d00505830010660283816200cd6984805100643c3b603038160c002a5800060283834205030142e0bac8018a605070b802206
  | 6, 3, 1 => 0x3038ea0c2ac418480e05830001d6030141c0b0658180a17058302c006031a62c0b0600180c0e80a043c1d60305416000c87580c4405880323b603016be0b0600180c0e0583040bc6028381752060818a67b01838160c632038160c6687580d5e0702c182060348c1c0b06001848050b82ce2206
  | 6, 3, 2 => 0x7540160c1007580a0e058300029603016c60b0600180c050a8b802006320141c0b0006580c050102c001960702dba0c0807580c05070b8202a6030141c01082fd8060e1702c180060358c160c105898c8050702c18ad61c8141c0c100798480505830203b6320141c0b061ad80c15b0830401d6
  | 6, 3, 3 => 0x311018200f0ed80c0e05bc0201d603038164d0c87580c050702c183261201416200c8edac8050702c182061e01418200f0ed80c152002c00196030141c2e2580180d3105830403b60280c2a0b0600180c0b064ec761d6298141c000c87980c0507258401e6030141c20152fd800060283840225
  | 6, 3, 4 => 0xac0141c0b06081848050a830001e628038160c978b1890050702c183260303820190f07580c05070b8026f6340142a0b0006580c172202c001960702c18200eb6d80c4105830001d624281d80b06081aac0e05830401d6030141c0b360658900505830403b6030141c01104d980c15060003c1d6
  | 6, 3, 5 => 0x283a800b060019ec030702c18206298981c0b0607580c050700440516120141c100c87980c054802c0019603038160c1059580c0505831da3b628014160c100ed8a6050583000126000181c0b0613140c05073a80220603014660b0608180c170590c001d60303817151007580c05070b8024d6
  | 6, 3, 6 => 0x3014040b0600180c0b5a030403b60358c160c0007589e0505830403b603014160cb30ed8a60e058300029632038160c568758c80e05830d61d6340141c0b2686580c0507334321e600098060e0583140c05000643c3b6640141c0c1007980c050a85c0200632015240b0600180a0e0580032db6
  | 6, 3, 7 => 0xc0501004403b6030141c01102fd890050702c181062402c18201d87580c0e05830de1d6281ec1c0b064bd80c2e00880761d603014042e0080180c0e05830641d603015aa0b0604180c0e9882c18106
  | 7, 0, 0 => 0x3008880e0583040e240285c1c0b06081c0006b502c1820b130180a0e5383040bf7030141c0bb488032e06028388c0b06001c0c050702c1820b4381860050702c18207299980a0e0583040e0602838165d061c9ca6050702c18011038180a0e058309a1970303a020c100783ae063d81416200c8edc0c05070b8160c3938180b670702c18207
  | 7, 0, 1 => 0x180a0e05b3432c06028082e0e00881c0c0505830403b383818cc05060803c3b70301418011007876e060285c1c0c39079c0c05070b8176c1038000c172202c18006000180a0b0006476c06029e41c0b10065c48050702c18200838000c0e5b02c18106030141c0b0600198e06a48142a0b06001c0ca022038160c10381ad6050702c18207
  | 7, 0, 2 => 0x340141c0b8088032e240283818200f20dc0c05b7838160c103818ea0b06080761d7000141c0b0628440c06028541ca710065c0c05b703816000cb801a00507030401e603014f20b8083000e00030141c0b064ed8000607030201e0eb0180a0e0610c201e7030141c20150643ce06b68141c0c10079c0c050b83816430038000c4005830403b6
  | 7, 0, 3 => 0x30141d730588032e0601038160c10075c0c050703041720f38000c0e05bc0401d6120141d01060803ce0607250160c10075c0c0534838160c00381880170702c18207030141c0c080643ce06b88141c0b06081c0c054902cba0c003818cc0e3a82c8620703015242e0583000e060282ee00c100edc0c050a82d4a200cb8180a170702c00197
  | 7, 0, 4 => 0x181cb60588032c060702ec20c10075c0d49503b0160c10381aec050702c1810700014ca0e060803cc0003038160cba87580d7402838160c103819360e5b02c18207000182e0b060003ac060285c160c21801c00680283816100cb0180ab30702c1820703014160c100ec58e0650038160c10075c00050702c181610301a920505830403b7
  | 7, 0, 5 => 0x340141c0b6783040e002e0141c0b060818000602838ce200cb01a1e0b06080761d7030141c35060403ce000303816961007580c050702c180064b818d4050717418007030141c2e008821ae060285c160c00065c0c050702c18209738181c0b0610c41247032801c0b063343ae0602838160c00151c00680282c18201db0180a0ebb830401e7
  | 7, 0, 6 => 0x30141c0b8210c40e0602838177a10065c0c050b83816206638180a0e05de418207031101c0b8083040e24028390c0b06081c0c055c82c1810bc38180a0e8782c1810703038ea0b0608220e0002838160c0036d80c050702c196c0038000c0e100643c1d6030141c43100643ce0602db81c0b10331c0c05070b816010038180a0e53830401e7
  | 7, 0, 7 => 0x30141d7e0600440e0602838170410065c0c6602854160c0038180a150583002007030141d69060803ce06071d56c0b06041c0c050702c181015389140050702c1820703016fa0e0583040e060285c167110079c0c050702c40199238180a0e05830201270301416200c8eef8e0602838169906001c0c050702ef60c1039a00a170702c18207
  | 7, 0, 8 => 0x3014160c100ee6ce060702c40191d875c0c050702c18205e3bd8a6050702c1800700018d45d0608076c060283840550c879c0c05060803cfd1db8180a0e0583041817036001c0b060803ae060282c18101d875c0c660702c18430838180a170702c0272700018880e0583020c060702cba0c10589c0c053c83818200f38180a0b065fc403b7
  | 7, 0, 9 => 0x30141c0b0084032e680283816a506081c0c490b838160c103990f60e05830401d7030141c0b060021ce060285efc0b06001c0c05070d440190f38000c5a0702c18206030141c0b0612c00e060702c18000f075c0c050b83818000f38181c0b06082c50e7000900a0e100643cc06500141c0b00065c0c660283816430838180a1705e08e2207
  | 7, 0, 10 => 0x30141c750615432e060702f080c10075c0c050702c4019093800c80e05830001d6000180a0e05830c6c060583086201d875c0c050702d9c0c003818d40e2e83040107030141d73060803ce060282c18100f0edc0c6a0b838ba0c1038182a0e0583040d17000181c75061543ac0602838178306081c0c660283816100cb8180a170583000707
  | 7, 0, 11 => 0x301686150583000e06028381610c3065c48050702c182041b8180ad90702c182070302c18200c8ec3ae00030396c0c1007980c0e0588033720eb8011a0507030401e6031ec1c0b1403040e0602838160c978b1c0c050a83818205238180a0e058330a207000180a0e1288032c06028541c9306081c0c0e3aad816200cb81ada050702c18207
  | 7, 0, 12 => 0x30141c0cc58003ce060283218200f0edc0c05014f4160c1038180a0ec502c18107120141c0b8083040e0602838160cc4881c0a0e05b3c18200cb8180a0e05e2018207120141c0b060003ce060282c40191d875c00060702c500c0030180a0ec382c18207030141c2e0088076e0602838160cac841c00062203816200cb0000c05059c440706
  | 7, 0, 13 => 0x30141d04060803ce00488141c0b0608180c7b0702c192f163818cc050702c184d7030141c0b060049ae00029941c0b0608180c050a83002201db8180a0e10000321e7036300a0e0583040e0003014168b1006580c05071d418200f39600a0e05830401e70301418200f0eef8e06350142e0b38881c0c7b02854160c0038180a0e1717418007
  | 7, 0, 14 => 0x31a81c0b060003aea20285c1c0b06081c0c7b0283816100cb8180a0e1702dbc207031001c0b8083040e0602838160c3e849c0c051703002201db8180a170702c9620700018160c358ec3ac0602838163506041c0c0505830866b1db8180a3105830403b7030141c0b8080032e0602a481c200c879c002402838160c0830180a0b100643c3b7
  | 7, 0, 15 => 0x3014040e05830e4e06501a81c5d06081c0cc60283816000cb8180a0ec502c40197031980a0e060403ce0602838176906081c0c6a0282c18101db81b1a050702c1820703014160c0007a40e060285c1c0b00801c0c0224838160c1038180a170702d9c207000141c0c2b0803ccd3298141c0b06081c0c0505830d6191dbb200a0e0583040197
  | 7, 1, 0 => 0x3038eab6060803ce060282c18207e8edc00060702f24431030180a0e060803c12703038ea0b060403ae0602e44160c100edc0006074c4160c1030180a0b2188077907120141c0c1063c3ce0602839280bb6081c0c0e06081021e0eb8000c050a82c184d600038160c508803ac060282c18201db59c0c05c7038160c10394c0a0e0583040db7
  | 7, 1, 1 => 0x3038160c086503ae0633038184310079c0c660702c86200038000c4407030401e6030141c0c086183ce6802838170106081c0d930283816200cb80048050702c40196030142a0e5383040e0602db81c0b06001ca6050702c18200eb8181c0b060821a1d7030141c0b10065eae0602ad8160c100edc0c050702ee00c0839a00a0e05880323b7
  | 7, 1, 2 => 0x3199240e0590c40e06530541c0b06081c0c0507658160c0838180a0e0590c40707030141c0bca83000e00030141c0b56865800060702c187d0eb0180ae505830403b7030141c0b0604058e00240141c0b060818000602838166b0cb000a67b02838160c6000181d160583040c06a48141c0b06041c480507030ac200f3818cc050b82c18007
  | 7, 1, 3 => 0x30142e2e059c440e680283816200cdc9c005c0702c18200eb0180a0b10065983b7030141c0c0007906e0602838160c3e865d2205071d4160c1038180a0e05bc01820703014160c1000024e000280c1c0b0608180c050702c18de0038900a0e06081021e7030141c0b4d00032e06c00141c8a06081ca6050702c18200f38180a0e05830004a7
  | 7, 1, 4 => 0x303816200c87648e00030141c670608180c050702c1810cc3800a60e05830001d6320142a0e0583040e5302838160c21801c0c050740418000f381b006a0717418207030141c0b0618c24e06cb8141c0b10065c0c413b038160c1038181d0f05830201d7000181cb60583040c06330141c200c879cd0050583040191db8180a0e00880321e7
  | 7, 1, 5 => 0x30141c0b065fc20e0602838195910079e90050702c18200eb9900a0e1702c18207298141c0b0600032e0607668160c10075c0d990282c18201db81940050702c19087030142a0e7f83040e0602838160cc5801c0c050583218201db8182e440702c18727030141c0b80a0500e0602838177010065c0c260702c18200eb8182a0e05830001d7
  | 7, 1, 6 => 0x30141c0c08079fae06028b8160c080edc005002838160c1030000c053c82c1800600000060e0583000a060702c18200eaf1c0c05ce838160c1038181d313a82c18207030141c0b80db040e0602838160c86151c0c050702c401916381b380505830403b7035240a0e0588032e060702cba0c00075c0c050702c419b0cb8181c2e05830001d7
  | 7, 1, 7 => 0x305c1c0b061c83ae0602838160ccf001c000620038160c3eb0180a1505830001d703014880b0608076e060282c18205f8edc0c0501038160c0038180a0e171d402207030141c200cc183ce06330141c7506155c0c0e05830001d8738180a0e0f830401e70016c1c0b060803ac0602839280b06001c0c050597418101db8000c6a0717418106
  | 7, 1, 8 => 0x36840a0e0583040e2402838160c1063dc0c0e0583040d6923818170114030403b7031ec0a0e100643ce060702c184308075c0c0507680160c1038180a0e058333c2c7030142e0e05b7840e06cf8141c0c10079c0c05a782c18201db8181c0b67030001d703016d40b0608192e063302c18201d875c00050702c1856103018160c00880761d7
  | 7, 1, 9 => 0x30141d090588032e0618038160c10151c003c02838160c1030182a400702c1800703038160cc48803ae063501418200f0edc00060283800190f30000c0505831643b60303816280608100e060702c18100c875c0c05071c440190f38180a2e0590c403b7030980a0e0580032e0602838160c10049c00060283818b00f30180a1505880323b7
  | 7, 1, 10 => 0x30141da20583040e063c9101c0b06081c0c0e3a830401e0eb8000c050702ce4196030141c0c860403ce060282cba200c8edc000622038160c1030000c6a0717440196120141c0b0608076e060283840190f3f5c0c051702c40191db8000c055c82c18106320141c0b06082c4e060283816100c875c0d4902838160c3eb8181c0b06082e41d7
  | 7, 1, 11 => 0x35240a0e060803ce00278141c0b0608180c050769c160c10381b00050702c18007030141c0b06004d8e0602838160c00699c0c660282c186b1db8181c0b060813e1d703014160c009ac76e2402838160c10205c0c0507694160c0038180a0e100643d0b7036900a0b0608076e0602838160c1068dc0c050a83818010838000c05070d440836
  | 7, 1, 12 => 0x30141c0b0806500e060b83816ce10075c0c7b05830403b0eb8180a0b0608077aa7030142a400583000e06028385c0bd4881c000602a4816000cb0180b110702c18207000188e0e0583040c06028385c0c00841c0c05b5038160c0038180a1507030402a703198620e0590c40e0602838168a06001c0c0518838160c08381b50660702c86207
  | 7, 1, 13 => 0x3014040e05b7840e060282c02201de41c000605830003b0eb0180a0e058309a1d70302c18201d875ace060282c1843000edc0c790702c18200eb8180a0b06081003b7001900a0b0608076c06331ec1c0b21881c0c6a0702cba0c0038180a0e0600440bf7030381769060803ae060283816000cb15c00060702d680c1030180a0e0583040eb7
  | 7, 1, 14 => 0x30141c0b0633432e0602838160c083f5c0c050702c195966b81b50050702c86207030142a0e0088032e06d58141c0b10065c0c0507644160c0838198c050702c1800703014160c0006476e00031981c0b2180180c050702c18208838000c0e058319a1d6030141c0b06041ace060282f040c100edc0c050702c184366b8180a0e86080321e7
  | 7, 1, 15 => 0x3038160c0807458e06028385c0b80a05c0c6602838160c3eb8180a0e05830027d7030141c0b06081eae0003038160c1031180c051883816200cb9a00a0ed602c40197036a00a0e05d6440e5302838165d06081c00060282c180009314c0a0e1702c18207320141c0b0608020e060285418200f0edc0006070b802200eb0180a0e5b02c18107
  | 7, 2, 0 => 0x30141c0b0806598e0003014040e0088180c0e05bc018200eb8000c0e0583040c76030141c200c8797ee00030141c0c3907980c050729c16000cb8180a4105830403b703014ba0c1007876e060282c18201da71c0c0507394160c0838180a0e0583041ad70303ae60b060803ae06028381601101c1c000663038162062b000a6030702c18206
  | 7, 2, 1 => 0x30141c0b0643020e06c71001c0b06081c0c0e05a5818200eb8180a170590c403b7030140417059c440e06029a4165d06001c0c05076c0160c1038180a0ed782c18207340141c0b06082e4e060282c1820660edcc8150702c18200eb8180a0e060803dae7299980a0e0583000e5302838160c00801c0c050702c189a0039a00a0e0583020197
  | 7, 2, 2 => 0x30381704060803ae0602838169610075c0c050702c1810d8b8180a0e05aec18007030541c0b1403040e060a838160c102f1c0c050702ee00c1038180b6e05880323b7036640a0e0583020e3c02838160c10049c0c0e06080321e0eb8181c0b10000321d7031a81c5d0608076e0602838ea0b2a865cc80e1702c18200eb818160c100eef81d7
  | 7, 2, 3 => 0x2c0141c0c1007906e06a48141c0b06081c005302854160c0030180a0e0583041b37030385c0b1403040e003403816200c875872050702c182040381b38660702c86207036700a0e0583020e06028394e0b10331c0c050b82c18000f38180a0e0583041b27032481c0b100643ae06028381820c3079c0c0507080321e0eb8000c0e05c0450816
  | 7, 2, 4 => 0x3038160c008403ae06028545c0b06001c0c0522038160c0838181c750583040c47035240a0e058319ae0602838160c082fdc0d7402838160c0038011e050702c4019603038160ccf0003ae06028385d7000881c0ca00702c18000eb8000a0e058302c006322800a0e0583040e0602838160c100b1c0db402838160c1038181d7e8b02c18207
  | 7, 2, 5 => 0x3281d80b0608192e060282c196c100edc0c0e0583040120eb8180a0e05c304019703014160c100ed92e0635014ba0c100edcc805076d4160c1038180a0e9382c18207030142e0e05ea440e06028385c0110001c00060282c00198330180a0e060820c1e703014620e060803ce240283818200c879c0c050b82f040c003818cc0e05830201d7
  | 7, 2, 6 => 0x30141c0c10079ace0003038160c4f87580d4902838160c4438180a0e05830412b7036700a0e0588032e00030c5d80b0608180c0e0583021860eb8180a0e0583041b6732038160c10076c4e0602854180110001c00060717418204e30180a0e05c1086007030141c2e0590c20e06028541c0b08065c0c05490385c011038180a0e05880337c7
  | 7, 2, 7 => 0x30141c0b060826ce0602838160c00291c0c050702c1820dcb8000c050702d0280600018920e0583040c060282c1871101c1c0c051882c18200038180a0ebf03002007036e00a0e0583040e0602838170400065c0c050702c86205fb8180a0e0583064c97030141c2e0584032e6402838160c00075c0c050709418200cb8180bb705830403b7
  | 7, 2, 8 => 0x31ec1c0b060403ae060283b760c10079c0c050702c41ba0cba300a0e0583040197030381701060003ae6402838170106081c0c05073b040190f38000c050702c1900603014160c2588076e06b5038160c00075c0c050702c500c003819400505880323b7000181c0b0608152c06503b05c0b06081c00064b838160c1030180a0e0588032bf7
  | 7, 2, 9 => 0x30141c0b060018ae060702c18200ec41c0c0e05830201d6b38180a0e0583020807031980a0e058319ae00320141c0b0604180c050702c180166b9400a0e05830402c7340141c0c100643ce6802838162000065c0c050708032cc0f38180a0e1702c186f7031980a0b0600076e060282c1801000edc006405830403b0eb0180a0b67030403b7
  | 7, 2, 10 => 0x303816200cc183ae06028541c0c08079c0c050b838160c04b9901c0b06080201d7030141cea0583040e000302c500c100ed80c050702c18811638000c055c82c18206030141c0b060437ae0602838178206041cd0054903816200cb8180a0e0588033bc7030141c0b2e8309ae06028385c0b06135c0c0505830d63b0eb818800e0583040127
  | 7, 2, 11 => 0x3014820e0583020e063d83816200c875c0c050717418100f38180a0e05830209c7000181c0b061ac3ac0602838160c219adc0c050702c182028b8180a310702c18207030141d04060003ce2402838160c10065c0c170702c500c1038000c050702c19086000901c0b060803ac06df0141c0c10079c0c05071d5140c1038180a150703002207
  | 7, 2, 12 => 0x30141ca70583000e060283816200ca01c00cb02838160c103000c8050702c401960325c1c750583040e063d8141c0c40879c0c059e038160c1038188e0e0583040707000180a0e0643216c5302838160c0b081c00060702c18ad0eb0180a0e0583086ad703016740e0583040e0602839280b80a05c0c6a071d4ba0c1038180a0b80880323b7
  | 7, 2, 13 => 0x30141c0c818803ce066301416200c8edc0c050702ed20c0038000c0505840323b6030141c0b061f43aed3298141c0b06001c0c050702c181066381b2e0e05830401d7030141c0bc108032e063303818200f075c0c050702c18ad0cb8180a0e05830d6197000181c0b000643ac00030142aa51006580c050702c86000cb8180a150b82c18007
  | 7, 2, 14 => 0x31ec1c2e058325ee060283817bf06081c0c7b028385c011038180b3e0702c18207000181c0b67081acc0602db81c0b08065c0c05074f416200cb8000c05070b896206030142e0e058818ae060702ee00c10075ca6050702c18006db8180a1507080321e7030142e0e0590c20e060285c165d06001c0c0e05dc1680c103801a4050702c40196
  | 7, 2, 15 => 0x3039280b1403040e000303a2c0b0600180c050702dfe0c00381a860e5b02c18207121980a0e060803ce6450038160c10075c0006028385c010030181c0b060803a2c703014820e0588032e060283816200ca71c0d490702c18200eb94c0a0e05830001d7030141c2e100643ce06029041c0b061b1c0c05b702c18201db8180a0e05830fa1e7
  | 7, 3, 0 => 0x3016020c1007876e06028541c0c3e879c0006028c4160c00316c0a0e05830401d7120141c0b0608000e0602838412f0c879c0c050702c181064b8000a030702c18006032801c0b1403040e00478141c0b0608180c0b06080761d64b8000c050a830020063203b6a0b060803ae0602838ea0cb6155c0c0505e5418201db8180a150588000197
  | 7, 3, 1 => 0x30141c0be103020e060283b820b06081cd0050702c40198338181c0c100783ad67030141c0c218003ce0607030e2200f075c0c050764818200f38180a0e06081001e703017800e0583040e2402a481c0b06081c0c260702c18000eb8180a400702c187d7032800a150583000e060a82c18201d875c0c0501054160c0038180a0e05832d8107
  | 7, 3, 2 => 0x1a00a0e0580032c06500141c0b08065c0006e183816431031901c0b80830401d703015280b0608076e06a49001c0b06081c0c66070b816431039a0f6050702c4019703039cab60583040e0602838160c219c9ca07b02838160c1038180a0e06000321e7036700a0e0583040e061702c18201d875c0c05010b8160c0038180a0e0583041b17
  | 7, 3, 3 => 0x180b210608240c06189101c0b06081c0c050702c41c50cb8000c9205830001d6030141d4c060803ce060282c199e100edc480507030e2200f381b3805070b802207030141d4f0583040e6402838160c100edc0c050102c18201db8180a0e0588032c97030141c0b0612c20e0602838160c10711c0c050702c18205fb818d4050702c187d7
  | 7, 3, 4 => 0x30141c0be308032e0602838160c000a9c00060702ed20c97b0180a2e05830d63b7032800a0e0583064e000301440190f0ed80c4702838160c1038180a0e0583000127036701d910583040e0602a48160c00065c0c05070b802205fb8000c050702c18b26030142a0c100003ce00298141c0b10065800640702c18100eb0180a0e0583206207
  | 7, 3, 5 => 0x3016dc0e100643ce00031101c0b0600180c050b838160c36b8180a0e0588033c87030541c0c008803ae24330141c0b06081c0c052082c18200038180a170710c401e7030141c2e0588032e0602838160c0871dc0c0501038160c37b8180a0e1702eb2207030142a0b8083000e060a900160c100edc0c7b22038160c1038181c755b02c18007
  | 7, 3, 6 => 0x30141c0b0080032e003203816200c87580c050702e02100cb81b000505830403b7031980a0e058315ae0602838160c00ab5c0c05d282c18201db8181c0b060820c1d7030c41c0b060803ae06330141c0b061adc0c050702c180135b8180a0e058319a1d7030141c20080643ce0602f241c0b06081c0c0505830003b0eb8180a0e0599c40197
  | 7, 3, 7 => 0x30141c0cb60803ce06630141c0b08065c0c050702f9a0c103818d40b2e830403b7030141c0b0608100e06028081c0c00881c0c0507730160c10394c0a030702c182070301416200c8ef96e063d838160c10075cc8050702c1820e538180a170590c4000703016d40b0608076e00030141c0c8187980c0505a2818201db818cc050702c00197
  | 7, 3, 8 => 0x3054800e0600440e243d8141c0b06081c0c05b7038160c0838180a0e0583041cf7000180a0e80a043cc00033b0160c1032580c780b838160c1038000c050a82c00196030141c0b0602440e06028541c0c10079c00d202838160c1030180a0b062c8777c7033180a0b0608076e0602838160c10739c0c0505832763be5b8180a0e0588033627
  | 7, 3, 9 => 0x3014820e1700440e0602f401c0b06081c0c0507118160c103818f6050702c00197030141c2e9e80440e06028541c5d061f5c0ca00283840190f38180aa705880323b70303816200cb303ae002980c1c0b0600180c0520838160c10380048050702c18006004280a0e0583040c060283b8c0c10079c0c660b838164310394c0a0e1702c18007
  | 7, 3, 10 => 0x18ec0e0583040c06070b8160c08075cd0050702c182083393c0a0e0583040bf7030141c0bb803000e0003014160c9d8ed80d9c0702c18200eb8180a170702eb2207320141c0b0608248e06b68141c0b80a05c0c150702c18100eb8000ca07602c40196030142e0e0590c40e06330141c0c00079c0c050703041d10f38180a0e80830201e7
  | 7, 3, 11 => 0x180a0e0593432c06350141c0b06221c0c2602854160c0039901c0b06080761d7030141c0b0600058e0602839280b06041c0c0ebf458160c00381b007b0702c192f7035240a0e0583000e00030141c0b0640d80c0e0583040bf0eb8180a1705c041800703014d20e05830bee0602838160c006c9c0c05e903816200cb8181c0b82030001d7
  | 7, 3, 12 => 0x30141c0b0675000e060a83816200c875c0c050702c18321038180b5f0702c18207030141c0b0608192e060283a02200c879c0c050702c199e0838000c172202ce2206031980a920583000e0602a48160c00801c0c0501038160c0838180a0e0588033d370302c199e100ec3ae00030142a0c0007980ca005830403b0eb8180a0e0583102807
  | 7, 3, 13 => 0x32014160c100ec3ae06630141c200c879c0c050702fae0c00381a86970702c1820703054800e0583020e004f0141c0b0608180dd602838160c1038000c0507040321e6030385c0b100643ae06b6838162806081c0c050702f840c1038180a0e058319ac97030142aa50608024e0002838160c1036d8000602904160c0030180a0e05833aa207
  | 7, 3, 14 => 0x303a622e0583040e06028541c2e00881c0c05b703818200f38180a020702c4019703014160c1029076e0602838165d0617ddec5302838160c1038180a2e05830003b700018d40e0608148c0602c84160c10049c0c050702c18de3eb8000c050b82c86006000182e0b388803ac4802838160c10325c0c050725016200cb8180a020702c86207
  | 7, 3, 15 => 0x18f60e05cbc32c00298980a0e0583180c0e0583040800eb8180a0eed82c1820703016d40e0583020e0602838168a06041c0c30071d4160c10381940050702d9a197030141c0b06083b4e640702c1820e5075c0d6a05830403b0eb81b00050702c1810703014160c100efb2e0602838160c10761c0c05070b8160c66b8180b630702c18207
  | 7, 4, 0 => 0x180a150583000c0602839d40b06001c0c172203816431038181d3d05830401d7033180a0e0583020e0003038160ccf49180c050702c00190eb8182a0e060803c1d7000181c0b0608178c06ee0141c0b10065c0c050702c18ad0eb8181c0b100643b62700018160c080ec3ac0602838160c35875c0c6a07394ba0c1038182a400702c40197
  | 7, 4, 1 => 0x30141d910583000e640702c18200ec91c0c050702c1820ef38180a0e05f74182070305c1c0b218803ae68028385c0b10065c000605880323b0eb0180aa705830403b7120142a0e060803ce5302838160c0b001c0c150583040000eb8000c0e058325e2c6340142a0e0588032e060b9101c0b10065c0c050702d14200cb818820e05830401d7
  | 7, 4, 2 => 0x30141c0b0608094e0650038160c08075c0c44070b8160c1038180a150b8380220732015240e0583040e00030145c01100ed8000602838160c19301a92050aa941820703038ea0b1403040e060283817bf06001cc8050702c18200038180a0205830400070301418200f0ec24e060282c18201df7dc0c054803816200cb8181c0b10040321d7
  | 7, 4, 3 => 0x33180a0e060803ce0602838162086865cc8050702c18100eb8180a9205830001d7036640a0e0583000e4f028385c0b06081c00530702c18200eb0180a0e06780401e7030141c2e0088020e060a900160c10001c0c0507080321e1db8181c0b06750001d7036000a0e060803ce060702c18200eb25c0c0e058333c100eb8000c05059ac323b6
  | 7, 4, 4 => 0x3014880e0583000e0602838160c002fdc0c0e4a4c4160c10381ad40e05830201d703014040e0583040e003401416200c8ed80c0507250160c86b8000c050702de0206030141c940583040e0602838160c08291c0c050702c21940cb8181c0b060803bd870358c1c0b060803ae065003816200c875c000001838160c10281b38050702c18007
  | 7, 4, 5 => 0x30141c2e058315ae06500141c2e00881c0c05070b8160c35b8180a0ef182c1820703014040e1700440e06130141c0b10065c0c050778816200cb9a00a0e05880201970014c0a0e0580032c060282c1801080edc0c0b0608077cb0eb8180a0e4a0b802207005201c0b060803ac24028385c0b06081c0c05f083816200cb8181c0b06004001d7
  | 7, 4, 6 => 0x322481c0b060803ae640702c182000075cd0a00283816200cb8180a820702c18207030142e0b8203000e00320141c0b060018000602808160c00314c0a030702c18007031ec1c0b060003ae643d8141c0b06081c0c057602c182064b8180b190702c18207030141c2e0580032e48500141c0b06081c0c05f2038160c1038180a0b06080543b7
  | 7, 4, 7 => 0x30141c2e100a980c052082c18010038000c050700440bf6031241c2e0583040e0003038160c2687580c0520838160c0038000c05070b802106
  | 8, 0, 0 => 0x180a0e3a82c18107000180bc30702c18207000180a0e06081021e700019fc0507030401e7030141c0b5283040198031980a0e1702c18208030141c2e0583002208030141c7505c0418208000181c0b52830401d7000180a0e060803c3b700018d4050702c18007031a80a0e05830e2208031980a150702c18208030142a0e0583002208000180a0e0583134207000000c0505830d63b6
  | 8, 0, 1 => 0x184c050702c18207000180a150702c1800700000a6050702c18006000180a0e3a82c40197031ec0a150702c18208000181c0b2e830412f70301686150702c18208032800a0e0583040198032800a0e05832b2208000000c050702c187d6000180a0e0583021947000181c0b06678401d700019400e05830401d7032800a0e0583086208000180a0e05c0418817030142e0e0583040708
  | 8, 0, 2 => 0x181c0b80830401d7030141c0b8083086208030141c0b060803d2080001ad40e05830401d7000180a0e058a018207030141c2ec882c18208000180a0e0597418007000180a0e0583040a47000180a0e1702c18007030141c2e05830e2208000180a0e05a4c18207000180a0ecd02c18207031ec0a0e0597418208031ec0a0e1702c18208001900a0e05830401d703670d4050702c18208
  | 8, 0, 3 => 0x30141c0b0600440108000180a0e0583020197031980a170702c182080352540050702c1820800019fc050702c18207000180a0e0583040c57000000c0e05830201d6000180a0e0583086107000180a0e0583041cb70001ada050702c18207030141ce5059741820800018cc0505830403b7000180a0b06004403b7000180a170702c18727030141c0b80830401980365d40050702c18208
  | 8, 0, 4 => 0xc05070b802206030142a0e05830401d8000000c050702c18cd6000000c0505830003b6000180a790702c18207000180a0e05da418207036a00a170702c18208030141c2e0583040bf800018f60505830403b7000000c0e05880321d6000180a0e0590c40197000180a0e5382c18207036700a0e1702c182080001940057602c18207000180a0e3a830401e7031980a0e0583040108
  | 8, 0, 5 => 0x180a920702c4019700018f6050702c192f7000180a0e05c1018207000180a0e06080321e7000180a0e0588000197000180a0b06080777c7000180a0e0610c401e7030141c2e05830401e8000000c0e5b02c18206030142a0e05830401e8000180a0eb982c18207030141c2e05830401d8000180a0e05bfc1820703280cc050702c18208032800a0e0583002208000180a1505a9418207
  | 8, 0, 6 => 0x18cc050702c18107000180a0e0583002107030141c0b06080323b8000180a0e1a830401e70001940050702c18007030141c2e9e82c18208000181c0b06080761d7030141c0b0610c403b8000180a0e06080aa1e7030141c0b060803b628000180a0e058304194700000d0050702c4019603280f6050702c18208031980a0e05c0418208030141c0b8083002208030142a400702c18208
  | 8, 0, 7 => 0x180a0e0580440197031ec0a0e05c0418208031ec0a0e05a281820800018cc050702c8620703600f6050702c18208030141c0b0608033728000180a0b06080761d700018cc0e0583086207000000c440702c18206000180a0e0583021867000181c755b02c18207000180a0e05830402a7000180a0e0583040127000181c0b06081021d7030141cec1702c18208000180a0e8782c18207
  | 8, 0, 8 => 0x1b3e050702c182070000048050702c18206030142a0e0597418208000180a0e0588033067030142e0e05e0818208030142a0e1702c18208000180a0ec502c18207030141c0b06080201e8000180a0e05832b2207030142e0e05830401e800018f6050702c18107000180a0e05c041800703014d20e0597418208030141c0b06080201d8000180a0b060803c3b700018cc050702c40197
  | 8, 0, 9 => 0x180a0e05830402c70001a92050702c18207030141c750583040198000180a0e05dc018207030141c2e05830412f8000181c0b060803b247030141c7505830862080001b2e050702c1820700018cc0507030401e7032800a0e05830401d8000000c050702c00196000180a0e059c440197000000c050702c18ad600018f6050702c40197000000c050702c186b6030141c2e0597418208
  | 8, 0, 10 => 0x30141c0b8083040808030142a170702c18208000180a0b2e830403b7000000c6a0717418206000180a0e060803cfd7000180a2e05830403b7000180a0e05830201d7000180a0e061c4401e7030141c0b060803c838000184c050702c18007000180a1505830403b7030141c0b80830401d8000181d0f05830401d7035b4cc050702c18208031980a0e05830403b8030141c0b06004403b8
  | 8, 0, 11 => 0x180a0e1703002207000180a310702c18207031a80a0e05c0418208030141c0b06080aa198032800a0e0583040c98000180a150703002207000180a0e06430401e7000180a0e0583041867000180a0e05880321d7000181c0b06080321d7000000c054902c18006030141c0b2e83040108000181c0b0610c401d7030141c2e0583040108030142e0e0597418208000180a0e060803d0b7
  | 8, 0, 12 => 0x180a0e0588032cc703015240e058304019800019240e05830401d7030141c0b060800019803015240e0583086208000180a0e7602c40197000181c0b06080001d7030141c0b0610c40008000181cec0583086207000180a0ec882c18207000180a0e0583040d67032800a0e1702c1820803014040e1702c18208030141c941702c18208032800a150702c182080301404150702c18208
  | 8, 0, 13 => 0x181c0b06004401d7000180a440702c18207000180a0e0583040bf700018f6050702c18817030141c755b02c18208000180a0e05c1018007000180a0e1702c181070001b38050702c18207000180a150702c18107000180a0e05830417c70001b32050702c18207030141c2e05c0418208030141c0b06080761d803016860e3a82c18208030142a0e05c0418208001a00a0e0583040197
  | 8, 0, 14 => 0xc0e05830001d6000181c0b060803ad67000180a0e05e4818207000180a0e058304080700000c8050702c18206000180a0b80830403b700018f60e05830401d7030141c2e05830410d8000180a0e058825e197000000c050b82ce2206031980a0e0583040558000180a0e1702c40197000180a0e1702c86207000180a150702c4019700019400505830403b700018cc0e05830401d7
  | 8, 0, 15 => 0x180a0e0583040cc7000180a150583040007000180a410702c18207000180a0e05830409c7030141c0b060803b248031980a920702c1820803015240e0583002208000180a1507030401e7031980a0e0583040008030141c0b0600440008000180a0e0583000197000000c0505830203b6030142e0e05c0418208000180a0e05e0818207030141c0bb803002208031ec0a0e0583040198
  | 8, 1, 0 => 0x1940050702c40197036a0cc050702c18208000000c050702e0281600000a6050702c18206000180a0e0583040c970001940050702c18107031ec0a0e05830402c8032800a0e05c0418208030141c2e0583040818000180a0e0588020197030141c9405c0418208000180b6e0702c40197030141c2e05830403b8000180a170702c862070365cf6050702c18208000000c0505880323b6
  | 8, 1, 1 => 0xca07602c18206031a80a0e0583040198000000c050702c2019600018f6050702c1800703015240e05830401d8030141c0b06080001d8000181cec05830401d7000000c050a82c18006030141c7505832d8208000180a0b0608077cb7000180a0e058300200700000c80e05830401d6030141c0b06080321e803198f6050702c18208031ec0a0e0583002208000180a0e0583096207
  | 8, 1, 2 => 0x1bb8050702c18207000181c0b060803b627031ec0a0e05830401d8000182a400702c18207000000c0507080321e6000000c7b0702c192f60001940050702c18cd7000181c0b060825e1d7000180a0e058333c207035b40a0e05c0418208000180a020702c18207000180a0e4a02c18207000181c2e05830401d7000182a0e05830401d7000000c050702c184d6000180b6e0702c18207
  | 8, 1, 3 => 0x181c0b06080201d7000000c0b06080761d603015240e1702c18208030141c2e0583040008031a8cc050702c18208000180b6a0702c18207000180a0e05a281820703014820e0583002208000180a0e05830001d7
  | 9, 0, 0 => 0x30141cec0583040e0602838160c10075c000602838160c0030180a0e05830e2207031ec0a0e0583040e06330141c0b06081c0c050702c18011038180a920702c18207030141c0b0608000e0602838160c10065c00060702c18200eb0180a0e0583086207030141c750583040e0602838160c10205c0c050702c18201db8000c050702c40196
  | 9, 0, 1 => 0x30141c0b0604180ca002838160c1038180a0e0583040107000180a0b0608076c0602838160c104bdc0c05070b8160c1038180a150702c18207
  | 10, 0, 0 => 0xc050702c18206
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
  | 0, 0 => 0xff030380fe04080ffffffff8a00000fffe0280fff8000ffff039ffffc09ffffe0280fe00000ff03ffe0fe07fe0ff030380fe04080a001fd607407fe0
  | 0, 1 => 0xff03ffe08a00f20f003fd60f407fe0ff023ebffe00f3fff0333a0fe04ca0ff03c3c0fe070c0f0ff313ff5fccbfaafdff7f7dfffff0000fc600003f60
  | 0, 2 => 0xff03ffe0fe07fe0ff0333a0fe04ca0ff03ffe0fe07fe0ff020280fe0000000fd312001fcca000fc001f01f801fff02cedffe0335f551e00878238007
  | 0, 3 => 0xff033fa0fe04fa000fc3c3f01f8f3f0001fd7f0007fff00fc3c3f01f8f3fff03c3c0fe070c0ffff0f9ffffc39f00fccc5f01fb35f00fc303f01f8c3f
  | 0, 4 => 0xaa1d33277c3cca7ffffffe0fffffe0ff03cfc0fe073c0ffffffff8bf8f3fff03ffe08a00f200000f0600003c60f0ffc15ff5ff0dfaae1ff787dc7ff8
  | 0, 5 => 0xa001fd607407fe0ff03f3e0fe07ce0ffffffe0fffffe0000000070000007ff0333a0fe04ca000fcfc7f01fbf7f0001fd7f01fffffffe20280ffc0000
  | 0, 6 => 0xffff33a0fe04ca0ff020280fe00000ffff3fbffffcfbf00003c200000f20f002001ff40001faae1ff7f7dc7fffff03ffe0fe07fe0fffe0287fff8007
  | 0, 7 => 0xff020280fe00000fffe0e9ffff831ffffe02808bf8000ffffffff8bf801f0ffc029f0bf801ffffe0280fff8000ffffffff8a38007aa1dc3477c3f0c7
  | 0, 8 => 0xfffe029ffff801fff03ffe0fe07fe0ff03ffe08a03340ff020280fe00000ff020280fe00000a01dfd67743ffe7ff03ffe0fe07fe0ff020280fe00000
  | 0, 9 => 0xffffffff8bf831faafc02077df80075ffe029f8bf801faae002077dc0007ff020280fe000000000001f000001fff020280fe00000ffffffff8a0001f
  | 0, 10 => 0xaffdfff87fffff8ff0333a08a00c20aa01c3407c070c0001c00070038007fffffffffe07fe0ffffffff8a03c6000fc001f01f801fffffffff8a00007
  | 0, 11 => 0xaa01ff607c07fe0aae1ff7f7dc7fffff020280fe00000ffffffff8a070c0ffffffff8a07fe0fffe0287fff8007ffffffff8bfffffffffffff8a00c20
  | 0, 12 => 0xff02c2c0fe03040ffff33a0fffcca0fffe02808bf8000ffffffff8a07fffaafdff7f7dfffffff03ffe08a07fe0f503fde0f607fe055fe008783f8007
  | 0, 13 => 0xaa01ff607c07fe0ff03ffe0fe07fe0550200808200000aa01ff607c07fe0affdffff7ffffffffffc3c0ffff0c0ff03ffe0fe07fe0ffffffff8bfb35f
  | 0, 14 => 0xffe3fff88a07ff8ff020280fe00000ffe3fff8ffc7ff8ffffffff8bf8000501e00078038007aa01ff607c07fe0f0033120f404ca000fc001f01f801f
  | 0, 15 => 0xffffffff8a38007ffffffe08bf8f20aa01ff607c07fe0ffe3fff88bc0f38fffffff8ffffff8fffffff88a07ff8ffe3fff8ffc7ff8ffe20280ffc0000
  | 1, 0 => 0xff03ffe0fe07fe0f003fd608000f200000000075ff0dfffffc3c0fe070c0000030200000c20ff03ffe0fe07fe0aa0133207c04ca0001c00070038007
  | 1, 1 => 0xffffffff8a03040fffe02808bf8000ffffffff8a00f20ffffffff8a03340a001fd607407fe0ff03c3c0fe070c0001c00070038007aae1ff607dc7fe0
  | 1, 2 => 0xffe20280ffc0000ff03ffe0fe07fe0ff0333a0fe04ca0ffe3fff8ffc7ff8ff03c3c0fe070c0fae3ff78fdc7ff8ffffffff8a38007f003fd60f407fe0
  | 1, 3 => 0xaa01ff787c07ff8ffffffff8bfbf7fffffc3c08bfb04000003c3f0000f3fffe3ffe0ffc7fe0aafdff7f7dfffffff020280fe00000ffffffff8bf801f
  | 1, 4 => 0xffffcfdfffff3dffffe029ffff801ff003c140f4070c000fdfd7f01ffffffffe0280fe00000ffffffff8bf801fff0333a08a04ca0ffffffe0fffffe0
  | 1, 5 => 0x1fd600007fe0fffe029ffff801f50020000800000055fe008783f8007ffffffff8bc0f380001fd600007fe000fdfd7f01fffffff0232a0fe00c20
  | 1, 6 => 0xffffffff8a00007ffe20280ffc0000ffffffff8bf831fffe20280ffc0000ffe3fff8ffc7ff8afe1fff87fc7ff8ffffffff8a07ff8a0e1fd7875c7ff8
  | 1, 7 => 0xfc0c1f01f831fffffffff8bfb340ffffffff8a04ca00001fd600007fe0ff03c3c0fe070c0001dfd7f003fffff503fde0f607fe00001fd7f0007fe0
  | 1, 8 => 0x1fd780007ff8fffecedffffb35f00fc000001f8000001dfd7f003ffffffffffff8a38007fffffffffffffffffffffff8bc3358afe1fff87fc7ff8
  | 1, 9 => 0xff03c3c08a03040ff03fffffe07fffaae1ff607dc7fe00000c0400003040ffffffff8a00f3fffffffff8a380070000001f000001fffffffff8bc3358
  | 1, 10 => 0xfffe0287fff8007000131200004ca0f503fde0f607fe0fffffffffe07ffffffffffffe07fe0ffffffff8bf800000fdfd7f01fffffffffffff8bc0f38
  | 1, 11 => 0xa001fd607407fe0ff0333a0fe04ca0ff03c3c08a070c05502008782000070000000001f801f0000000075ff3dfff03ffe0fe07fe00000000075f8007
  | 1, 12 => 0xffffffff8bf801f501e00078038007ffe3fff8ffc7ff8ffe3fff88a07ff8ffffffff8bf801faafdff7f7dffffffffe0287fff8007ffffffff8bf831f
  | 1, 13 => 0xff0333a08a00c200001fd600007fe0500200078000007f0020000f40000000fc001f01f801fff03ffe0fe07fe00afc021f09f801fafe1fff87fc7ff8
  | 1, 14 => 0xff020280fe00000fffffffffffffe00000cc400003340a0fdfd7f75fffffffffffff8bfb358ffffffff8bfb040ffffffff8a0001fff03f3e0fe07ce0
  | 1, 15 => 0xff030380fe04080fffe3ebffff8f3f00fc000001f8000a0fdfd6075fffe0ffffc3c0fe070c0ff03f3e08a03040aafdff7f7dfffffaae1ff607dc7fe0
  | 2, 0 => 0xffffffff8a380070000cc400003340ffffffff8a0335fff03ffe0fe07fe0aafdff787dffff8ffffffff8a07ce0ffe3fff8ffc7ff8550200808200000
  | 2, 1 => 0xff03fffffe07fff0001c14000070c0aa01f3607c07ce0aafdff7f7dfffff00e03c3801c0f38ffffffff8bffffff002cc40f403340551e00808238000
  | 2, 2 => 0x75f801fff020280fe00000ff03ffe0fe07fe0a0fdfd7f75fffffffffffff8a07fe000fcfc7f01fbf7fff03ffe0fe07fe00001fd780007ff8
  | 2, 3 => 0x1fd600007fe0550200808200000fffffff88bf8f38fffe0280fff801fffffffff8a07ff800fc0c1f01f831ff0fffd7ff5fffffa0e1fd6075c7fe0
  | 2, 4 => 0xffffc3dfffff0dfff03ffe08a07fe0aae1ff787dc7ff80001fd780007ff8fffe029ffff801f5f0202808a00000f0fffd7ff5fffff00003c200000f20
  | 2, 5 => 0xaae002007dc0000001c00070038007ff020280fe0000000fdfd7f01fffff00fc001f01f801fa001fd607407fe00001fd600007fe0ffffffff8a07fe0
  | 2, 6 => 0xffffffff8bf801f0f0002800a00000a001fd607407fe0f503fde0f607fe0ff03fff8fe07ff8ff020280fe00000ffe20280ffc0000fffe0280fff8000
  | 2, 7 => 0x551e00808238000ff03ffe0fe07fe0f003f160f407ce0ffe3fff8ffc7ff8affdfff87fffff8ffe3fff8ffc7ff8ff0333a08a00c20550200808200000
  | 2, 8 => 0xafe1fff87fc7ff8fffe0287fff8007a001fd607407fe0ffe3fff8ffc7ff8a001fd7f7407fff0001fd780007ff8ff03f3e0fe07ce0
  | 2, 9 => 0xff03c3c0fe070c00000000001f8000f003cd40f4073c0f0033d20f404fa000fc001f01f801f00fd3d3f01fcfbfffffffe0fffffe0ffffffff8a07ff8
  | 2, 10 => 0xffffffff8a0001fffffffe08a07fe0ffffffff8bf801fffffffe08bfb34000000000743f0c7ffe3fff88bc0f38aafdff7f7dfffffff03f3e08a07ce0
  | 2, 11 => 0xff03ffe0fe07fe0fffe029ffff801fffffffff8a0031ff503fde0f607fe00001fd780007ff800fc3c3f75fcfbfff0333a0fe04ca0ffffffff8a03340
  | 2, 12 => 0xf003fd60f407fe0afe1fff87fc7ff80001fd780007ff8ffffffff8a00007f003fd60f407fe00001fd600007fe0f003fd60f407fe0550200808200000
  | 2, 13 => 0xff03ffe0fe07fe0f0fffd7ff5ffffffffffff8ffffff8ff0333a0fe04ca0fffff3e0ffffce0f003fd7ff407fffffe3fff8ffc7ff8001c00070038007
  | 2, 14 => 0xf0033120f404ca0fffe0280fff8000a001fd787407ff8ffffffe0fffffe0ff03f3e0fe07ce000e0cc5801c3358fffff3e0ffffce0ffe3fff8ffc7ff8
  | 2, 15 => 0xff030380fe04080ff03ffe0fe07fe0f0fffd60f5fffe00f0002800a00000ff0333bffe04cbff003c140f4070c0ff0333a7fe04ca7550200808200000
  | 3, 0 => 0xffe3fff8ffc7ff8550200808200000aae1ff787dc7ff8ff03fff8fe07ff8ffe3fff8ffc7ff8ff03c3c0fe070c000fccc4001fb340fffffff8ffffff8
  | 3, 1 => 0xaae1ff7809c0f38ffe3fff8ffc7ff8fffffff8ffffff8ffffffe0fffffe0a0fdfd7f75fffffff03c3c0fe070c0aae1ff787dc7ff8ffe3fff8ffc7ff8
  | 3, 2 => 0xfffffff8ffffff8ff1fc3c0fe3f0c0ff03c3c0fe070c0551e00808238000fffeced8fffb358ffe333a0ffc4ca0ff020280fe000000f0002800a00000
  | 3, 3 => 0xffff33a0fffcca0aae1ff7f7dc7fffff03f3e0fe07ce0fffff3e0ffffce0aae0ce587dc3358ff03f3e0fe07ce0ffff0380fffc080550200808200000
  | 3, 4 => 0xffe3fff8ffc7ff80000cc5f000335fff0333a0fe04ca0fffe0280fff8000000000070000007ff03f3e0fe07ce0ffffffe0fffffe0ff03f3e0fe07ce0
  | 3, 5 => 0xff1fc3c7fe3f0c700fc3c2001f8f2000fc0c1f01f831ff003fd608003340fffecec0fffb3400ffc02800bf8000ff0333a0fe04ca0ffffffe0fffffe0
  | 3, 6 => 0xffffc3c0ffff0c0001c00070038007f003fd608007fe0fffffff8ffffff80000001f000001f00fc001f01f801f550200808200000ffe3f3e0ffc7ce0
  | 3, 7 => 0xff03ffe0fe07fe0fffe32a0fff8c2055020080820000000fccc5801fb358ffff33a0fffcca0aae1cf587dc73d8000000070000007fffffff8ffffff8
  | 3, 8 => 0x551e00808238000ff03f3e0fe07ce0aae1c3407dc70c000fc3c3801f8f38ff0333a0fe04ca0ff0333a0fe04ca0ff03ffe0fe07fe0f01ffd67f43ffe7
  | 3, 9 => 0x1c0007003800700fc0c1f01f831fffe3ffe0ffc7fe0ff03f3e0fe07ce00ffc02800bf8000aae1ff780807ff8ff03ffe0fe07fe000fcc04001fb040
  | 3, 10 => 0xff03c3c0fe070c0fffe0e9ffff831faafdff7f7dfffffa001fd7f7407fff00e0cc5801c3358f0fffd60f5fffe0aa0133207c04ca0f003fd67f407fe7
  | 3, 11 => 0xf0002800a0000000e03c3801c0f38ffe3fff8ffc7ff8ffffc3c0ffff0c0ff03f3e0fe07ce000000c1f000031f0f0002800a000000001f1600007ce0
  | 3, 12 => 0xffe3ffe0ffc7fe0ffe3fff8ffc7ff8ffe3cfd8ffc73d8ff03c3c0fe070c0aae1ff787dc7ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x303800000000ffffffff0000000fffca800fffaa0000030380ce04080fffca8003102a00fffffffffffffff00030380ce04080a080a8003102a00
  | 0, 1 => 0xf3b7ffad1168f2df093fc04f127f04cc48942dee9252d332733a9de4cca9cc4bc3d2ee970d23c4b3052d094c52aee8ab7a3dd2afafffcfc7f31fbf7f
  | 0, 2 => 0xf3b7ffadff6ffad332733a91000800fcdbffd6ffb7fd6cc4880002002000ccdb9ba921b66a903240029004802933246456de49956551f5487c23d507
  | 0, 3 => 0x33b73faddf6cfad33b43c2d1168f2d000357ff00055ff33b43c2ddffdfffcc4bc3d2200200000930f84cf24384ccd8cc5621b3356332430291048c29
  | 0, 4 => 0x6638672e1c719aefffca800fffaa00ccdbcfd6efb73d6ffffffff1168f2dfcdbffd61120f04ff6cf07b30dbc7bc327c029e04f029aae0ab783dc2af8
  | 0, 5 => 0xb090bc043122f04ff6ff3fbfedfcfbfffca80031b2a00000354870005507332733a91048c29fffcfc7f31fbf7f000357ffcefd5ffbbe4a800ffcaa00
  | 0, 6 => 0xffffbba9ff4eea933242000100080033b73faddf6cfad33b43c2d1168f2df090abfbf122afbaae0abfb3dc2afbf3b7fc04ff6ff04fffcbc05fffaf05
  | 0, 7 => 0xf3b4a8003102a0000900c04cf20304fffca80031faa00ffffffff00480290f6c03fb0ed80fbfffca80031b2a00ffffffff0031106995497552caa5d5
  | 0, 8 => 0xfffca852fffaa52ecc8a800ff92a00fcdbffd621b3356f3b4a800ff6aa0033242000de48800a184a801310aa01f093ff84ff27f84fcd8a800ffb2a00
  | 0, 9 => 0xffffffff0120304eefbfc873df7f075f7f57ffcefd5ffaae3fc873dc7f0700000000ce00000000357ff00055fffffca800fffaa00ffffffff00000fb
  | 0, 10 => 0xafecabfa3fdaafa332733a91048c29884083502c820d0111414050028505ffffffff3102a00ffffffff30dbc7b000000000000000ffffffff0005507
  | 0, 11 => 0xa8c0a8003d82a00aae0ab7a3dc2afacc488000ee92000ffffffff00050d2ffffffff0005504fffcec06fffbb06ffffffff21b77ffffffffff1048c29
  | 0, 12 => 0xcc48c052ee93052ffffbba9fffeea9fffca8001168a00ffffffff00055ffabe4ab793dcaaf9fcdbffd600055d6f49bfc04f337f04dddfdc87e3bf707
  | 0, 13 => 0xaae0ab783dc2af8fcdbff54ffb7fd451175485c22d505a080ab003d02a80afecabfb3fdaafbffffebd2ffffad2fcdbfc04ffb7f04ffffffff21b3356
  | 0, 14 => 0xeeebebfa00050faf090a800ff22a00eeebebfaffd7afaffffffff1168a00541b5406c035506a2a0ab283d42aa830033000d004c000c4800520090052
  | 0, 15 => 0xffffffff0039507fffffc041168f04a8c0ab503d82ad0eeebebfa1140a28fffcab78fffaaf8fffcab7800000f8fbf7fffdffefffdfbf4a800ffeaa00
  | 1, 0 => 0xcc4bd7d6ee975d6f093fc041120f0400000000eedf0fbffffebd23102a00332430291048c29fffffc04fffff04222023281c408a8441844060031106
  | 1, 1 => 0xffffffff2093052fffca80021b2200ffffffff1120f04ffffffff2123304e090ec043123b04cc488350ee920d0040800020010002aae0ab503dc2ad0
  | 1, 2 => 0xfef8a800fff2a00332777adde4ddad20032380de04880ffeffbfbffdfefb884383d0ee860d0faf3ff7cfde7ffcffffffff0028505fcdbfc56f1b7f56
  | 1, 3 => 0x222023781c408f8ffffffff31fbf7fffffebd221b32520000142d000052dfefbfc04fff7f04eef8ef7e3df3bfeb3a4a800ff4aa00ffffffff00b1156
  | 1, 4 => 0xccdbcfd6efb73d6fffca829fffaa29c003c000e00700033b77fff116dffffffca800ff4aa00ffffffff0090052332733a900044a9fffffc04fffff04
  | 1, 5 => 0x357ad00055adfffca87bfffaa7b50135404c02550477bf7c87d37df07ffffffff1148e29000343d200050d20c4b57ff00955ff33243029de48c29
  | 1, 6 => 0xffffffff0001106eee8a800ffd2a00ffffffff0131306aae0a800ffc2a00fefbff7cfff7ffcaee8abfa3fd2afaffffffff00044f9a2a0a8283142a28
  | 1, 7 => 0x900c040120304ffffffff21b3304ffffffff00044a9000357d600055d6cc488000ee92000441b57ff00355fff49bfc86f337f06000357ff0000000
  | 1, 8 => 0x313f900044f9fffcec56fffbb56ccd8880021b2200111757ff002d5ffffffffff002d507ffffffff31b3b56ffffffff2193252abe4abf93fcaaf9
  | 1, 9 => 0xcc4bc3d22093052332777ffde4ddffaae0a8003dc2a00cc48c0522093052ffffffff000052dffffffff0020104000003fb00000fbffffffff2182250
  | 1, 10 => 0xfffcfc07fffbf07000313a900044a9f59ffc87f33ff07ffffffff3107fffffffffffff4eea9ffffffff21b2200032757ff004d5ffffffffff1140a28
  | 1, 11 => 0xa2a0a8283142a2830033380de04c80cc4bc3d200050d2440b5487c21550700000000cefd5ff00000000efb73d6f3b7ff84ff6ff8400000000fffff07
  | 1, 12 => 0xffffffff006852d51175405c02d505eee8ab78ffd2af8bbe7bbf900044f9ffffffff0000000afecab7b3ddaafbfffcac04fffab04ffffffff016832d
  | 1, 13 => 0x332733a91040828000313a900044a950135487c025507f090a800f122a000c4803fb00900fbffeffbfbffdfefb0e68037a0cd00faafecabfb3fdaafb
  | 1, 14 => 0xcc488052ee92052fffffffffffaa00ccd8cc5621b3356acc8a8523192a52ffffffff21b2250ffffffff21b3252ffffffff00055ff332773fbde4dcfb
  | 1, 15 => 0xcc4b8380ee96080fffcbc2dfffaf2d33b428001168a00b3b4a800316aa00ffffebd2ff97ad2ff6ff3fb2093052abe4abfb3dcaafbaae0ab283dc2aa8
  | 2, 0 => 0xffffffff0008001c090cc042123304ffffffff0001156b3a7bba9ff4eea9bbf4ab783deaaf8ffffffff00054fbbbe7bbf9ffceef9541b5486c235506
  | 2, 1 => 0xcc4bd7ffee975ff000343d200050d2aa60a3783cc28f8bbf4bf7d3deaffd22a028281140a28ffffffff116dffff090ec04f123b04551f5404c23d504
  | 2, 2 => 0xfffaafbecc8a800ff92a00332777ffde4ddffa3a4a829314aa29ffffffff00055d6fcd8fc5631b3f56f8d3ffd4ffa7fd4000343fa00050fa
  | 2, 3 => 0x35784000558450135484c225504fffcab781168a28fffca800fffffffffffffff00050fa33b42c041168b04f093fc04f127f04a2a0a8003142a00
  | 2, 4 => 0xcc4bc3d2ee970d2f3b7ffad00055adaae3bbf93dc6ef90000037800000f8fffcbc2dfffaf2d5c5b57d6ceb55d6f3b7fc2df16ff2d30903c041120f04
  | 2, 5 => 0xaae0a8003dc2a0011175487002d507a080a800ff02a00133757ff006d5ff0f6c007b00d807b200020001000800000357ff00055ffffffffff00055ad
  | 2, 6 => 0xffffffff00900fb0f6c03fb0ed80fba080ab283102aa8f197fc85f32ff05cc4bc3faee970faffeca800ffdaa00ffeca800ffdaa00fffcabd2fffaad2
  | 2, 7 => 0x551f5485c23d505ffffffd6fffffd6f003f000f007c00faf3fffcffe7ffcafecab783fdaaf8fffffffffffffff332733a91000c00541b5404c235504
  | 2, 8 => 0xce950d2aee8ab783fd2af8fffca802fffaa02b090a8003122a00fefbfffefff7ffea080abfb3102afb000303f800040f8ff6ff3fb3002800
  | 2, 9 => 0xcf6fc3fbeedf0fb00000000cef8000c093cc04e12730430933c04d124f0433b428291168a2933b73fad116cfadffffffd6fffffd6ffffffff00000f8
  | 2, 10 => 0xffffffff0000052fffffc040005504ffffffff00d807bfffffc0421b330400000000eebf5d7bbe7bbf91148e29aae0ab783dc2af8ff6ff3fb00054fb
  | 2, 11 => 0xf093fc04ff27f04fffca800fffaa00ffffffff0000104f093fc84f327f04000357fd00055fd33b43c2ddf6cfad33273000de4cc00ffffffff21b3356
  | 2, 12 => 0xf3b7fc2df16ff2daae0abf83fc2af8000353fb00054fbffffffff0000003f093ffd6f127fd6000354040005504c003d404e007504551f5487c23d507
  | 2, 13 => 0xfcd8ab50ffb2ad0fcdbfc56f1b7f56ffffbbf9fffeef9222323a8de448a8ffffbbf9fffeef9f093fffff127fffbbe4ab78ffcaaf8010400010008001
  | 2, 14 => 0xf093b800f126e00ffffe882ffffa02a080ab783102af8ffffbba9fffeea9fc4bf3d2fe97cd288c088502182250fffffba9ffffea9aae3abf8ffc6af8
  | 2, 15 => 0x33272380de4c880eccbebd2ff97ad2f3b7fc04f16ff040c4803d20e900d2332733fbde4ccfbcc4bc052e097052332777afde4ddaf440b4082c215002
  | 3, 0 => 0xeeebeb78ffd7af811071081c20c401eee8eb7a3dd3afa332733f9de4ccf9bbe7abf8ffceaf8c003c380ee07080ccd8cc0421b3304ffffebfaffffafa
  | 3, 1 => 0xaae0ab781140a28fef8ab78fff2af8fffffbfbffffefbffffff84fffff84b3b4bc2d316af2dff6fe3d2fedf8d2aae3ebfa3dc7afabae3bbf8ffc6ef8
  | 3, 2 => 0xffffff7cffffffcdd5fc3d2eebf0d2cc4bc000ee97000551c0000c238000fffca850fffaa50bbe7bba9ffceea9ff6ca000feda800032403a90e480a9
  | 3, 3 => 0xffffb800fffee00aae3ffff3dc7ffffffffbfbffffefbfffffbfbffffefbaae0a8503dc2a50ee6be3fafed78faffffab80fffea8000030080c204000
  | 3, 4 => 0xffefebfaffdfafa000044560001156ff6fb3a9fedeca9fffcaba9fffaaa9000000830000003ff6ca378feda8f8fffffffffffffffff6fb3f9fedecf9
  | 3, 5 => 0xcc5bc7d6eeb71d633b43c041168f0403b40c2d016832df093fc042123304fffcec04fffbb040f6c03d20ed80d233242328de488a8ffffffadfffffad
  | 3, 6 => 0xcf6fc3d2eedf0d2551c54070039507f093fc040005504fffffffdffffffd0000005200000524c58445600b1156550f5083c21d403ffeffbfbffdfefb
  | 3, 7 => 0xa083ab80ff06a80fffcb829fffae2911040000c208000ccd8885021b225033b73ba9df6cea988c08b502d822d0000014050000505ffffabf8fffeaf8
  | 3, 8 => 0x551f1081c23c401bb67b3f9fececf9aae0ab503dc2ad033b428281168a28f3b7bba9ff6eea9772f73abde5dcabe2a3eba8ff47aa8f49bfc06f137f06
  | 3, 9 => 0x100404002010411941c050128705bbe7b800ffcee00ff6ff000fedfc000f6c00000ed8000aae0ab7800000f8f3b7ff2cff6ffacccd8c85221b3252
  | 3, 10 => 0x80038380ee06080fffcac04fffab04aaf0af7c3de2bfca083ffff3107fffccc8c8522193252fcdbfc04f1b7f04332433291c48ca9f093fc87f127f07
  | 3, 11 => 0x3800e0008033a438291148e29aae0ab78ffc2af8fffcab50fffaad0ff6ff3a9fedfca9000004040000104032400000e48000000353fb00054fb
  | 3, 12 => 0xfbf7fc04ffeff04ffecab78ffdaaf8cccbcbd2ef972d2fcdbebd2ffb7ad2bbe4bb793dcaef9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 485 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 485 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 485 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 485 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2000006 zs)
def CN : Nat → Nat
  | 5 => 118
  | 6 => 1896
  | 7 => 3202
  | 8 => 659
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x714d3590713403b4700fa4896f4a155b67dd3d2964b616d861efd09d5fd2cbf25dfbfd9d5ca9139256a8b42d54e12d3d526664404a8d01a2486838c447e87aed43dd071543d350813e2ebc703e2d4f593d697f143bc8dd5e38beca713662cf9e35662f3233b85d943343b6c6308151c02fdc84402f1b80952dff38442cb139f62b5685e628df3e9b27a0696126e60b86259d06f81eae3a821d77d22f1d196cbf1c0feb0a19f4ae251846dc87170e00c216ab2016161339c31528b1b9130ba15a12aedc8812634c1f0f07c6a30e02885f0d40fa120c53a4190bc006320bb9dccc09e11e2106c46d6e0655bba40644c8b103e554c7032489530240c7be00214c2d
  | 5, 1 => 0xfdaf930afcd5051afb3a2827f57f000bf4f8f2f4ea98666ae7d60812e760c906e2d4c3cfe11b89cce0b017f5e0479902e022922edc963264d81531a2d1892645cda56f4ecd27be46c9a94c66c94dee20c8c16a00c7866730bdc743cbbcf9226db8550e4db22ad006b05fe987ae764609a598357ba22917bca0b946399de0c3429d192cf8998b457997d2d6f0977c6660973f13a59718697291e756538eef31c78c9d10a18b3ccc38875923d88745f53b82d9c61880a7c252806740207ef61eff7b6c82827a5786937a0ee02e77bb42887726c23375fd7d32
  | 6, 0 => 0x493b8ce04895373046f856304415f6c0436d6da0431abe40425e25e041becdb04110b4803e6063503dd3a5403a69690038a824103800a6a035b4f9c0338b85d032e8dd3030bfbe9030656fb0304e3ad02ec2a2702ce653602b5106402a93601028d9000028a2a4e027021e4026eedd9026e1b3d0256d3aa024d33c6020d768701f4cf2d01e72b9901e1709901e134a201ad03d401981a740187b442017c32ce0152c528013c11ac0111a26100ee799700d48b4200c96ae500b827f500b76d9900a4f13500a1a26900989e1900943c27007ee4b400770ead0072f2f6006eb4ba004ff950004857b5003c573600312e4900209232001223dd0011872b000082d3
  | 6, 1 => 0x97cd533096941330956ae82093f09e7093c9a31093a6db20922d6b408dedb0c08dccb2f08bf705708a16ba9087a601f086796c508093a3907fec56207fa4e2907e2d2cb07e19b7807b6d72707b50a3607a888130790213907872bda077505160749e47a073477570733186b072414460709da1b0702c08706f972a306d7df9e06b85bd5069b233a069311e906829733068207b906372511062ec8a8062a083d06227ec50601a90305f05daf05ee46f805d7dbca05a05e5d059af01e0588e7a8058546cd0581c6cb05781eb205461a680538e56905345641051fd19b051f6e86051021da04e00c5004d39ccd04bc091404b4289904ac5a4b04a891cf04a37833
  | 6, 2 => 0xd5e4d530d5d08820d4b23870d497d500d48cda30d3f17e90d21b7dd0d1db77e0cffb8df0ce2834f0cdba0260cb4ee030cacb85c0ca73fc00c96fd6d0c87d8440c78d9970c7684840c7649590c6736af0c61794b0c320ce60c312f090c30968a0c0944360bfd910c0bf0d86e0bdf74b10bd8fdf00bc2c5470baa17fd0ba9c88f0b8e79a00b7585b70b64466c0b5adf600b45cf580b41d0ac0b0493f80ae92bcf0ad9200d0ad0aa590acf84cf0ab718020aaef9200aae387e0aac4bb80a97dced0a950c5c0a8f3a430a8dbce80a6e02460a34704d0a30db6a0a25a7bf0a1e88070a1440a80a0e1db509deef4809da0b3809cfb39709c9a82709b301ed0984cf39
  | 6, 3 => 0x1316e06813078b6713067d5112c515be129cc207129a4d1112757dfb1264be4812405b15122d7e24121c83b3121853a811f09e2111dd40f71171c45f11378db11136703f112cb926111abcac10d9957010cc7cea10c784dd10b8fa791087a8e8107931681068a17e1066c3441059cdf0105374d5102e95ba102a0ccb102019950ff83e8e0fed829d0fab9e580fa5832d0f9014250f825f8d0f6925d60f61bde40f4b10470f2d15470ef640d00eae69920ea0008d0e97a1530e87b37e0e76d85d0e7247f70e62394e0e510c9e0e3647b10e299e740e241af70e0f4ae90db4a5a70da9a58c0d9b5dac0d9324240d91d37a0d8901d90d764a220d755e450d7096e5
  | 6, 4 => 0x17de141017c6ba8917aa2fff1795c049177b7e0a17758f9017755f18177382b0174afe25174358c81728fa641711bb971704a11e16fba27016d73ed416d299bf16c0920c16a3053e1671bc501669b4181666acd21657bf7916309a4216304272160d841c1600ca1715fb341015f013db15e3394615cfe61e15cdf9db15c4f62d159b76ab159891b3158da92515806e70153e3b951511210114d4c16e14cddd0814c97c3214bd59cf149936ec14953b321494ef68145589b5142d0242142d0207142561fe1423684f14088a3013fd715d13f2796013e6df3313e6a23d13b63fcf13b3797f13a9f6ba139e6fbf136470871343b6a8132cd131131ec549131bb1e8
  | 6, 5 => 0x1cd155c51cae8dc41cad87bb1ca5e2f61c85be161c767c8e1c72b96d1c6f942c1c66a0ef1c59eadb1c547ba41c379dd71c33a92f1c2d9f941c00a9ca1bf050321bdc41951bcce2a11bc5beec1bbe01611bbd202c1bb13d5e1bb051ac1ba50d781b75ede11b5df7811b48496f1b3e92db1b30b4bc1b1e5c971b1c3f3e1b02e1941ae902d11ad6fa421ad690dc1ac8aaf01aa5a5d61a897acf1a7d20161a677ee31a65d2a41a59075d1a44829d1a414ac51a086a691a085f7219ed845619dafb0919d2750a19b456fa19b13d0c19a5f372199922d019550ff61942bf4b1907f4b918eef81818de3a6718b07e5118934d3e188c249e1813222a181123391807e334
  | 6, 6 => 0x233c062623361d592331bf2c2328a02522c27933227e269d227bb310225d259a224c30992246b6b2222d68b321ef807121ee2655218dfde8218b76d92143849521376a252109a07421064c4e210484622101a01620fca0ea20ba186620a9b0ee2098ebd82094238a2094017b2086825620801157204fa1562008f22c1ff5cfbb1ff1d5741fc000361fbc4e281fade56a1f9dcb0f1f73b3711f52e50e1f4a5ed51f178c3c1f104d041f0477371ef4970b1ef09f391ea3881a1ea30eff1e78e4ee1e5b208e1e4be3ad1e056cc71dfc55471deb080d1ddb68621ddab2541dd47ea41dcced311da454901d8c94491d8a3b911d82a40a1d7885711d7855641d5f0efc
  | 6, 7 => 0x2929e38828def9e628de87fc28d56f3428d3ce1428c5422f28bf172e28a8b21828a3694c284bfa69284a55b9284515f52843697c283ce9752830923a27f9e7a327cc9a37278cb1db276cd04327556afe274d63782749627c273c313e26fae5f026f96a6726ce714826cce29c26a8d94b269153ac2687f29e2687473a268486fe262df7532624379e25c6a05925ae561e25a26f9a259366c72546ec05252afd26252323eb250cf10424f636eb24ebff7d24e9d7c424dfdbd924d671c3248107ce2469b95b245c8a03243c179b2419eda52415f17924153b7f240ee1d723ee9c9523e119b523bfea4d23b60a0e23a32f58238375af2381f08c234aed67233e2ddf
  | 6, 8 => 0x2f2ff9e32f18d9372f0cd4ee2ef126602ede17b72eb59c072e61a6422e52addf2e452db32e4077082e3d19ca2e2deed72e088d002de2aa2c2db694c92d9c9ea72d2afee82d17d9332d04e6802cf3f4f32ce551002cdd0f7c2cd8e6632c87452a2c6828282c56af412c369a542c34d88e2c281c292c04ea2c2bdda7da2bc76d3c2b8fb8e52b4459042af8b65e2af6f8892af572c32ae4d1c52ad9738c2ad7d2cb2acb03b52aacec262a9706a42a96ea112a7f6e0d2a5f89ab2a5f529f2a37f22a2a37e7332a2980d32a12d5c42a00c7e129f5bec529e3673b29dd595729db88bc29d57b3329907151297bdc8c29673651296061ff295a55752954e385294926eb
  | 6, 9 => 0x35b58f18359ee167358c5062356959cf3566641a35309f1f352fc49c352874f63507c9f334fc05df34c50ac33496bd7e3484c6ab345f1062345721c73455c0b0341c1cb4340e4ef0340ae3bf33d0dc9733bb883133b9cba533b8a8b433ab6d7c3399d97a3374857b331f02573317bd443317392532ef651d32e3ee6f32c35f9e32c191f4326966b4322ca05b3228119731e80f4031d1040931cf245f31cb0c43319f3071319d4efe31361cd131341a183102f0d330fded0930fd06f130e52af430bb951630b3493b30a2c8a4307a9780304cd1fb302cd0013029b4043021fa9b2ffafc322fec681d2fe04d8b2fb8136a2fb11b9b2f8f0b232f8b18182f3c52f3
  | 6, 10 => 0x3b02a8cf3afe68593af06dba3aee88683ae1a1ed3ae132103abb07883a8880943a4074713a3b34163a3461593a345c1f3a25b03f3a12d1ed3a10aa343a100a9a3a0f1ecd39fd443339fa493c39ea529139e97e7439b20fa5398f3f39398d14e939810d0739590a64392bcc1539285b5d3912aa0b38f31ec438c10a7d38beca7138b9389138b15f0438a097223893df1f3870a3bd385e4337385d2f82383bacd63828036737e8044737acb98337972d8a37883778376360b63757b05237469c51373242df37312fcf3723462e371d55313704a2c937038d6636d2484c36c50fb036b152df36b071993642a6d8363fe963363df4e5360772c735f7612935eddeb0
  | 6, 11 => 0x41f8df6641b19ebd41aeeefc41ae179a4165b66e415d6cc4414040444126c42a41218a2b411a73a94109532f40e1314340cedbab40c2fd3540aa1f41409ea7eb40786350406ca13140604c9a401dcaf93fee26e43fc573633fbeab6f3f79f2d23f78d77d3f55da193f4d946f3f487f833f13e1f23f0883b93f01abc93eeb2bdd3ea60fcd3e9817f53e9611563e82103e3e7bcf903e72ae433e05cc563dc5ad213dc140933d8b9a493d733a693d697f143d4f03e63d1eddb93ce3a98a3cb33dcb3c9450463c932e043c8e7a9b3c7f13e43c6a28763c675ef03c6307993c3b51823c3a24893bc208d33bb6d4243b7d33d93b73e0c53b3d10d73b26804a3b1c807c
  | 6, 12 => 0x47cbe30847af77be47a6cbb34792e87747903924477ae6e34755c4624743db1e473f8e394725d6bd46b406e6469cc6e84689255b46728e084665c42a466421d74655180a4651a594463d88e545eb387e45e8440645bfa67545a5dd2745a3e85c4595ebdb458f23cb45764eb8450a0e4844e14a0e44d95da744bac10644a736d444a5f26844890a43446c6d99446a6a5c4465eb9c44571e5c4457045b4454e878443bbe124415d8b84408ee8843daf53d43b1154543b0328043a6b1044389f5e4435852d44339a3974316419f4309060d42f9fdf942f9653642b11c1742a0a08e429613b742922956424c67c1423100b1421c6bf2420d8742420086ed41fa9404
  | 6, 13 => 0x4ec79fb64e8784a14e7f739a4e7d3f9c4e653f724e5b727e4e40ca3a4e1f4fce4dd831744d8515a74d5333ea4d4b556b4d3896854d19a6584d12eeea4d122c974cd38bf34c99b0374c5bc13a4bf9ff324be65be54bb72cec4ba3472b4b9912d84b93e89a4b7c5b844b6a5bee4b645af94b33b4704b22a3694b1c1d804b129d844ae2f2fe4ac5b3d74ab67fec4ab212664a9a8b314a94ea324a902c3f4a716fcb4a706a444a6932f74a6699f34a3e3df74a19063549ed32d049ebdd3349e49f4549e2f76349d1732449af155d499eb6ce4996453b497edc4d4974d1cb4918999f48f4fef448f3c2b848e0e6c548ab6877480ac0df480a4a5047e8739d47df52c2
  | 6, 14 => 0x55f1fafb559deda0558b783555685340555d8a765559c4a15518f6a354fceb0254f96cbc54d57a2954d3e57154ae2c3154a6704f54a0ac05548a7ccd546b45d3545140f754243ecc542315ea53fc266b53f8067153f0f2c053b97da553b1633d53a7045c53a5e63a539980b353501a3a533afe6c5322c6ba52f5d4e252d7c4dc52d752e252c59b7852bdefae52b4b9795299216a528abb58525f65c5523427dd5222eb8e520e8182519fd756519b89ad5174e7475173792f512a5eea51101e1050e4da18509c28f2509615a25063e347505c463350447267501f6e894fee9bd84fee33304fa79f744fa4a53d4f72b40e4f6ba95e4f58a3714f4a645e4f1050e4
  | 6, 15 => 0x5e3d037a5e18a4485dfd59ef5dbedf085d7cdcf55d7ab99a5d78d3835d67ca065d5a1f405d345a4e5d13a8225d0995315d039f195cad7ffd5c88a2095c694e635c62f1195c4cd3715c4267a15c2adc975c1783ca5c110d6a5c0d02f35be0706c5bddbdc85b85afe25b68ea605b0975285b02d8b25af77a795ac00b725abeb3375aaca8535a4ceb865a1e515759eb649659ce094459b177d159a74be559463f925931ae7b592a1d5b5905a4bf58cd8374584856405840da4c583d92f858268a95580c24f158068a2d57b04cc757aa900c575118b85740a946572d4c1b57242fd1571418a45705cc3156e3f34e56b7d92f56adb04d5630259f56218156561b34eb
  | 6, 16 => 0x658125c46569d2db654cf370653f2e3d64ebcd3664e0fad464ca75a764328bf6642c55dd6419f197640852fb63d98f1e63d3b56a63cca18163c8775a63c1be066395a9b1638ce246637cf4db63713e73635a9f86634853f5634683866327439c631f71e163100645630e504b630a044e62e87a6e62c36e5a6258ce4c6238ff07620cf7a761f8795e61e8deee61ccb3e76199fb5c617d43de615423be61128cd860f9f80160f0436660b7ac46609bf2c3607aefdf60688e98604975d9603d07516032b1116008228f5ff443645fe469e75fe3ec4b5fdc53f45fc9d6095f8553505f5320565f3d9ca75f137b3c5ecfde125ebd17ab5ea046fe5e88a4d05e5a3b3e
  | 6, 17 => 0x6e07704a6de4e5696dd6869d6db44eaa6daec1306d6a49d76d546bf46d01de2c6cf748046cef50226ce66a8b6ca96f7e6c669f2b6c4c58f76c1597da6c0f8b046bf9a4016bf60a6a6bd18f106b991fb66b0170ba6ac52d986ac169ee6ab0811e6a973c646a3a50a16a383c6e6a125f5369d2bbcd69bdbddb69afa0076999311f6978c0a6695537b36941504a6923e7c4691e300f6915a9d66908cbeb68e0b00a68d0e6c968c16a5268aadf28688c7f03686ed31b6869059468400986683dce35683a78136813660367e4c21e67e0f0f36782427c677e4eae6759ddd1673553f266c81f836692495166694661661acbd4661a29c1660b4d9f65d3960565983a54
  | 6, 18 => 0x75739f29755a4a57754161da7510eab274f0a87974eba9aa74e4445b7491b84e74610d41744f5da874385b0774278c5d7404eae773d4470073cc12e273ba536f73798dd973784b00732808837319e7a97318bdba72f2767b72e9da9072b8d4c0726e5e32724dfcf2723e824671b9dcf271aab3c1715d4082711bee4f70ff7dfb70f4e22f70eea5aa70e2577e70631aa3705cf5f470430dff70401d97702a2f66701f78b17013f1a870099c2b6ff64cb56fe276e16fd38f796f79345f6f68210c6f54bdaa6f542fba6f521c546f3e194a6f1313da6f1237066ef388a46ed9f74a6eaa55ff6e9cdc4b6e91c6316e8ffcf86e6cec716e68e9226e34a5436e2a6f5b
  | 6, 19 => 0x7e33b3937e16fed67db5a57e7d83f3b57d8146957d7125f77d3f71a07d3a464f7d30b9df7d0a07937d0829b87cacdba97c8ebbdc7c37f0207c1c29a77c08d8977bf96bf27bca8e247b9657447b682ca47b24dddb7b0b67667afbe1f87ab7cde37aaa364c7a9d1b687a5d9c387a45e2817a2d29fa79f369ee79e3d12d79e2f45979cd6044798c923f7969fbd8792ffb18792a161f7916707d78e0eb0478d81fef78d5743478d3f5a178c0725578801c5d7874e122786d55f6781df8e077e8116e77d5a0da774dcbc2770e995d76fd30ac76a6b431768a2ea9768689a1762b4f387615c02775e755b575cf327475c7c21575a5d0b975a31c3e7592b83d758bb159
  | 6, 20 => 0x8709b53f86dd87ca86d63bf286a221cb86a0fb3186a093ce86799b65866b2cb3865e7905863fe839863d09978616dd7685e1886385a21a0c85821f25856a4fb18508fc2d8483653e845deea4844b8ee6844598648427206c84217fab8417f5798407d35a8403533883d85b478389c3a68370ce61830f2a9682fefb9682b0c27282b08519827ab03482354e18821204e48206f7d781e8f97481dbbcef81c7f2ab8155a6ce812f28d8810d340280f31eba80e8a03280ced86780ccd66b80c240ad80933622808c7db5804fca26804ae021803ee14d8025d4767ffcdc667fc2ac2a7f9c75d47f9469d57f86ec657f80da197f7fdeea7f31af1b7ea3d4927e67a343
  | 6, 21 => 0x904e48b2901e62c190193c2d8ff716e88ff4081b8fd459338fb888d08f45d5938f0ce1958ec03b938eb532158ea5168a8e994c878e8f4e378e7de5c18e5d2cd18e3c6f458e3a0b588e38bb7b8e226fd08de52d3f8de3bb3c8dc97ac78dc4e6b98db0ce568d8ca5f58d7d12a58d7a56bd8d04ee988cd306968c88563a8c74a87d8c615eb88c4843378c2f14578c2eee658bc7e4818b97b4658b15e1568b07a70e8ae055248a809d588a6cc43c8a3644d78a22f1af8a07e18289d1f233894362b48913ca84890eee0b8900957488ec254588d9c50f88b44c9e886362f6885d0a8d8853f7b08850c78388094b6087fd61db87d215e287c349b887b00ea4878341d2
  | 6, 22 => 0x9b0fdce59ac994fe9ab693cd9a7e452d9a7d14b69a5b2ae699e45b66997565fb99301d35991d8b5499074c9998f30caf98db9be598a18ba398823d7a985a29b79843f1dc981004c197e2bf3197a37c75976471c696c5ce0f96b8744696b41bca969f772e966b22db96537c0a964de4669601b64595de2ae195493bed953ab03f9532862595223b6a950d0795950857a194e27ae894df46b294a6aa83946f4aaa9465d63294651ce7945b4d60944954d9940eea5d93d2e75293a1fbc5935c4a9b933219aa92ea42d392e00cda92cd11c092940a22922a0bfa921a22ae92086ba591af239a914631e49130c52e90f15af690dbdff29072873690611d08905575c1
  | 6, 23 => 0xa733828aa72a009ea7246991a6464cd5a61006aca5b911f9a5858611a567e635a5519d51a54093c2a4ed1f8ea4893254a467463ea41123d0a3b09ca2a38b087fa2dd2dcea2ccdc6ea2883acda280fa68a278ff0ea1fadd71a1a4c5c2a18a5424a180fb77a1604cefa12d517da125722da100b06ea0b9f4eca0af3e4fa07fb9d3a07dd073a06a5e80a03f4f7f9fe392199fc12f099f9fe2a79f4b642e9e76aa3e9e45bac39e1934209e0f19339dfe03cd9defce909de7b8559de31dfa9da9de7e9da7813e9d7d0cbe9d539ddc9d4e84929d45446f9c9fc7c79c8cdcd19c86cd8a9c688f639c42d4079c3f64859c3ef3bf9c37f7ce9c26a5b59b56c26a9b2fda24
  | 6, 24 => 0xb39a3202b363d4cab362da25b346c550b2f88ef3b2c9d403b25865fdb212cc7db1fb140cb1aa703bb177d7d7b1632560b13d51e8b0fde163b0795170b0635fd4b0379479afe59f9aafc92bf1afa0289caf9d5243af5c13c6af418e75af0f6269af08418caee40216aec2dec2add39dfcadbacb56ad9e27b6ad93c25bad88bfd8ad8615fbad81b349ad139ef6aceca331acd99b4cac5de458abe2960cabc54878abac4f61ab45d115ab042c90aab2fa77a9db76fda9d37993a9c8cfa5a9bf8e65a9afb4e8a9952f90a96b2213a953d894a94daea6a841ee8ea83f8c82a82370fda80cf230a7ee03f3a7e2af66a7cdbb53a7a96161a78aa078a777a009a770851a
  | 6, 25 => 0xbf905ff6bf6f2911bec956a7bea42edebe90c8ddbe6b7372be247eb5bdbff018bdb7cffebd0e6ceabcff78c0bce532aabc6f14e4bc5bb881bc219f7cbc043063bc02834fbbf2ea8ebbe3376bbbbd9ca7bbacd8fdbba9b259bba4ba3fba41fc99ba400629ba1c9298ba03f839b9fb8a63b9d11f3db987d58ab95367dbb92cf4f8b924f05fb908a3e2b8e2c2d8b8c244ffb8bed3a5b8bdb197b8aa7ceeb8a134a6b87bf158b81b5a4fb7a54a3ab70dbf91b6fc584fb6c83f1db691b734b66469a3b6538ba1b6443dbbb603d6d1b5f098a6b59e4c57b585b5b2b4cd1160b4a64728b4a02549b48bee55b451b0ccb43c9385b3f94c0eb3db3308b3d5d50fb3d4108a
  | 6, 26 => 0xcbffc6c9cbc87bc8cb759e02cb12bec4caed9033cae051c9caa8b498caa4c9bdca8d8baeca6faff0c9f652abc95066e7c8b06071c8ade487c8775f0ec859954ec850e1c9c812a33fc811f5f6c7fefe94c780f07fc74de0e2c74c9196c72bf1ecc6d7318cc6d55294c68c9cb9c68644a0c6771c24c62963cac6202067c60f6f50c5e40677c5dce59ac5db9e92c5992910c591588cc58bc960c5780bbec53377a5c505c611c4e06cedc4686669c40b37a6c3beb4efc3bb4ac6c3af1c2ec3ae3f5ac2c44dfcc2c1345bc2ade802c29e26a7c2605b95c21a7523c1c27fefc18b5876c15f9b3fc11decf1c119ab2dc0b6a938c048f5a7bfcfb05dbfbeaae0bfa4d1c8
  | 6, 27 => 0xdc62ac52dbfb5558dbe51dbddbdd2f94db9b9047db81ab8edb26c27cdb1026c0dafc102fdaebca0adae7c727da70cc9ada2388a1d9c261e9d9b6a58bd9ac0a18d98ce4d8d9738b27d94ff647d8e7973ad8bf2106d80a0418d7ce4c58d7bb6e7bd7bb207ed7771f6bd6cf97d8d66fd84cd63ff37ed56ae0bbd566c91cd4d1c45bd4ad38d2d44eb204d3e1944dd3a66aafd389b51dd2c13acbd27a9eced26580ead245e973d19dfefdd167109dd11db7d0d0f17ff8d0ada349d07a1a91d036a5c2d02827c3cfbaeb42cfacd364cfa0d6f1cf8bc6bece83c1dece6d76f9ce2bb1e2cdd0fc5dcdb278d1cdaeaf1bcd8bee30cd42aeedccc30c5fccb1b417cc29ac4a
  | 6, 28 => 0xed5d07d6ec7846c8ebf627beeba5b83ceb970504eb05433eeacdf61beabdd0b9ea70bb05ea52d955e9db56d8e9ce8e79e9a26a9fe987f984e94bee24e8d2dccee8af6afae7561b49e7502ab1e7301276e7287402e71a5f3ce706574ce6e39997e6c8d37be6a473f9e60342cfe6002777e5cf66cbe58180a8e57107f2e54e4a3de4fb2525e4f336e5e4a71014e4996d8ae4835329e44460d3e422c21de41f0794e417851de3f21777e3b7ff9ce37f8ff8e354a0bfe322541ae2358cb8e1c23441e18392d7e12fbcc7e0caf6b9e0a30ae3dfb20404df2e395cdf1486eedefdd126ded3a2a2de7b09cfde781e7bde759abadd821877dd61081edcffd14adc8d0f35
  | 6, 29 => 0xff52ac84fed38aaefe0dffcffdbbdf98fd05a298fcf36bdafbc7daf3fbc03ddffb8f6b50fb51ecd7fb3e1907fb089ce9f91f0ecff8af4d17f78b8783f7745ac6f73256c2f6f981ccf631077af6295621f6292f59f58ee85bf3f7bb57f3e76c82f3b4b02cf30cb2e5f2179d7ff1dd43a8f1dbd358f0f82caff0efb492f0e97cebf0df27def0c5f047efdae757efad63abef71ff48ef5f6c9dee16c0c2edb0f85f
  | 7, 0 => 0x33e715203390c9c031499760304beee0301104c02ffc2bf02f9c02502f8e1d402f47dae02e7f07002be2aa402b475fe02a6e7f202a4758f029ffacc029de1ff029716460291e06f028c73de027e4aaf027b1bfb0256d3aa0248be50023f4b7f022cf8b302221e4f021cffa80216b8ae01fb1b4d01d65fac01d050ed01c81f1501bf0cf101a3aa0b01981a740194e369018ac961017e1099017c32ce015d5c41015b1bbf014b80490144f4bc0134ff3c011d5e48011a90a100fbb3ab00f9ecac00cc4aec00b03725008fc65a0089f07e007ecfe600673c4f005e47fc0056e4f2004857b50022111d00159dec0014e811001223dd000fbe51000f03ab00023942
  | 7, 1 => 0x60c0fdd0607c89405fefd8805fa5e3f05ebfa1405e0316b05d95a3c05d7a31c05c50d8005c26c7a05c0100f05bc7db105b3eb0405a8c5c205a72825059902d5058eddde056de055054f7abc054dd284051f6e8605162593050541f104f9c05704ef2dec04ea434904e410ec04e2926004e207b704ab166c04a19e3d049aa72e048f9e7c048c2bc60487e45c04859a57048136b6047aa1230449bbae043851a60429924f042859dc041ce52c041656a20415b4b403ff033003fd4a1403f98e8403f2544a03dd96c903d9324703d6cb9d03d3211503d204b703c2bbe803be323703b9819a03b428e203a710e103916d4403906aa7038119ef0356735903517ba9
  | 7, 2 => 0x93603c3092b7158092b2c55092911d309263d4809223491091f84dd090a5470090897260904f77d08fe665508f2285c08f16b2908e3d06808b4ad7208b2d139089d921108951d7d089465a1089399fb08780ef308607074085ff62e083b080a083aecd5083947fe081db29308116c42080fcd30080b782c0804291e07ea2df907cb6ac807ac4dff07a82fdd07a56cb907872bda078574ba077d5ab70761bca20753e02007526fc5075049bd074a631b0746c65c0742722c073d1f77073cad960730734707281b5d06f9382206e9099e06dc413f06c6ba38069ef60f068f8fed06809af906595ee506564251064878cc0639e44e0628f00a0614ddb90610c146
  | 7, 3 => 0xc52901c0c30a1750c27900b0c1aec250c040aee0bfac4a80bf6babd0bed50700becb8990bebc4130be5c3ef0bdf2ba10bdd936d0bd2f2440bcf1db50bcc86440bcc3f030bbaa9b10bb3779b0b9e2cbc0b6d68e10b6b46600b4fa57d0b45cf580b43f50c0b41a9f30b3fc37b0b2d69c50afb7db10af63c360af62de50ae5a1450ae09b5e0ad93c870ad6dcef0ab8260e0aac97490a91a5f50a7fff480a7107b90a6cf19b0a603bfb0a418eb00a3f7ed20a3a7c4f0a2f3be40a1e1bed0a111e4c0a0aa70809f05b1e09ed79e709d73a0509d1260009b00b8909a2c7a7099b4cae0996db71099074db09760efd096f8405095d8452095a26f7093f2f780937ff8c
  | 7, 4 => 0xf5e93850f54a4020f4fd7d00f45c40a0f3cbbf40f27f34c0f2477800f1e6a5e0f1e14030f120fa30f0946190ef7978f0ef5aea70ee888f40ee2b02f0ee157bb0ed68da00ed07bf20ece890e0ece07670ebe6c160e9ed8ca0e94abab0e8a1ed40e8280e40e74424b0e714df80e308bc50e2730ac0e20f1510e1c95390e17a1a10e0e9e850e04c2280dff78d70df98eec0de63e980de54d4d0ddd917d0dd020dd0dc5ff730d9e46320d9d0ce70d9b79c50d9146160d8cdc7e0d6c2dab0d61d59e0d5e4d530d4d6b380d2973c20d24e2ae0d0224f90cfae5920cf53c500cb4ebb70cb208d80c8ec21b0c8a1e0e0c78d67d0c5f89300c5d48770c57ba1c0c54fe57
  | 7, 5 => 0x127666d1125a64391256fa05124c8769124a4a781236b3db1215d5161212078e11d331cc11c19ef511b9d145117e444311707ac1116bf44d1169f06511664f3b115b7e7011553e141141786f1131b766112d83cf111650f7110f886f10db2aca10d5c52610cde7ef10cbe5a110c4094010c078af10b48cf510aaedcc10aa537910a7505010806df8107f3fbf107e656c107de2dc1065b4f3105bc5891054e7131046667e103e8b6c103cd4e71039837b1032626c102a0ccb10165755100151830fff21790fdd2e070fcf7eff0fcec1f40fc2a9230fb4d0580faf7b6a0faa8d550fa76c760fa035af0f8f375b0f8cc6670f8c671e0f89680d0f693be60f622a9c
  | 7, 6 => 0x168758b91670053016495a08161c12f01602be0516006be415f0ed4d15e742d215e08c1515dbb7b115d04c6f15ce6ef215c98a4715c0a18315bdaf8415aeb13b15ac7c5d1592fb5015868c5315683e12155398da15496be2153ae111151e6380150f9c0114fdbf5314e489e014e1b9c114c475b914b3f7d914a9ba6f14a2c9f7147c5163146fa80f145c76dd144fee6d1445de631430b090142b94f5141ffc5c141de3951406535e13d6c20f13ce1ff713928a691391d4d61381036a137e97e9136e5c47136e30711363bc861358c9d4134a26fe132bd3b8131ec549131420d9130fe108130c916112f6c58712f32f8f12c1d67112998a71128ff22f127c8f4a
  | 7, 7 => 0x19b1dc11197f8720196faf9f196e377e1965c39419612f7b1956e65c19381ee7191e00d019094cbc19016fef18fa5bc718e99e4a18e0735f18de876618d2de8318cf707518c7a19118c5f47318c249d018a8a9d618a6c5d418784e19185917c61841eb77183e505a18352a57182f72da182711de1819d6f01816a97d180d672a1806602517fc21b417fb774f17f1de2717d5dc0b17d2ebb717b6b39b17b3464e17af98e21788f046177fd17e177ebbb9177e1e0d177779f31766c9e817539e511724a40f1721098617202e62171a4e961703f8111703008c16fc63e916ece43516e0149316dc1aea16da973716cd0b0e16c494aa16b1d2e616a5993816a3053e
  | 7, 8 => 0x1c8b8c0e1c888f121c68f9921c683f221c507b551c4b73a21c427ef61c0aedbc1c07d8f51c07860b1c0772f91bedf3c91be6b6261bddd6ff1bd662cd1bcd48041bc3b08d1bb13d5e1bb0e6df1ba415431b945b791b9037fd1b86520c1b7b714d1b7616691b43dfd11b437bd41b3a9f771b39cf4c1b30ca661b230fc21b1b247d1b1669e51b0c02e11ae6e27f1ae124861aced1ba1ace0c2b1abb950d1aaeb8a81aad2f9c1aad2d471aabff511aa0fd481a8f05861a8e44fd1a8ccef61a815a211a7efd051a7609a51a75b23f1a5d1c1e1a59075d1a5822fb1a54506d1a3d67d91a3a2ec91a29c24c1a1a92a31a03f73f19e2fb3119d24f6819d0b8ae19c5dc37
  | 7, 9 => 0x1fa5a3e61f98c3a71f93fd821f8abf6e1f8998871f81bfa71f7d8e9a1f7010af1f6b26091f4fd5b81f3e264c1f3c606e1f34633e1f2c5d711f2454bf1efa8d1b1ee0a4031eb250401e9f1a0a1e9141811e7fd2bf1e7e85d41e78b8a61e774ea01e74cef21e61c0491e6013861e51fec51e4c9ee31e4a86371e482c0c1e1a472f1e16a7d01e10ca0b1e06ca531e002df31df100d71dee7f7d1dee51bd1dd4da7b1dce3cda1d9b5e461d892daf1d6515171d5f0efc1d5bb9281d5b09e21d4d9a1f1d4cbb7d1d35415a1d3423aa1d2eb7181d1ed2721cfd8bc11cfc71ad1cfc66b61ce068541cd0e1601ccf024d1cce0ded1ccae15b1cadfe4a1cac472a1c99fab6
  | 7, 10 => 0x231742fd2317121d230b71fb22f82e0d22e852bd22e67a1e22d3315a22c74d6a22a2aae9228b69d7228553f522843d2022742d552219df0a220dedd0220d0676220062b221ed0f4621e6c80621ca234d21c45c5521c2a20121bd6a2921a6084a21a43cab219fed14219d17a6217f8ec5216fcf3e21566e33215630422151791e21466eac21376a252135325c2133346d21320cad2128958a211e5b90211422e020ea1ea720da2f0f20d1da1420c4ff2c20a1d02a20959fbc20904007208a20532073e98f20732ab820449413203f3da82030d944201819772009598d1ff77eb11ff198641fdf8b4e1fdef87e1fcfed3e1fc35a891fbc4e281fb874761fb107bd
  | 7, 11 => 0x2709bc9127005c1b26fda98326ded10d26dcd32026ced0dc26ce714826bcea7826974d3126963bec268735f82683c7dc26827c9a267d2837267c108426725d0f266ff94026548f4d261681e42611e5a526100828260ff48425f2b81125ee9fb425e881f625ac181825a3fe5325a1f678259de307259310242584c10f257c864d2573f2a4255c8a0e2549a546253981ca252e76ee252297cc24d41ce524d0b3d724c5149b24bfb06024a0122e248b72852489f1cc24813204245dfcfc245cd5942414472d2412b6d023ed554523ce14ab23ce042e23bd3ca723ae3450239db83223835b87236da907235e78b123517a3e234e70df233b97ee232d6063232cd5a1
  | 7, 12 => 0x2990671829808df5297df1ce297b48972961d54d29531b36294c93f4294a22402947a879293f95862938259e292d20382929e3882925d9d728fef83628feebdb28f5e8d128eeba5d28d06de028c8164d28c6906228c4785b28bf476b28b961fc28b4054c28a7d5da28a6404528a25d62289b048b2896529d288e9fb4288ca2ab287d9ca1287b60232876c75628750ea0286dd81b286624532862aa6c285c621c285842b3284ab23e283ce975283bd01d283af34928350796282b41142810c77b27f0e45027ca897c27c1391427affd5f279c7152279c50a2278ffa44276d4b152763d55c27556afe275554ca274fc8162746b33d272a57eb271c6bf6271a44af
  | 7, 13 => 0x2dabc80f2d99514c2d8929d02d5bfcc72d54f0f52d4ebab82d3d7bed2d235f3a2d22388a2d1fd8382d1aa1662d0d77172d0621252cf4cf252cf093182cdff6d92cc907ee2cb389412ca4f07d2c92a3632c58e5102c56a98b2c4b47762c3d2e2f2c2420e62c17fc032bfbdcaf2be7b8c82bd75db42bd397692bb7c8e92baaa6132b9d5bca2b8f4d2c2b7d781a2b6ba02c2b6348cb2b5effd32b55abc72b1f3d792b1dc04e2b0fa6eb2afe25ad2af572c32ae4d1c52ad62ae02acdac382aca49842ac0a17b2aabcd8c2a9a03f12a64daa22a58d64d2a563cb52a4dd29c2a38b8a62a13f5f129f7003129f5e1fc29f47f9329db88bc29c0214229c00cfd29967a7f
  | 7, 14 => 0x318a0296318100df3156fc03313fed8c3131c02c3126f9a8311e848331032d8730f0dabb30ee27b530bafc1730aae55a30aa9c0d308c59bc3089f94d30842701306ab2413066255a3052843d2ffafc322fe04d8b2fc4d8512fc4bf852fbd9d472fb80ed22fb562392fb5176d2f9818832f965bf42f8936802f79280a2f722acd2f6e9c242f5c85482f46624b2f42ed9e2f30db312f2317612f1c236d2f1aeea92f1010bb2f0693a12ef5adec2eee40612ed731672ed00a282ecea1cb2ec8591a2e96865c2e8dc8772e8c2c4b2e8c1f6d2e52adbe2e2afc662e29430c2e28425f2e1dd4b82e0a91562deaffcd2dcd810b2dc211542dbbac7f2db00c102dac43d7
  | 7, 15 => 0x361e4606361e2a26361d8ef53616192a360592133601017f35fbe3cf35dddddf35d0ad4c35bde4b935b6315c3594e36a357ab11a3579cd373564c46b352985b93525f98c3519ea6834ee10f234e9333934cdc64934bf138734a54211348db6da34794ed3342c841634215f8b341a2028340cb2d53407f8113402864433daaced33cfa92e33c2214633bf587233a44bf5338e007233766313336e9ec43336fa9c332089be331cc60d3315242d32e7e05f32b2038832b1b4a73281dc5232813c76327c6dc132746b47325e19aa325af61a3258e2c1323fa1af32038af331fce09b31f7b3d031e9f7f231e7fc7531cde82431b192c431a453f131a28da3319043f4
  | 7, 16 => 0x38bb0fe838b191bb38aee78238aaadc03899db7638978a7138820287387b442e3870a3bd38648f573860b8b4385eaa2f385a6b5e385432d3383a4a02382e073e3819871e38157cda38128809380901ad380184c937b5bcef37930c0337901b3837893b043788377837794df337773321376bb65737674a9c376360b6375dffdd3747f6883735b98c3735970537316a623727fecf37274d453713e1b6370c5ae13708727536d5a77f36cf10bd36c8968336c7bc0636c53e7a36bbca5a36bb3a9136ba743b36acaff836a92ec0369f74c0368c786436805bca367b97e73679aa6136778407367758163667bea1365e3c9536480fa7363a588c3629bb7536214ad4
  | 7, 17 => 0x3c347cd23c2e388a3c2762483c0469d03bfd244b3bf73bda3bf501f53be420fd3bded0343bd2d6ed3bd1d8f23bbed4ed3bba6f9b3bb8eec63bae1d093ba566483b9dce503b96de8d3b89a39f3b6ec98a3b472c313b30e23d3b2fb41a3b18d8213b17912c3b08b2e33b005f683ad0c27c3acc63b23ab916943a9fc6123a9dea423a95e2e13a8966c33a8880943a6e325c3a5d4dbd3a5483993a2687f23a2407543a115c753a0d104639f794aa39f3f98939f2a83239ed532839ecdb8939ebe70b39ea529139c2c8b7399da91e398428973978866939728ab439637b28395058c4394eade13933fc67392dcce538f82c2038eddc5f38eb686d38d506c038d2bea0
  | 7, 18 => 0x3f5e2fba3f5ae22d3f58ac3d3f570edd3f5486813f3c3e693f3ac8613f2116da3ee995c43ee8325d3edcce9c3eccc0b83eb3581d3eaadb683ea097153e99ceac3e8af12c3e70f4b03e43b5de3e3aa6463e366a6e3e2b61bc3e2102f33e1cf9f63e1767a93e0fc4c03deee8bd3de57eee3dd2f8453dd1dcbc3db3751b3daada9f3d821d483d7f15233d6ee4553d5bda063d4d0e9e3d2fbb653d25df083d0aa1243cffa93b3cfef5853cfa393b3cf56b483cf4fdcf3cdd85b83ccd3aa23cc6339d3cc60a483cc343c23cb4b6423cb1b19f3c9d4eea3c95af833c80b7d53c7cf2d93c7a35503c769a863c6badaa3c69960b3c65ccd33c58040a3c512a5b3c3bbe0c
  | 7, 19 => 0x435852d443538948435026034337bcfb432ec6e8432c675b43252f67431feb844311d23d42e69c5c42d491d442d3c2cc42cc1f4842c7349842adf2fb429a29954294adf3428deb9c426c1ef7425cbf47425afb7442010e3041fc33b441f8b88f41e6d54341d6e66e41d37d8841ccfc2b41b975d3419eed924193cec4418c1f394173c3844168f0ac415e6c8c413672654128129a41278c0b411ac9c4410458c740e357ac40d187f740c923a140c2fd3540b2b15440a4220b407a92564063e8bb4063ddc44052d33d404feca540462d894040ae0f402fd6554021e81e400171c43ff09dde3fea0cc83fe43c0c3fcfd2f83fa2fff53f8735483f63e31b3f60d0c0
  | 7, 20 => 0x4705ece447052f404702d3d246e9e20246e5537646be3d8e46b8f14c46b0f4ad46ad29a2469cc6e8469445d7467b3eaa4675b459466b0002464df12c464dcc18463fb8644639fa20462daadb45ff7def45f8629a45f520a445f505d445ee535c45da257c45d2cc3a45cdc83245c1daa545ba5b4545ae636045a5dd27458a1afb4582415b457fd311457fabac456ae0f545650e0d454d2d5e453c10644521eadc450ce4554500857c44ff066c44f0c3a244dd6d3344d580dd44d3010544d0930844c9de1744a72da144756f2544712444446e1d4c445bac45442a18e14420431343f6dc9843f3a3a943ef457443d5919b43ba209243b49ae7437bacce4379888c
  | 7, 21 => 0x4b22e3c94b0cd5c34b0958744ae4a4ac4ac537ad4ac1e2ef4aaaaf6c4aa8c9244a90e3704a7b230b4a654e314a5db67f4a4d16f84a45b88d4a453a5f4a425bc94a3060364a2f60e74a032a3949f8580049f6837d49efee9a49eac35c49e49f4549d87ab349c23dde49b9f703499c526949948889498345ed4971546849490f5549227982491d8a5e490e962d4904f21548fe7a4c48ec46f648e311d248c614d648c51a7e48b3be8248ad28bd48a8e41348a2294f48a0fc8f4895ed1f48818f49486a4c4e485a9f4048587142484a866248146c4047fb6b6647d8d54b47befdc947b59a2e47a1b97d479b3e18478413dc4779d9e2477752c247709e0e472d7d4a
  | 7, 22 => 0x4e7fe0754e78d6994e682dbc4e5c029c4e5356ab4e3e7e9a4e2818894e2718244e0e5b0f4e0ad5ed4e0777984df67c0b4df524cc4ddc1baf4dda743c4dc4ef284dc476984da2169e4d97f1eb4d93412d4d90a64a4d8e92754d8102814d37f66f4d23c4144d1f64964d1b373b4cfba3954cfb074e4cf936f84cec4f8d4cdf462e4cd09af34cce2e2e4cc889f74cb802e04cb0291c4ca3fc3f4c9288c74c818f5f4c7fea884c7086eb4c6a4e4c4c612f384c57fb804c4af2a14c4913994c37e2fc4c1fe3274c15647d4c0e57f54c09d4704bee8e764be84aa94bdda4ca4bcf05e64bab9ccc4ba5c3c84ba560164ba26a574b936a164b6ef50c4b53c7264b524b45
  | 7, 23 => 0x533e3a1953188d0553009d6d52eacfde52dda83052d88f1552d3e22752cbd0c852babe5652af663652839a7b527b7ff752647c5152607363522b412f5222eb8e52213a575204582851fc4b9151e4e55751da74de51b2d03551a107c0517c21f0515276db513a49dd511b94be5107f8975100ec7050f8ab6250ea8a4e50e93aa150e2c68450df264950d637c350ce7d3050cc38b850c4c02a50a78c4050779c615073fcde506248b9505c463350574234501a40235015ebf54fdf10f14fd6c6e94fc3180e4fabf3af4fa4a53d4fa2f66a4f8bbd324f8a1cfc4f7631674f72c0c64f4c57f14f3154ab4eefa7bb4eee06764eedd5554ed2249d4ec1258f4ebdb1d6
  | 7, 24 => 0x56ffac2f56f206b856d615d256ca579e56bcb41356b6b6b256ab05b856a53c1a56912104568c92bc567c5a1f567671e85657b5315651517d5648d1f85645edce5621d037561936d2560b03095601e8b855fa122b55ec3a7055e7889d55d196fc55c5b99255a29ed655a164c65593023b557357a2556853405567807f5532fcac552be4b45528541d55264877550b0e7c54fe771354fd846654f9cf4554ef645954c0d36a54ae2c315492c0125484c15e547f7ead5479ffbc5477e24a545d316b5412131b540f626e540b8a6253f9fe3653f1705b53eeb2ed53de6d0953d5f20953aa390a53a7655453855b785383ebdd53619f77535bbfdc535a7bfc535702d4
  | 7, 25 => 0x5b1bb4965b183edc5b0e37e05b00c0635aef48935aee01745ad850e55ad5eca25ad32d655acdcc8c5ab71b165a9719f45a7638cd5a6f79995a64a7c55a4e2e705a3d7c6a5a350b295a1427065a06ebce59fb17d659fa131b59f9d37559f852eb59dc5aec59b7478659b46ada597f2553595fc77b5959493959422dbb593e1dee593d8927593486e759255bc75921e7f95921b19759110f0b590ad38658f192ef58e0f30258cfe99958aca2bc58a1d8a158995268589596d85864885058268a95581d2f4a58036b7a580096ff57fbd6c657f27bad57ee858a57e0ec7257d2acf657ca7e2f578be7f657583d71573ef48f572998545718b639570f6f995700e1fb
  | 7, 26 => 0x5fd74d045fcffb2b5fb7b5e05fa5441f5f9a122b5f805b185f57380b5f5633575f5151d75f4c396b5f4809095f2555965f225e685f1f2a705f0d100d5f0cdd565e972b285e7da09d5e6ca0385e0369585df898d45dd4349b5dc5513c5dc24c5f5dbedf085d78d3835d5f0bb85d5d1fd75d3f96ff5d3269c25d1e7da75d1e0d075d13f46d5d04ad125cff65c45cfd39375cfa84b55cdffd775cacf9fc5ca418605c9b1ab15c89242a5c81dbd45c7aa6e05c79c1f35c5632495c544fba5c52df7b5c4992315c3fc22e5c3555bb5c110d6a5c10b4725c0856425bfac7e85bc1e26c5bb12e3d5b8de1095b8ce9f65b7925ce5b526b8a5b5194265b3c5d845b274708
  | 7, 27 => 0x646d0499644e24d5644154a6642a3e9064069bdb63fb732963e8c8cb63e7189b63d72cce639ab87f6388937963865e41636eda5d63606a8d635b278d633ab32a633820d762eeac5662dec4a362d930a162d8712b62d0e3be62ccbe3062c6c83e62c5a6c862c0234b62be85eb62959740626e7fbf62676a7b6258a29d6243991a621d8725621acf2b6212527662099b5b61eff6f361e7672461da487a61d1ab2661cd8e0c61c22ad861aa72f56192be23618fd30e61615bce615eb56c61438aea612d68a5611251ad60cb278b60b82f3660996cc36070e439606ec23460681e5d605c56c76044fcc6603d6a9d602e9d0260241a556004dae45fdb8d4c5fdb7a59
  | 7, 28 => 0x68aea25d68abd3fb689565136893036d688c41986886826b688662a968807a6b686a650b686a503c686a4eb268441ae7683a781368381eac68301ec068287a7d6805699f68003b6a67f889b467d264ca67c57f1067b28e2a67b0292d678fae5c678f8d78671c92bf671c061b67137cd26710d0a96709990066e41a7766bc7e9e66b7aff166ae0fe266ab6af766a1abdb669f3431668ca6756680d93e6679494b66786ea4665ec10a665e4a7b663c5b396605f8b966059d056602578f65ef184565e9281b65e58eba65d3960565aef7ca65a3fdd565697c316568853e6560609865296c7464f3964764dc1ba664c9c8da64b472fd64ae499464999336648176ed
  | 7, 29 => 0x6d6eb5cf6d30e1a06d1f39db6cfdaa0a6ce121176cd8bfb36cd3ee756cd11f466cc3d7526cb1c51f6c9638656c8de67b6c735ab76c6ce2256c6927946c66f30e6c4379746c2893926be9f63a6bce832c6bc54aea6bbb98b26baea9796ba683646b8ded026b8ab3296b7418876b4886c46b449be06b36afca6b31d5796b06f5986b02b5266b007d5d6afc2bdd6aed60226ae9d9116ad1bb966ad0b1836acca2966a9fbadf6a894d496a59e9fd6a476f776a3b76756a38541a69e1be5469d2d11669c1b02f69b7be72699521e9698f4f3c69871826697855146966f4fd69516fba6940e96a693a5b47692691a268f1920968ef9fc068bc04b068b3772168af18ec
  | 7, 30 => 0x71cbcf4b71855ab6717e5479717a2a33717312ab716ca2067159f1b07141eb4a710e580a70fe8b8970f6098370f4ebd170d7619070b0a46170a81e21709d4949709a1bdd709733e9708ed95e707d10c9706b7044706ad3fd705fb8e17056c732705280f970519c4e704f12dd70487338702d58567018e5cd6ff9ffd56fe3d5c96fe33e176fdf77946fcca93b6fcadfda6fb39e736fa667da6fa48da76f431d306f40ecfe6f3c0c196f354f2b6f3244b76f2b0dda6f2213226ecb48c16ea8f5946e9f78d76e984e2b6e8691516e8135e86e744cd16e2cc6626e1118806de7dd806ddd5dd66ddca1e16dd665356dd58ab46dc8e18c6db75c256d8b5ac06d868665
  | 7, 31 => 0x768cf713766d06947625ca5d760deeed760be63075f03ab175cf3cc175aa5dc675a9357e759efa18758d2a6375782ffc756bcf36756209cb754dfcbf75416e8b752891f7750f330c7508258f750342b674edf84374bf77de74b8175674b0feae74862aed748129b074766da77469d9617466543f7433afc6742d6bfc74070dd073f3703d73dea25d73c940f673c24b3273bb2a5573a5283d738f5312738a0cd273804f55736274de735571187347cddf732e5d777317def57309f9c97308a31672fda36f72ea53f972e921c372c74b1072b4f8447270e2cf725f746a725e75ff72342dab7229610e72289c9d7226383472161b9d7200529771fe58c671e78fe8
  | 7, 32 => 0x7bc97b787b9cb3757b97e3527b6f9ef27b6c28d47b67a0987b365a0a7b31fa0e7b189db87b0b0cb57b0ad31a7afee29e7ae486417a8971be7a6269527a5ced9c7a3a4ae17a3a244d7a28d4ab7a15780b7a0f8fe879fa33b679f7a9b879ec26ce79ce850879bf2c93799abb75798a118e7968e633793c0e89793a97fd78fe21fd78f7c7d978f5967e78ed6d3178eacb0978db5cf978c78f7c78aebf2478913407788a55a878688d4f78452ef078380dfa78063f0b7804329877e9cc6b77e6f5bb77e51ae877d7a04277c4a87977bf3806778caefe7786f7807786ccc07750505f77227b04770cc44176f68d6576f40abb76ee4b2576c7d2bb76c1fe1676b51191
  | 7, 33 => 0x8055916d8037d93e801d1d5c8011679e800eff558002ca377ffc30fc7fc089a07f9aa40c7f94b5847f80da197f70f13b7f52713a7f38b9757f0cc2ba7edf12a67edb17467eda88127ecd108f7ec4134a7ea3d4927e60cdf87e5c33e87e4d23127e42deb37e3c6ac47e39727e7df9c6037de92eff7de83b347ddf46487db817cc7db1b75d7db0306d7dad49197d9af42f7d94e1bc7d9122ac7d7121c77d5171e67d487b437d3f71a07d29ee697d25d5f07d14864e7d06840a7d00bb377d0098e57cf3e64f7ce771327cd7a6817cd6fb9d7c97e5867c8ceca47c7ff85c7c7ab73b7c5734af7c48019a7c35aece7c2109627c0bfecc7bf23a3c7be97c0c7bd28898
  | 7, 34 => 0x857d99a285621f0b855fc3a28558a2c685556539854e1c1a853499ba84c8d2dc84bc2a8a84a7f2a484a57b22849881cc84917d38848c00338488abb6847ae5828471be5f845ee7aa844f219e844d95008446fff5840e2a1e83e74aa183def5f283d85b4783d4e3ea83be80a983bdd30683b647f183ad63c183a5c354839b15518391fc9f8382328a838107918348ba38833daf0783382ad78336b0d882f1225582e58fe682c11e8682b1b09b82adb20a82951e25827cdcbc8263b56c825f57378248bc958215ca91820e278881adb48c81a65fa48194acb58127bad780ab278980a9acc28093a155807cc513807a79d78077e9f680754dd9806e04d2806a7247
  | 7, 35 => 0x8aeeff138adcf53f8ad6106c8ab2217e8a946ea28a89d6f28a74ed738a7352a28a6cb5a08a68fd348a63d14d8a32ab208a23f5ac8a13ad1489f1feb389e93fec89d8746889bb49a389a3d247899bef1e899b788f89921e2889899c52898925c3897ce7868969ce9d895d83a2891fac70891a52ca890096ec88e0863888b44c9e887f0fa9887307ed8853f7b08834e2d687ffd88a87f0126487e3dbf187d56a3087c9a9f687c79a6e87965ab58785486f875409ee8727250786dd16d786a2b8fd86917e9e86585d0b86502bfc864fc1b6863e95f7863d1d718637c45c862e211c860e2ae885eb6d3385dbd96a85d5f9cf85c86f4c85a48c5d859e21ee859340fa
  | 7, 36 => 0x906095fc9040ff5a90193c2d90123528900c17468fd759ca8fc050d58fa96de18fa078fc8f9c67bc8f80d0418f7347e08f68afc18f65d8158f4698628f33ef638f2d0ee68f1650138f0885798f063fc38ef0ad958eee67238ee5c05b8eb853738e994c878e9529188e5d42258e2fbf0d8e1040068dff837c8dd45c688dcd05a28db43b0c8da9f1ed8d5139448d4655e38d4194398d1b71048cfa41e38cf0b69d8cd3fda08cb80af48caf451c8caa7c218ca3977f8c77895b8c739e268c61ce718c3deea08c3769f88c1189828c0a761c8c001fcc8bf49cb88bc29c518bbb67208bb0ef808b9f95ba8b8e30a78b74aa688b1ca93b8b15b2b58b02a0848af2d70c
  | 7, 37 => 0x96dc65e9969e2a26967e49d19678f5a49662f91a964cd1cb95fd750f95df2fc495d5816295d4b2b195c2c8bb959e9b8295840489954f06f694f9072094ee2eca94ee212894e70ded94bdd30d947e3ffa947414259464ce859453b42d9424cc7293f7ffa093f510bd93f50e6893d4226c93bd936093afea46939f21dc938e40de9355244c9353203593524ff9933561e7932f5a46931ca5a89313a6b6930eb111930a52dc92eb1e2c92e8d55f92d9e12e92bd536a92742a45924f0bce92133e6491f56d3b91f55a7b91d33bfb91a8e9ac91a8ba729187d4f29180e52f916d047e9130589a90f18f8190d62cdd90b5684f90ae0b9990a9c9b2908108d69072d2c7
  | 7, 38 => 0x9dd96ea09dc4776c9da9b80a9d72de329d6122d29d51077f9d1d6f309d0c686a9cf94bd69c8f5f009c78da109c46caf89c42d4079c274e209c1932239c10eb789bfa0bde9bf5567c9bf1ccb69beaf1569bc796929ba432299ba14ad79b94df1d9b69b24e9b15f22a9b040c059ad54dc39ab6016e9ab3e4b99a5f75c79a58790a9a3bcb3f9a2a803c9a1c4eac99bbcbb399a15a5f997f8db9997f291d9977eace997565fb9951b1ed9941075f9918d82298a8b7f298a30b4498730f65987199ef984b70cd983d43319827e40598268d69981dd20d97ff2b0e97fc5ee597bd842a97b19ce39799acf897633cec9738f84f9736a8249714d49896f01c0496e60bac
  | 7, 39 => 0xa3c39deca3c03c17a3997e37a394eea4a383e6c2a37e389fa373d9eea36b0923a36585e5a35a3305a34c2d69a2f75a85a2e50df0a277be2aa27439c8a26c2e4da23f7bf3a2117555a1dce611a1ceb67ba1c4e3aba1c3aaf6a1ac3773a12dfd45a113bb53a0f899baa0eedcc3a0dac065a0a83fdba0a25639a09cd4d3a095a29fa07650b9a072aa90a06b0e3aa066c236a04ee840a041686aa03f4f7fa03e72aba03cccf7a02b34fba02a035aa013d1bfa00ad47a9fbeabbd9f9005ac9f7d1b439f6a289d9f69482c9f5f00a19f46495b9f30f2869f2bff129ed511669eb2d6c09ea1fdf69e6c90cc9e4530799e23e1689e13e1419e113fa99e0826f59de99b58
  | 7, 40 => 0xad86fb9ead629eb5ad4b274cad136c4fad049d4cacd80632ac92157cac86d15cac7e7fddac3d06b5ac1dc05cabeebf4caba20754ab9be809ab8a09deab87d8f5ab3aab1dab3950e3ab11ad09ab068182aa78681daa08b59eaa03fe54a9c7d2a3a991f778a95b39e2a956fdbda944e250a9264b5aa8da56d9a8b33325a88fa481a8415a29a8338315a82ade90a7ff99eaa7a8583ea772409fa7662892a761bee7a6fb011aa6f0d440a6e8ae4ea6d9e4fda6d84365a6d1be09a66f6361a65e0380a647ebeea63eb134a6217d4aa6139bd2a5c78182a5c551a3a58692a2a4ae645ea49e4d54a48f31e5a4727d28a425dd52a3e9bf80a3e21ec6a3dcc4e7a3c7bc5a
  | 7, 41 => 0xb391dda5b37743b1b377162fb34e25a5b34965c1b33be200b3298f34b319fd2bb30c346bb30a084cb2fe5619b2f80d30b2d74c5ab2d026cfb29485f4b2942fe0b2928eecb28e1f02b27ada85b2622d26b23e565cb23949bbb20369adb1edd0a9b1e1785cb1937addb18aa57cb17d8837b174b8f2b1556293b144688cb13bd376b131ac57b1252c7eb0f23a9db0db65ccb0d73bd5b0cc5c94b0b9cec2b0b14889b0a90b47b06a7f32b0639ce5b05b0f56b01f11cbafc9e967af9ee106af5c13c6af3bf1a6af285e14aef2d1a3aedc3d81aeb181daae8215a2ae7f9d7aae7ef6a4ae4cc1eeae21ee2dae0cc6afae01ba34adfed6edadf55f6badb47768ada277cf
  | 7, 42 => 0xba31ff13ba104b6bba08a7d5b9f8a357b9e8c253b9c574c8b9a038efb98b2858b8e5ff9fb8e49feab8bc1a07b8add2fcb89824deb868d3cfb8207177b7f1d307b7ee0ca9b7e05411b7a8a8d7b7a18fd3b78c4380b782a726b77ef179b75f76aeb751b3b5b750b045b733fdbdb713573fb70989ebb6ee7ac4b6dcda12b6dac4e4b6bc9b5ab6bbcd09b6a9528fb6903bc4b65ed5f8b652953ab63d8d73b615d281b61567d6b5f5dcd6b5f35a44b5e6da55b5bbfc3db57515f8b5530311b54308aab53f6388b53e7ea8b5140335b4fbb450b4f716afb4991b7ab4896ea3b46db214b4604c74b4451da8b431592cb425ab8db42534feb4053722b3c68c03b3a380e4
  | 7, 43 => 0xc1e02be0c1a4e103c18b5876c162ebc9c1295f61c110cf0dc0fb1dedc0bcf1ebc0bae4b9c0b4b447c0944dd4c07f49f6c05d3db2c056a7fec00bef04bfff2bafbfc3c812bfba4e54bfa48f86bf75d4e6bf6dc3eabf65232bbf03a0edbef12879beee4d8cbee0167ebeca27f1bec7b432beb1a3ebbe6e6769bdbff018bdb20fb6bda9ed5ebda66217bda4dd54bd8f26ddbd88951fbd71b0f9bd688b6abd66ffa7bd1c8514bd135f60bce7b77dbca8501dbc2800ecbc2099c5bc14e66abc0e4b25bbe465a4bbb64c43bb943da1bb8e0477bb63d5f3bb4c245abb481ab8bb0d2a25bb0256b0badd03a8bacee875ba966756ba69a7deba68944aba61b862ba485bca
  | 7, 44 => 0xc8aa6d05c8a1f23ec88e23b7c88da27fc82091f8c7b93fc4c72aedcfc7125977c7065b48c7049543c7019671c6fac7fdc6ee4e18c6ddc0c1c6dd0e47c69b2ec2c684b723c67445e8c669c60dc667176bc62a956bc61124f3c5d9a9ebc5b6d95cc599ae2dc5988dd4c591ce22c5710abbc54cb2c0c509b644c4cb4ce8c4caa7f2c4c960aac4afd142c4a2c854c48d6c1fc466ce34c45ff839c45a684cc4580a28c430e164c428389dc41f2524c4151104c3e73e71c3af1c2ec366b98ac33f1a7fc33cfcebc2f2646ac2c677afc2bb25e8c2b6160ac2a741bfc2943e2fc2937620c28c6f1bc2844ae4c2655674c22b63edc1f0652ac1ef5eb0c1ed9dc6c1e6d32f
  | 7, 45 => 0xd2c1df13d2b962aad2af340dd2982ac3d294de35d275351ed25abb65d18f8a1fd184bd89d116a47fd07ff574d06a88abd05e774bd023f1fdd023a80cd00f2cefcfaf56e6cf85376acf671501cf383b95cf0bb4b8cedf9d20ceb13563ce8f0167ce5c25b9ce574b34ce128a38cde7fb4dcde27e59cdcc036ccdc1a6e4cdaf2c79cd7fe7e3cd4fae88cd30efa0cd2d3c5bcc446e2bcc140796cc05016ecc0323f1cbbd70eacbbb4152cb7dbb2dcb1824edcb05fd3acadddc29ca821699ca3fa144ca093dfbc9f05eb1c9e27d80c9d8c69ec9ccb13ec9b4a98cc9a31146c9857a35c979cd7fc9541faac9165547c90f9c63c8f68b70c8d80dbbc8b901cfc8b24111
  | 7, 46 => 0xdb4261e5db348b6ddaf4655fdac07cf4da4a9193da3e1dc8da37e921da1f6c2cda0c9c90d99baabad98fc9f6d9888202d958eef2d9261331d916edd6d90ba216d8fc2394d8e7973ad8cff10ed8b8f21fd8b10b5cd841bb75d8378fd7d80df91dd798d03ad74db8efd7379720d6f94866d6f8c8e9d6dcedbad6d4cfc2d6c61b67d6a9f897d6a89e8ed68be308d660aee0d65f75a4d64a78f4d64267f8d63dd7dfd6348c6ad60bf458d5c2f19ad5b2ea50d5a9166ad58c300cd583dc66d5794229d56f324dd56ae0bbd53f8068d5290d15d520d738d513b9b2d503478cd4f03fbad486b3c4d460b2f1d4587477d4344835d3f9a608d3879513d380b3b5d35d6929
  | 7, 47 => 0xe4a81f9ae47f2fbae45fb165e4071640e3f5cb3de3b21996e38114f3e37bbbb3e3548d37e34a741ee316141de2e4b925e2d9a57ce2890fbce271e32ee2293626e21c6dc7e2191af9e1a6fa00e17ed335e17aa6a5e149b4b4e139c157e11986c4e0e7d464e0ceb8f0e09c2820e0761fbbe0744fbce05352b3e034f56ee02e441be01cda82e00ba367dfc8ac13dfb542f4dfa2e3fddf56b396df33a0dadf2d68acdf1dc351df0522dfdf040a50deef5c9cdede37a2debaa741dea9c39fde998669de7ae63dde500eb7de301986ddd18511ddc59e6fdcff3979dce0b068dcdef1b7dcd59ddddc82ef91dc6a23cbdc66ea22dc4c16f8dc45aec9dbde5a52dbc0a57c
  | 7, 48 => 0xeffe8f98effab73fef7b330def72f0a0ef41ea11eee29194eebe4cb8eea6240eee6d7448ee5ba091ed661f61ed44c046ed17c8b1ecef943ceceeac7fece2ce3decc9b6ccecc3ec59ec3ff568ec3f84c9ec35b54cec1176dcebeac21debdfd1f0eb839b3ceb00001eeaea68e3eae75fd2ead59569ead0f86beaa7d4f2ea997d63ea7461f2ea4ed527ea320d37e9fa5e90e9f6d645e9e02c5ce970db8be949d92ce926a60be903459ee8d33519e8911911e88d97c0e8650f36e84add02e758f9a1e7301276e6bf6f35e6a6a6a7e6a473f9e6676d56e659db78e60afb53e5ecc3d1e5e6e1d3e5e15a2de5addd09e5a2dd62e5913a47e584019de5514ad4e4fc9e50
  | 7, 49 => 0xff0f87a2feec5cfdfecf0cd8fec7445afdbbf70cfd4b4348fd472a5efc963f80fc778170fc596a03fc222179fbc4e663fb709944fb570850fafcf758fabd859efa954c57f998ab0df98ce96ff942a001f92425adf8ef3485f8d2f75ff8d0ea92f88e46daf87b33c2f870f8b7f86e0a50f84f44f7f80bc2d2f7f3e40ef7e34516f7c907aff7a48bd3f7793622f6b9bcdef6b800eef66fb991f63d1700f631abc2f5d677f7f5a65375f552ebfdf527bd31f4a5f01cf448af76f3e76c82f3da733af3b55476f38217fff3326b1ef2e946f9f2a251d1f26f5bfaf25ea243f241d336f2232ea1f21edf6af180f2b6f13bd01bf0d7be97f0b39ba0f0b37beff037531e
  | 7, 50 => 0xffbea545ffb5d3f2
  | 8, 0 => 0xf116fc70ee916120e7b10910e33cabf0e12d6850db72cf90d48e7f30d0c425e0ce2b78e0cdba0260cc117e50c96ceeb0c847c1f0c6602590c4842230c37ccf30c284bd40c095b5b0becb8990b47591f0b34e5f00abb2fb70aa783860a9530ba0a82c9420a7b331e0a0b8e4609cdaf3e09b00b8909965476097acb84093523ce0922d6b408cd6180089f236108822da90877ec1907f8203407ea2df907750516072a374207176947070a5de606cad2e106893af3064582ed0626add0062183f905d7dbca058f1f2c0560a131050541f104d1aa1004cfdb4604bd887a0497b14f041a15bc0319d16402a2966801f747e3014fe3b1012de32300596db80044c46c
  | 8, 1 => 0x1f1e1eed1e8c67051e7fd2bf1e546fbb1e49a9241e0cc8601e0c326e1dd844901dbdbc4f1d8a81291d23b0251d02fe471c746f5d1bf104111bee630b1bc984c21bc377b91b79c9151b6c555d1ad1b6dd1ac69dbf1abb950d1aad2d4719ff17a619e0eb7919d9e54719d42c5419cf621619bc613818cbf15d1830e2ee182711de1807f3f317f1a014178f4b231760f5cd174418e41724ea7a16a3d0821682db83150b777f14608ce4145baef213fbe9a813c19db3137d6c57135da5e1134bfdab13078b6712f558c712a8f6ec1280cdab124e180a11cdf59810f05ccd10dc986810aa53791092b995105582a610525497100822fd0feb25870fa5577e0f4f85fc
  | 8, 2 => 0x2fbd8cd12f7b032f2f7339592f6db55a2f6415782f5997b52ebb74802e9658752e1c13a72de2aa2c2d982be82d90524f2d44977d2d37bf912d0cd43f2cfed1fb2ce886d72cd2656a2c9096e42c385ed42c34d88e2b4552fe2b2a47ff2b290eda2a3249ef29e5e49129acf9fb297b3d3c294d59212922bc1829020f6028787dfa28239d6727ff285d27556afe27396581263ee3232603e44c25fb2c9925b2acd32571ba9b255455de2522232b24fa7f9f2448a215242b716923c9037823a305f322ddff69227e86ad226930c0223aaebb2193214e21880bec216da0842159605620be1d5a200e14311fc2d2021fa2058e1f99dacc1f63f61d1f5767e91f2a5ce6
  | 8, 3 => 0x421ecd104139f7c941386f9640faea6340e8979740c0c0cd404fe14a3f9b30eb3f94ee6c3f55da193ee99fe73ed3cc6b3e61de773e56d9203e1c3f933d4862873d2ab4403d29a0143d01178a3ca39ce23c9edfcd3c27a4d13bf42f7d3bca16a33ba598ff3b34290d3a88cc2539c9aec339b64d9a39a32ec138ec5f08376360b637208b5a37066c1e36c53e7a365ccfd535c4ba3835b58f1835a1425c355c80cd353cd60d35320bf235313ff5352985b93505e9ed349df81a348c0a173482aefe34611ec533dea55a33b9cba533a8e98a3314b6c83286ce09327e9285327c2b58326a44ee319b41cd3108159b3066255a302701502ffe45f92ff1d2c82febf32d
  | 8, 4 => 0x58ab811657ffd24357c40ee157839c47577f475757560d5c56d2744d55976f1855233af255107ed35456c5465443400b54172ad1539628865379517951eacb7e51b5f15751b377205152e4e850527e83504ffde55028deeb4fbe32664fa812464f3e974c4e9085e84e4560124e4506f14de59b4d4d9cd0684d3851724d2a4f2e4cfb074e4ce2b44a4cd8a6894c8a33264c2506f34bb042d84afcce604a95c0c14a4a7f4249b9f70349b9e37d498027224969bb9d4941f870490a6d514907f1414902a141481e20534792e8774790b0ae4762249047576a55468292af457fd311457485ad4572d92b44fa985c43bd2ae54318167043097c9c42f634bc42cecd1c
  | 8, 5 => 0x6f6a147f6f227d5b6ec5caa06eab425f6e681fcb6e1118806dfd37cf6de62d2e6dd406496dc687456d33d8ff6d20111d6cd132ab6ca96f7e6ca268796c5afc416c5084266c03a0ee6b84a6d26b255c696ac99b9e6a8eb54769aba45568c79d496845a2a7681ad3f567830a5d6768c37a6724a1f364c5171d6437922e63b75858637ad134633367cd6321b1ef62c4026f6283f6256258a29d623a4e86622e553f6226cdfb62147b2f611161786101ebd96078946360688e986047e8d55fffcb9c5f644ce45f0d100d5eec01be5e4f32ac5dc734a95cec5a2f5c53cebf5c19630b5bfedaca5afd0eca5ae249575adf8c905a8802685a2b2780594558c158e1d101
  | 8, 6 => 0x86f4eb1586da62d48698e8ef8689e6c7862b797d853cc3d984b9ecbe8454172684398ee583cf8dab8357cafe82ff96b282caa15982b1b09b81b6a9ba8174baf8811487608053d13d7fbb45cd7f80da197f6651d87f3c08de7f29b6127f1be5ba7ef9dc397e5ee9cc7e5b4e7d7d50f4e07d06840a7cd7d8717bc640087b83c85e7a39eb5b790e7e9c78d6fe4977d7a04277beb42675fcaa5a75d13ab075ad6321758a013b7581ed52752834ef7523d6ba74a14e18748ad9a0743e3a91740d5ef573f3703d72ee071972d37ed8725935077193c308717e621b716854157104477670fb9a4170ab636970401d977015f1697009b4776fccd2ba6f7908b06f70ea89
  | 8, 7 => 0xa2912d20a18c543da1400493a0e3e5d8a0b86beea047a5209f46495b9f328d019d1e87809cf223a09b86eb739b815bca9a7bc1d79a3a20af9984da059943a7d598e61784988fabfd988b4dc8987199ef97281de796f8c79b96d88f1b96a2d3e69688d6a896557e279610acec9603494495fe5a2095ec35f89563e2c7951f65da9515c17a9438dc289412da77937b2704933c9f6991e8707391d61da791cf96d990b7ea37909763e5906ba97d90032bf78fc2734f8e9e40098e939cfe8e68b1ac8da974398d4a80c08cfe5fe28cfab2838cb08a6a8c86256c8c2f14578c26d9f18adcf53f892abab687bcda20879f093c87800777876e896d8751a7ad873cd746
  | 8, 8 => 0xcaffb3d8cab833ffca453dd2c9541faac8cfb81ac8c43f4ec8bc703ac8659bdec81f5fcfc6f85325c6c24088c10f630bc09a695bc085fe8ec04bec02bfdaa76fbf9c85b1bcbe776cbc722ce2bac04cd7ba075e83b9e29a52b9c574c8b97823fab96f2508b965d12eb8be2021b854017fb850d8cdb761ad76b6ce5119b66db37ab660b6d9b5413eadb4e6b7e4b4c0d987b467fd36b333c71bb1fb140cb0f0837db0c47b86b08143b9aff8a490afed9c7aacb3db5dab680e36ab24512eaae77e85aa60c5d2aa1790e8aa053e1ca9c5c54da98c5067a969545aa8a43ae7a776bcf9a7646a2da6f4b082a5cc6f8da58692a2a568410ca35ac97aa33bd3e2a2a37fec
  | 8, 9 => 0xf443799ff2607fc0f2218a91f216bfa4f07ed646f0094812effe8f98ef3352dbedf40762ecc295bdec3de070eb24defce9e5a119e8efbc81e8e7ed6de8e0d284e8c64893e8a1e44de84add02e815a3f7e7103299e6feba0fe6da75dbe5cdacc0e53523fee4e2e68de40d8e08e401e069e3e41371e2bf36c2e2acd8b8e242129ee1a57047e192ad32e0e901abe0b50032e08d7d65e0374432dfe6a6aadef1b9a5de96fa49de71bc94dd78e751dd6ed591dc4ed896dbf685dcd97e0681d8e99d54d78d2aa9d74db8efd6dca233d5693c62d4a14d57d42e860fd2007968d1eb4271d13f65c0d0dc0291d0b2cad6cef908b2cd2d3c5bccb3c618cc97188acbea92b4
  | 8, 10 => 0xff76885bff1848a3ff170f9fff147071feedfb45fe9d39c7fda3f07dfd041ce0fc8fc235fc16de11fbb6a7dffb4e4be2fae23216f9d490bcf9d39a73f8d0b370f75f26b1f733bccdf6b9f59d
  | 9, 0 => 0x9c2cb90292fde6cb72e5b17863851e6660e44a775dbedf085c110d6a4f7e3a6a4bcd38ed4b55fdf13a5767fa38a9965c27556afe
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6000010143080c000000001080000004350c2030022aa8180602c0164d4029004b2601a80520080150520c03010000009190401d931016315004000d2a0601808000032002200000000000c201d9400164050078a64890602008000000000004000000000000000640c0018c040062aa060180f64c8058c9401ec2120b210803d92101621500400c22a06018080181420c0301ec9000b10280200404c0048c04000000000002f608505884401ec20a0b2088020000000000008000000064080000002050c203
  | 1 => 0x12a60024602000000043040c0086a2820980800150280e30100000a218040200300c9028c04000a8280318080149500c5301000000000000200068c0018c04000c81c091808009530006301000000a00c402dd2148430100400c8180091808010130006301000000000000c000008541080c000021807101800c9540c0301eca080b20a803d9120161250040080aa0601808000043002203000000b218406000000002840132601a80320080158420c0301eca180b21a803d910016105007b28402c84a0080188540c0301
  | 2 => 0x328a01c602002040e048c04006c92801180800060381230100000001002000016081200c04006c908601808010d324c03010031a8281c602000000000840c000aa0a071808000000084100001024000c6020010406048c04006000c05180800192500e3010023062980602002100e048c04006002c64980801150080a301002000b20260200460c5310c040000000620818000000000007002020501c602006250c420c0400c01aa0318080114454c9301001b24a9806020036002028c04008c88220180800c9420c0301
  | 3 => 0x322a01c60200460c9320c04008c29220980800850080e30100028050246020026514018c0400000040310080000038122010018a8218060200314c4048c0400c210201180800594200a301000048400c6020031416300c0400820040918080184404c0301000040500c60200614c9120c04008290282180800021540a301003006280c6020025095018c04004298009180800c53000a3010019224990602003140a038c04008c1026018080000510122010030a86a18602006550c410c040084a1003180801193000a301
  | 4 => 0x1b22a0046020005484038c04004290807180800190590d3010022a0301460200650c5048c0400c222a05180800c130006301001080b10a60200600c9048c04000ca280318080118254c03010010a2090860200001140288040084a106018080000000c010000000a41804020040500028c04008c1920118080119058c5301002120b2106020043402018c04004c882091808010d4300a301001806280c6020040500018c040000000070818010901812301000000301c4020021484008c04008c90207180800c930006301
  | 5 => 0x202649806020046081104c0400002a06010080059300123010020a82180602001640a018c0400c021a09180801095010d301000000b18040200460d5204c04000a80c0718080105500c93010032840824602003000e048c04008c10240180800d9420c0301000004a0244020046055300c04000c82c62980801093000e30100000a400c402000008130080c00c420a601808005920006301001326a0246020045115104c04006ca10091808010145041301000000502440200600d5210c040000280091008011850448301
  | 6 => 0x3282082460200600c5028c04002aa0880180800000180a20100208a021a602006014d424c04000000003081801183140e3010022a8a00c60200410c0038c04008c19203180800c5324c03010002a0a0246020006914204c04006c90a60180801191000a3010020a820046020065504400c0400208140918080194324123010031a84a106020006914104c04002a80409180801182040e30100004070246020012406038c040000014031008005503812301002100b1806020046081008c04008a18a20980800000280e201
  | 7 => 0x2324201c6020046141324c0400c421a60180800550080a301000000010a2060026015018c04006098005180800d9154c030100230a29026020032509420c040042a28421808018d450c93010032a862106020046145324c04000118a031808011820406301003006480c60200000c0048804002c9280918080118210c030100232629806020021140324c04006c882601808009945002301002100101460200000d4048804008c282841808000000081103002020100c602000280e048c0400629086018080000058c9201
  | 8 => 0x1806a00c602004340a018c04006498009180800593500a30100000002082060000002028804008c18a2098080059050123010030a86014602000015002880400c210205180801080180a3010031280a006020010485100c0400c090801180800d945041301001320a0146020062115300c04000a2100918080114500c930100328628046020042508008c040082804091808011810440301003286480460200600d5410c040000028091008000005901201002304281c602000000030040c002c90005180800c5420c0301
  | 9 => 0x10a4202460200460d5104c04000000409100800c932006301002100702460200424d5420c04002002c209808004110012301001800b18a60200460d5124c04006280405180801182040a301002320a0146020060484018c0400c0192051808008100812301000040302460200000c002880400c0a10801808018015412301000002a02440200464c5008c04006aa1882180800993001230100108010246020020480048c0400000a80510080119324c030100302820246020062504038c04008c192051808011810402301
  | 10 => 0x10a0100c6020005508038c04000000c091008009525012301001802080c60200210c0038c04008c92a601808008505884301003108a80c602003140a018c04004c98003180800991500e3010003460024602002540e048c04008c98a03180800003500a201003126298860200460c9300c04004c8a8091808010543504301002020500c6020032449300c040000000620800010d03812301001320301c6020026500018c0400c0a1201180801191500e301000348a18a6020041504028c0400c0992601808011412441301
  | 11 => 0x2326002460200600d5214c04000002c8690080181415043010020282a086020060485300c04008202c82980800c001812301003088681c6020030109018c04008081c09180800020281230100000a20144020036002048c04008c9a8051808010935002301002306481c6020032455300c04000aa120718080118314023010021a8610a602006510d008c0400c021a03180800d535012301000004a00c402000010130080400c0a12031808001a450c9301001800301c60200460c9104c04004002c40980800845010d301
  | 12 => 0x1b00a80c6020046441018c04008c928031808009905006301003106a80c60200104c0028c04008c90a0718080049120c0301001aa8a0826020065508300c04004c980051808011930406301002306a9086020002806048c04000002c84900801043000630100230428046020063505028c04002c9a80918080000324c020100232420046020042140324c0400821a80118080180354123010018a600246020005504038c04004282c6018080119150023010018a0702460200624c5300c04000100c07180800592500e301
  | 13 => 0x10aa090860200304c0048c040060a12601808010d00812301002180500c6020030104028c04008c08260180801181040e301001326a00c6020031016314c0400428140318080180314123010020242a00602000080a038c040084a828418080019058c9301002320b192602003000a048c040084980051808011905841301002326000c6020036504300c0400c021a0518080119324c8301000b26a00c6020026504008c040084a1007180800c00280e301003004a8246020045140314c04006ca0807180800c43140a301
  | 14 => 0x18a010246020036002018c04008c82c4098080181314c0301001086000c60200460c5028c0400c420a07180800d543108301001086a00460200614c9300c0400c221a011808010100812301003006aa106020043406048c04006482c60180800c03500a301001900b1926020021505410c0400002a003100801844040e3010018282180602002140e048c0400a2a8086980800000588420100290a018a602000180a038c0400c0a0860180800c045406301000b24002460200354d4018c04004c8aa60180800c5154c0301
  | 15 => 0x30a8418060200460d5214c0400c0a088018080085404843010010aa0192602004350c018c04002c980031808010002806301001920501c6020046084038c04000000042881000594500e3010018a030246020041540314c04006c9080718080098104c0301001b2820046020040406048c0400c4a0a821808011921402301002100b2126020036485038c0400caa10801808010c0590d301001a88202460200610c9300c04002c9280318080118314063010010a869086020005485038c04002c92801180800000000e100
  | 16 => 0x822001460200464d4048c04008c902091808018440402301000b2600146020021402048c040062a126218080041300123010022a6000c6020000114018804006281409180800d910406301000006000c4020000806028c040060908601808010d450c5301000a82a81460200464c5048c04004c988031808009910440301001b224180602006110d028c04008a192209808010920508301003006a8146020036504018c040060014031808004931484301003024202460200460d5120c04008c282421808018542406301
  | 17 => 0x1322081c6020036484008c04008480c071808000005841201002320a02460200434c0018c04000022a60100800855010d3010010a421806020041002038c04008c28242980800d9214023010020a0b2086020036441028c04004298007180801193041230100208600246020030055028c0400c498805180800410180e301001a80302460200610c9320c04004280c091808000000012103002028a18a6020065484300c04008480407180801884140230100228a488260200068c0028c04006ca08051808010930012301
  | 18 => 0x302849806020032509300c04002080403180800840080e301003028201c6020046406038c0400421800918080041324c03010020a64a08602004100a038c04008c18a4298080181210c03010020a8201c6020060115314c04008481407180800c5450c930100212208806020042140314c04004c0aa60180801192148430100232620146020036484018c0400208140718080115500c530100308808146020041006038c04002a98009180801853240630100288a021a6020046084008c04006018a05180800c9120c0301
  | 19 => 0xa60244020042406028c04004aa1080180800c5424c0301000140301c602001040a018c04006a9a80518080118214c0301001b2208246020046484300c0400429aa42180801090080a301003028a19260200104c5300c0400c498809180800981040e301003122080c6020010402028c04008482c6018080141450c5301001928a980602000000040040c008c90a09180801843240e3010010a6000c60200214d4008c04006c90a42180800480180e30100302428046020000016420804000121203180800d80540a301
  | 20 => 0x8a01c40200000c40288040000228209008000010012201000004a8244020000109100804000002a0310080000414022010000024004402000010801880400c0908071808008402806301000000b10a40200620c5018c04008c90a60180801190180a30100302429086020021016300c0400c0a10031808010d0180e301001b2420246020036485048c0400c2192011808008400806301003028200c602004240e048c0400869800918080149450c530100182429806020060504008c04000ca28051808000245406301
  | 21 => 0x629084020000105410804000022862900800001500220100000868144020000144404804000020a03100800002148420100000a21024020000084008804000020807100800003200620100000248904020000101420804000018a649008000020480201000008a99040200001481048040000202429008000005848201000006001c40200001094208040000218091008000050504201000008a80c40200000811048040000092051008000043402201000002080c40200000550488040000228409008000005881201
  | 22 => 0x62980402000010120080400001a8429008000035406201000008a192402000011400880400001aa051008000042002201000004200c40200000c5028804000028884900800004350c2010000062988402000005520080400002100710080000500c5201000008a10a402000010902880400001aa42100800000000a10100000620244020000115314804000022a649008000010440201000008080c40200000c542080400001aa209008000031485201000008200440200000810088040000082091008000042412201
  | 23 => 0x208144020000015038804000000009080800003250820100000848924020000095410804000022a05100800004200a201000000a82440200000003004040000208031008000020406201000008698a4020000105300804000012801100800002550020100000421804020000144324804000008201100800005110d20100000609804020000148434804000008207100800001000a201000008610a40200001010088040000202801008000045084201000008681c40200000413008040000182051008000043406201
  | 24 => 0x8098a40200000c5038804000020a071008000042481201000004002440200001153048040000102091008000035485201000000b18a4020000109038804000012a601008000051481201000006200c40200001010388040000192071008000042012201000006a00440200001454348040000102071008000021412201000008a988402000014543080400000000508180000125082010000082814402000008503880400000a807100800003200a201000006a00c4020000104048804000019209100800001540a201
  | 25 => 0x20a0840200000854008040000282869008000043108201000000000c202000010102880400001aa091008000052101201000006280c4020000115204804000002c829008000015508201000004201c402000010c410804000010282100800004548020100000820144020000105324804000010205100800003244820100000648924020000145424804000020009100800001248020100000a0a0a4020000140434804000018a01100800005044820100000a0192402000011521480400001aa409008000043508201
  | 26 => 0x8600c4020000114124804000012a201008000041100201000008682440200001090088040000192011008000031441201000006aa084020000105204804000010a011008000045441201000008088240200000c80488040000212601008000052501201000004a01c40200000150288040000108091008000025406201000008480c40200000c504880400000aa6410080000324c820100000a498a4020000101324804000021a209008000043501201000002481c4020000141324804000022a201008000010006201
  | 27 => 0x240244020000141314804000020a84900800000584920100000808804020000101048804000028a6490080000154c0201000002480440200000c9028804000022a2490080000454842010000040980402000010510480400000824210080000454482010000060a08402000010d21480400002824290080000420c020100000429804020000104300804000028284100800005250c20100000608244020000109304804000009264100800004210020100000a6a124020000081120804000010a03100800000080e201
  | 28 => 0x648824020000149434804000020a0910080000520c520100000809084020000048300804000021a821008000045048201000004288040200000c520480400001aa84100800002000a201000008698040200000c54108040000280429008000020508201000006090840200000d51208040000282421008000040504201000004a988402000014841480400002126210080000200062010000084a0240200001000188040000212649008000012441201000006080c40200000854108040000192031008000005904201
  | 29 => 0x18220200000003104040000000808808000000040101000000021220200000004304040000000400808000000104101000000020a2020000000120404000000062880800000010d1010000000210202000000021440400000000108080000000c91010000000102202000000003840400000002088080000000c8101000000020020200000554008040000212829008000043509201000006090a4020000109314804000020a8090080000524412010000086a0a402000010d2108040000028051008000053501201
  | 30 => 0x248808000000084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x581200811028150500404c120480e0440503c1003c0e0340c02c0a0240801c060140400c0200400
  | 5, 1 => 0x88110a02705026094240741308c22084190801f078140741c06c0505404068190600504c1205c02
  | 5, 2 => 0x5030040160440e0082f0082e07c110040c0b42604c260a02c0ac150a80c01c0e0a4020380a00819
  | 5, 3 => 0x8270440a0141001421054270042708c0f05c1008c0a0c8230c422
  | 6, 0 => 0x1244811c4603c451104310841098400dc260403f0f83d0f03b0143a074390e01f040370d8350d033
  | 6, 1 => 0x145c0145b168591604b0401f0745415c56120131545414c05148511404f1384d1304612c370144a
  | 6, 2 => 0x1c8711c0481bc5c1b8021b46c0983e0dc6b1a8691a067198651900518c621846017c5e14c0f17410
  | 6, 3 => 0x886214372101020c8220480098051fc2f1f81d1f4051f0481ec7a1e47816c771a0761d4741cc10
  | 6, 4 => 0x2600525c1d258952504024c922449023c8e2340f230261508b04c8a0145b22479150770407622087
  | 6, 5 => 0x2acaa214a92a00529ca6294a428c3e288a1100a027c9e2745b2700f0bc371002626c5b1509a26483
  | 6, 6 => 0x114bd2f0862ecba008b91e00503cb82dc8507cb62d4b403cb32c89d270b103cb02bcae2b4ac0409a
  | 6, 7 => 0x3303712c4d0bccb008483284932448320c7120c60141d3140f310c3270c2304c02fc5b2f8ad2dcb5
  | 6, 8 => 0x3701f36c050bc052f4da36456360d71e4d6354100742607cd40bc2f34cd2014d1320d033c5b338cd
  | 6, 9 => 0x384eb3a84616ce91640f3a03939c490dce6394e403c4338c6e3881020ce13800f1502637cde2b8dd
  | 6, 10 => 0x31c2f0f895124f53d01d124f33c88f3c4f0014530dc68250ef3b8ed12c050e8103b0bd03c480bc37
  | 6, 11 => 0x40048014ff04c953f86a124680740f3f4fc264fb07cfa16cf9040f80bc2f3dc5c07c0f3d85b040ed
  | 6, 12 => 0x2691043d020dc480741d0750e2f50d0bc1d0bd0c42d0a4250841c054190503d0440c483ed02404f8
  | 6, 13 => 0x4709c0ecd8014bd0f82f46d1a0f85403c024651831517120370751645514251130dd124443c42c37
  | 6, 14 => 0x2143748cba008542d4bd488020dd1d470563601317121098370152047c85478483b8b703c262751d
  | 6, 15 => 0x4b92d4b04f0bcc83ed2b2c81f4a8a70081f4a4131852803c3749c0f3000216c1f115261903749524
  | 6, 16 => 0x4e8050092f07c78345390093804d374d802385354d133009320081003cb94c4014c0050080f0152f
  | 6, 17 => 0x51c020741d04c85014b53702f150ae04c795194551143385425042f014d15013f4f93d4f13b16cc5
  | 6, 18 => 0x5494e264020dcc800551540952094f2bcae16c055394d530ef3601f3b54b07d4a3e1491205615148
  | 6, 19 => 0x5755c3249756c0f42d1a5690254c05174b3151590dd584f55725c37559553b80f1515454c0f20848
  | 6, 20 => 0x99635a80103cc216d692dc545a01d03d673602f041660156559163015620f8c25856016c0557d5e
  | 6, 21 => 0x16d731e5725c541150f3015700d4bd0091d4716f5b8d80755d5a4b717c2f5b56c2ed6b13ce4040bd
  | 6, 22 => 0x121816002f5fced4b41f5f95d5f4bd0157c5ed73275695e9795e00f4f1025dc565d9750bc5f5d05b
  | 6, 23 => 0x63402630d162d3e00805629896205b61c1f4c450008056192f12185014b00152e6101d60d820dc85
  | 6, 24 => 0x144f008130159816cbd0159765995014376341d4b19416d4364d92644106405d63d5716c051258e
  | 6, 25 => 0x68da2684c5538563fd39590ee6819f6782f04002674372519c0dc3703d9b6685b0140f075990dd92
  | 6, 26 => 0x5615c574b16ada525c02075aa008266a5a854da7698650bcbd5b03e6941f2144869005208055b02f
  | 6, 27 => 0x6c805498bd215b16c1af58cc2014850080f03dac5a1ae03c106b45b1e19313c05151ac2cda5504fb
  | 6, 28 => 0x165ba6d82f0151d3b5b928d340085b6e1b75cdb604c2f2ec5f0dcc8121b00bdb54f4056d0136cd69
  | 6, 29 => 0x7000551d726fdbe0999f0dc2f008356f4c50402f03c5b535bc2f4023646a35c013b5876ec9f07d66
  | 6, 30 => 0x725c800835649c71582f0405455d8d719c50d437710050142f140050984870cf05e03770988099c1
  | 6, 31 => 0x75d33ec37749d10dcb7575d003caa1fdcf015ce009cd1213f5b037730262ddcb0bc4f728d13200f
  | 6, 32 => 0x7601d761d7041d62089e7542f1b80207c37695d43494e075671505b3dd4e0ed5c03c8d5b002215af
  | 6, 33 => 0x471e30ddb67880278401561e01589777c2f778137742f77096009db768260413e2d449075d9159ac
  | 6, 34 => 0xbdeb16dea098266e4100bc560dd5709802009e47a4fb6d95d015e879d34214857997916ca7795e4
  | 6, 35 => 0x99f50bdf4770057cdf2365f17c0377bcb762c0f0dc8567d5700805014371515712049121ee7b5ec
  | 6, 36 => 0x4d0c0bd3d0154e0dc497ec487e9f9429be07584428375f80f1e0350d81d07df83ec05365f7429f6
  | 6, 37 => 0x81450811e13dc3c15010151d1014136a85680c2680a012f6007fc5b7f9b71745f075fd7f01316c10
  | 6, 38 => 0x2502f824782d826120261840203d2104dda0d6082f45d07c3a0d80f81c1d006063b5da108dd28c26
  | 6, 39 => 0x2601d85a158500507c8c84c56848b10fa118400f0160f83a0d408728320b829de008960086b574b5
  | 6, 40 => 0x21c0f2ec372e41d04095244374142f874b2870050082f1d8852f61b40a1a8643e0dd0530a1830217
  | 6, 41 => 0x15a238880f16c1d0bcbd2e56711a2184d498804d075dc1200f2c0492c0ae0421f878021f80527c05
  | 6, 42 => 0x8be050dc508ba2d2f4058b02634cdf37a2b8aa290986e3c0fb8a01f31e2747c023482f8990c89624
  | 6, 43 => 0x74bd8ee3a0de130081d122398e23718a3600426576350045d0be340e6338c8728c4058c01f3446b
  | 6, 44 => 0x7437040980bd020dc055fc2603c052313d04243602429043e03e402163f8f8858f63c0414e14c26
  | 6, 45 => 0x92476920a291e1304c374d09a0dc5b2e485014d910246914b2910ef4091f3903e120658042f04050
  | 6, 46 => 0x4cbd4146e93a4d3224c16c3735c104f4133ec2f5113957405120780bc0f92c370dc4d0c0104fe4a
  | 6, 47 => 0x145d15a5494c02008262f405784022f61622ce131c85014ae41c059480101651940052d8542ca4f
  | 6, 48 => 0x96810964bd0d45c099a203d6a03cb76e40f158260be5895c5603cbd958954b8269542f014370155d
  | 6, 49 => 0xdd4d97c2f0f8054b0373b92903c02605eb074e617e5e0425d5a9e9971784f01d0f88596c1d5c91f
  | 6, 50 => 0x2148c2526454c0f0bc2603c0f0142f8de6350c059880509a6198054240bd4fd2d4e5e67f87e008f5
  | 6, 51 => 0x9b1419ac1316c4819437015aa9aa6907c5b03c5b688029a2674e0fb042662dc017801d3b9e20de65
  | 6, 52 => 0x5e13c120484142f9ca711642f5c8c26d0261e035042650bc029c16a774374f4260be139be6e9b41d
  | 6, 53 => 0x67c1211d9ed5d3d405009021427a014850be7939a78605be008379de7604c859d40f120109d273
  | 6, 54 => 0xa0de89680100802a0a81a00100992f014029fc1d040d93ba7e55da2120058dc8513cf07fa7d0dc3e
  | 6, 55 => 0x15a87004056c04816cbda19530141d7a2850740f9aa840141f6b05604037042406967d6d0ee0dcbd
  | 6, 56 => 0xa2c5f1244813c050049d0f8f52f402599d100a7b0428a1428900a79014266f9e801405a202601410
  | 6, 57 => 0x1641da428f04c106486e12cd907e130e8130d8023de01a398804e377e8050083701a8d09805a3083
  | 6, 58 => 0x42826014c70402603c01a5002008ee1700207de92f69307c2f9d9e82142603e920086f016912f402
  | 6, 59 => 0x41fe2f4010159317e95
  | 7, 0 => 0xa92a307ea2a86a06300507e9f07e9ea769c03d5d03e9b0140f07e9aa64dc07e981e43703e97a5848
  | 7, 1 => 0x7eb02deaf0beaea86ad00aac07d7d0bc0f46aab122aaaa405aa03738005042a707448302a6a9479
  | 7, 2 => 0x4c0f07eba0be390bc10014480deb9ae2b70980f15ab6ad6b43640f00a9d07eb309ab204eb109aa3
  | 7, 3 => 0xb082f07eb01e2c11e5664692eb0005afc02af82603c1f1211aaf43703c480bc48a86a7042bc632bb
  | 7, 4 => 0x120a3ac2cc1e5661e2bfb2ebe016cab258cb22c7016c6b141f15aa709ac4b0c0503ebb03c370080f
  | 7, 5 => 0xbc131e01fb5448076d415ad34babb042be0bed20bed1b40fbb3ece370101501f3001f03ecdaa81f
  | 7, 6 => 0x5984807ed41e6de214c003edd016dc01405b6eda076d9b600207c1fae43704ed74684803ce4122d6
  | 7, 7 => 0xa96c0b90100400f28edc03c2f01448b58020bee312026632d9b7edc0141fb8ae1b80d90417db7c48
  | 7, 8 => 0x1448ba80f03c2fb502f00ae9ba0af122e7b9ad4b5c79b62a41e4af1500f4685600adf4f6e53bac6
  | 7, 9 => 0xbc6f0bbcdc03c8503edfbbaa2042edbb2e53ec1d0742f3141da641f09826bac10b941d0740507c05
  | 7, 10 => 0x140f0ded40bc0f042fabe6f80def73baf6016f503ec907c0f496df07c022dc48152f4bcc1f076f2
  | 7, 11 => 0xc02dfba81307c2f07c0fbfc050141f4940fa7efebf4b7bf01f1205b0140f392debb81fbec2f158b7
  | 7, 12 => 0xb530100b08c1c05c1b0503f0401437c0c05bfc372169603c4807ea8a76fec081f31410c06e51201f
  | 7, 13 => 0xc3566122bd00848c281f0becfc30020bf0b4130a0082f3bb00ae00f00ac2c241f014101504800805
  | 7, 14 => 0x20c480bc13c440546aa9043101230fc301003ef0016db2142f398540dec704f0e0140fbf81fb818c
  | 7, 15 => 0x80503c05b9b16c54d9ac2d0bc21303f1404002c4ce403cc0016b0a8ebdad805c34051e002c4312
  | 7, 16 => 0xc6c37b00050170903c1f03c0fc687804f143ec48c6410a7f18b6c1f1201004c78c5c48aff07008c5
  | 7, 17 => 0xc8abfc871dc550503f1803c54afb19c80050171f03edf03f1ea72beb4c4807cafc771c04078bde16
  | 7, 18 => 0x120e0ca81003c0fca40fca2a7c9c05b7c1fa885bc9810b4c371e6b3c96a1042f7ac324b687959b23
  | 7, 19 => 0x4013af8483142fa632b1200f03c1f07ee5077260080fbd0370cc0f0bf050741304c7803c2f016f1
  | 7, 20 => 0x120c520c0f03c05016dc07ee503ed91201003d040980f0bedbcbec90980f04e9db52d9cbb2dafb2c
  | 7, 21 => 0x3bb08bdc0f122c74080f1501f1230c1233112026cc2db016d9016d703c0fc981d008e60bc0f0141d
  | 7, 22 => 0x7c0507c2f07f34ba82f3b87807f33bf80fa4cc5042fe03c0503c48cc2f803c4807732bf40f3981f
  | 7, 23 => 0xcd802317380745607d8c4944820c1003f372def90141f07ee709849bb925bdaa804336cce9916f35
  | 7, 24 => 0xdf0f03c260bef10bc2fcf33d07c78bf88303f1103f3cbfae24952e04cd900837b2336cef35ceb39
  | 7, 25 => 0xdc0507616ac0101592eb041007f3f4b81fa787803f3e09b39c3e390bc0f09affb543703ebd03f38
  | 7, 26 => 0x7c1da8eaabdb44b6f43016b0aa81f1e010122b5aa93d217422158c07c0fbc613d074007c1016f01
  | 7, 27 => 0x1230803f0db6005c401fa9c2620f4657437b243301437c3078b9745af93d8e405b402603c2fb441f
  | 7, 28 => 0x3c26c8c0f46b49d218c0bc1fbccc0016a7cb41f04033d1c0f12026042f003c0f4f41f0141d01448
  | 7, 29 => 0xbc130402fc613daf805016be03c0f0dea40dec82bc0fd281fb7f22b97231e2d3c52c0abc0f4f40f
  | 7, 30 => 0x20f4daf83704c2fc8e9dbe6a2ca6fece40fa895d07f4cbb6d31e04812311bdeeb07f4b0147903d05
  | 7, 31 => 0xbc0f07f4f04ee50df0003d5d122ba2174e0400f07e9921437bf8371580f03d5dc9885af7150985b
  | 7, 32 => 0x16c020dc8507c02b6c1315a963702fa6505c6d8c00ad604315d4448bfb0503f02c64c5c2750a740f
  | 7, 33 => 0xae0dc0bc020df5307f5203cc0122e3b88e6d44050081f0bc924080fc184803c0f07f3857525cec02
  | 7, 34 => 0x63005b6eb303c2f4bae80dee0aaed4576dad5ceeceeca04356b4c0203c2f04048c1c0f07f55cc354
  | 7, 35 => 0x12358d56d015b3403c10a8c1dba01340af9016ab03c780080fb081fc981faf74803ecbc282fc8410
  | 7, 36 => 0x46b3c2148303c2f1200f0140207c1fb0b26b98791252503cd903f5912167c2b3600ac8a741fcd53d
  | 7, 37 => 0x3b81fae3484092bbc4104f6fdc9adad73511e0020092ec3c02d6c26d682fb2010ce402040fbce2b8
  | 7, 38 => 0xcf89203c49a635f0401fa8410d001faa805b6b25a875e85810bdc0f00b234f58cd6c48d77260dd3d
  | 7, 39 => 0x7eba1580f07f64a86be4f6ebd8f4ad8826098eeaf35bd840fb36a2b0037d469d03c1d1e2b5a8760
  | 7, 40 => 0x3efe8e402123696305b00b6803c0fd9c10a840f1581f03f3bd7c10d981fa9f1e20c78d9033d9402
  | 7, 41 => 0xd76f83158cc26fdcc826af80f2def7bd2afb1d3d1500f0df5fadc2f1e70c03c100dea803c0f03f6a
  | 7, 42 => 0xc081d15b5ddb45bdb36a03f5d03c1f03c4815a62574c0afb6bab80f150050774b28c050140201639
  | 7, 43 => 0x15883dbf6e1e00fc0ab9db31803eb6c040f03c0f0be62db36ba742f03f3703eae07c5b07c025774c
  | 7, 44 => 0xd642fd3d5003eab5745407c0fdc81fdc40fdc3390bc10bfc37a64260bc0f1e03703efe4f6c10401f
  | 7, 45 => 0x16c2fdcc1fc982faa80f15805c7437ccf26dd2d007f520743700a3903c0f0beb8aad3d57773cec10
  | 7, 46 => 0x7e9fd52b3aac0f216d815b230deb804378dde162dc104f733bb2c3a86d0baa9f0092b03f760df75
  | 7, 47 => 0xb200fdf82607c0f216bddf502d201ddf04828eccd2726042f91e77bc281d4f4050177ade6e803c26
  | 7, 48 => 0xd8c5400b5bdacfb0bc1f152fe07c10ae0104f6bd0df180141f0dc0fb5c2603c10b8c1f5777f07c0f
  | 7, 49 => 0x7c05c8c10d66d415b2d646a2574c50df81a8776ce6e5af6d007c850dea112048b6a9d0bc0fbdf80
  | 7, 50 => 0xcc4265740503ca3bd4d9d934c098260980fb5037e1383014260982f0142fb6c2fb4c1fd353de081f
  | 7, 51 => 0x3c1fb501f03c0fc1c0f5740203c02214028e61603c85b5b15b233ba86961582fd4c0fd840207cd9
  | 7, 52 => 0x3b810c484907ed30be13042fe03c5403c1d8e75503c1faa037632e403ee2126f400aab3671230005
  | 7, 53 => 0x7f86db0c507e13d9e620082fb940207f6bb32abc98fb120105741f03f850dc37aac02042c5a900f
  | 7, 54 => 0x7f5cd440200b89c00780741d0080f07f86ce788c46b8a777a5775b008d900b26e040f03f8704002
  | 7, 55 => 0x3d020178b07c2f0befd01410d5c1f03d3d00849afb26d200259c10b7f743bab8d200f8f38a07ec1
  | 7, 56 => 0x3e3985810b82a1dd93d216c300aefa7c0fbf84803eb8d841d03c2fa881f03f60c773307c10b4056
  | 7, 57 => 0x14024f454af40fae00fc670faa80fa86130bc0fb6c0f04cfbe2c2fbf80f1240fe36fa03ebde330f
  | 7, 58 => 0x28c780140f0174f03c37bbb2301448e381f40854632d40dea507eefd7c2f0172f24b6a09b05c9479
  | 7, 59 => 0xdc2f8e58c576e503f78e477a03cd9c2613d3abee400fc480f07f8fb7802d34c584c02b6c02af41d
  | 7, 60 => 0x42f51e6c503c0fd334cc5437cdc0f04c1003eda2141fb940f20c0faaf3515ad307f4dae383b5354
  | 7, 61 => 0x2142f0df2ae501da877403eda8e40f07f93098102140f07e134f55d03eda1e0020174a076fc57792
  | 7, 62 => 0x3f88e54eed2395c000503c05a6f3b12085aa079b503701698adabc00b93cdc100df125747803cb7
  | 7, 63 => 0x4083703c370436003c0fc26a17202fc9810b7c0f0bc0fe4e9b3801f03cd91201fd441f016ab03ec5
  | 7, 64 => 0x7c0f008560dc5bbf8780df6ba92eac02a000ab803c0faf402bf02640abc0140207ec1c8ec807c0f
  | 7, 65 => 0xaab6a0093db941f03d0407cfb16f8b84c2f03eb4acc050152e016beaf95d0141d2dc02c3f8a5f6bc
  | 7, 66 => 0x3c0f098780430fb952e014eeba52bb2c1fc181fdb6d0d82feaf40f03f56aaab9b5c2fc601f00af6
  | 7, 67 => 0xcec1fc8ee6cbc1f46b1803ee1bf483e5abd84c0f16e3c0bcc03000f0dc0f03c0203c10b88050081f
  | 7, 68 => 0xbd662beec0151a07f1203c02d8398d38a3b58c584c108e72cd3c1fbaf828581f01410e5437e5c10
  | 7, 69 => 0xb6b8a0080f3641f03f86ae2fa4b80fbc783c869f03c10016ab03f940400fd6ea8e379998ae5de010
  | 7, 70 => 0xaeb0503edb03e9f07c0207efce6f93b787807c1f4f48303c0f07c2fc0c1fb833b84f9a216df09967
  | 7, 71 => 0xbc1fc234fa7048b901f03f8307c05c3f0bc541f03f00bbe98016c7ad805372fe00ae53641fb7c1f
  | 7, 72 => 0xc5b15c681f0dc8503c37b980207c0203f07a85c8bbb0cbd80f03ea138005122131231307c370bea9
  | 7, 73 => 0x3f19de95d03c1f4f4103001fc9b8db4078b34050dc0203eb04141f07402af485b400fa8778ba6aa
  | 7, 74 => 0xac00fde048412b984ebfb5f9309885b240fb1c10aef860bf9ccf40f09ac0ae0050dc02016e603e13
  | 7, 75 => 0xe342f03c02d7c1003c1f0400f1234cc98b70bc85ce40fb8805e7456d83160dc0f03eeb00b4a07c48
  | 7, 76 => 0x42c703ce603f920740f0dc105779f03c48a6c78abdc809aab00ab8bac0f03efe0981f1239e016e6
  | 7, 77 => 0xd3f06d340507d3d49703b5402bb8260df84a641f040020dc0f0169e07c0f8e437ad71ac445603c37
  | 7, 78 => 0x2163907ec7b400fbf6fe03c0503df5b46aa24ad1b97850dc1faa96601726a6c0f4143712357bbfa0
  | 7, 79 => 0xc42ee0bc1f46aa9c500f07c0fc1fa184efb84c48040d91236703c3700ab803f0fc5c37beadb0752b
  | 7, 80 => 0x3c102140f1202f076d4e8cafe881f0155d3b856e340f098480150503ef0042eb03f1a15b0d0dd04
  | 7, 81 => 0x2144807eb831410d5f3003ef6b4c4800802c105bd940f03c05c1b0141002b2405e080f03ebcaa405
  | 7, 82 => 0xb1efe1e41f0141303c0f0df5b03c0f2141fc32a109810c842faf40203c1f2142f07c542dc0201405
  | 7, 83 => 0xbc05c9c0f497a5e6c2f0140f366cfcd6d00deede9213014488e4023b8024aefdc440f03f50af6e9
  | 7, 84 => 0xac00f03d0507f930cc260080fe1aa12480fb642f3b82f03f584bb06b36f146b44d813d00b3c0081f
  | 7, 85 => 0x740fb7c260081fda41d03f5a07c021202fb2357016bd21448c5b673ec370400f07f5f1200fac037
  | 7, 86 => 0xc6d5dc338dc4fa007c0503c1f0981003f5aa8f0903f3307c0fbafa60140f120054130103c0503cee
  | 7, 87 => 0x14020df220170f0140f03c5607e3c03efe01402d381d03f59d3c0201485dd329b4c0fdaea10dc83
  | 7, 88 => 0x74ee3ef4516eb007f7be9f5239b29d46fdd5c2f0ded30df78217a41e56684f55d2f9203c1ddac83
  | 7, 89 => 0xbec21200f03eb0d04050cc1fadf2cbcb60bac1f03f4901613b8c0fa7cee41410ad2bd0be9303ed8
  | 7, 90 => 0x7c02016fdbfceed840503e13bac2fd83a8b8f0fae31603c1db3f8215afec0ce6016cfe04ee00848
  | 7, 91 => 0x3b878ae005b3b86042dbd6eb5a840f20eef1e2b707ed3d93550080f0141003f672df5fc183703c1f
  | 7, 92 => 0x141d0401f12359d3f6c03c0fdd360008d9042f6ab8ee03c0f0423cbf72320f5db4f6703f600bf7a
  | 7, 93 => 0x3ce420c264aceec50c0bf80fde3a9d5776a7c13c481f043610981dc881fd813d07ed30401f03c0f
  | 7, 94 => 0x7ead16c05632eb20c1fccc1d21437122a70740fbe3aa21426deae3b34eed358c0998cd6abda4f29
  | 7, 95 => 0x3c8507402deab603c0507426b3f93d87921e40f0776b0085be50101208307c5603eb61201f04ea9
  | 7, 96 => 0x9856dead4b5c0f07f863b81f07f2620ee3d800f07c051e43700ad35f48307ed61e6d40740f03c0f
  | 7, 97 => 0xbdb7603c05a902f1200fd80ee1581f0dc1fb680f0dc262dceebf8101217db6c05a902f0980f0400f
  | 7, 98 => 0xc68374f40fdbaf6120eeb0c0fb9293c4802a840fb373303c0fd57a20081f1200fc8afd03c0fb957d
  | 7, 99 => 0x8b7dd322b9b0c07c1fb50ee316e503c1fde93da7c1fc9aeb00b540401fc26ef21410b515000805
  | 7, 100 => 0xca426
  | 8, 0 => 0xebbb1b300f03fb107fae07c100dfac07fadec3af0dfae03c0f07c05123adbf7aceb02f0dc1f03fab
  | 8, 1 => 0xcefae03fb40bfb1bf41fed6fdee3b7ed80feb80f0dfb103c0fed40f01405ed3b1ed3b307f3bebfb2
  | 8, 2 => 0xef01feec37eb41f03f3beb00feeb3b07fb1eb3b90dfb8ed437ceecc07fb107c0f03c37ed40feac1f
  | 8, 3 => 0xed3bb07c2feb80f042fdee3ba07c2fed3b1bd80fefbb1eb7aced00f03c1fef7b003c0203fb1eb3ae
  | 8, 4 => 0xec7ad0dc0fec01003fb8cec0f1233bee6ccef01fec7b207fb4ebc2fefc1feef3b03fb1ed3b503ef6
  | 8, 5 => 0xeac0feb7b007c02b33bc03fb1ef4100bc1f03c1fef3ad0bc0fec40f07faeeb3b3eb7aeecb3b07c0f
  | 8, 6 => 0xbf41f07fb803f3bb304803c0f0080f03c0203c0f03c480dfb1ecc2f03fb2effb4ec40fbdbb70dfb6
  | 8, 7 => 0x401003fb7f0005eb802ef2f6043adeb82feebbd07f3b0dc0febbae03c0fb301fcec370bfbeeaf3b
  | 8, 8 => 0xcefae0df3bec7b4ebbbbeb01f0401febc37ec3b803fc0b33aeee80f07c0f07c0febfbc043b1ec42f
  | 8, 9 => 0x3c37ef0021200ff033bef3abeb84803c1feb00febbb407ef6ef00f0bc1f07fae03fbd03fb703c1f
  | 8, 10 => 0x82fec7abcec1feb40f0141003c4803c3707c0f07ecceb73bbf7b3f06fdee002ed3afbf7aeec00f
  | 8, 11 => 0x7fb8bf7b8bd80feec0f07c0f03fbeebc37cefbaec40fbf41fee80f07c37017ad0dc0fef00fee7ae
  | 8, 12 => 0xf03ab03c0f03fb1cefb91200fed73b03c2f0141f03efdee3bf0bc1febbb7cefbf0def6b303703c1f
  | 8, 13 => 0xbf7b8ec33beaef6ed2fdee3aeefc3703c0fcefbdbdbb3f06fdee3b7f001feec3703fac07efdee80f
  | 8, 14 => 0x7c1fefc10bf7b7f02f6ec80fef01feebc0bdbbeec00febbb4017bd0dc0f07f3beafb9efc0f043bc
  | 8, 15 => 0xf03bebd81feb2fd07fbdef40fefc1f03c3703ef6effb5ceefdeac0fbdaf603efdedc0ff03b7ec80f
  | 8, 16 => 0xefc0f03fbd0140fbd81fefc1fb33bdeb80feafbfec7b7f02fded40fbdbb7f000feb80fbdbbd07fb7
  | 8, 17 => 0xefc0f07c0fbdbb1bd80f03c0fef41fbf7bd0bc0fbf7babf41feebbc07fb7bdbc0bd81feafbdbdafd
  | 8, 18 => 0xec802bf40f03c0f03c05ec00f043ba0dc0ff02f6ef7b103fabbf7bfbf6f6ecfba017b2bf7babdbb0
  | 8, 19 => 0xeebb2ebaf607fbd07c05bf6f6eac1f07fb1bdbbaeffb103fab07c1fef7b207fbaebafdefbb0f03ba
  | 8, 20 => 0x3b107fb2ec81f03fab03c0f07fb4ec7aeec81feafb4ecbae
  | 9, 0 => 0x370dc370dc370dc370dc370dc370dc37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 2000006 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 5 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 6 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 7 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2000006 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2000006 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2000006 zs symsG zs (hk 2000006 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2000006 ys h symsG ys (hk 2000006 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2000006 pool6G cutHitH s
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 891 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 891 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1143 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1136 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1143 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))))))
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
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (4556611465959462396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130543__k11_aux

theorem PEqualNP.Outside.V_meta_130543__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556611465959462396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556611465959462396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130543__k11_aux.upper, PEqualNP.Outside.V_meta_130543__k11_aux.lower⟩
