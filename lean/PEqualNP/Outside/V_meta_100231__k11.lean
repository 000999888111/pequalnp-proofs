import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100231__k11_aux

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

def dom_88 : Nat := 0x10101010000000001010101
def goal_88 : Nat := 0xffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000
def roots_88 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ff000000ff000000ffffffffffffff00ff000000ff000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffff88ffffff88ff000000ff000000ffffff88ffffff88ff000000ff000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffffff88888888000000000000ffffffffffff88888888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffffff00fff0f0f0ff000000ffffffffffffff00fff0f0f0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffff8888f8f8f0f000000000ffffffffffff8888f8f8f0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffff88ff880000ff000000ffffffffffffff88ff880000ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffff88fff8f0f0ff000000ffffffffffffff88fff8f0f0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_88
def pairsG : List (Nat × Nat) := [(8, 24), (8, 72), (16, 24), (16, 80), (64, 72), (64, 80)]
def r1sG : List Nat := [8, 8, 16, 16, 64, 64]
def r2sG : List Nat := [24, 72, 24, 80, 72, 80]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627624785944]
def xsM : List Nat := roots_88.map (· &&& dom_88)
def goalM : Nat := goal_88 &&& dom_88
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x627e345c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040000000000000404000200020000000000020002010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 89 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_88 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_88 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_88 == dom_88) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_88 goalM u ys) : RunD dom_88 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_88 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_88 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_88 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_88 roots_88 goal_88 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_88 goal_88 := by
    have h0 : isConstB dom_88 goal_88 = false := by decide +kernel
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

end S_88

theorem low_88 : Lower dom_88 roots_88 goal_88 4 := S_88.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101000000000101010100000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_88

theorem low_91 : Lower dom_91 roots_91 goal_91 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a, 66, 67), (0xc0c0c0c000000000c0c0c0c, 65, 67)] (by decide +kernel) (by decide +kernel) low_88

namespace S_115
def pairsG : List (Nat × Nat) := [(3, 67), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (64, 80), (64, 96), (65, 67), (65, 81), (65, 97), (66, 67), (66, 82), (66, 98)]
def r1sG : List Nat := [3, 16, 17, 18, 19, 19, 32, 33, 34, 35, 35, 48, 49, 49, 50, 50, 64, 64, 65, 65, 65, 66, 66, 66]
def r2sG : List Nat := [67, 80, 81, 82, 51, 83, 96, 97, 98, 51, 99, 112, 51, 113, 51, 114, 80, 96, 67, 81, 97, 67, 82, 98]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [72649962381394]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x353c489
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f00000000000f000f00000000f0000000f0000000f0000000f000080008000800080008000800080008f000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0c7391c36b500ffc000f83e000631ff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4d7393c76b592ffd049fa3e245631ffadef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(4, 36), (8, 24), (8, 72), (12, 28), (12, 44), (12, 76), (16, 24), (16, 80), (20, 28), (20, 52), (20, 84), (32, 36), (32, 96), (40, 44), (40, 56), (40, 104), (48, 52), (48, 56), (48, 112), (64, 72), (64, 80), (64, 96), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [4, 8, 8, 12, 12, 12, 16, 16, 20, 20, 20, 32, 32, 40, 40, 40, 48, 48, 48, 64, 64, 64, 68, 68, 68]
def r2sG : List Nat := [36, 24, 72, 28, 44, 76, 24, 80, 28, 52, 84, 36, 96, 44, 56, 104, 52, 56, 112, 72, 80, 96, 76, 84, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [22042918275096, 74938795435104, 74853367421008, 52949503200280, 74973289915488, 74818671089736]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x93649d7e883076ed6946ba64
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888808080808080808000000000000000044444444444444462002200220022002200220022002201111111100000000111111110000000088880000888800008888000088880004040404040404040404040404040404002200220022002200220022002200231111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11de174752c6885
  | 6, 0, 0 => 0x47505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc039c81ffffc01c07c07f8000383e07001ce7fe3f83f80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfedfde80dad6c95c2fd27fa114ba3e5704bce76a3d03fc94a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8a9eb421
  | 5, 0 => 0xb49fe53cb2968124966cf63a0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_88 roots_88 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 67), (4, 36), (5, 37), (6, 38), (7, 39), (7, 71), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 51), (35, 99), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (50, 51), (50, 54), (50, 114), (64, 80), (64, 96), (65, 67), (65, 81), (65, 97), (66, 67), (66, 82), (66, 98), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (70, 71), (70, 86), (70, 102)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 32, 32, 33, 33, 34, 34, 35, 35, 35, 48, 48, 49, 49, 49, 50, 50, 50, 64, 64, 65, 65, 65, 66, 66, 66, 68, 68, 69, 69, 69, 70, 70, 70]
def r2sG : List Nat := [67, 36, 37, 38, 39, 71, 80, 81, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 36, 96, 37, 97, 38, 98, 39, 51, 99, 52, 112, 51, 53, 113, 51, 54, 114, 80, 96, 67, 81, 97, 67, 82, 98, 84, 100, 71, 85, 101, 71, 86, 102]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [76017017300064, 75957087191888, 71550685630531, 38582854100019, 76077346283600, 76017016448096, 77060893786960]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 5
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf08929fdee8f261c779a4a1c74a9bd155dd4e463
  | 6, 0 => 0xf0b9dfc4eda32f29d3ddc97066920f0a64980b294c026c3214650098
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff770077007700770077007700770077ff00ff00ff00ff00000000000000000000000000000000ff00ff00ff00ffff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0880088008800880088008800880088
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff00f000f000f000f00000ff000000ff000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x329055310855210755321655432105
  | 6, 0, 0 => 0x32105521ac7564321ac6329ac5631ac856321cb56321a056
  | 7, 0, 0 => 0x321ac56
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00007ffffffffff1f9f9ceffff0000000000000fffffffff0000ffff800000000ff007ffc0ff0000007f83e000000e060631
  | 0, 1 => 0x1c1c1ce6666b51f1f1f07878c6e0e0e0f878739ffff00007f83effff00ff8003f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6d0000555e1dbdbdb1f9f9ceffff9295555e100006d6aaaa1e9292ffffaaa1e4949ff407ffc0ff00492aff83e242424e060631
  | 0, 1 => 0x3c3c3ce6666b51b1b1b07878c6e4e4e4f878739ffffdbbfffdffb6b600bf8003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 2
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x88da40d81467227d
  | 6, 0 => 0xfee325e58a70078a66c2c4d1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2008040100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 67), (8, 24), (8, 72), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 51), (19, 83), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (64, 72), (64, 80), (64, 96), (65, 67), (65, 73), (65, 81), (65, 97), (66, 67), (66, 74), (66, 82), (66, 98)]
def r1sG : List Nat := [3, 8, 8, 9, 9, 10, 10, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 19, 32, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66]
def r2sG : List Nat := [67, 24, 72, 25, 73, 26, 74, 27, 75, 24, 80, 25, 81, 26, 82, 27, 51, 83, 96, 97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 51, 57, 113, 51, 58, 114, 72, 80, 96, 67, 73, 81, 97, 67, 74, 82, 98]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [71679031329632, 72783241615696, 21076501352499, 71653764849731, 71653262563401, 54061848285235, 71550685630531, 53958769074227]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 7
  | 5 => 34
  | 6 => 55
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcf32301ab77d81924f7677504141450e23eabc6019ecf0fd06ce2deb
  | 5, 0 => 0xff998beafb5c8ea6f15ec343f12371ebede927c7e725a688e5fb22bce3eb5c64dc6c4f7edaa05179d26e841bb8d01aedada81354ac3af7fe817becf97bd12d217b94657371b892476d6d620068e51ba467b6298867a16c4f5bf089b74e0303214c07fa02440537be3b52095731543df42b31ba9e26eddffb1b7f563c0f25e4360997574d018d5258
  | 6, 0 => 0xff344b64fb5c8ea6f8c67807f73a998af15ec343ed00d003e5529a9bde82192ddd4895a6db54cf38d7c05a15d75874bed717d1f4cd1a0691ccdeb539c2e0e9d6b82792ccb4b63be1ae29c769a49ebce09662dc619354ae418c6510fe87f63b4c8519e59a7ae0c8df77a67ebb757260296ec591036b7494c66629a672634c0895614100605e51d30658d4d9485891e3b84e91b69147e74e8c4592d0da43716cd6435caf9d37abcd053623bdfa3415f89131d1d4e531b494ef2e5afbfc2dbcfe092c25f2972a2729951c0767f31bab1f500e74a11102a92349012ff42d
  | 7, 0 => 0xdaef8eb2d717d1f4cd1a0691c8bc1351b313b80c90717f2f8519e59a6f0ff18f60d528e8569c0c2d530637b941e4e9c03f074be33a0d165437f61ac434901c96344d27062a4cf9df202033550d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f080f080f080f080f080f080f080f080000f0f00000f0f00000f0f00000f0ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f0f0f080f0f0f080f000f000f000f008080808080808080808080808080808f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f00000f0f00000000000000000000f0f0f0f0f0f08080f0f0f0f00000000f000f000f000f000f000f000f000f000070007000700070007000700070007f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f000f0f0f000f000f000f000f000000000000f000f00000000000f000f0000000000000000f0f0f0f0f0f0f0f
  | 0, 2 => 0xf0f0f0f000000000f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f007070707070707070707070707070707c080c080c080c080c080c080c080c08c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f00000f0f0f0f00000000f0f08080f0f08080808080808080808
  | 0, 3 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c5050505050505050505050505050505f0f0f0f0f0f0f0f080808080808080800500050005000500050005000500053030303030303030303030303030303f0f08080f0f08080000000000000000f000f000f000f000f0000000f00000000f000f000f000f000f000f000f000f
  | 0, 4 => 0xf0f08080f0f08080f0f08080f0f0808f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ca080a080a080a080a080a080a080a08f0f0f000f0f0f000f0f0f000f0f0f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 0, 5 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe0cd04050070cc010010b281400318901002070c6400718501040c20405
  | 5, 0, 0 => 0x318d5c0500710318050070d6040500810d04550030585c0500810335550040c658050043551405008103354500435414050042ca4d2500334124050110cd04050040cd40050081c334150042cd04f5
  | 5, 0, 1 => 0x434114050080cd057500810318d500d0455c050070cd540500418d140500810305850070c6040500405814050040d560050001c318040040ca04050040cd300510334101a60070c648050040d90405
  | 5, 0, 2 => 0x734114050081033415
  | 6, 0, 0 => 0x1c3593480620435348560d34985c062040cd4c1610348160061210cd040610358d04061c33526c060e03535c0610d4c1140610380d04061037cd780610335d040610335370060cd4d2240610349b6006
  | 6, 0, 1 => 0x10329348060040cd04050033415c050040c634052040df35260040cd880511f35214060040c1600510336304061c3352040610334100f610334114062040cd04061c40cd04061037cd880610318d4806
  | 6, 0, 2 => 0x103353980610b35348f61cd4d214060040cd54059440cd04062040cd4d2610d4d2140620335349763534855c062040d349861240cd0406113498140610318d04062040cd49b60070cd040510d49b1406
  | 6, 0, 3 => 0xa040cd040600810334151270cd04064433534806004341140510b0cd04062070cd4d26
  | 7, 0, 0 => 0x10334101401c335348060040cd4d201800cd4d25c060040cd48101801034d260061033634d201c40cd4d200f70040e035301840cd4d214072040cd4d201c710335348070040cd49b0184843353480710358d4d201c40e03534807
  | 7, 0, 1 => 0xa040cd4d201c02040cd4d2600435348501842c335348079440cd4d201c49033534807
  | 8, 0, 0 => 0x1033534806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffff007f800007fe381ffffe01fff007fc007ffffc0000001fe000ff80000007f8001fe00001818e0607ff8000000000
  | 0, 1 => 0x7ffffc000000001fe0007fbffff801c7e00ffffe000ff80000007f8001feffe00000ff804007fffffffff
  | 0, 2 => 0xffe00000fffffff807f8001feffffe7e71f9f80000786381e1f01c1e1cf87843c0e666b9999001fffff00000000060638181
  | 0, 3 => 0xf01c1ffcf87ffc3f199946666ffe01818e0607c3f1801466000fe3e1e3078780000000000000000000000003ffff807ffe01
  | 0, 4 => 0x1ff818ffe043c0e666b9999ffffffff000003c7fe66bff99fffc1e1cf8784000066638199001fffe0ffff83c0e7feb99ff
  | 0, 5 => 0x7ffffffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaabfffff6aff8ccb6ffe3abffbba0155700556227ffffd0000445feaa8ffaa9ddedffc2ffff11049818e0607ffc9555e5555
  | 0, 1 => 0x4452400095003777fffff550122293fe02affb3349001c5400ffffffffffffd99edff82fffe55400000950040036aaa1aaaa
  | 0, 2 => 0x77600000bffffffedffdeffffeefb67e71f9f8c4327863a1e1f11c9e1cf87847c1e666b9999ccdfffffd5001555b6063d581
  | 0, 3 => 0xf33dbffcfafff83e199946666fff6dd5ff57570341001444000ee361e30787955494042550122293fe02affb775b007f5401
  | 0, 4 => 0x555ffab8ffead7d5f666bdd99ffffffffd55557d7feeebffbbfffedf5ffd7d44c1666638999667fffe8ffff8fcbeffebbbff
  | 0, 5 => 0x3337ffffffeaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
  | 5 => 36
  | 6 => 58
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe72546d1db5f831ed7c05a15cd873d5accff81c8c3218fd5bce8332bb811c29bb27282c3a8e3264f9354ae418c1a7f3685e147628519e59a7d0059aa7ae0c8df77a67ebb7669e94974646f19706c4fb06ec591036629a67265e0652f65804015648c744860bc174f5f01872c5e023f0f58b63f9358708e154fd551db443c178f350b4bec3265b5ad0f60fc8b00f97a09
  | 6, 0 => 0xecd4d01ad650a8f9bc0082c1b93c2601b71ac66cb37edee2b1f9aa30a8bac516a193515c9edcd323972bab06943e010092fbb26a8e2dc611849e699d83a6438a7a82c5b972e191b66fdde88f6f0ff18f67d5c28460d528e85886b916569c0c2d5618ea9d530637b9501fb2674d73d5954c0ce7964b8d001c48cd1afe4819b5bd47f8c55b439962c141e4e9c03e62da803cf7e42b3cb1e3223b465c8e3abcca7a39bd825d37f61ac4361dd12f33d004ec263001382628d3da21b5bff2202033551ff75add1905db9c1812509a15e7169a1287896910c68f3a0d6a7fc407cdb0cd06381e0504b8983a
  | 7, 0 => 0xc89013688dcd670d8048d7967d4e94aa60128e285f6186d84e9cd5044b992bdd31d42deb2748436a23b408a91a1e1dce17019fdc11d9147d01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80201004000000c0100802010040200804010080201004020080401028020000006008040100802010040200800000300006000040001c010280200000060080401020000700400000080001
  | 5, 1 => 0x300408000080003
  | 6, 0 => 0xc010000006000040001800010000100400000080001802000000800010000080204000040000000010000200004000100000802000000c0000800020000000004000080001
  | 6, 1 => 0x200810000000007004080001000010000200002008100000000020000400008000000000104080000c01000000200000000000000000000000a008000001
  | 7, 0 => 0x8000080001000040000400010000000002000000000000030000000000000100001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_88 roots_88 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 67), (4, 36), (5, 37), (6, 38), (7, 39), (7, 71), (8, 24), (8, 72), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 51), (35, 99), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 52), (48, 56), (48, 112), (49, 51), (49, 53), (49, 57), (49, 113), (50, 51), (50, 54), (50, 58), (50, 114), (64, 72), (64, 80), (64, 96), (65, 67), (65, 73), (65, 81), (65, 97), (66, 67), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (70, 86), (70, 102)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 49, 50, 50, 50, 50, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 68, 68, 68, 69, 69, 69, 69, 70, 70, 70, 70]
def r2sG : List Nat := [67, 36, 37, 38, 39, 71, 24, 72, 25, 73, 26, 74, 27, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 80, 25, 81, 26, 82, 27, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 96, 37, 97, 38, 98, 39, 51, 99, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 52, 56, 112, 51, 53, 57, 113, 51, 54, 58, 114, 72, 80, 96, 67, 73, 81, 97, 67, 74, 82, 98, 76, 84, 100, 71, 77, 85, 101, 71, 78, 86, 102]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [47378038265907, 71653764845635, 77026333759816, 53976016052275, 75965342947408, 71679100593248, 55161443799091, 75965912010819, 71653196047456, 23146741647384, 76051814291528, 47464071832600, 75965811351632, 75931552276551, 76077144949600, 55075544441907, 75931114557512, 53976016046131, 76077481859152, 54061915394099, 75965342950484, 21076567673880, 77180952585568, 47378948182067, 16557352952856, 25354371614744, 77031065786439]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 65
  | 6 => 380
  | 7 => 596
  | 8 => 276
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdeb128f4956b449a51b97963
  | 5, 0 => 0xec970bfceb83a709e90e7243e87e6a70e7975a59ddfc8575cf9b15c6cb5a4bcec82d5f02c57a1118bd4c2e6ab6ff0580b548ce82ad5d9f15ad13d378aa4555a2a74c9e47991c7aea92bf4c5884fd02b98280cb907a28326676f19c07768f0200741e952471e38c026a3aeb9e6875bfed65e2645c62a95ecf60d86db2606a1de35e90bd435e5ee2745d8c53c55809697c5723f6f256b4441851c86dd54fb00b334f253bb24994291f4906f91546ca45c540e7e9ed3bb71e5f3b8c63eb3988f1e733b1594a2993b67727abd21b2689206724e6f20e223e02301c08be5d1af563a11a27e7091970725e14f665d9121b23590f7cef4e0b22a92a0a20a5e409041bed
  | 5, 1 => 0xf353c198
  | 6, 0 => 0x2406c0d92301e8df2255849821ccba892191c7fd215e48fb20f92e191fe3d2d31e8fcb251e5763c31da913511d98efa41d38c0521b108b501973438a1941ca4f189c37bf173f3d1b16fc8ae616f315bc156c941a1533346e15181690147841471327ef021304b3b71244594511667fda111453b7110b2bf8108faf451086c5630fd6695e0f64b3e50ee079880ec007b70e2c55520e172da20da2e8870d3c4dc50d26d29b0cd63c870c071f6f0bba383e0b8b219e0a639c2b0a4d3dd408f7efb008f12434084f786e071f12be0709c1db06bdf19106b5f7a8058e1bcb0580fa98056c0e76045094e803e18bb0034319db02d69ca502bf9df501a1443800aba531
  | 6, 1 => 0x49e653f14996077648963e2648864aa447330607456bf68243af69e043aa3e77419ae71541484fb5407560fb3fdac4e73e8a16ef3db236bf3d8613993d642f3a3d411f1c3d0a24ad3c4623a73ae698853ad7c06c3ac3b10339e16d2a398dfd8a3987f12a38d44e6838b7fa6f38a044e13793dbf93701c3713648704634d95d563379f270324a02a831c8773d3117290c30b1dc1f303d1a2c2f58c8882f4fa2412f0765692ebbefdc2eafdf542e87bd552e7204c82e6318362de35e492cf0e99a2cc635482c13a34b2bfe4a912b83eb1c2aa2ddd82aa2a830292c4ec028df12f8285cb3e327aead4827741eba269814d924fe15e924e9c0a924e9486d24324e8f
  | 6, 2 => 0x6e5000eb6c4a2a166bf8ddb86b38ab576aa0160a696ae7b468f864b268b04b3168654a9967d19834669c69de65c4cb96652dc0dd6474eb04644ca90d641ace3e6256878761f4bb50603a64ea603631f45fb57a645fb3cac85f361ab95f335ead5e823cdd5ddc19c45dd097905d7661b75cdfe2bc5ca0ab7d5ba3f0ea5b464f865a02e3c3599ed12b597504fa59528b635928d549589c03e25809697c579fa4315754c5fd56748bf4566f537355209cf6527297dc5258c42852460dec520bbec151f681f051e35d0f518d3760512f9cd650bcc9b5508e225a4fa708444e7098334d4c519d4d4789c14d2358bf4beec2134ba23d914b74d9024b5ea9044a9ef870
  | 6, 3 => 0xa8df6faca8421556a82a5386a7a15171a6f77fa6a69fe6fda5febea6a5fafd68a4fe387da3f6f71fa36d02ada360f0b79ed866b49ecdf5019e44b44f9cae58909bf7883898fd36099867d76b973771bb9734740796db6e1696caf09a969a40e39530974e947d0b589476b799933ce46f928868b5923d259b917646bf90fcddcb8f8602248f6ea7c58e65b6cb8d2e94bb8cdb9e198c8170268b45ff3c8a571f018964aa52883cb75a87c95db08544d8c584485f3a8171d6a1813e9402802966637e0588b57c1c454b7be375b17ac037177aa083e378b437ba77a6d42d773e328676bbd50c76a5929475fbcd0e74c0685073d714be725303267220ae1271d6a3af
  | 6, 4 => 0xd9c25e6bd91d74d6d8e4a801d8dcebe1d790669bd788b33bd64e113cd5fac279d41f9d51d3157d08d2f2358fd1690022d1511f7bd0de30a1cd1c42facc3233eacbde59fccb06ba09c95ca5fdc9427fbbc889dbf5c8833ab4c82480c8c823689cc6fc7d8ec68e2827c65c2cf7c4c56d99c4c165e8c4861735c461f289c3fa80b6c38daf21c1413d66c0b14b43c0534e0dc035275fbff96144bf2042dbbd4558dabcfced1cbb41e6d6bacb7c63b9dfa7ccb676a47bb64f8ab8b5d6ea2cb5c8c913b58cc20db56a4e39b48dd6aab176a7f8b15c3f72b0c88d0daee65894aec11ecead170ac2acd5e51fac6afeceabdfe8b2aaab5206a9bb4a79a964c70aa9027f89
  | 6, 5 => 0xff317246fd9e1b01fc192107fbe12755fab87507fa8bdebcf94f166ef8aa90f6f8703dc1f7db6427f5d78a13f55268cbf3c22f05f39c80f1f34f2ecef1c7493bf0ea7851f0d57758f0a0acb4f000e094efd551e6ef84c960eeaa431bee8af9ceee48ae9bedd22edeece9c096ec1885cbebf3e08debe2687deb3994abead97783eacf038ae9c60cdde913aef4e8b3cc45e8af397be8213a45e7c9c6f1e6e2b6dae639c196e538425ce46253bee41e8176e3a3ab5fe23f0318e142732ae137cc9de0bc0c54e08c6b4ae02e6694e017d763df4548b4defdd892def04ce8ddd3c2f1dcc218a8dc3c7322dc072110dbb8dc24
  | 7, 0 => 0x1562840b15617a8615209faf1515ef10150e0c8d14f5d95e148ced4a14415da4143cdd421385109f132f3bae1320877212b5d2ba12365c3b11cf74ed11a3e922113ef71311279cb410c8df8710048b0e0fb3c6fe0f6354fd0eb010660e8d06df0e7de2730e5da48e0e3a65150e0b64380dc590c80da27b160d7faab60d3bfd930d0f35060c7fb08e0c1013f00b9faaee0b3ce6620b37ca880a8682730a40b73008ff05a507eecbc507a21f26072a9d4406af3e7e067e8d700601542905e6d01005d687110581832304e02bd404ce16a2046c56c70377384f029c5872021f215801d9bbc601d4b81001c0909e0187ef96017cc7dc0136810900d83764000152b3
  | 7, 1 => 0x2b6f5f9a2acc7b582abb74782a974a332a2a827c29f043fa29ee3a5929e34875295b615628d3909a28b074952877ab4127bee0f3275d7f38274745912728b57626b72d6c25b64e9e257962182525f79c245a37a024355af6242bfbc923d7913623d20f7523521d5a2324eae022c9928a22ba3ec222340cba2203a0be20cc771a2071e4952039438d1f56b7ed1f2f2f541e65ae7a1e2d3a7e1db78e311d0eb7f51caf01861c3ecf361c1b4f211c0c404f1bceb5171ab7357b1ab62af81a034a5019e16340192b822119057f2c1861f38c185335d2183a5e92179f56e0179d473a179a8b2e175b6b2016e98c3d16e73744169dd27e163e723d15ef05481585e0cc
  | 7, 2 => 0x467e6288464c773145b375a54590dffd4546a410430ab45442fa32554283636c426a4032420c42fc41ee1c4e41867bce414eccc04141bd0540da66de40d937ca40a2844f4093ac36405ec533404c5650400ed1ea3fa5fa433ec2225c3dc122773d3b064c3d0073ef3c7e82703c766e513b989cbb3b8dcaae3b4132bd3af7f12a39bb8c8139823dbe382f996a38087fa737c176d237262e8b36ed0eab361fff683511e8b534eb0cba348371cc34493fb933c743073395ed03336ab85e33153461328181fc31d1db6931705281315b24cc3000c3ad2f4d42ca2f4bbf872ee83a8a2ed162632e9afec22e7661542e5488252de1a7bd2ddaec752c4f87552b743f68
  | 7, 3 => 0x60a941d7600020b75ff310fc5f8e52905f8cb7e05f4173ee5e3451565e0501665dfbb04e5dc555465d92546e5d71d1135d31a2e15cf297f65c6f06355c2b3f3d5b79faf25b6d81d35abeb49d5a9d9cf05a9addfb59ddbbe259cead10580c7d5757b3b7685754c5fd57105f8757060b9056769f8f5670a319566de4245624604d559e62a2551dd7e15506e36754ab2a7e54a9a4055493695a538fa9a8530a146a527c85de526fa384524f5a0b512eb99050e5c09e50da0ef24f9e9e3c4f7b6c3c4e5586164dc50b7b4d974eeb4c940c4e4bdf2ff94b915ac24afb74aa4a42d0e449dd75b749dc5d8b49489e2a491af50748f4b38e486b857248471d16472dedae
  | 7, 4 => 0x79a869e779945916798cf91f79314a9d78bfda4378b02f9c788f0fd9776d562d770b5dba76f2570576d1e14e75b7627275b75f87757b23f47545310b74198ff673803e2a733aa8857100ae027063968a7063380a706079157043eebd7001a38a6f9c2aad6f8b23cd6f6568216dd17aba6d9b5d6c6d6ce8176d178f436cf2899a6c9e3d336c959c486c8b00e06c5f0b096c16f4e66b9a979e6b7f01cc6b0aceaf6acca3e36ac05b686ab608506a49116d69ddd4796938c57867f7f0c367b0a71a67506bad66ab5bb86403b65763f7f8076398058e638aa69563355dcf6331f99162fb681962fa3f2962841e2962750143622276fa61b7248b61aa34c36147bfd9
  | 7, 5 => 0x945e34389411040593fd4e3493a79cad9360cf639305cfac9248a434923fba5292274851921ce1829200bdaa90996e7790610a17904a57058f1653088ef542b48e8f31768e4d7ea48dc0145e8dac16758da56d178d732d2d8d44168d8d32f1478c977c688c1c911a8bafc4db8b00c48f8ab0e49f8aaa19238a915bbd894d144288c2b6ca881334fb8768387b8739ef87870b0aeb860989d7854dbdd584948c6384903546848f9194847892e482f8317e82649a2081e6b1c680ea673580cdf858806297bd8045d02d8022da197fb729ae7f570ff07ec4b4ff7de201937dd215f67dd13eab7d4034927d062a8c7cea88a37cc91f0a7c61ad377c49dd877c44d3ab
  | 7, 6 => 0xb25f9167b25138d4b1c80ab8b111bd77b0c05a58b0bc721ab0a79bf3b09e8be1af9c5338af5c0aa0af3fb279af125e0eae4988e3adcc983aad3ce00bac5bd2c7ac5b9d1fac295b86abd6af28ab7b0b0dab28d3c0aa9bbfecaa9420a4a9a8db96a92d13a9a92a37cda86b07e9a85a55eaa85109c8a7e5240ca6a2b598a5eb437ea4baddcea44afd1ea3e7cacea385af78a2d4b0bba2c037e9a20981f4a0ab460ea048c014a02c1f6a9f6208409f1b55269ef1b5419e23c3359dc28d789da098de9cc9803f9b464ee49afabf3e9af40fa29a552cae98b57fd5989dbd939794cc999764ab629725890996ec295d95e59d6494d624d294c42b2494a76d71947bf3cf
  | 7, 7 => 0xd0563805d0423ec2d0298d22cf63b767cf007eb0cdd6f256cd3fe4c5cd2dcdf1cd179df3cc88d239cc57ed5fcc0feb65caa5df9cca83fb01ca4f3315ca3f3f93c9d3eb7ec9c4ed31c80eac0ac70ba9e1c6c83384c6a43e67c66d370dc5aae023c58ef2b9c30144a4c22e55eac18604b2c15850b5c057b4e0c03fd925bfa91e87bf9eaa8ebf863f3fbf70ee5cbf6b2baebf3f0888bf1d2429befa140bbde9e6a2bd8f8998bd837349bcf0e149bcb7c169bc9f8d74bc90b55bbc48b831ba8d4357ba0870b9b9a56399b94cd0e8b9000e94b8e2c6edb89cd197b89a4bd5b8703543b796c3c5b6925245b532e75fb530286ab4445ac6b379cc48b36633f8b3383c24
  | 7, 8 => 0xf49dc54cf239ed17f22a0267f21d5f56f0187fb4ef75e9e4ef6b6f41ee06dcbaedf7eeb4edb1d2a7ecf1a046ecd4cacfebb72cc2eb12ade9eab93b33eab159a1ea8458e2ea1e3f88e9ece863e98a8d23e8af397be8555ecde64a82fee62ddff3e5d3c32de5c79adee4e71ac0e47acfcce3eb047be3adb03fe142732ae0ef0fa8e0ec539ce03b31cce0398230df8a884bdf2f56a6de98d7abdd1f1f72dd0bf033dc8dce9edc57c43cdbbbd8b2db691560db45c9d8daa3fcd7d9c5757cd9c25e6bd90dbaecd8bf6087d8774c02d8284862d7d57f01d74b9fccd6f6f7a6d60d5617d5031ffbd44b26c6d411b917d39c51fed3462c4fd275bea4d23d9210d1672bbd
  | 7, 9 => 0xffa3d970fdd53a3afd9c6aa0fd2c5ae7fc7f1d6bfc792c06fc5978d2fa6d2ca9fa3b1117f9b8ef71f9b09f95f8f72775f874c9fbf7eb3a93f7289ff9f686d2f8f61c3aa2f5bdfdcdf5a84b9df59009ad
  | 8, 0 => 0x2c54b4db2b61d0852adb030f2a8c93c12a4b17672a23fcd82a134ad929a94a66299e18fb28d33cda28cac30b27fb74ab2629e4ba2603f20d24792cd8233af72222643afd21fceae320d44a151f598dcd1cad04911ca7503e1bfa5e071b2c93f6191da05119056fde18d249fc179e9253168f19c11634e8be15c9f8f41519c452146bfc3013e03d4013d5d67113b9b299139e092c1398ef50127e084312621fea12034bf41134d98b10cf47f7100673930f6354fd0e8b8cce0b0609310aefa66c0a7c280e0a6e173a07e8d250072f7f9a0706b2c40703f3cf0637c2e403adfa42039fa6b5030285c302dfb56302c61e3b0286ed4701dbcf0801701e9d009a68d5
  | 8, 1 => 0x53af9a6d53945c03535bbafb511cac5650da059f50af687a4f3dc68f4f2eb7bd4ef8d9b44dc8e0544c5ed48b4b846afa4b7de2204a7de28e4a09aeb248c49ed0488128734875c714485d335648262bfc47af64b847aa86504763d5124750e8494747e7a844542e9c43b590c3431145a4423aaae84210a9cf41f8ce1441bf3ebf4162137641579f7d413f3aa64129e34b40c24e17401c24793fa2db913f3c68383ea9d6383e70b6583bef7fd43b5e58883ab903833a292a32399a377a394fb8b435becfe03532c137351f28e73458f877340a2dc333fa8a6f3380ffa732a3cb59326090e2321af59831e4c1ee30f8a7682ecb0af82e33970b2de250752d3767d9
  | 8, 2 => 0x8cf5db518b46ae338a4c211088c0da10879fc4ff878f7c00873a781286870b9184554d618379858d8335bccb83197923814eb24380bf2f298028538a7e64327c7c6b15987b71e4607b6994847adff66a79eed83c7761408c771805597656ba3b762e030575a5dada75a3384473f2d57473d65445739aba4d73314958712eded371246430705be07b6def1a866d7021b16ccba2d86c7230226c64739d6c3d4dd169f47773694327da67c3833566a00faf6660b8af6633c4bb65a3f96a62fb68196176ff9361437d3a6035215e5fcb7c025ed814615ec4e5225e46c38d5e10b92b5d220a4f5d10b1c75a78557659e3bf5458afec9556bc14ea561caa3e53f686ff
  | 8, 3 => 0xdfed4645df7e4a35deea97d0dde4342cd90dbaecd8bf007fd7dd553cd7575791d66298f4d64c5e49d5489e97d4289873d2e7ae7fd134612bcf7e006acd9824e8cd75390eca247a61c8056c20c749d4ecc4c3a943c2935bcdc25b793ec24ca125c217ba22c2054b3fc1c7c6d9c16ff612c15eef32b917cd8fb8df237ab8a6039ab63c66bbb523ad4db5092934b3294770b1b9b89caf056e46ac857047abb18747aba938e9aba72f48a9167427a8d9d6f5a6132c8fa4dddfcfa2856c09a22ad984a01ea3699f7083209c702a6a9ae477109a1ae87b99563c299953801d98a02c3398204296973ed5bb971b78fa971a6f7593ef512a9322982590541a4f9016997d
  | 8, 4 => 0xff8a339afe1aa226fd4ed672fb615ed6faea3f8cfa2e214ff7705476f5d284e5f21c8b79ee573222ee4e9137ee43f5cfed538c8decc7db07e9699c09e7b46f4be5439b84e4ee52bee3db6be9e234d57c
  | 9, 0 => 0xf7e6f7f4f4ea3e47e227e5b4dec9a6b6d54d50f2cd3d5fe9cbc2a3a1c2f82f95b777c4cfaa83b7faa11191f49983301d904481bd7be7163e6e80cff64328eb013dd5d1c136c21e2330be63352efa42272a92cbe429b9032419d93785120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff00ff00ffffffffff00ff00ffffffffffff0000f0f0f0f0f0f00000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffff0000ff000000ff88ff88ff88ff88ff88ff88ff88ff88fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 1 => 0xffffff88ffffff88ff00ff00ff00ff00ffff00000000ffffffff00000000ffffffffff00ffffff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff0088888888888888888888888888888888
  | 0, 2 => 0xffffffffff00ff00f0f0f0f0f000f00000000000ffffffff00000000ffffffff0000000000000000ffffffffffffffffff88ff88ff88ff88ff88ff88ff00ff00aaaa8888aaaa88888888888888888888ffffff88ffffff88ffff0000ffff0000ffffffffffffffffff00ff00ff00ff00ffff0000ffff0000ffff0000ff000000
  | 0, 3 => 0xff88ff88ff00ff88ff88ff88ff00ff880000ffff0000ffff0000ffff0000ffffffffffffff00ff00ff00ff00ff00ff00ffffffffffff0000ffffffffffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffffffff00ff00ff00ff00ff00ffffffffffff0000ffff0000ffff0000aa88aa88aa88aa88aa88aa88aa88aa88
  | 0, 4 => 0xffffffff0000000000000000ffffffffffffffffffff0000ffffffff00000000ffff0000ff000000ffff0000ff000000ffffffffffff0000ffffffffff000000ffffffff00000000f0f0f0f00000000000ff00ff00ff00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ffff88ff88ff88ff88ff880000ff880000
  | 0, 5 => 0xffffffffffffffffffff0000000000000000ffff0000ffffffff0000ffff0000ffffff00ffffff00ff000000ff000000ffffff88ffffff88ff88ff88ff88ff88ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff8888ffff8888888888888888888800000000000000000000ffff0000ffff
  | 0, 6 => 0xffffffffffff0000fffff0f0ffff0000ffffffffff00ff00fff0fff0ff00ff00ffff0000ffff00000000ffff0000ffffffffffff88888888888888888888888877777777777777777777777777777777000000000000000000000000ffffffff88888888888888888888000088880000ffffffffffffff00ffff0000ffff0000
  | 0, 7 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff000000ff000000ffffff88ffffff88ffffff88ffffff88ff880000ff880000ff880000ff880000cccccc88cccccc88cc88cc88cc88cc88ffffffff88888888f8f8f8f888888888ff88ff88ff88ff88ff88ff8800000000
  | 0, 8 => 0xfff8fff8fff8fff8f0f0f0f0f0f0f0f0fffffff0fffffff0f0f0f0f0f0f0f0f0ffffffffffff88888888888888888888cc88cc88cc88cc88cc88cc88cc88cc88aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff000000000000ffff000000000000ffffffff00000000000000000000000088888888888888888888888800000000
  | 0, 9 => 0x770077007700770077007700770077fffcfffcfffcfffcf0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000cccccccc888888888888888888888888ff00ffffff00ff00ff00ffffff00ff00f0f0f0f0fffffffff0f0f0f0ffffffffffff0000ffff0000ffaa0000ffaa0000f0f0f0f0fffff0f0f0f0f0f0fffff0f0
  | 0, 10 => 0xffff8888ffff8888ff888888ff888888ffffffffffffffffff88ff88ff88ff88ff88ff88ff88ff880000000000000000fffffffffffff0f0f0f0f0f0f0f0f0f0ffaacc88ffaacc88cc88cc88cc88cc88ffffffffff88ff88ffffffffff88ff88ff88ff8800000000ff88ff8800000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 0, 11 => 0xff00ffffff00ffffff00ffffff00ffffffffffccffffffccffccffccffccffccffff0000ffff0000ffcc0000ffcc0000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff0000000000000000005555555555555555555555555555555500000f0f00000f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff000000ff000000
  | 0, 12 => 0xaaaaaaaa888888888888888888888888cccccccc88888888c8c8c8c888888888ffffcc88ffffcc88cc88cc88cc88cc8800000000ffffffff0000000000000000ffffffff00000000fffff0f000000000ffaaffaaffaaffaaffaaffaaffaaffaaffff8888ffff8888ffff8888ffff8888f0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 0, 13 => 0xffff0000ffff0000ff880000ff880000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff88888888888888880000000000ff00ff0000000000ff00ff8888aaaa888888888888aaaa88888888ff00ff00ff00ff00ff00ffffff00ffffcccc8888cccc8888888888888888888888888888000088888888888800008888
  | 0, 14 => 0x8888888888888888888888888080808000ff00ff00ff00ff00ff000000ff0000f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffcfcfffffcfcf0f0f0f0f0f0f0f0ffffffff00000000fafafafa00000000ffccffccffccffccffccffccffccffccaaaa8888aaaa8888a8a88888a8a88888ff00ff00ff00ff00ff00f000ff00f000
  | 0, 15 => 0xff00ff00ff00ff00ff00ff00ff000000fff8f0f0fff8f0f0fff8f0f0fff8f0f0ffffffff00000000f8f8f8f80000000000000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ffffffffffffff00000000000000000000ffffffffff88ff88ff88ff88ff88ff880000ffff0000ffffffffffffffffffff
  | 1, 0 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff8888ffffffff00000000ff00ff00ff00ff00ff008800ff008800fffffffffffffffffffffffff0f0f0f0ffffffffffffffffff880000ff880000ffff0000ffff0000ffff000000000000ffffff00ff00ff00ffffff00ff00ff00ffff8888ffff8888f8f88888f8f88888
  | 1, 1 => 0xffff8888ffff88880000000000000000ffffccccffffccccccccccccccccccccffff0000ffff00008888000088880000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 1, 2 => 0xffffffffffffffffff88ff880000000088888888ffff888888888888ffff8888fffffffffff0fff0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00cc00ff00cc00ffffffffff88ff88ffffffff00000000ffffffffff00ff000000000000000000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000
  | 1, 3 => 0xffff000000000000ffff00000000fffff8f8fffff8f8f0f0f0f0f0f0f0f08888ffff888888888888ffff88888888ffffffff88888888ffffffff88888888fffff0f0fffff0f0f8f8f0f0f8f8f0f0000000000000ffff00000000ffffffff77777777777777777777777700000000ffffff88ffffff888888888888888888
  | 1, 4 => 0xffffffffff88ff888888888888888888fffafffafffafffaf0f0f0f0f0f0f0f0fffff0f0fffff0f0fff0f0f0fff0f0f077777777777777777777000077770000888888888888888888888080888880800000000000ff00ff00ff00ff00ff00ff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff
  | 1, 5 => 0xffffffffffffffffffffffffff00ff00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffff00ffffffff0000000000007777000077777777777777777777888888888888888888888888ffffffff0000ff000000ff00ff00ff00ff00ff00ffffffff0000ffff0000ffff0000ffff88888888888888888888ffff8888ffff
  | 1, 6 => 0xffffffffffffccccccccccccccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffcc0000000000000000cccccccccccccccccccccccc00000000ffffffffffffffffaaaaaaaaaaaaaaaa00330033003300330033003300330033ffffffffffffffffcccccccccccccccc
  | 1, 7 => 0x555500005555000055550000555533333333333333333333333333333333ffffaaaaffffaaaaaaaaaaaaaaaaaaaaccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88ffffccccffffccccffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 8 => 0xfffffffffffffffff8f8f8f8f8f8f8f8ffffffffffffffffffccffccffccffccffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffff00ffffffffffffff0000550055005500550055005500550055ffffffffccccccccccccccccccccccccffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 9 => 0xffaaffaaffaaffaa0000000000000000ffffaaaaffffaaaafafaaaaafafaaaaaffffccccffffcccc0000000000000000ccddccddccddccddccddccddccddccddffffaaaaffffaaaaffaaaaaaffaaaaaaffffffffffccffccffccffccffccffccccccffffccccffffccccffffccccffffffccffccffccffccffcc0000ffcc0000
  | 1, 10 => 0xccccccccccccccccccccccccc0c0c0c000005555000055555555555555555555ccccccccccccccccccccffffccccffffffcc0000ffcc0000ffcc0000ffcc0000ffff0000ffff0000aaaa0000aaaa0000ffffffffffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffffffffffffffffcccccccccccccccccccc0000cccc0000
  | 1, 11 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffffffaaaaaaaafafafafaaaaaaaaacccccccc0000cccccccccccc0000ccccfffffffffffffffffff0fff0fff0fff0ffffffffccccccccffffffffccccccccaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffff0000ffffffaaffffffaaffffffaaffffffaa
  | 1, 12 => 0x8888ffff8888ffff8888ffff8888ffff3333333333333333333300003333000055445544554455445544554455445544ffffffffffffffffffffff00ffffff00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffffffaaffaaaaaaaaaaaaaaaaaa8888888888888888ffffffffffffffffffccffccffccffccffccffcc00000000
  | 1, 13 => 0xffffffccffffffccffffffccffffffccffffffffffaaffaaffffffffffaaffaa00007777000077770000777700007777ffffffffffffffffffaaffaaffaaffaaaaaaffffaaaaffffaaaaffffaaaaffffffffffaaffffffaaffaaffaaffaaffaaffffffffffccffccffffffffffccffccffccffcc00000000ffccffcc00000000
  | 1, 14 => 0xffccaa88ffccaa88ffccaa88ffccaa8800000000ffff000000000000ffff0000ccccccccccccccccddddddddddddddddccccddddccccddddccccddddccccddddaaaaffffaaaaaaaaaaaaffffaaaaaaaa00000000000000007777777777777777ffffffffffffffffffff8888ffff888800000000000000005555555555555555
  | 1, 15 => 0x3333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffffffffff88888888000000ff000000ff000000ff000000ffffffffffffffaaaaffffffffffffaaaaffffffffffff8888ffffffffffff8888aabbaabbaabbaabbaabbaabbaabbaabb55555555555555555555555500000000
  | 2, 0 => 0xfffffffffffffffffafafafafafafafaffaaffaa00000000ffaaffaa00000000ffffffffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000ccccccccccccccccffffffffffffffffffff0000ffff0000cccc0000cccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c14090302140e03008180aa040180802005
  | 5, 0, 0 => 0x2c3209000214000405034181850002c06090b821408030102400086000281a0c040594080a04818100560005408030a0314000b018240c08500010140d0604d4000409004220c500010200106015400040503c180850200c0209030158000e04830100550200c04010601580004050041a0c5
  | 5, 0, 1 => 0x10140d060a54000406830102850000c120c0409d40004050341808500098140d060214001c1280418055000900601060154000b0188c1022500010140c040854000401880220c5000103e0c0f0154000b01874000850002c08030a00143807018040005600010140d0d821400040506818085
  | 5, 0, 2 => 0x1c1603008014000405034183350000c1223040c94380b050240008600010140d060c5400041804418085000705e0900021400070180446055000105c090602140004050b4180850380c12060401580004090441808500010142c0683140004050340008500010280c0f0154160a04818562a6
  | 5, 0, 3 => 0x9814090002140004050047a0c503810783b0601580026050241829500010140d060e94160304818100560002c06091c80140007018e0180550002c6e0900021400260502436085000100614000154000b018d80008500010120c040d54000b01824003450002c06010488d4000b0488c101e5
  | 5, 0, 4 => 0x8031280400056
  | 6, 0, 0 => 0x10062f0480010c000200c020d06015800150200c0209003000080304800103260001006090d8cc0ac1c058281200158a9c000b01804120c20b000080d060203c056000100609061140ac000a8101200040798000b0200c1200223000080a068305643600070840c040880ac000582418080f1058000b0200c12002030007e041f02418086
  | 6, 0, 1 => 0x10120c278780ac00020281a0c1502180004018249c0802b000080a00824184d600004120c0f0580ac0401804760900015c00150200c120c09b0000600040882c0560005408030483098c000212c18080f0158000401928102202b00008370480010056000109209060200ac000182490080b0158000401804124702b00008030491810056
  | 6, 0, 2 => 0x5438420483010c000200c120018815816040500c1200043800080a06830565a6000100609041640ac000a810065806021800040195c120c02b0000609118ac543260001006091c8000ac000200cac09061558000401824a80802b000080307830100560001006090614c0ac002900ca209060158000401824a00802b0700e030480010057
  | 6, 0, 3 => 0x10145e0683054c000a80c1200040598002601824183302b0002a04018249408600010120c200780ac00058100601048018000401880120c02b000080a04830264d60002c0809000203cc0002174120c0c015800042e0f4180802b0000819008241805600010061106020b6c00020281a0c040158000401834181302b00008030d82044056
  | 6, 0, 4 => 0x100609061940ac000182400080b1918000b0488c562a0f30003825048301005600028120c040589ac003180c12000401580004051881a0c15b0000803068303005603810c203008300ae000a8100609000618000405160180826b00048030483010056000101833110780ac000200c1260040158000401804be0c02b000060d060202c056
  | 6, 0, 5 => 0x2494080f0580ac000200c1869110158000404830d01e02b000380701804180560001006010e8300ac000200c220c041558001c17824180802b000080a04830304d60005408030486c10c0004830301e0b0158000401824006702b00006090613c2c056000101200220780ac000200c120033015800040e830101e02b0000801088303c056
  | 6, 0, 6 => 0x2c0609000202cc000200c120c369558000401830522202b000080a018341808600010060d0d8200ac000a810120c198798000401830682202b000080300830d805600010120c358780ac000200c340c040158000b018d8002b15307008011d8241805700010066a060200ac0002024182b150d58000300824941602b0004c030602044056
  | 6, 0, 7 => 0x2c6e09000ac54c000a81c0803008318000401824e80802b000060939800100560009814090d8ac54c000200c70090601580003060cc441602b000160339024462a6000100609001c40ac0002028121b0413580004019c0000802b0000812048301005600010de09060200ac0002024dc080f0158000401824900802b070160a0483010057
  | 6, 0, 8 => 0x10120c260780ac003c0101409060218000418024180802b000080304800ee05600010060c041d80ac070200c023b06015c00150200c120c1a3000080306020420560001006110613c0ac000a8101808110798000304800881602b0000801048003c0560000c0211060580ac000200c1275040158000701824460802b0002a260182418086
  | 6, 0, 9 => 0x10b00c040780ac000200cfe0c04015800150182418330b300008030491c100560001006090d9100ac000200cfc010481580000020281a0c04280006093e8001005600010060d060200ac000200c12333e0158002601834180802b000080300830f605600010120c098780ac000580c120c041e980004019e4120c02b0002a040182418296
  | 6, 0, 10 => 0x1014030084418c000200c1a00040158001c21004120c02b0000803060c4440560580c1206158a80ae000382c0601060158000401824000832300016030480010416000100609030200ac000200c1a0c148158080300a0c120c02b80038820483010056000981409060209ac000220406010601580e041e00c020c02b800080304a0000056
  | 6, 0, 11 => 0x981409000ac54c000200c120027815800150183010220b300008030485c100560000c0209000580ac000200c0209250158000401820f82202b00008611d82418056000101409000209ac0004800101e0b0158000404928101e02b0001603048306805600010062c068300ac004200c1223040158000405024182926b000080906020504d6
  | 6, 0, 12 => 0x100609001000ac000382c0609000218000404830108c45b0011489018241808600108120c042200ac000196018080b0158000401830ce2202b00008190480010056000100687040880ac000200c02090d815800150200c120c18b0004c03048308805600010121b040780ac04018bc020906015c008601824180802b00008034283010056
  | 6, 0, 13 => 0x100609370200ac001302418080f0158000702004181e02b0002a0404830881e600038120c158a80ac000a8100609438218000405024180847b00008030e80010056000100601088000ac0002028120c189358000401824361302b000080a068311c2a60e02c0609000200ae000200c0033110158000430824188d02b0700e030083010057
  | 6, 0, 14 => 0x10783b048300ac00058100609041f18000401834183302b0002a0401824003360024c0601048300ac000202418290f0158380401804220c02b800080a04830107a600010b80a0883010c520200c760906015c000404830681e02b000080311820440560000c121b040580ac001300c0209060158000b018241808493000089104a4010056
  | 6, 0, 15 => 0x100609221f00ac04018081200158a9c000b01830102220b00008033f024100560002c06090008c10c0005034182b150598080300a5c120c02b8000609062582c056000981409060200ac04050240c2b15015c0004018252a0802b0004c030483026056000101409060cc9ac000200d280c0401580009060cc3c1602b000160304818562a6
  | 6, 1, 0 => 0xc120c148580ac00058641200158a98000401824189802b0001604018240033600010140c040889ac0006020441e0b0158000401824001302b0000e04018309e0560001c0601060580ac0401a0c120c04015c000405024182902b0002a030483088166000540801048303cc000a8100600040898000b018242e2b1530002a040182446086
  | 6, 1, 1 => 0x1012083e0780ac000e02c060900021800150200c1a0c043000080a048f41808600010320c040880ac000200c120c36a3d8000b01824460802b000080a0686c562a60001006094d8200ac0002028340c158a98000404830621e02b00038420480010056000100658000200ac000182418084d0158000401824189902b07008030082400057
  | 6, 1, 2 => 0x10060c042880ac000a81006090613d8001501804120c0b3000080906021420560e0101409000200ae000580c3a00158a9800a004830109f02b0100625048001005700010060c200880ac000a82418080f0598000401804127c02b0004c030486c100560001006094f0200ac0002024189d0f0158009c0580c120004300016040180010226
  | 6, 1, 3 => 0x10140d060ac54c000200c120c4b0158000325020441602b0004c0a06830562a6000100609062900ac000200c1200518158000401960183102b0002a040c8241808600010060104a1c0ac0002004be0c0f0158000405034180826b0001603118ac54226000101287040780ac0002028182b150858000701804a20c02b00008030486c52056
  | 6, 1, 4 => 0x1006aa060200ac0001824107c0b0158002601824180802b0000803008441855600010120c042a40ac000200c120c54015800150200c1833113000080d060ac542860000c120c158a84ec000200c120c538158080301024180802b800080a06824180860005408030483080c000200c12a6220158000404800661e02b00008035282410056
  | 6, 1, 5 => 0x380c1206158a80ae001300c1200040158000304830103220b0000e0401804000560001006011e8300ac0002040120c04015800150200c3a0c04300008031280418056000100609060a40ac000a8100601088318002601824182902b000080306830740560024c0609060200ac000200c120c560158000405034002b15300008030483156056
  | 6, 1, 6 => 0x22808030480010c00020285a0c158a98000401824002902b0000609300202c056000100609000d00ac00020480209060158000401804122302b000080316024180560001006790e8300ac0002004de0906015800150182494080b30000800040883c056002b40609060200ac000202446080f0158000401960183302b00016190483010056
  | 6, 1, 7 => 0x2c061d060200ac000200c220c04249800000580c1223042800083008830562a60000c1200198580ac000200c6c00040158000b0200c280c02b000382f04800562a6002bc0803008300ac000200c12ae040158000417024182b153000080a04830105b6
  | 7, 0, 0 => 0x2d80803048301005700010061d0483010057000116a0304830100570007008030480010057000100609062c054b470001006011d8241805700000060c040882c056000100609060ac5205700010060c598a8440570001006010483164057000102209060203c05700010120c152c43c05700054080304830104170000ce409000a82c05700010060c58020440570001006720492854057
  | 7, 0, 1 => 0x1172030082418057000100672048317a05700010061d000ac540570000c120c5e0a82c05700010120c040780a4d7000100609062ec54057000100609060ad74057000117209060203c057000101409060ac864d70027008030480010057000100609060200a5570001006095c00010057000100609061103c057000100609062dc540570e02c0609000ac54058000700e030483010057
  | 7, 0, 2 => 0x100609370ac5405700098120c158a83c0570001006620488c56057000100609060ad820570030008030602044057000100609062385405700010060d060a8100570001078030082418057000980609062385405700010060906020d805700054080304a1c562a7000100601048300a4d7000100609060217e057000100662048017c05700054080304800540870001006720486c54057
  | 7, 0, 3 => 0x3100803048301005700000080304820f8056000101409060a8104d700010e409061683c05700054080304800565a7000100623158a84405700024182a040782c0570000c121b158a82c057000100609062f9860570000c120c15af42c0570002c0609060ac54927000540809060ac101e7000112209480ac5405700054085c0182418087000100600152f8440570001006090030854057
  | 7, 0, 4 => 0x10066204a98560570005408030480010057000100609060a89e057000002a030483010166000101409060ac547a70001006c6048301005700054080304831662a7000100609060200a6470002c0609060200a4170000c0209060a82c05700010b80a08830562a7003140609060202c057000540803048316008700010060d060acb405700054080300824182b7002282a040182418087
  | 7, 0, 5 => 0xc2209060202c0570000c120c152c42c0570e01c0609060ac100580001006090604c0a4d7000540e0401824180870001006c804830540570000c120c590202c057000002a040182418186000101409060acb44d7000101403048308805700024182b2d0782c0570000c182b040882c057000100609638001005700010120c040780a8b70002c0803048ac547c70001006090023854057
  | 7, 0, 6 => 0x981409060ac540570002c0662048305641700055800401824180870001006094a8ac5405700010120c040782c0570014808030082418057000100601048303c0570001006620483198057000000809061103c05600010065e068305405700000080304a1c100560001006cb048305605700010c20304830da0570001006ca04830540570001006090632410057000101409060200a4d7
  | 7, 0, 7 => 0x100609670005605700054080339024180870005408030488c562a700010c409061103c0570001006090d8ad7a05700010060906020f60570000c120c040580a4d70002c060c158a844417000100609062c054cd700098067204830540570002c06090008c562a700010066206830560570002c08030480054087002800809060203c05700054080331024002b7000100601048302c057
  | 7, 0, 8 => 0x30562a110782c057000540609060ac1016700011020304830100570001006d20e83056057003442a0401824180870002c080304800565a70001c0803008301005700010146204830564d700010060915820f8057000100609060600a4d7000100609003405405700188120c158782c0570005408030483056c370000008030480066056000100609061100acf7000540803000ac54227
  | 7, 0, 9 => 0x10140300824180570001006d40483030057000100658000ac540570000c120c158a934057000100609060a4100570001014030882418087000101409060203c0570001006010883054057000100609063318605700010c20304800100570001c16030483010057000100609001b4100570000ce409061682c0570001006090634c100570002c0803048001005700010140c158a8444d7
  | 7, 0, 10 => 0x10140304830104d70001006090d8200a4d70000008030002044056000fc080304830100570000c120c040782c0570000008030488c10056000100609062f054057000103262048305605700011b00304830880570001006090035c540570002c080304801662a7000100609060adac057000708409000ac5405700010120c1590c3c05700070080304830660570001006090635454057
  | 7, 0, 11 => 0x9806090d8ac5405700010120c040780a4170002c0803000ac5422700010120c042303c05700010122b151f03c057003640803048301005700070160304800562a7000000609061102c05600054080306830562a70001014091e830562a700010320c158a8440570002c080331024002b7000000801048303c05600054087204830541e700011220304800100570002c0609118ac54057
  | 7, 0, 12 => 0x36c08030480010057000700803060204405700010060c158a94405700010060906238b40570001006420480010057000540803008241808700010120c158a9420570e0101409000ac5405800280120c158a93e0570200c4a09000ac540580000cc409061102c057000100601048300a417003680803048301005700010063e048301005700054120c158a83c1670001006012882418057
  | 7, 0, 13 => 0x280609060202c057000100601048005405700010120c6e8a83c05700010140d060ac544d7000118a03048001005700000160304830104160001006dc0480010057000101287158a83c05700010063b04830100570001014032c03010057000101200150203c057001e00803048301005700270080306020440570001006620e8305605700054080304830660570001032030483010057
  | 7, 0, 14 => 0x100609002c81005700010120c580203c057000100209060ac3c0570000c942b150882c05700010060c610a844057000101200159683c05700010060015820440570001006096f0005605700054081904830562a70000008030683010056000100658060ac8605700010b809060203c057000540803060a8102270000cc409250ac2c0570001006620483184057000002a040182400086
  | 7, 0, 15 => 0x200c0409060ac54058000000601048302c05600054067204830541670001006e0048305405700010140d04830562a700011b0df04830560570001006110480010057000540803060acb4227000100609000a96205700000080a04830104d600010780304830100570001006a5048ac5405700000120c040782c056000100672048a8f805700010120c598a83c057000980609060200a4d7
  | 7, 1, 0 => 0x1172d404830540570005538040182418087000100609060adc40570000c122b151f02c057000100609060a40a4d700054380401824180870001c0809060203c057000100658060a810057000980609060ac5405700010060c470a8440570e0100601048305405800010120c158a9520570005408030602044057000100601048309e057000000803048309e056003842a040182418087
  | 7, 1, 1 => 0x819048301005600010b80a0483010057000100609060200a8b70005408033102418be700010c409000ac3c0570e01006110483010058000102009060ac54057000100609060211a0570005408030e830562a7000100658060acb405700010067204a1c54057003000809060203c0570002c0803048306605700010060906238260570001006d40483010057000100609000200a4d7
  | 7, 1, 2 => 0xc1260158a82c05700148080304830100570000c1200150202c0570000016040182400086000540609250ac5416700054080304831842a700010002b150883c057002b40609060ac5405700010e409060203c057000101223158a83c0570001006c60483054b470002c3209060ac54057000980609000ac54057000100609000adc605700300080300824180570000c120c158a864417
  | 7, 1, 3 => 0x7016030483010057000100609570ac54057003a406e804830540570028008030483010057000540803048311c2a700010120c738203c0570000c1200159682c05700010060c680a844057000101409060ac545b7000100609060a9cc057000000803060cc4405600010067204831ca057001700609060202c05700228080304800562a70e0101409060a81005800011c8030483010057
  | 7, 1, 4 => 0x7084620483056057000000803048008805600010120c758203c0570000008030e83010056000100611060ac54927000000803008441805600010c20306020440570000016030488c562a6000100609000203c05700010060c36820440570001006090d8a8100570001006ea048305605700270160304830100570002c08030602044057000100609062f410057000100636000ac54057
  | 7, 1, 5 => 0x100609000ac5432700010060906021da0570001006ec0483088057000101a0c158a83c0570001006620480088057000540809000ac541e7000000609250202c0560001006090d8acb405700010060d062385405700070840c158a8440570002c120c158a83c417000118a09060ada6057000fc083e04830562a70001c0609060202c0570002c061d060ac54057000100609000202c057
  | 7, 1, 6 => 0x10960c158a83c0570000ce409060202c05700010064a158a84405700070080304830880570001006090611186057000106e09000ac54057000109209060ac5405700054080304831a02a7000002a0401824183360000c1248158a82c057003b80803048308805700010140906238544d7000100609230ac5405700010062f04800562a7000100609060200a8f700010120c040793e057
  | 7, 1, 7 => 0x10e45d0483054057000100609060200ab470001006092a0ac540570005408610182418087000101403048001005700054080304830da087000100609280ac540570e01c0609000ac540580005416040182418087000700642048301005700010060906021e0057000100609270ac54057000100209060203c05700011de03048301005700010060906020500570000c002b150882c057
  | 7, 1, 8 => 0x10140d060ac5405700010182a040883c05700010061b158a844057000000809000203c05600054384204830562a705810140304800562a8000980609060a8100570001c080300830540570001006090602118057000100609158a8b20570005408032c030562a7000100609060200a7a7000100642060204405700011e2030483010057000100611048306605700010b8030883010057
  | 7, 1, 9 => 0x540609000ac5416700054088901824180874e0101403048301005800054080304928562a700010182b2d0883c057000100609000200a41700054080304830880570001c080308830100570002c0809000ac541e7000980609060acb405700010b83d060ac54057000002a040183010226000100611060ac545b7000100609060cc0a4d70000008030082400056000118a030602044057
  | 7, 1, 10 => 0x18c0609000ac5405700228080304830100570000008032c03010056002700809060203c0570007008030082418057000540803210241808700010120c15bcc3c057000fc2a040182418087000101458060ac544d700010060906021e40570009808030483010057000700809060203c057000900609060ac5405700010be09060203c057000100609300ac540570000c1a0c158a82c057
  | 7, 1, 11 => 0x100609063d454057003682a0401824180870005408031f02418087000705e09060ac540570005408030486c562a7000100609060209e05700010060c040880a4d70001006560082418057000103a0c158a83c057000100609063d05405700000384204830100560000c0209060202c05700270080300824180570000c1200158a82c647000704a09060ac5405700028120c158a82c4d7
  | 7, 1, 12 => 0x2c08030483080057000000609000202c05600010066a060ac54057000100609060200acd7000100609002cc54057000100601048300a557000540809060acb41e700000080304928100560000c120c04059ec05700098060c158a84405700024942b150782c05700010120c610a83c057000100609060cc3c05700010b80304800100570005408c501824180870001014030483062057
  | 7, 1, 13 => 0x1006091e830100570005408030082418057000100609060206405700010126e158a83c057000100609240ac540570e02c1409060ac540580002c0609000ac5416700070080a048301005700010120c470a83c05700010062504830100570005408030882418087000540809060203c05700010140306830562a700010060d0d8ac540570002c0803048308805700010061a060ac54057
  | 7, 1, 14 => 0x101403048306605700010060c040882c0570001006f70483054057000700609060202c05700010060c040883c057003440803048301005700054080304830104d70000008030486c1005600010060906021100570001014090d8ac544d7000100670000ac540570000c182b2d0882c05700010062f0483010057003a40803048301005700010060900020f80570001c08030480010057
  | 7, 1, 15 => 0x100609060adf2057020280609061b41005800010060c158a842057058101403048301005800054080c158a8441e70001006010883010057002bc080304830100570001006093a8ac540570001c0609118ac54057000100609060adf0057000544c0304830562a7000100672048001005700010060900240100570001006090639c100570001006093a0ac540570000c1273000ac54057
  | 7, 2, 0 => 0x10060d060ac54057002100803048001005700010c209060203c05700098060d060ac5405700010120c368203c057000540609060acb41670002c0809060203c057003e808030483010057000100609060200a92700010060915968f80570002c0609060ac547a7001e0080a04830562a7000106009060ac5405700010060c158a8ec05700010060d060200a4d7000000809060cc3c056
  | 7, 2, 1 => 0x2c0609000ac54417000100609030ac54057000000e0401804180560005408030483010167000710409060ac54057000981409060ac544d700010060d0483010057003ec0803048301005700054080304830101e7000101403060204405700010b00c158a83c057000540609060202c05700010c203008241805700010060104830da0570002c0803008241805700000080a06830562a6
  | 7, 2, 2 => 0x1006090008c10057000101409000ac544d700010b803048306605700024002b150782c057000000803048305205600010124a158a83c0570000008030483068056002100609118ac5405700010120c158a8504d7000540803310241844700010060906021f80570000c120c040580a64700000080c040883c05600010060d000ac54057000004c030483010056000100609000ac54647
  | 7, 2, 3 => 0x100609060200a5b70001006420082418057000100609062397a05700054080a0182418087000000609060cc2c0560001006820483010057000108409060203c05700010c20a0483010057003f40803048301005700054060c158a8441670001006090b8ac54057000100601048001005700010060c040880a417000100609060216205700010060906021ec05700010062b151f044057
  | 7, 2, 4 => 0x2a0401804120c600229120304830562a700108120c158a9100570000cb00c158a82c0570e0100601048301005800010065f0483010057000002a0404830101e6000103209000ac54057000100687158a8440570038408030483010057001840609060202c0570000c120c368202c0570001c0803048306605700270080304830da0570002c0609060202c05700010121b158a83c057
  | 7, 2, 5 => 0x10065604830100570001c160304800562a700010120c158a9188b703810c2030483010058
  | 8, 0, 0 => 0x100609060ae002a02c00000150200c120c15969c00e90200ce409060a80b00000010060c152f844057000000609250ac541602b80000040182418c215015c00000200c1200158200ae0060010067204830540580001c0609060ac541602c000000401988120c5f015c00000a8100609060a810e000200c120c158a9fe058000100609000ac541602c0000809060add62a0f016000000200c3a0c158a80ae000200dfc720483054058
  | 8, 0, 1 => 0x100609060a8100526c0002a0b0200c120c158aa0001c01908120c158a80b0000200c120c158a9e005800070080304830560802c000160401824182b810160000401844120c159680b0000200c8462048305605800011de0304830562a02c002020401824182b150160000401824182b150a00b000019c8120c158a82c058000000803048311c2a02b80000150200c120c04015c000404830562a0f27c0b0000200c2209060a810058
  | 8, 0, 2 => 0x1c080308830562a02c000080331024182b59016000000a810060c158a844e0002314060c158a844058000000809000ac541e02b80000150200cc409060adc000401824182b2d0149b0000231406620483056058000100609060ac548c02c001b60401830562a110160000431024182b150780b0000200c120c158a80a7a8000100642060ac542202c000085c01844182b150160000401824182b1501569000020280609000ac54058
  | 8, 0, 3 => 0x54080321024182b1540007e150200c120c158aa000048180c120c158a80b0000200c120c150203c05800000086101824180802b8004c0401824182b150160001c02024182b150780b000000100609061b41005700010be09060ac541e02c0000803048311c2b1501600000058100609060200ae000a8100609060ac1005800010060c15ac8542202c0002a044480c120c158aa0000401824002b15014830000000008030483066056
  | 8, 0, 4 => 0x401830102202b000085c01824002b1501600015023140609060ac550000001006720480054057003682a0401824182b154000080a01824182b21816000150200c7c09060ac550000200ce409060a96205800010060c158a8440526c000080304830565a0f0160000401b7c120c158a80b000000708409060ac5405700055b60401824182b154000080331024182b029360008a0200c120c158a80b000022e406620483056058
  | 8, 0, 5 => 0x1c080304800562a02c0000803048f4182b15016000000200c8409060200ae000200c120c158a86405800010066282024182b02c000080a01824182a040160001c02028120c158a80b0000200c4a09060ac5405800054080308824182b1540002a0404830562a0f016000150200c120c15ac8550000000c1200158a82c057000100609060ac540566c000000401824942b15015c00040182400b0158a80b00001824182b15059ec058
  | 8, 0, 6 => 0x10060c158a8441e02c001800401824002b15016000d10200c120c158a80b0000a8100609060ac544d8000000809060a8101e02b800080a01824182b2d016000000200c121b158a80ae000200cc409060ac2c058000100609060ac548802c000080331024182b0f016000006d8100609060200ae000200c5e09060ac540580002c080304830560802c001d20401824182b150160000401824002b151f00b0000e01006720483054058
  | 8, 0, 7 => 0x100609060add62a02c000000401844120c04015c00000200c120c152c40ae0b020280609060ac5405900000080304831640802b800080304c14002b150160000002024182b2d0780ae0000010060c1582044057002bc080304830562a02c000080339024002b1501600004018240090158a80b000000002a04018241808600010060c158a8441602c000000401804120c15015c0000023140609060200ae000e00c120c158a82c058
  | 8, 0, 8 => 0x86204830561e02b8002a0401824182b1505a000042e00c120c150200b0000200d8c72048305405800010060d04830562a02c001f60401824182b15016000150200c120c158a83d00002028060c158a844058000540609060ac541602c000000401824180802935c00840200c1200158a80b00002028066204830560580002c0809060ac541e02c000080304830562a02a4a000150200ce409060a80b0000200c1a0c158a80a4d8
  | 8, 0, 9 => 0x108409060ac541e02c0001604019c8120c150160000001824182b2d0580ae000200c182b150880a418000100609060ac54b102c000080304830562a7b016000070200c120c150200b0000200c1200118ac5405800010066204830560567c000080331024182b02906000042e00c120c159680b0000200c120c158a9f8058000000609060a8101602b8000609060ac5416029920000002030562a110780ae00000980609060ac54057
  | 8, 0, 10 => 0x80331024184402b80008032f824182b15016000000a810120c158a83ce000236006620483056058000118a09060ac541e02c000160304830562a0b016000db0200c120c580a80b0000200c120c158a80a5b800000080304830101602b80000000200c120c220158000401bb0120c158a80b000038100609060acb405800054080a01824182b154001b60404830562a0f016000000200c120c040780ae000200d0409060ac54058
  | 8, 0, 11 => 0x10120c158a83c0526c001b604019c8120c150160000401824188e150149b0000001014030483010057000700e0304830562a02c0016c0401824182b150160000401874120c158a80b0000e0100609000ac5405800000060c158a8441602b800081104830562a0f016000150200c120c158a883000023140609060ad640580001006626f824182b02c0000809060ad642a0f0160000001988120c158580ae000200cc409062c056058
  | 8, 0, 12 => 0x540e0401824182b1540000609060ad642a0b0160000404830562a0f015170000a8100609000ac54058000002a0304830562a0b3800080304830562a029920000b01824182b15014830006280c120c158a82c05800000080304830100520b80114150200c120c158aa000c40200c120c158a80b000000100609158a8f805700054085c01824182b15400000000200c0209060158000000010120c040780ac000200c120c158a8d8058
  | 8, 0, 13 => 0x1c160304830562a02c000160401824002b1501600000038100609060200ae00022040609060ac54058003442a0401824182b15400000000182418080b015800150200ce409060ac55000000100609000acb4057000100609060ac547b02c0000609060ac541602936000a002024182b150780b00000010b803048301005700010120c158a83c1602c0000004018250e2b15015c000405024182b150149b00001844120c158a82c058
  | 8, 0, 14 => 0x54080304830565a02c00008031f024182b150160000404830562a0f0148300002024182b152303c05800364080304830562a02c000089101824002b15016000040500c120c158a89b0000200c121b158a80a4d8000000803000ac542202b8007e0401824182b150160000304830562a0f0580b00000010067204830100570000008030488c562a02b800380401824182b2d016000040500c2209060ac5500002028120c158a83c058
  | 8, 0, 15 => 0x10061104800562a02c000000405024182b15135c000004830562a0f0580ae001300c120c158a80a4d800000080306830562a02b800085c04830562a0f016000000a8100609000ac54e000500c120c158a82c058000118a0304800562a02c000000b01824182b15105c000401b701200158a80b000020280658060ac54058001e0080304830562a02c000081901824182b150160001c0200c182b150880b0000200c8409000ac54058
  | 8, 1, 0 => 0x280080304830562a02c000001c0200c120c04015c005c01824182b150580b000023900609060ac5405800000160401824002b15380000040c824182b15015c00042e028120c158a80b0000200c120c158a80a8b80e010061104830562a02c80000000200c1200040158000401824002b150149b000058100609060acb405800054380401824182b1540000e0404830562a0f016000150200c182b150880b0000001006010483010057
  | 8, 1, 1 => 0x100609000ac541e02c000160401830562a11016000004e0100609060200ae000e02c0609060ac54058
  | 9, 0, 0 => 0x58100609060ac54058000100609060acb4057000100609060a8100570a8100609060ac540580e0100609060ac54058000100609000ac540570200ce409060ac54058600100609060ac54058038100609060ac540580000c120c158a82c0570200c120c580ac54058021700609060ac5405800010067204830540570200c120c158a80a41800010120c158a83c057020280609060ac54058
  | 9, 0, 1 => 0x200c120c158a82c0580200c120c158a83c05800000080304830100560200c120c158a80a4d80200c2209060ac5405800054080304830562a7023140609060ac540580200c8409060ac5405800010060c158a844057
  | 10, 0, 0 => 0x100609060ac54057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0x3fffffffc00001ffffe000000000000001ffe000000003fffff00000000000000000000000007fffffff800000000000000003ff800003ffffe0000007fffffffc0000000000000000000000001fffc0e00e07ffffe3fffff800000007ff803ffc03e
  | 0, 1 => 0x7ff80000001ffffe07fffffffc0000000000ffffffc00000001ffe00000007ffff81ffc00000000007ff803ffc03efffffffffffffc000000000007fffffffc00001fffff000000000000001ffe00000007ffff8000000000e00e0700703803031
  | 0, 2 => 0x1ffe0007ffffe00000001fffffffffffc00000fffffffffffffffffffe00000000fffe0000003ffffc00000000070070380381c01818800001ffc00001fffff0000003fffff001ffe00000007ffff80000007ff00000000000000000
  | 0, 3 => 0x7fff0000001fffff8fffffe003ffffe00000ffffffc00000001ffe00000007ffff80000007ffffffffffffc000000ffe00000000003ffc01ffe01f000000003ffc0000000fffff0000000ffe00000fffff800000000000000e38e07007038e3331
  | 0, 4 => 0x3fffffffffff800001fffffffe00000000000000000ffe00000000000000000000007fffffff80000000000000000000000000000000000007fffffffc003fffffff00000fffffffffe001fffffff800007e0000000000000700700000000
  | 0, 5 => 0xffffffff800000000000000007fffffffc00001fffff0000000000000000000000000000000000000000fffe0700703fffff1f01e03c07e07c3f03e1f81e1c8780f01e38e399c71cce38ccd400000001c01c0e00e0700606200000000fffff800003ffffff
  | 0, 6 => 0x3ff800003ffffe000000000000003ffc0000000fffff0000000001fffff000007fffffe00000000e00e0700703803031ffffffff8ff8fc7fc7e3fe7e700000000000001fffffffffffc0000000000000e00e00000000000007ff000007ffffc000000
  | 0, 7 => 0x3fffffffffffffffffff800001ffc00001fffff00000000000000000000000000000000000007fffffe07ffffffffff10000000000000380380000000000000003f0381c01c0fc0f0c400000001c01c0e00e0700606200000000fffe0000000000000
  | 0, 8 => 0xffe00000000003ffc01ffe01f7ff00000000001ffe00fff00f800000001c01c0e00e0700606200000000fc0e0700703f03c310f01e03c0000038e398000000000001ffc00000000000000000000000000000000000000000000000000e00e0000000000000
  | 0, 9 => 0xffffffff8000fc7fc7e0000077fff0000000001ffe00fff00f8000000000000000000000000000000000e00e0700703803031000000007ffffc00001ffffe07ffffe00000001fffffffffffc000000f000000e38e60000001ffc00000000007fffffffc03e
  | 0, 10 => 0x70070380381c01818fffffe003fff81c01c0fffffc40000000000000000000000001ffc00000000007ff803ffc03e000000007e070380381f81e18800001ffffffffc01c0fffffc400000001fffc0000000000001fffff800000007ff803ffffff
  | 0, 11 => 0xfffffc007ffffc00001fffffff80f01e03fffe1f81f0fffffe400000f0000000fc0f80000000000007fffff007fffffffffc00000000000000000000000000787f0fe1c71c6638e331c73328007ffffffffff000ff8007f820000000000000000000000000
  | 0, 12 => 0x70070380381c0181880000000380381c01c0e00c0c400000001f81c0e00e07e07863fffff80000000000000000000000003ff800000000000000000780f01e3fff99c71ccfffffd400000fffc01c0ffffff006063fffff800000007ff803ffc03e
  | 0, 13 => 0x3803800000007ffffe00000001ffe00fff00fbfffff001c01c0e00e07006063fffff800000007ffffc00003f0000000071c73380381c01818800000003ffffe00000ffffffc00000001c01c0e00e0700606200000000e00e0000003803031
  | 0, 14 => 0x70070380001c000187fffffffc00001fffff0000003ff80000000000fffffffffffffffc0000000007ff803ffc03e0000003c71c73000000000000780f01e03fffe1f81f0fffffe400000001c01c0e38e070060620000000000000000003ffc000
  | 0, 15 => 0x7ff800000000000007ff00000000001fffc0fff00f800000001c01c0000000000000000007fffffff8007fc003fc1000003ff8007ffffffe00001f8000000000000000000000000000000001fffc0e00e07ffffe3fffffffffffffffffffffffff
  | 1, 0 => 0xffe00000000003ffc01ffe01f000001fffffffe00000000000000000001c0000000007006001ffffffffffffffff803ffc03efffffc0000000380380000000000001ffc0000000000000000000000fffffe00000007ffff8000000000e00e07fff03803031
  | 1, 1 => 0x780f01e03f03e1f81f0fc0f0e40000000000000e00e00000001fffff800fffff800003fffffffffffc0000000000000000000000001fffffffffffffffffffc00000ffffffff000000000001fffff80000000000003ffffff
  | 1, 2 => 0xfffffc007fff000000000000000000000380381fffffe00c0c7ff80000000000fff007ff807c00000000fc000000003f03c00000003fffffffc0000000000000000000000000000000000003fffffffe00000ffffffff807c00000000000007ff800000000
  | 1, 3 => 0x7ffffc000000000007ff00000000001ffe00fff00f800000001fffffe00e07006062000007ffffffff00703803031ffe00000000003fff81ffe01f7ffffe00000001fffffffffffffffffffe3fe3f00000000000000000000e00e0700703803031
  | 1, 4 => 0x70070380381c01818fff0f000000001ffe00fff00fbff80000000000fff007ff807dffffffff000000ff8fc0000000000000000000380381c000187fffffffc003fffffff00000fffffff001fffff000007fffffffffffffffffff800003ffffff
  | 1, 5 => 0xfffffffffffffc00001ffffe07ffffe00000001ffffffff00fc00000ffffffff000000000001ffffffff1ff1f8ff8fc7fcfce00000000700703fffffffffff800000003ffc0000000fffff03fffff001fffff000007fffffe00000000ffffff00703ffffff
  | 1, 6 => 0xf01e03c07e07c3f03e1f81e1cffffffffffffffc71cce38ccd7fffffffff81f0ffffffe07873e03c000000000000000000000f01e03c07e07c0000000000007ffffe1e38e399c71cce38ccd43f87f0fe0000f03f07800000dffffff80fc0f87e07c3f03c39
  | 1, 7 => 0xf0fe1c000e38cc0000038e66507f0fe1fc0fc1e07e0f03f0f183c0780f1c71cce38e671c666be03c0780fc0f87ffffff03c39f01e03c07e07c3fffffffffff8780f0003f0381c01c0fc0f0c7c0780ffff81f0ffffffe07873ffffff80fc0f87fffc3fffc3f
  | 1, 8 => 0xfffffc00700703fff81fff81fffffffe03fffe1f81f0fffffe43c078fffc71ccffffff1c666a000007fffffffffffffffffc0f0fe1fc38000cc71c66000005780f01e03f03e1f81f0fc0f0e43c0780f1c71cce38e671c666a1e03c7ffffffff1c7338e3335
  | 1, 9 => 0xf01e000000000000000000000780f01e38e399fffcce38ccd7c078000000000000000000001e1fc3f87fc0f9fe3fcff03c3b0f01e03c71c7338e399c7199af80f01e03fffe1f81f0fffffe7ffffff01ffffffc0f87ffffffe03c0780000007e07c0000000
  | 1, 10 => 0xf01e03c07e07c3f0001f8001c787f0fe1c71c6638e331c7332bc0780f01ffffffc0f87fffffe00000780000007e07c00000000000003c0000038e3980000000780f01e3fff99c71ccfffffd400000ffffffffffffffffffffe03c0780000007e07c0000000
  | 1, 11 => 0x3c0000038e3980000000780f01e38e399c71cce38ccd7c0780f01f81f0000007e07873fffff800fff007ff803fffffef01e03fffffffff03e1f81e1c8780f1ffffffffffffffffffffffffffffffffffffff80000001e03c7fffffe67ffffffffff5
  | 1, 12 => 0xfffffc007fffff80381ffffff87f0fe1fc0000007e0f0000003c0780f0038e301c0180e39991fffffffffff007fffffffffc00f01e03c0000038e399c7001a0780f01e38e399c71cce38ccd400000ffffffffffffffffffffe03c0780ffff8000000000000
  | 1, 13 => 0xf01e03ffffffc3ffffffffffc8780f1ffffffffc71ccfffffd7fffff0003fe3f000000ff9f9dfffff878fffe671c733fffff5fffffc3c7fffff8e399ffffff8780f01e3fff99c71ccfffffd7c0780fffffffffc0f87fffff200000780ffff8000000000000
  | 1, 14 => 0x3c071c703f03e1c7199880000000000001fffff0000003c0780f0ff8ff3fc7f9fe3f9f7e1fc3f80fc7f9fe07c3f1fcfb0f01e03c7fffff8e399c7199a800001ffc7fc7e3fe3f1ff3f3bffffffffc01c0ffffff006062000007871c7198e38cc71ccca
  | 1, 15 => 0xfe1fc0001f83c0000007e1e37f8ff1fe3ffff9ff1fcffffff7fffffffffffffe00e07006063fffff800000ff80000000003f0f01e3fffffffffffffc7199a800001fffffffffffffe00c0c43f87f0ffc71cfe3fe7f1c666fe1fc3f871c719800000000000
  | 2, 0 => 0x3fffff0f1c71ccfffe67ffe67e00000078fffe6000000000000fffffffff1c733fffffc7199a8780f01e38e398000000000003c0780fffffffffffffffffffe00000780000007e07c0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaab557fffffffdb6dabffffef666ccd556db6fffff2a6db007bfffff8892492a924954925543112227fffffffa4920124801e44488bffa49203ffffe492aa07ffffffff6db55fffffb6dff84cc999555fffc0e49eafffffe3fffffd55b6dbffffcabffeabf
  | 0, 1 => 0x776eef337ffc02db6fffffff0999333ffd2490092480924aa8599b33ccdffe00b6dbffffff81ffc001112492afff803ffc03effffffffffffff6db55b6d55ffffffffff6db55fffffb6dff8488911445ffe002492afffff8022044088e00e0700703803031
  | 0, 2 => 0xaab556aadb6dfdb6c01fff54f3bb776000000016db7fb6dff8400000776db6d56db6ab6daabc664ccaaafffe0724f57fffff11502a06470070388391c01818bbb777fff6db01fffffb6dff87fffffccdfff2ab6dbffffffc2889117ff492407ffffc925540
  | 0, 3 => 0x332665557fff01925abfffff8dddbba002db6fe00000db6aafeaad55ccdfff2a2492afffff8199b337ffffffffffffdb6d55effe88aaa924957ffe55ffe01f777eef99bffe556db7ffffff0333666fffb6daafffff924aa802604c0a8e38e07047138e3331
  | 0, 4 => 0x889112224924a8924aa492aa0666ccdffffffffb6daa492007800000ffe924806db6a924aa8199b337ffffffffffffdb6d55e889112aadb6dfd2480092400f6eeddd774003ffb6daa00000fe664cc332001ff49240000007e664ccaaadb6c0724f56db7fe1
  | 0, 5 => 0xffffffffedb6ab6db55249550dddbbaeef6db54db6d5b6dff8599b33ccdb6c00b6dbfdb6ff80eedddeeefffe07b6ffffffff1f11e23c47e07c3f03e1f81e1c8f81f03e38e399c71cce38ccd5552aa999c01c0f24f57006062000000002492a80000124801e
  | 0, 6 => 0xccd99bffffffffffffedb6aaf555aabddfffefedb655fffff79112228884925592495249003d332664ccf24f5700703803031eefddfbb8ff8fc7fc7e3fe7e7000000000000004925524955004408811180180e00e05006043ddfbbfffdb6d57ffffedb7fc0
  | 0, 7 => 0x44488bffb6db57ffffedb6aaf000000eed24900db6d5249550111222ccc92400b6dbf924aa80eedddffffffe07ffffffffff100000155249203927aa492aa0388711a23f0381e81f0fc0f0c6664ccbbbedbffe92e0749607e664ccaaafffe06006036daab1
  | 0, 8 => 0xffe66488db6d57ffe01fff55ffff667556db4abfff2afffaafb776ee999e49eaf24f57006062620c4288fc0e0720743f03c311f03e07c6186238e399451990800001ffd24900924800000002224448892492a00000000000022044088e00e0600603002031
  | 0, 9 => 0xccd99aaa8000fc6d8540000077fff33446db6ebfff20fffaafd112228880000092495000000122244488f00f0700703803031aab555117ffdfc924abffffef7ff776444924abfff7fffffffd11222dfc92480f7dff924aa81ffd111112492afffdffffd57e
  | 0, 10 => 0x554aab77749703db7ffc93ab8ffffffbbbfffd5edbfffffffc4cc99900124900800804925543fff33555b6dbffffcabffc03e3506a1647e0703983b1f81e18dddbbbffffffffdb7d5ffffffc00000555fffc0400402490021ffccc9112492afff803ffeabf
  | 0, 11 => 0xbbb775117ffdfc924abfffffffbbf77fbbfffe1fdbfffffffe511222fdc92480fedff924aa80ccd99ffffff407fffffffffc0666cce2249200249255249540707e0fc1c71c6638e331c73328005dd555b6daa0006a8007f8244488a22db600124956db7fc0
  | 0, 12 => 0x1903206471072380381c01818c88911623d03e1d01c0e80c0e5d53aad99f81c0f64fd7e07862eeddd800000004924aa492aa1889113fffffffd2490092400f1f93f2bebfff99cf3ddfffffd5552aafffd25c0ffffff24eae3ffddd9112492afffcabffeabf
  | 0, 13 => 0x44488b77249203db7fe492aa07ffbba446db6ffffe00fffaafffffff999e49eaf24f57927562aa955000000004924a80000211903204471473380381c2181a91122288bffcaa49255fffff7944288911c01c0f00f0700606222044088e00e0200203002031
  | 0, 14 => 0x1102204470070380301c01018eeeddd77400355b6daa0000087ff80022249255fff2afffaafdfffd5555b49bafffcabffe83f889112fefbeffd2490092400f799f33eabfffe1f93f5fffffe4540a81b1c01c0e38e4704606244488a22fff00124957ffffc0
  | 0, 15 => 0x222445117ff800924abffffe07ff000eedb6dabfffd5fff55fa22444bbbedbff49240249003c000002aa49240000354001540000000cc8003552490000000f666ccd112492552492a0000002eeddddddfffeae49eafffffe3776eebbbfffffb6db57ffffff
  | 1, 0 => 0xfff112aadb6dffffc01ffe01f6eedddffffffffb6daac9280fc88911445f6c002492afb6ff81ffffffffffffffffeabffeabfffffff776db6abdb7ff6dbff0a22445ffd24901b6daa000000088911fffffe806db6afffff80aa9555dde00e07fffab927031
  | 1, 1 => 0x554aaa2240040249255001010faaf55f33f03e1fc9fafc0f0e51122299880080f24f51002001fffffc44b6dbfc924ab6daabfbbb774004924a800001249550c44889fffffffedb6d56db557800000776db6d549240249003c664cc80000000000002492aa1
  | 1, 2 => 0xffffff777fffab49355b6d558aaa55422380381edbffe49d5c7ffd55aab6db7ffff007ffd57c44488a22ff600124957fb7fc0bbb777ffffffff24b01b6d55fd55aab1124925400000924aa03ffffffffffffffffffffffffe88911555000007ffca8924000
  | 1, 3 => 0x889110005b6dfc0000092400f7ff555556926abfff2afff80fe664cc111edbffe00e0749607f332667ffffffff49703a4b03fffe88aeeb24b57fffd5ffe81f1993320000000049255b6dff87bbf77eee3fe3f1b6150db151ceedddcccf24e07927abc93ab1
  | 1, 4 => 0xbbb776667927ab80381e49d58fff3f2546db6bbfff08fffaaffffa22eeedb655fffbffffaafdddfbbf771b6150ff8fc5b4fc01102204470070380381c01818aaa554664001abb6daa00000fccc99900049255000006db557f776eeffffffffa492036daabf
  | 1, 5 => 0xffffffffffffffffffffffffffff554444924abfff2afff00ffbbf77ffffffffdb6d56db553d556aab331ff1f86d8547fcfce11022044700703927abc93ab891122288bffc0049255fffff02eeddd8896db7f000006db557e22044088e49eaf00703a4b03f
  | 1, 6 => 0xfddfbbe67f27ebf93f5f81e1cfffffffffffffff7deefbeeefffffffffffedfafffffff6fff3e67ccc0092490480482492aa1f11e23c47e07c360341b0141cffffff3f3cf3dde79eef3ceed4330660aa0000f03605000000dffffffccfe4fd7f27ebf93eb9
  | 1, 7 => 0xa0b414000a28cc0000030c4450770ee1dc0fc1e07e0f03f0f197d2fa9f9c71ccf3cf771c666beabd5788fc0f87f6ffff27d79f11e23c47e07c3f27ebf93ebc9f93f2b23f9391cc1d8fe4fac7d57aaffffa5f0ffffffe4faf3ffffffddfedffffffebfffebf
  | 1, 8 => 0xfffffeeefb6ffffffd5fffd5ffffffffbbffff5fdbfffffffe57d2fafffd75ccffffff3ceeebddfbbffffffffffffffffffdec0d81a828000cc618440000057ccf99f33f93f5f81f0fc0f0e5fdbfb9f9e79ccf3cf779e776b3f27e7ffffffff5d733aeb33f
  | 1, 9 => 0x3f27e42049242208211249550afa5f57f78e399fffeee79ccd7d57aa88920120924954805043e3bc778dfc0f9fe37cbf03c3b5f4beb7f75d733df7ffcf3bbafddfbbfbbffff5f93f5fffffe7eefddf11fdbfffc0f87fb7d7fe67ccfaadb6d07e4fd6db7fe1
  | 1, 10 => 0xf11e23c47e07c3f0341f8141cd05a0ac0c71c66186111c7332bc4788f11f93f5fc0f87e9787e801007aa492407e4fd492554044488a7e208203cf3dc4108805fdbfbbfbfffddcf3ddfffffd488911777ffed56db6afffffbde23c4788d80d07e07c2d03c21
  | 1, 11 => 0x400817d2492039e7ba492aa04fc9f97f7df7ffd75ccebaccfec4588f11f81f0480406c05073ffffff77fffbffffdfffffffff99f33fffffffff4be1fa5e1f8f81f0fefbefbbdf7ddefbddffffffffffffffffffffffffffefedfdffffffe67ffffffffff5
  | 1, 12 => 0xbbb774447b6fff80381f6dd5f8770ee1dc0d81407e0f02d0f0380f01e0438e301c1188e39991fffffffffffd57fffffffffe11f03e07c71c7338e399c7199adfdbfb3f3cf3ddc71ccf3ceed444088777db7d5edbeaf6deaffe67ccfaaffff86c06836daab9
  | 1, 13 => 0xf77eefffffffc3ffffffffffcdfdbfbffffffffdf7ddffffffeaad550002da3f000000db151dfffffefeffff77beffffffff5bfb7f47c7befff8e399f7dddfbfb7f7bfbfff99efbfffffffd7eefddfffffffffdbfafffffff002007aaffff8240201248018
  | 1, 14 => 0x530a63d575d703f27ebcf3bb8a22444000000016db7f2495503c4788f17f87f1fc3f8fe1f8f7e37c6f88fc5f9fe07c3f1bcbb9f93f07c7befff8e399d7599f800000ccc36c2a1b6150db153bfffffffff6deaffffffb6ffe2000003030c30886184430c44a
  | 1, 15 => 0xaa1540001683c0000006c1437f9ff3febffff9ff3fdffffff7ffffffffffffffb6f57db757f33266000000bf80000000003fdfdbfbfffffffffffffdf7bbfeeedddfffffffffffffedbd5fc7f0fe1fbc71cfe3ee771c666fc1f83f071c7198c308861888a
  | 2, 0 => 0x3fffffbfbefbffffff77fff77e100202fafffe6208201248014fffffffffdf7bbfffffefbffa8f81f03e38e39986188c3088d7c4788f77fb7f5fdbfafedfafe889117cc480407f27e8901400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 262 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 262 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 262 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 262 then wireAt i else 0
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
  | 4 => 4
  | 5 => 35
  | 6 => 400
  | 7 => 882
  | 8 => 479
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcc9d746ab4e0b6624901b8e71b456abc
  | 5, 0 => 0xf01511c0ed22cfd3e76d1e45dce52753c5abeab0b5a3e0c4b2ac3917b139eb919b47e1759557157094a6aeb193fa076592ac521c9288979a8f97162d8d56ceb584d4de2b77da5825759a10ad6ea269c9554177b65387842d3d2c32753bc85a0237f34d2b2ad70208256f746d2517bcbd227935021b0b7e3e0a7b9a0509dd24bc09bb1332036da7c6007a7fc2
  | 6, 0 => 0x26c1fdd2261db65525b0080b25665dad2559884324fdaf6d2480eb2323d20f7523a2beb62377fa29233af722227b31492240d819215caceb2127cc0d1fb4803c1f7623691f42f7941e7e43481d0eb7f51d07eda61d00d6641cc129481c2190891b03a3331ac95f0019bfbbd019568a2818cbb2fb189a5d63165fa3a0158908e4151b2a3a150f537914ec024214a5a3b61452d02914418c8914183f9b1413c7f613aaafd313351ed412a78ffe124d1fcd1227e55211e9122e1130473e10abdc4c109801060f53e3df0f2149610d4fd6e60d3a9a2a0c8382d50a4f7d900a1b4b0908bde97d087136fd06366b8c05a2b927039c68ba02dc334d02d4c249001c3259
  | 6, 1 => 0x4a8b5bb64a4c87ba480e79b0478c6b6c4775479745dad06b455c928d4503e71c4498516a43d0aace42efe5f142d6994c42bda79f4283636c414eccc0412c854041052d75404ccd9740431bf43fd920043fbd95643fa5fa433f54a44e3e3537d63d020ece3cef178e3c1c9c443bf136f13a769e8d39b6b4b1397bc5c53915264c375b7e3f35becfe0358cf3ae35574244350892ae340dfc6032f2e08032b3a83432994a4c31f72724319fb3932fea24322e29c1b12d2a4ad72ca67cb02bedb1742bed806f2b9b33c32b20cf572aff40562af9f7812ae4568f2aacf2b929d1f33d2988faf72900d18728a97c7428572b3128283ff427fe364f2735cb4527297c74
  | 6, 2 => 0x78265e8a7794cb427768f9a176b8982a75c74b6175a5dada72fb977272d4cf8e72321ddc71e54a7271ce06af71b5d6917123ebd37035669c6fb074a96d792bc96d4504996d0f32566c9e3d336c99b38f6b0be2706a2937986970b1206926133467aab222675dc3576710876e66060e3e6514ecda64afce326437fc4e62ccc5a261295b3960388a8e600020b75e98577a5db18dde5d6a0cb85cd161995c4f656a5bd614ea5bd4f5765bb1f5215ba06b855a3c03a359a4852f58e3774b58b606a4584d19bd5833980a57b0c8bf56db6302568c11c85526d9645447c56e52ae6f0351e1987551a00bb9501607974d69fdf84c94b2404bee2a694b846afa4b1cdd5e
  | 6, 3 => 0x9aadc6e49a933df69a8836f99a7b91b4988995fa979b9563978646f797783c5096c5216b966fbb0e961a4d9895a67ac895906e8694e5b6ec942ec9cb9322982592bb0a89928e7f7b91204fc190541a4f8fec8cb38fab71608f69427f8f3ac19e8f0a00168efee7dc8ebb99448e61c8a08dd493cc8d65de888c5c1ac18c2a7fc08b9619ab8b2b7cce8a849f9b8a7387c88a6ef25589b3897088da8b8f88aa987687bce2e38773766686d8defd85fb01b6854dbdd5851594cc848d44b9839c42a283555c0e825f4ea9823374b181b2c84080b90bb18045d02d7fb729ae7eeef2017ebdffcc7d9b8cc57b846a987b809ba479d8420379cdfffa7847a68f784624e7
  | 6, 4 => 0xc341b5c6c2f5a1a7c23ffc91c2032cf8c0d309d2c0cce4e1c0ca3b1cc07bef13c0574123c04e9650be821096bbfd02fdbbc5ca63bbb49b56bb63361abb02cd47ba105947b9ac421ab8703543b7a47ee3b7485bb4b6a2e006b5411eefb3970ae3b3280b90b0774ee5b01c7196afdcb52caf089259af056e46aebfae0baddc2a1eadb14ea1ab61a2c1ab0d6eb8aab742b0aa6c2a8ba94b0ab8a791bd1ca76384d3a6c0a663a670e93da58a32f4a4fdea4ea4f033b1a4e8acbca4466341a4315785a4024db0a3d323d3a3460f3fa33e98b0a221b5dba182c09aa103cd3fa0bc88afa0701adaa031a9c49dcadcf79dc28d789cc4732d9bb7ad689b1f59e59ab8ef99
  | 6, 5 => 0xf2787030f222ad54f1969ac3f15977a4f05b5eb8f052c3e7f0027372ef152721ed8f7ed4ed3e2dc5ecc7db07ebca541eeb665040e9bfe306e97c0502e8a4789ee6cb846ee654bb7ae64a82fee5e9791ee5d11708e5cc0cf3e49b64f1e45c62ffe43355fee3f8e77ae34c9fb5e259cd1fe227e5b4e218e0dae0f15088df7d7639df4b4109df09c0d9de507814ddab81f4dd1ea28adc581cb8dadac116dacca5aeda46ca7ad97cd05ad83d4ecad794ba76d786e0a1d723f3bbd6fa6ca5d4c481c9cfd5f461cd992ee1cc243561cacab10bca1b71f4ca040d4ac9ecec81c89aa1dec8340cedc763ef61c72efdfec69cf850c660cf43c50e7a67c4f5df55c39c4a99
  | 6, 6 => 0xffc5dc43fee688dffee12d4afe4e2cdcfe2eca30fd2684b8fd047fa0fc8dceb6fc7f1d6bfc7dfc51fc180b09f98346b1f9770817f9748282f9505150f6554624
  | 7, 0 => 0xbf9c7400beeb3c30b6c7e5f0b26de100b0f40540af567840a74d4000a61ec200a452a260a35e04f0a1ce84e09e815d909abf82b0988679109784a480975d7d20908571508b20ca808a013600891d3ec0878cb860868d31f0846faa107c39a7007b3f6a5078f1ee8076ca8b50764968407491cdb074491e00706b2c40703f3cf06ce89bb06c6ce2806b7d867069ee059067b72fa061fa5300581c80d054720d70531292b04bc783904ae6e0b048f0e74048598db047c125903e62a92039d8bc80378c9660320e637031d5df902f837d302d6e57702986773028fbc280285c8da0283078001f2ab5901dfc60501701e9d00fba37f00ddacaa0076f4bb00296a2e
  | 7, 1 => 0x1bbca6341bbbfe191ba25f9e1b93fbad1b86d9071b23afb81abab825196e34a2193f3be6193bb1251939b1b31931313f1902c96318b6bc66182d10ee181c0ca3175808f0174963751707ea2216f68584166030cc165ad6cc1652a29715fc2c44153fddbe1506e03e1447746a1413c7f613ecef13137d159a12c987a11297dbf81264e6ce120d0f3e11f60a9d11ea91c511dcad8f11a581a21181aa771164664f112ebfc41116a9fd10fe772e10f3b68d10c2f50510a1ffd610967d6510931955106c29871019a0d00f5ad0bb0f1ed3770ed1cef50e8b8cce0e1cc3380e150fb00d9a56f70d65691d0d279f170ce5a85b0cd582ae0cbe7aec0c9f47c80c2c7cb7
  | 7, 2 => 0x2763609f27568a0e274f2814274327e326c41248269b937e267f747326757cc9260f2fa525fb628a25e1be8e258c272125734d75251ea8fe2514b8ac24e5ae9b24dc2bde244a9f27240fea0123f9879c23f4142323daaaca23b7fcdb2347e6ea233bb58922e8322522bcc22e22969a15227764612264529a222cbc9922290fc921c524e821a9affa21665c9f2123624f20f586b120e5525020cdd00120ae554020a9d5a32086e9f020843979207969141f83d1e61f6981191f39f1401f0ebbb21eb6a00e1e9f194b1e2708db1e16f1201dad68741cb242451cadccc41c9e7c701c7cdbcc1c71e4881c4c32e51c3486a31be5404a1be0f1111bcad3701bc4decf
  | 7, 3 => 0x37e6f41937a11a96375c31ee37127417369c324d367e9fd2366f70bd363a718b360e644d35cbbfa835af86903583c18d355cc055352f1c3334ca49913484a76d347febe2343e582e325712c7323649fd31ee417431b6299731a1089d3195aa1b3151419e3131f056311f0c6e30c1874830be633530b7f1f0305892422fca65242f014c3f2e2d424b2e2d2bb72d9ecf902d83afd32cc663a72cbc209e2ca18c992c70379f2c01baa42b9e37bc2b9b32122b87e9732b7c21eb2b6264c42b03ffa72af239c12ac0ddcb2a9d14172a4ad19a29b9032429517588291c79c228ecd37628d669cb28c9e06028a985ec28a59e02289969d02891e9e228799b522823bbeb
  | 7, 4 => 0x44834c98446036eb44376a154434ab2043f8f18043f2dd6543f2c6d143aee96d438fa48242b6fb4f428bfec14248d2cd4234e40241ded95a41c75c724134ba264128b85840bd809d409158dc408d4e6b407412774062af3140106cb43fe87d793f2abd0b3ef8de9c3ea6761b3ea0d5ee3e663c503e61e7e03e5784fc3e00f6c43da1925e3d6d90453d6c99483d4b42323d1c2b093d16ecf83cd85cd23ca9083e3c94d2bd3c58ab683c57cc1b3b93ae6b3b869eb03b70ac343b3278ee3b1f020e3aee77d83aa8be943a9041623a486f223a382cfe3a292a3239e493de39d503af39baf75f399a680e399419c3395d73d2393e2975390150a338c5309537eb05aa
  | 7, 5 => 0x558beff55503964854e28a3653be990553b5266e5339be9452a1ccf65235187251ca04c751bb157951b27c0b514aed3b5136474e512b010a51133db950677d8e505042a84f7c41694f794c924f071e7b4eec97a34ee7563d4debd66e4dac8f334d7307324d5727714d3882744d2bcbe84cc975b84c87408b4c83a5fa4c7652944c4ac2b94c44d0584bd466e34bbd02394b8457bd4b4d97c54b4b224f4af5abfc4ac1297b4a8ef44b4a426bc84a2d75e248efb45548eba98648d1af4748b5d9e748871e5a4843f1aa480e79b0474ad45246d50fe246aed4444640fdbc461e2d5c460260f146007c0b4596d49d45553f88451750a344faaab544ae9696449cab7f
  | 7, 6 => 0x64e5f84864c7305b648df318644d64b3642f99e06412c20e6400dcad63e0daa363d1d5c9634159c76338a24c630f399962aa4577622ef63a62128d19610c61cd61072352610435f860fa26c460c2b5c860b4ef9f5ffb23d25fe5c8375fc647715f508c135ed797795e99d1705e7703d75e3de3f75e2372055df0cfc25daa32935d7a3f7a5d56e7835d1790475c6a0cde5c2e61f15bb1851f5ba4e5665ba1adaa5b5bdba75b2251ec5aba0e3c5a3f1ea55a25d20559f643b959e3cce559d4896659c09adf59b7fcc05969f0b4594daf655922bc1f5915e22058f9c31958ae9e8f587d24e65815251d5776848c56e763b256996fef567d76b855ef7daf55b2637e
  | 7, 7 => 0x748879d9745a4dc9744efcae7431651f73dba24373d0fb947365936273584d667331495872fb9772726aa883724d347971bb6861718bcff3711f1ab2703e3a6a6fcb7fac6f9f68d36f57ddfd6f4873c36f124c5b6e80cff66e41797c6e295eb96d9deb9a6d898f606cf638bd6ce7c25f6c83dbc66c093b046bea76b46be9d66b6bdbbe3f6b5e28d56b34f9f16b0d7d186abc5bd46a5d6d8d69fc764669e10c5869b55df069a0eef068ab04026884795d681506ba67d40c3f67ad94e767a26e0d679cae2267672dde67536c9b669e58b3669afce266796f1b665459e0661557ee6603dba565f2120965e9496f655ca04e6525cd606510b8e2650594a464fdcb28
  | 7, 8 => 0x84e01c0984c8a231848b61e284890f1c847db29f8425e5d083f759d683c2e8cc82f6cf8d82524c1481fec164817ed132809a223980637ef5800721cb7f6747c67f16c98d7eeb25197edf79a77ecb9a337ebd748f7e77af467e6e4f727e36f1407dd0fff87d7330017d6eff287d5410fd7d31c4957d2cd0197cf9946c7cef37ee7ced29cc7ccd495e7bda27f47b57b72e7b4e4f277b4e07a07b2ffd067b2d3ed67b205a2c7a8ccb7579fecb8879d3a5e379c677c7796f777578fd47d978d1f4b4783066ec77fa99bf77f6f1ec7777657a7759e18376a84197769f796a76684738762e0305761b003275b2caa275ad726b75a5dada750150c874f8af7d74a16c39
  | 7, 9 => 0x9b0f7f179ad3283799ffa31e9983301d98d4747998b01f7f9815cd3297f50224979656a296d2d3fc96c8486896bc2fda96333b3d960e62e59605f6a395faf2c595d1348a95ccbce5958b308f94a3122a946084ed9433ea8c94187d9893e0da41939a99a89322982592ce3a7a92824f8b927c3e889250f5f591ed170d9113a2ba90f2d9f0903d23ea9007f4cb8f744ebf8f42a3bd8ef38f198ec2e2f38e3c77c48e29ea4f8dbc5a878da729cd8d86b0a18d55c31e8d4826ab8d2c90848b910a908b1cc0208aeddcb18abe4a978aa5ebc28a6c67b38a5d4af888c28cba88c276268866b1e787ef607b87ae99df875bae16874c44de86f408bc8622a2d9851d46a4
  | 7, 10 => 0xb7103733b6fca314b66fc151b5f12616b4c678f3b4b74a9ab4523142b3bc974bb2df2d80b27b28f8b17f2de6b10de5aeaf9e9e62af750a15af3dd81dae5f719fadc0bf04ad5428b2acb83545acb2ec70ac9d4b7eac65e7a8abf39abfaaea9c93aab742b0aa102020a9e134e3a9b5e602a9ac432ca8e27163a8ba78a9a7e5a264a7bee307a773e0b1a72b462fa71f529ca6daaecca6b6a45ca639e012a5bfecb8a46bd54ba4466341a29f3795a2991fa6a11191f4a0ef45dfa04f29c09f1c46409f0c4dd99ef5815a9ebc93859e7a1e379dede79d9d6a48e29d1992669d0d0ebd9cde526c9cbc98229c8253ef9c5c3e319c42dfe09bf0e3339bb3cc369b6c9f54
  | 7, 11 => 0xccd5d24dcc77db55cc6645b8cc057ca9cbff5209cbac56eacbac0d68cade76e0ca64c8dbca2c5f04c945605bc861f688c793c55ac715877cc6bcdc0bc66641c7c6291ea8c5e41ea5c5115d2cc49d066ac4567e38c39891ccc391be6cc363542cc3613a05c2f0bd0ec277d0b9c242df56c22af8a0c205c286c184400ec15eef32c0f18e98c035f744bfa98d91bf5c7acabf4cf72ebf027e85bee0b8f1bebb03bdbea80c7dbe555a6cbdd59133bda6d551bd3a3532bd22ef2dbcdce5bcbc708fb4bbfd02fdbb8d5eefbb892955bb34bab4bb24627ebace1b3bbab1a4afb96c7afeb95c7f5eb8e452d3b8a4789eb7d46b43b79fac04b777c4cfb745e89db7411473
  | 7, 12 => 0xe20e9720e1d37476e1c05818e0f4334de0dfee4be09d2e7fe0514c69e02b5e22dfb324b3de45c8d5de2fe626de0dcec1dde3940cdd8dea65dd596074dd50f1c0dbf4f892dbd217b7dba9b9bfdb8828b0db5eba8fdb5d7a1edb57c61adb20dfa7db142462da9c6c3ad9ec8cf9d99360abd969bdaed9575986d9335404d91d47c2d90399e1d8acaa62d71ae9cad661101ed5c28945d4a27a0dd46a025ed3e17c61d3b0f850d3929248d3885ee8d2fd7436d2bc2dadd28a48fcd25c77c2d21a60acd1dfbb6fd1b441cdd15d75bad14d1923d13bd951d0a0df07d02f862bd001ffc4cf8df9eccf22f2e7ce4da72fce442986ce1f6b34ce1955c1cdff90abcd3d5fe9
  | 7, 13 => 0xfd957a82fd3d5f87fc9c3ac3fc70c121fc057249fb86f4e9fb694212fa7a216afa292f47fa195623fa009b7ef9df5379f9968cfbf94dc031f8718d19f847a12df7b4edd8f74ad84df6af565ff662c999f5a6ed2ef578bfcdf48dc47df4574d34f3f58140f243e63ff1ee5b8bf124c0caeefdf988eed712c4ee573222ee3f4de3ee2a3fbaee208f78ee092ebfedc4ae98ece67a42ecd6a87fec184eeeeb28e637e9e99897e9b050ece963a711e7e72bfae74cfcefe6b98251e668c321e485ba91e27f78bfe227e5b4
  | 8, 0 => 0x15ecdf7b15d172871526407d143b447a1416aabb136fccfe1363b45d13172ba711f56dd811aa665d1130462f10fb98ac107bd7e21069f2810fe2df3e0fd78a7a0fc3b1df0f3fa5900f0eb80d0f011b9a0d7d6c860d35e4690cd5cba30c773f860c5d09e50c0d30c80bfe0a830ab35a530a944c7d0a7b81a90a39349c0a1fa6d6090539cd08f35af208acfdab089092cb083550080833f08107db97c807c4f17b06e1b524069910f8068a02260636a78e05dedabf053879fc04f8aa720430c5bf0428183103b7b6530335e21d033360f9031a46c5029f3d03025d084f02364b0c020738450164f91b0149a9e501203cb5011ae94c0079ee1b0028e6e600274461
  | 8, 1 => 0x360b263135758c3a3517af4533c6600131579351307e3de22f6adf782ee480802e4d59812dbc729b2d8fa4172d894d6e2d8692982d0125432c70379f2c1b908a2b6edaf12ad765462aa02e0c2a709c152a4383fa29cf964b29c1469029a87ee2292cd5a028e43b1e281f543527b71d74279654aa2770017727561ea925665dad254a64ef24ebbc0224b7414724582c8423d66c012337f35b22a83ace224ab5592227758f22081eaf2161c55120d53b2f209f6777207588742073dbac1f233dd11e1533201da0ad9c1d6cc1251d2594431cca14431c726da01c4f9d401afe2ed51a69146e19cec22119adf71318f69717188bc8eb17beeb9216bebe4f165c0719
  | 8, 2 => 0x4fb656414f7b8cff4f47666b4f23b3f54ee79c974ddd2f934db846f84d654bd94d1f0d0a4c976bcf4beff0934bc1e32f4b77e89b4b4f885c4b1a6c944a558d764982a83a491ea3b24917934748729a874827f46a47e213974795521e4732c7a146710d20460f7327455186bb454ab35b451c491b44618ebc44474d2343baff44437784f0431932434273a13c41f4466341ce8a6741a5e610416d3a76411db98440bb7374404f1c0b404bf1993ed6458a3e95daab3d6e44253d5b38783d4653de3d421e443caadeff3c6a999e3b256fed3ae53f653ac240543a5d6d8d3958a0f338e1339038bf936638b598033828b640375cae6736b8da2f36703f8936650291
  | 8, 3 => 0x6ce1db266c3fb0cc6bdfc9916ba28d866b6945db6b0d7d186aad1ab569a020e96905f1de68f2e2c1687be4eb676cf9c5670c27f9658d4dec653f8376650d018564bf7039649c97a1645167ba63e0daa363794d07632cf898630cd1b062e4a8246256236e61ef8f45615cecf9611f4c9560e283725ffebdc45fe8db155faa0f485f9c88fb5f09e6af5f0070025e2929975d2578a05d17af7e5cd9d4965ccd19515bbbe13e5b104e755ad63cb15abc8ed05aaf22835a85d80d5a659f5158d3deb9586cdc5d581bad715709eed657071c3856cab362554b873754acda40547a381d536d36bc53166aa952f4ce4052d9dbb35259d3f651e4efb55146eedb4fd86023
  | 8, 4 => 0x887fc317873abcfc866762fa862c0e78848e733984515c6283a7510f8389f4fc832de15682b4986e81a96b4a813494a08059a2527fd0a08c7f4e6f717f3218677ee8f9c37e29b6107e1902957dbe67387d0011627cd1c3137bf5a68f7be224367b4f81ea7b0410d47abae5c17a7d51517a72d5957a00961c79fcbc39796de2c77922f37978bbf1df789c2ad678684b4e781bbe8877cf2def775fe21d770394487610422375ae762f7506df3b744b2fc67433b9e773fcdb2e73f5bfea72e473be726882b6724d347971e3484c709f29e0709007b36ffad4406ff842d26fefbffa6fe334a96efb5b9c6e9f6f316ddf9bf86dd143dd6d9071996d5aa46c6cf77b1d
  | 8, 5 => 0xb359fd8cb2eae545b2d8015db270e6dfb1835a13b0ba412eb011af5cafe6373aae42d19aadbaaf93acf61d51ac0707d9aa8f5ebaa7451c10a707e295a6cdad9ba6c36e48a69ea38aa44f8f04a2dc573ea1227608a0c06308a0580e3aa0486adb9fdffdca9f665d639f0c4dd99e6b37349e57715f9d7dd3be9d74f3089d5b548d9d1eedb49b2729919af4a6149a89a54c99901fe5980b978696bfd52d95ccbce595a5e402941c9e3293676f2d92e0a5cc925af4c592251e7691bc48de913f15cc90ccaa01904481bd903a07b58fd5b8278e8a72468e6174548dbb17a38d0644538c1c3a878bd5dd3d8b313f378af104c38abc432d8a98fbfa8a59084f8a31c075
  | 8, 6 => 0xdff6d8e6dfdc66f4df632782df333469ded08536dcdb46dbdb9cc1d4da67937ed9ce1a0cd92f797bd8a058a1d6d9413cd58cc4afd382f9b6d303e22ad2ef6187d2ef3c3dd220727dd2093797d0a58c92d0a04b2ccfa4cb5dcee4c0d7ce2f4783cdfdc547ccaea0ebcbd296edcacc134fcaa8a944c8b37184c74fc98cc5b466f5c5abd254c5a4c6f9c567de5cc401c7bcc397ce49c35f9b58c35c2706c2838668c24a4dcbc1a17268c188a4c0c0b1d38bc01f313fbf604b5fbf258e37be9151c1bd930d4dbd29a123bcfc50b1bceb6dddbca76cc7bc61b383bc493651bb892955bb73ec4eba7e2584b91526ddb7f3667ab7687b7fb6e81122b3a73663b36f1e86
  | 8, 7 => 0xff27f417fea82cddfbb7c077fb8c9ad2fab63cc8f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f589f083f4ea3e47f2d80fa1f0cb414af0c94cbfef56e089edc22ff3eb6e52dfe9c11186e98d012ee7d9c208e7ab06f8e7a23e5ee7484ecae6c9add1e6b6c017e60659a2e4fa4eb6e45009ede1b418c1e02ff8c6
  | 9, 0 => 0xf1b3c92fbe137c31b2f317faac905a35a71f529ca31aba409222e7707b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83d421e4431caa44b2eaf1240227957f715d5932113753dcd12859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2a117180455000000000000000c251526440400
  | 5, 0 => 0x30905899101000344e88084a000000000000003000242022a6004035499351000004e8808a9800000000040102000000000000200000d404480c008a0800718000000000000010000000000003094349910100000c222a409800019c10115300000006a0804080000040350812128a932202000000000000001000006a0804080045040028c02120f132202000001e10115300000000000000200000001004080000000200812740e1010940000000000802040000000000004000021a20102100d5264d4400
  | 5, 1 => 0x10109450c01422e3008aa000000000040102
  | 6, 0 => 0xc20600100d9450c000000000070818001e1000e30000000000000020000115038800000012a201020000010016200002124c8806000000000000004002031a0b18000000100d520400080c482c60000000402548100000000000008000046440204000006a880408000000000000c00000aa0210200000000000030000000000002000000010040800c001c429800001e2644030000000000000020027440048c00006a0806a9800000e1001230000000201aa408000000000000c0005232201800000000000001
  | 6, 1 => 0x23a4c88060000000000000040000000000018000010012200000000b0804080000114100810008e9a820180000000380420400000000222060027440424c00000f08005180000001000e2040002cc2102600000000000000c00000000508180000054402040021ac010a6000007840028c00000020220102000001001620400000000000020035499350c00004a880849800000000000001000808621a6000010012434c00000003420102000000000000100000000000020005919100c000000000000010000000000001
  | 6, 2 => 0x142060007840028c00000022a2010200004029013000003c2002c600000000000000c00000248a9000011960085300000000b0084080000016100810000032a20102000000684020400008c082c600000000001840c00000806a1020019d35040300000008a10a4000003840424c0000001822010200000101152000000000080204000000e1008100000000200810000000000003003b2202286000004980214c0000000800b102001151010930000132202286000000000000004004e8804a9800000e1000a300
  | 6, 3 => 0xd0804080004840424c00000000000001800400281630000000000000060004840028c000000000000008000000040102000000000000200000d404480c000000009081800000684020400000000000020000012010810000000807102000001001220400000000242060010190058c00000000000000800000000e1030002c4c880600000004045080000000086a90200016610813000023a6a080600001000e058c0000202326a18000000254402040033a2002c600000000000000c0000000200810000010016204
  | 6, 4 => 0x23a428086000026519100c0000000240210200000000401020022a0d0806000003919100c0000000806a9020009d1010930000000000000060064440058c00000b132201800004004816300000006a880408001010d424c00002001c0b180000000004010200000000000060000040058810002021886980000000001110300000000000020007840058c0000c40806a98000000000111030000000000006000000004840c000002c20102000000004010200000000802040000000000004000f0800b1800010110016300
  | 6, 5 => 0x802040005840048c000000008071020000000000001003928c880600000000000000c00000342010200000100162040003c20212600000000000000c00002128a100000000000000300000000000020045440028c0000000000508180000038402040038a8a80860000000400488100000000000008000000006103003aa8c880600000000e1008100000182201020000000000002000800502c600000000000000800c201c40980000000004010200000ca88040800000001004080000000000008000004840204
  | 6, 6 => 0x4000010d1008100000034201020001a1010930000000000000060010119350c000000080091020009d1010930000080c6a126000005984204c00000001c2010200040454163000000020024400001001a350c0000071322018000000000000030000000000006000000004840c006a9326a1800000000000001000000000000200000950108100000000000008000025440204000002002c400000000004440c00c48800b1800009d101093000003c2001c6000000040254810002023207180001c143440300
  | 6, 7 => 0x2002c4080010099350c0000000000000180040424163000003c20024600000000000000c00c08800b18000119100d53000000000000006000000002840c00000240210200000000000010000000080204000000e10081000000806a9020001626440300002024c880600000004005880000ce9a8201800000e1000a3000020207080600000004035481000000000000180000101152000022a20228600004341a100c0000ec8808a180000000000e103000000d08040800000000000040007080051800000004840204
  | 6, 8 => 0x20027440424c000005080091800000010016200000006a022406001018d058c00000b3084098000000101152000000000080204000000003840c00000800910200000100d52040002c4c8806000007899100c00000000000001800000000a10300000000000060067440058c0000000048a9000001226440300000800702c6000043440028c00006a0806a9800000000000003000800901c60000000121008100000000000008000001095204000000000000400001151008000000000000008000000040102
  | 6, 9 => 0x802040026440450c00002001c0b1800009d100953000002c20024600000000004840c00000000000080000000401020000080880408000000000000c000f080849800000036040204000000000c206000004004881000000000000080000000000010003c20014600000000a4508000000080091000000003840204000808682c600000000000000400000342010200000100122040000000080204000018445480000c222a409800004036514300000002002c4080005840048c0000e6a32201800005c60115300
  | 6, 10 => 0x1c2021260000000001004080000000000018000010016204000002002c400000000004840c00001b020102000000000000300000201aa408000000000000400002182010200000000401020000000000002000011910081000000000000200000100122000003c2002c6000045499100c0000000000888180040039153000023a070806000000040048800000012a2010200000058402040000000000002000000000000c000000005081800002544020400000000000020005899100c00000002c201000000000040102
  | 6, 11 => 0x80c882c600000000010040800002322010200000254402040000000000008000000000000400000002008100188100d5300000002002c400000000000000c0000080051000001e10016300000006c8804080003899100c0000200248a980000001000e204000808482c600000000000000c000000000000800001010d2040000000000002000000000000400000806a10200000101152000000000022206000000000000400000804a902000400281630000000000000060000040450800000b080091800000003840204
  | 6, 12 => 0x804c9a86000043499100c00000022820102000161000a30000000200244080000040048800008a8808a1800009d10109300000000b0804080010195424c00008681c201800000000000001000002012a408000000000000c00000000000180000100d5204
  | 7, 0 => 0x40058810000003420100000000000e103000000002c208000000001840c00001a82010000000434402000000000000006000000000000c000010a0210000000000401040000062808400000000004440c00000800b100000000000000300000c2102400000000000000c00000000000080000000000040000000000006000000000000c000000c8490000000000000030000000000006000000000000c0000000000000000000000002000002021a400000000000000c00000000b0800000000004104
  | 7, 1 => 0x6000000000000400002326a100000000684020000000000802080000000000004000000000001800000000a1030000000000002000000603880000000800b10000000038812000000000000002000000003840c00000002008200000000000000000000024206000000002840c000000020082000000000e104000002002c400000000004840c0000000020820000006881200000008a82c400000000004440c00003008a9000000030440200000000008020800000000000040000000090800000000000002
  | 7, 2 => 0x22206000000203880000001322010000000350112030000000000006000000e40480000000004a882000000000000400000ca88040000000000000040000000030818000000000000000008aa28400000004045480000000000000180000000000010000000080208000000000000c000000442900000000000000200000090804000000040058800000000020081000000380a200000000000000600000040588000000000000018000006840200000000121a400000000000000c0000000000018000006909200
  | 7, 3 => 0x142060000000100408000001c2010000000000000030000000014206000000e214800000000007081800001001620400000c082c400000004002880000000000508180000000000000000000000006000010501081000000000708180000000021040000000000006000000000000800000000208200000000061030000001024400000000002840c00000800b1000000010012204000000000000600000000104100000000000000000010016200000000000000600000000000040000000000008000000000004
  | 7, 4 => 0x22206000000000000c0000000000018000032440200000004c880400000000000000c0000000000018000000000001000000000c2060000000000010000030840900000000000a1030000000000004000004002880000000000000180000434812000000000022206000001210080000000800710000000610812000000020212400000000e10080000000000000180000101152000000000000006000000000000800001326a1000000042416200000000002420600000040588100000000000020000010012200
  | 7, 5 => 0x1c206000000000000c00000000708200000000121040000000024206000000004840c00000000908180000000000030000000000006000000002840c0000000000018000010012200000004c8804000000000100410000000008881800001001620400000c2102400000000001041000000000000180000000000010000000000000000000e0588000000308409000000000000003000000521a400000000001041000001a86a9000000000040102000000001c208000000000000c000000003081800000480e200
  | 7, 6 => 0x2002c400000000a1008000000000030818000000000003000000202c400000001202880000000000908180000000000010000000000000000000004440c0000000000008000000000003000000000000200000000384100000000090818000000000000000004c808400000000000000c0000000030818000000006103000000710a400000010121480000000000000000000068402000000000000002000000000000c00000000508180000000000030000009102400000000001840c0000000000010000003804200
  | 7, 7 => 0x1014400000000004440c00000002008200000000000010000000000006000000004840c00000000908180000100d5200000008a808400000000010041000000002008100000264402000000000000002000004005880000002122010000000000401040000000014206000018420480000000000888180000000111030000000080204000004003881000000806a9020000036514200000000008020800000403548000000080849000000000016104000000102440000000001004080000014201000000000000001
  | 7, 8 => 0x1c206000000004841000000808690000000204402000000000000002000000000000c0000024201000000000000001000000000000200000024248000000000020820000026440200000004282c4000000040028800000008007100000000000e1030000000000002000000010041000000808a100000000000a103000000001c2060000000048400000032a2010200000048852000000007080408000000000000c000000000001000000000e1040000000000008000010d058800000008007100000000000e103
  | 7, 9 => 0x2000000001840c0000000000008000000000001000000702c400000004005880000000000908180000254402040000000008208000000000000c00000240b10000000038402040000000000004000004004881000000002008200000264402000000000024208000008541480000000808a100000004644020000000c2102400000000004840c000000009081800000000a103000000001c206000000e1008100000000000020000000000001000002001c400000000000000c0000000090818000026440200
  | 7, 10 => 0x200000001004080000000000000000000012100000004c880400000000000000400000000708200000100162000000000008208000010901080000000b28a1000000000012104000002012a400000000004840c00000000b082000001000e20000000000082080000000100410000000000001800000001110300000090084000000000000000000000c4090000000100162000000000008208000000004841000000000000080000000000020000000080208000000000000800001328a1000000000000003
  | 7, 11 => 0x8280840000000990108000000000000018000025440204000000001c206000000000000c00000b26a1000000003804200000002002c40000000991008000000000000018000032440200000002002c400000000004440c0000000000018000004840204000002021240000001191008000000000000018000000004104000000708040000000121008000000080869000000000816200000000000c206000000000000c00000000508180000000041020000000000004000000000000c000001c8a9000000000040102
  | 7, 12 => 0x20212400000000000000c000008009100000000000000100000c010a400000000000000c000010a0b1000000000000003000000000c2060000040038800000020a021000000000000001000000002420600000000000100000080091000000000040104000000d0804080000000000004000000002082000000000000200000c2102400000000000000400000000708180000048402000000000022206000000000000c000008009100000001000a200000000000c20800000000484000000000088818000015404200
  | 7, 13 => 0x6c8804000000040028800000020220100000001010c200000008a90a400000000a0588000000014201000000000000000000000022820000000404548000000000090818000000000003000000902c4000000000000004000002c2010000000000401040000000000006000000e42480000000242010200000000000020000000014206000004043481000001020b100000004644020000000c210240000000000000000000000070818000000040104000002001c40800000404508100000132201000000010012204
  | 7, 14 => 0xc00000248a9000000000040104000000000000600000000384100000000090820000021404200000002001c408000000205880000000000000180000424162000000000000006000000010041000000000308180000000000040000040880400000004004880000000002008200000464402000000000000002000001a10080000000000000200000000000000000000080208000004043480000001a82010000000000000040000000022206000000010040800000004a8820000000040102
  | 7, 15 => 0x6000000000000c0000000200820000000000000000000000000400000400388000000000000018000000040104000002001c400000000000000c00000002008200000068402000000000000004000000002840c0000080869000000000016104000000000000200000000000040000000000018000000016100000006a08040000000000000000000000000018000000000001000002002440000000d9100800000003440900000006544020000000000802080000040454800000003420100000000000e103
  | 7, 16 => 0x222060000099100800000002c4090000000610812000000000014206000000001840c00000004a882000000000610300000000000020000040058800000001c201000000010012200000002002c400000000000000800000800510000000000000030000000022206000000004440c00000000000080000314042040000000000002000000010041000001322010000000000401020000020024400000000004840c0000000020820000000011103000000000820800000121008100000000030818000000040104
  | 7, 17 => 0x14206000000000000c0000000000018000026440200000002021840000000403548000000000000018000000095104000000d080400000000000000400002022010000000264d42000000000000008000000010041000000140b1000000000040102000000000000600000002544100000000000000000000000003000008aa2840000000000084100000080051000000000000000000000721a400000000004840c00000808490000000000000030000000000006000000000000c0000000000020000010012204
  | 7, 18 => 0x24206000000003840c00000002008200000000000030000000080208000000000000800000800b1000000000000002000004a88040800000991008000000000000018000000000003000000001420600000c110080000003004290000000264402000000000000006000000e100800000000009081800002644020000000000000060000000008410000001c20100000000000a103000002002440800000d435480000000000000180000038122000000000000002000010501080000000804a9000000000011103
  | 7, 19 => 0x4000000000000c0000000070818000003840200000004c880400000004004880000000800710000000000000010000000004208000004025480000001b28a10000000000111030000000000002000000000000c0000080071000000000000003000000012a2080000000058400000001420100000001010c20000000c682c4000000040058800000002a201000000000000000000006c88040000000000104100000000000018000004840200000000101c40000000000000100000000000018000000012103
  | 7, 20 => 0x12a208000001210080000000002008200000000000000000000000006000000000001000002326a100000004644020000000c010a400000000000000c0000080869000000000000003000000102440000000c501080000001a8201000000010016200000000000c208000000002840c000012a201020000025509200000000000c208000004005881000000040510000000000401020000000000006000010c43480000000248690000000000111030000000080204000000002840c0000000200820000025440204
  | 7, 21 => 0x52024000000040058800000001c20100000000000a1030000000000008000004004880000000800b1000000000000003000000102c40000000400588100000300429000000006840200000002022a408000005945080000002322010000000000000040000000004208000000e42480000000008a8800000000000002000000001c20800000000000080000232201020000000000002000002002c400000011542480000001328a10000000350402040000000022206000000e0288000000232429000000065440200
  | 7, 22 => 0xc20600000d9100810000030840900000001000e200000000008020800000404248000000000000018000000000000000000702c400000018420480000002326a100000000000e1030000000000006000000000000c00000808a90000000000000030000000080208000000000000c000008005100000000000000200000000000060000000058410000012a201020000004840200000006c880400000018420480000000aa0210000000164d4200000000a88040800000060288000000000000020000000000001
  | 7, 23 => 0x8082c400000000000000c000000000001800000490920000000201aa4000000040430810000003420100000001000e200000008c880400000000000000400000140b1000000000002104000000901440000000000000080000000000010000046440204000004a880408000000001840c0000000000018000006840204000000a88040000000c9100800000008005100000001011420000000000802080000099100800000000000001800000000a103000004c88040000001900588000000000000018000000114100
  | 7, 24 => 0x2001c400000000010041000000800b10000000264402000000000014206000000003840c0000000090818000000000002000000000000600000400388000000000000018000000816200000006c88040000000000000040000000000018000065440200000000d08040800000001004100000080849000000006840200000002022a40000000001004100000000200810000000004104000000001420600000000000080000000000010000000000003000002022a400000001a1008000000000088818000002816200
  | 7, 25 => 0x2000001a100800000020220100000000000e103000000000000200000400288000000000000010000000000003000000000c206000000010040800000800510000000100122000000000080208000019105880000000240b10000000101092000000000000008000009910080000000000908180000009152000000020228400000010d42480000000000000200000000000010000000080208000000e05880000000000b0820000000000003000008621a40000000400588000000000000008000000040102
  | 7, 26 => 0x8020400000400588000000000200820000000012103000000002c208000004002880000000800b1000000004840200000008a814400000001a10081000000000000000000000401040000000000004000000003840c000008086900000001000a200000000d080400000000000000c00000800b102000000000610400000648804000000040028800000001c20100000001010c200000000502c400000004003881000000000000080000000401040000000000004000000004841000000000b0820000010012200
  | 7, 27 => 0x200810000062416200000000d080408000000010041000000804a90000000000951040000000022206000000000000c00000800b1020000000040104000008c81c400000000000000800000800b100000000481620000000000000040000040424800000008009100000001000e204
  | 8, 0 => 0x4000000000000c00000008288000000000000030000000000006000000000000c00000000000000000000000030000000000008000000002840c000000003081800000010c1000000000000000000000000000c00000000000180000000041000000000022206000000000000000000000000080000000851000000000000008000000000000c00000000000180000000000030000000000004000000000000c000000002080000000000000200000000242080000000100410000000000000800000000a100
  | 8, 1 => 0x2c200000000005440000000000000180000000121000000000000006000000000000c00000004288000000000811000000000000006000000001840c0000000200800000000000004000000002c200000000010040000000004a88200000000000030000000000006000000000000c00000000508180000000c1100000000000000600000002144000000000608800000000012103000000010a200000000000000c0000000070818000000000001000000000000600000000384000000000000018000000012104
  | 8, 2 => 0x1c206000000000000c000000000002000000010d1000000000000006000000000000c0000000000000000000000003000000010a20000000003504000000000000018000000016100000000000c206000000025441000000000000080000000000040000000022206000000001040000000000000200000000951040000000000006000000000000c0000000090818000000000003000000002420000000000384000000000000008000000000003000000012a20000000000384000000000000018000000000000
  | 8, 3 => 0x2c200000000000000c00000000000080000000000030000000000008000000000001000000004288000000000021000000000000006000000000840000000000000200000000000010000000000006000000000000c000000000000000000000000300000000000080000000100400000000002080000000000e1030000000000006000000000000400000000508180000000000030000000024200000000000001000000000000180000000000030000000000006000000004840c0000000200800000000040100
  | 8, 4 => 0x6000000000000c00000000108200000000401000000000000006000000000000c00000000000180000000811000000000212200000000003840000000000000180000000041000000000000000000000040440000000000000000000000000030000000014200000000000000c00000004a88200000000121000000000080208000000000000c00000000000000000000000040000000004200000000020440000000000b080000000000e1000000000000006000000000000c0000000090800000000012103
  | 8, 5 => 0x4208000000000000400000000508000000000021000000000000006000000000000c00000006a8800000000000004000000000c206000000003840000000000108000000000851000000000080208000000000000c000000040880000000000000300000000042000000000100410000000000001800000000e10300000000802080000000254410000000020080000000000000300000000000060000000054400000000000000000000000a100000000022820000000001004000000000020800000000000003
  | 8, 6 => 0x80000000424400000000009080000000008110000000000000060000000450400000000000001000000000000400000001022000000000058400000000000001000000000e1000000000000002000000000000c00000000000200000000161000000000004200000000010040000000000000080000000000030000000000002000000003840000000000000200000000000040000000000008000000042440000000008a8800000000000004000000000000800000001004000000000050818000000115100
  | 8, 7 => 0x14200000000002840c000000001080000000000e1000000000218200000000000000c000000062880000000000e1040000000000004000000000000c0000000000018000000040104000000000c206000000001841000000000000200000000161000000000000006000000000000c00000002008000000000000000000000000000000000000000c000000008881800000001210300000000142000000000000010000000040880000000000a103000000000000600000000000080000000050800000000002100
  | 8, 8 => 0x800000000000080000000090818000000000002000000002c200000000000000c0000000000020000000101100000000001420000000000584000000000000020000000000004000000018220000000000484000000000000018000000040104000000010a200000000000000c00000004088000000000000030000000000008000000010040000000000708180000000000030000000000000000000000841000000000b08200000001051000000000192200000000000000c0000000000018000000085100
  | 8, 9 => 0x2c208000000035040000000004288000000000000040000000004200000000000000c00000000000200000000401040000000080200000000043440000000000000200000000000040000000000006000000003840c00000000000100000000161040000000202200000000000001000000004088000000000951000000000080200000000004840c0000000000010000000016104000000002c20000000000544000000000000018000000000003000000000420800000004244000000000000020000000012100
  | 8, 10 => 0x800000000584100000000050800000000040100000000000000600000000584000000000000020000000016100000000000000600000001004100000000020800000000000003000000022a200000000000001000000000000180000000000030000000080208000000005840000000002008000000000000020000000000006000000000000c000000000002000000004010000000000000060000000058400000000000002000000000e103000000000420000000001004000000000000020000000016100
  | 8, 11 => 0x80000000354400000000084880000000000000200000000000040000000058400000000020082000000000a1000000000000006000000004440c00000002008000000000061000000000000004000000004840000000000000180000000111030000000004200000000005841000000000000100000000c9100000000001420000000001004000000000090800000000000003000000001c2000000000000000000000000001800000000000000000000000000000000048400000000000001000000000e100
  | 8, 12 => 0x2c200000000010040000000004a882000000000e1040000000024208000000000000c00000000000180000000000030000000228200000000002840c000000042880000000000e104000000001c200000000000000c000000086880000000001210000000000222060000000028400000000000001000000000e1000000000000004000000000001000000000000000000000401040000000000008000000003840000000000000200000000d510000000000000040000000058400000000000001000000000e104
  | 8, 13 => 0x1c20800000000000100000000090820000000109100000000002420000000000384000000000090800000000012100000000000000600000000484000000000050800000000002100000000000000600000000584000000000648800000000002104000000002c2000000000048410000000084880000000000e100000000000000000000000000000000000000010000000000002000000000000400000000000000000000200800000000000003000000012a200000000004440c0000000000010000000000003
  | 8, 14 => 0x9082000000000e1000000000024200000000002840000000000000100000000121000000000000008000000001840c000000000002000000000e100000000001c200000000043440000000000000000000000000030000000024200000000045440000000000708200000000021000000000000008000000010040000000008688000000000d410000000000000060000000000008000000000001000000010c100000000022a20000000000084000000000000020000000000004
  | 9, 0 => 0x6000000000000c0000000000000000000000000000000000000600000000000000000000000018000000000000000000000000000000000000000000000000018000000000000000000000000000000000000100000000000020000000000000000000000000000000000000100000000000018000000000004000000000000000000000000000000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_88 roots_88 4 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 380 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 380 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 596 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 596 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 276 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 276 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938461268210075778378891264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100231__k11_aux

theorem PEqualNP.Outside.V_meta_100231__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461268210075778378891264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461268210075778378891264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100231__k11_aux.upper, PEqualNP.Outside.V_meta_100231__k11_aux.lower⟩
