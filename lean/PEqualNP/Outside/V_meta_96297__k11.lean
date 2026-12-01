import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96297__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x135f37ff575f77ff135f37ff575f77ff135f37ff575f77ff135f37ff575f77ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x575f777f575f777f575f77ff575f77ff575f777f575f777f575f77ff575f77ff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x373f373f777f777f37ff37ff77ff77ff373f373f777f777f37ff37ff77ff77ff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f3f3f5f5f7f7f5f5fffff5f5fffff1f1f3f3f5f5f7f7f5f5fffff5f5fffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x333f3f3fffffffff33ff3fffffffffff333f3f3fffffffff33ff3fffffffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x131f373f575f777f135f37ff575f77ff131f373f575f777f135f37ff575f77ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (46, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (43, 35), (53, 37), (46, 38), (47, 39), (55, 39), (43, 41), (43, 42), (46, 42), (58, 42), (46, 44), (47, 45), (61, 45), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (55, 54), (62, 54), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60)]
def r1sG : List Nat := [11, 21, 15, 23, 11, 11, 15, 29, 15, 46, 21, 23, 27, 21, 23, 27, 29, 27, 58, 29, 31, 62, 43, 53, 46, 47, 55, 43, 43, 46, 58, 46, 47, 61, 53, 58, 55, 59, 53, 55, 62, 58, 59, 61, 61, 62]
def r2sG : List Nat := [3, 5, 7, 7, 9, 10, 13, 13, 14, 14, 17, 19, 19, 20, 22, 25, 25, 26, 26, 28, 30, 30, 35, 37, 38, 39, 39, 41, 42, 42, 42, 44, 45, 45, 49, 50, 51, 51, 52, 54, 54, 56, 57, 57, 60, 60]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe38c501c
  | 5, 0 => 0xde8a89dbd7f8cb99cd40b6d9a0b2e0ed9af7f9568c6295d95a0813573892b9ff2ec9c2c9
  | 6, 0 => 0xee12c54ddcc8f24bb749d50ab03b1c5f69904ec95a081357481af5713e51fe3b0566de44
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ffffffff00000000cc00cc00cc00cc005555555555555555ffff0000ffff0000f0f0f0f0f0f0f0f0cc00cc0088008800aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff00ff0000000000ffffffffff00ff00aa00aa00ccccccccccccccccffffffffaaaaaaaa0000ffff0000ffffcc00cc000000000033ff33ff33ff33ff
  | 0, 2 => 0x3333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x31140e51b44c02ac622814c22814a311520530c404298622814623940a6188a45
  | 6, 0, 0 => 0x6f1300e658de26018c378810633c4c0298c37898060186228146f130e0630de26118c3130a06
  | 7, 0, 0 => 0xc3789806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9ee7fd900803fffffe402009ca7edda4dd6308e1240200fff912fff22b9d7a7b96fce9ca7edda4dd5cf71edbfdff
  | 0, 1 => 0xfcafedfe4fd4000001bfdfffcafedfe4fd67b9ff76db7dfffffffffffc001bb4003759ca7ed9008018d604896c8a
  | 0, 2 => 0x184600892482
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6e1dd000003fffffc000000001c0d80c833c8f13e6320fff000fff0031c387b863ce0001c0000000c370ec19cdf
  | 0, 1 => 0xf80fe0fe0fc0000003ffffff80fe00603401b877765b2dffffff06737c003ffc003ff0001c0000003fff8fc9fcdf
  | 0, 2 => 0x3e478889a4d2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (71, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (79, 77), (93, 77), (79, 78), (85, 81), (87, 83), (91, 83), (85, 84), (87, 86), (91, 89), (93, 89), (91, 90), (93, 92), (95, 94)]
def r1sG : List Nat := [11, 21, 15, 23, 71, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31, 71, 75, 71, 85, 71, 75, 75, 79, 93, 79, 85, 87, 91, 85, 87, 91, 93, 91, 93, 95]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30, 67, 67, 69, 69, 70, 73, 74, 77, 77, 78, 81, 83, 83, 84, 86, 89, 89, 90, 92, 94]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd08ffd0af93e2f93e5d6f9dd6f9eadaf7adafdfffffffffffffff00010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83e0c639cc639ea5a53a5a5d19daf19dbffffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(11, 3), (15, 7), (71, 7), (11, 9), (11, 10), (15, 13), (15, 14), (46, 14), (43, 35), (46, 38), (102, 38), (47, 39), (103, 39), (43, 41), (43, 42), (46, 42), (46, 44), (47, 45), (71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (75, 74), (79, 77), (79, 78), (110, 78), (102, 98), (103, 99), (107, 99), (102, 100), (103, 101), (107, 105), (107, 106), (110, 106), (110, 108), (111, 109)]
def r1sG : List Nat := [11, 15, 71, 11, 11, 15, 15, 46, 43, 46, 102, 47, 103, 43, 43, 46, 46, 47, 71, 75, 71, 71, 102, 75, 75, 79, 79, 110, 102, 103, 107, 102, 103, 107, 107, 110, 110, 111]
def r2sG : List Nat := [3, 7, 7, 9, 10, 13, 14, 14, 35, 38, 38, 39, 39, 41, 42, 42, 44, 45, 67, 67, 69, 70, 70, 73, 74, 77, 78, 78, 98, 99, 99, 100, 101, 105, 106, 106, 108, 109]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffe10ffe03e4f8bebfbe6f9de7b9bfffffffff9d9ef9e5ffffffc1404
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc03e0f83e0f8c639cc7b98c7d6cdfd78d8a78e4bfffffc0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

namespace S_119
def pairsG : List (Nat × Nat) := [(21, 5), (23, 7), (71, 7), (21, 17), (23, 19), (21, 20), (23, 22), (53, 37), (102, 38), (55, 39), (103, 39), (53, 49), (55, 51), (53, 52), (55, 54), (118, 54), (71, 67), (71, 69), (85, 69), (71, 70), (102, 70), (85, 81), (87, 83), (85, 84), (87, 86), (118, 86), (102, 98), (103, 99), (102, 100), (103, 101), (117, 101), (117, 113), (118, 114), (119, 115), (117, 116), (118, 116)]
def r1sG : List Nat := [21, 23, 71, 21, 23, 21, 23, 53, 102, 55, 103, 53, 55, 53, 55, 118, 71, 71, 85, 71, 102, 85, 87, 85, 87, 118, 102, 103, 102, 103, 117, 117, 118, 119, 117, 118]
def r2sG : List Nat := [5, 7, 7, 17, 19, 20, 22, 37, 38, 39, 39, 49, 51, 52, 54, 54, 67, 69, 69, 70, 70, 81, 83, 84, 86, 86, 98, 99, 100, 101, 101, 113, 114, 115, 116, 116]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [131354981631237]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdc35840c
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aacc00cc00cc00cc0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2358d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb3f5bd756fffff8504ffe10ff80fc3e4fafbfffffffff6e9ef7effb3f5b8504
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30f59d756fffff0000ffc00ff80f83e0f878c739ee7e72e8671e9f30f590000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(46, 14), (58, 26), (62, 30), (46, 38), (102, 38), (46, 42), (58, 42), (46, 44), (58, 50), (62, 54), (118, 54), (58, 56), (62, 60), (102, 70), (110, 78), (118, 86), (122, 90), (126, 94), (102, 98), (102, 100), (110, 106), (122, 106), (110, 108), (118, 114), (122, 114), (118, 116), (122, 120), (126, 124)]
def r1sG : List Nat := [46, 58, 62, 46, 102, 46, 58, 46, 58, 62, 118, 58, 62, 102, 110, 118, 122, 126, 102, 102, 110, 122, 110, 118, 122, 118, 122, 126]
def r2sG : List Nat := [14, 26, 30, 38, 38, 42, 42, 44, 50, 54, 54, 56, 60, 70, 78, 86, 90, 94, 98, 100, 106, 106, 108, 114, 114, 116, 120, 124]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [139081745829390]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4e99b9ff
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155555554000000015555555400000002222222222222222222222222222222255550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222200000000222222220000000055555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x346a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffa39f46d735befadef6bdffffffffffe410
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc1ff81b7e77ff839f06c7358e7a4af69d1b40778fffe000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (71, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (46, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (43, 35), (53, 37), (46, 38), (102, 38), (47, 39), (55, 39), (103, 39), (43, 41), (43, 42), (46, 42), (58, 42), (46, 44), (47, 45), (61, 45), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (55, 54), (62, 54), (118, 54), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (102, 70), (75, 73), (75, 74), (79, 77), (93, 77), (79, 78), (110, 78), (85, 81), (87, 83), (91, 83), (85, 84), (87, 86), (118, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (102, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (107, 105), (107, 106), (110, 106), (122, 106), (110, 108), (111, 109), (125, 109), (117, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (122, 120), (123, 121), (125, 121), (125, 124), (126, 124)]
def r1sG : List Nat := [11, 21, 15, 23, 71, 11, 11, 15, 29, 15, 46, 21, 23, 27, 21, 23, 27, 29, 27, 58, 29, 31, 62, 43, 53, 46, 102, 47, 55, 103, 43, 43, 46, 58, 46, 47, 61, 53, 58, 55, 59, 53, 55, 62, 118, 58, 59, 61, 61, 62, 71, 75, 71, 85, 71, 102, 75, 75, 79, 93, 79, 110, 85, 87, 91, 85, 87, 118, 91, 93, 91, 122, 93, 95, 126, 102, 103, 107, 102, 103, 117, 107, 107, 110, 122, 110, 111, 125, 117, 118, 122, 119, 123, 117, 118, 122, 123, 125, 125, 126]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 14, 17, 19, 19, 20, 22, 25, 25, 26, 26, 28, 30, 30, 35, 37, 38, 38, 39, 39, 39, 41, 42, 42, 42, 44, 45, 45, 49, 50, 51, 51, 52, 54, 54, 54, 56, 57, 57, 60, 60, 67, 67, 69, 69, 70, 70, 73, 74, 77, 77, 78, 78, 81, 83, 83, 84, 86, 86, 89, 89, 90, 90, 92, 94, 94, 98, 99, 99, 100, 101, 101, 105, 106, 106, 106, 108, 109, 109, 113, 114, 114, 115, 115, 116, 116, 120, 121, 121, 124, 124]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 14
  | 5 => 210
  | 6 => 974
  | 7 => 2056
  | 8 => 984
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf16baca1ebb08e4cd474641bcb416e28c2c3e262b51052aa887f8d6f80702f575835e180433f780642d7ea6a3e28cc492aca2ee41f4b5ecf
  | 5, 0 => 0x45ae9f594589529c44438ec543978807433f7806430fca69416e9f7f414931624115082a3e1297583d17a87c3ba68ef43b1e171939e4999139ddb0c3380c8cf337605f9c36f8d20034efa8c9330f383232763619321d2e1d2bc3331f2aeb97f02a780c4628f6bfdc28d6e15c288f32402604e74d22bd4b88229564d4228717de222a24b820f0596e1eca8e7b1e5854ae1d346f241d022d331a9dd1b5196b913a18c10f72189ea88718371aeb176ff7b316fb4b1e168a1f8b16088a6f155c2a0714e7830512bcb6f90f1e88240e97fa5b0d0198a40a680cc50a258d65092e0eec08ec82ac07f755f206772b1f05df131804782c61046a6f10008a7564004e9dd7
  | 5, 1 => 0x8cb3cfdb8b5ebb9b8a3433d889cca63c89297b8c8877d8aa884c96c9883696f1875d794c849c76b481d0b95b810c21e47f244c697ca075057c8daa087c5238107b8bee357b22cc4f790060257892a268752633aa744a68dd7388ec7e72ee16b072ede35a720bcb6470dc5fa3708c55d56fa6ed6a6ee751496ec5bb296e36d5456df44d176de8cf3c6b0130ba694d2f3b685663526627772d65daaad1652aa6875fd57bb45ddebdf05cd5486e5caf5fe35c87f5d45bf958ca570f2f4755e9567b55cf5fd854c62b29540b40cf5355146852c5ac3b515f137b513e88684cb6cd114b1e8a964a4a8c374a2cc1fb49c5345f47a8f6c346d0267f466f1ea5465ca645
  | 5, 2 => 0xe3068fb2e1df68bae0a26ab4dfdc3f2ddfd175e2dea879d1dde4074ddc8781cadae74c5fd9e5e86fd722f477d5d4a935d3f727a8d2c345e9d167d622cf336fe8cbf0014fcb7f69ecc909d17bc78f0996c6cadd22c6a93cb5c5e170b7c31df6edc31de686c212e90fc10fbecdbf7f1099bdb24a5bb9150511b80c9154b7f72c06b4526affb40b47b3b27e2ab4b26a1cc9b110c463aef6d7a5ae50295eacb2ae3aacaefe74aa85aee4aa27a18ba9dfa8e8a87a84afa59df2e2a3245056a2bbb8d9a1c139af9dfd68899bc3d3009a5a9c2399c7405a992a101b98f77f1c98a3f1e4983c644895c977ea93ae7a4e92d190838fc2a9828facba1b8f6cd7648dfdaa7d
  | 5, 3 => 0xfe1aaeb3fd62e27cf9d4eb4af858f696f5474a79f46ca01ff2d9c38ef29dd841f24552cef09ee2a7ef8823e8ecb5f7c2eb899eaeea5a32ede959a01ee8091638e58c9437e35564f3
  | 6, 0 => 0xfa285a00f8615c00f298f4e0ee26a8a0edf5e2a0ed2c4620e014c8e0de53a540d36ec7d0d02d9c10cf95e9b0cda0eb90cb867a30c4da0490c04c1040bedce580be3d2450ba19f980ae053550a41a31c0a19b5740a0e8c8509b9179d0970cbde0966d82e093a983408ff4a9207e6955f07d2a1f307ae510c07ad757f06e30cf6060b1ff905df131805a2b9b3058c70590587ff610582c91c05481caa04f18a0e04e8b58c04de32f404b683f6043de82e03fc602303fa491103eb20ac03d8efc303b5ad89037da4f802ebb6fa02a3ba1b028f15210249e09c023e1c12022e97390221a9b4021fa4d901f2572a01992f4e013a00e100a8b5b200834795001f1190
  | 6, 1 => 0x1e6e4b591e55c9f51e22dc321e13dff21e0a1dcb1dfe6e961dedc5cd1dd9ee901dbb4e961db2959f1dadd00b1dac52561d908e8b1d7a71711d7310991d62e54f1c958fff1c6223a91c3b9ce11bff6cfd1bc20c071add40e11a968df71a1be06419c2b88819bb5dc418f5630d18f3d0d1189ea887186f1c121864280b185feb611804f1d417f6bf5a17b7f24416e5a41416d2412f16be269e16a86ffa156f7d09154cd9e015236cae14f8980814e88fcf14da5bfa14d0e4161438967513393110132fb92c12bdf816129983c81276b3751266f52912401d7111ffc26e11cfada81158674d115556ba111722da10c1a33d10a041e7109929ae10808914106c4c4b
  | 6, 2 => 0x2d9906432cca69002c621faf2c5f844f2c56322b2c22fa532c0753bf2bec61562bde8f052bb9171d2b11ecf02af70f1b2aeff03e2ae49b232aae2ae92a7f92712a13a4e629e68cf929c34abf293db73428f6bfdc28f5fd9d286bb05f2845620f28221fd527fcb1b827b6f49227ac636b277851c7270f454d270341bb266f0b7825c160b225b7d870250952dd24734d97245772e9243b8831242b6ea42404b1c02403162b23cb28d22362b192231e03a42307a2ee228a43ba2273c27221d1976f21cc3047210b10d5209819e72081c196206f49792060f42a2023bde61ffda0031fe90a971fd6feb91fbaee2e1f68f3af1f4efaf51f0f91e71f0bf30c1ec18502
  | 6, 3 => 0x3fe4e8e53fab56563f988d303f7236763f49f9bb3e8852b03e5e629c3e259a5a3e0c10933dfda9943d6d9c853c9cd6d13bda8b383ba8dfcf3b8c4e433abf488e3a7e05b53a5ce28239e4b1f639c0f9a039b71821394061ae38f92bcc3863354c381293d137ee2e5537ccb89b37846f3f37605f9c3751b7df3724c01036a315233640e2f135cf268a35839526355585b23527b7dd34de6b5b34908f78346ee267346a10e3345a720a33cb2d2033aeefc13338fa63331076f73276361932715b3632282ce332115080316f4c0d3148887c30e0425130d6b87e30b8edec3078b4b5300ed4a32ff0c54b2fced2072ec7f5232ec61e3c2e5da2122de7d69a2db177f6
  | 6, 4 => 0x5154ae715121d59f5116af9650d0477950c2a477507c835a501c2d625014f5be5000af914fa694894f669b374f2ca4c04f1496ee4f0542d34ef7423a4ed58f5a4ea6ed974e51c8b24d4a68144d37c0b04cb397ab4c17da7b4bede60e4be61df64b2a6c214aed52f74ac2de854a98d1ce4a2cc1fb4a219f004a17fc5749d9843649acc36b49a1ec164924f82548951138482d839c48255f1e4786acfc47771bdc46a1d6ff46978f7f46627450465ba87e4652309a46006949448bb9564448241043db1ae143d68ce743a07b4a439f99a243708285433b762a42c5b72a42b3806d4266a7b94201d59841cf579b41928dfe4046381740454af440297d9a401b98d3
  | 6, 5 => 0x6491c37b6490825e645e595663a7454a639ca9d86388f5026362f19b6353f55b6305b866627bdfce625e6689620cda8761d64ca561c76dd060fb4fe260ef567f5fcc86a35f93c5ed5f44ef795ee43cda5e332d635e0cd01e5cc0c1795c87a1995bf958ca5be667b05b5393835b4497435a9edb825a661a38598140e459693fa759280add591e92f9591d3d335919b348591270ca5901568d58ee2f3858c1ed9558bb01195831954f579c3ffc576118f0575a265e5748eca6572b4cc7570fccc656d308ea55f1f0d755038e1d54ce37f754cd527654a9e83b546aae41544de9af54199178539b8dd652f0f32f5263cf615262ab1f525c9f0851a5fa9b51927b63
  | 6, 6 => 0x749116ed7470de1574613c54743815e573eea53773d49cf27382535c7367503173464d5073455de672f6532772d885757298e902727ecc1f72123bf171b9c65e71a432fc71784ffc7155732c71297604712778b770ab72e87082ba8b6fdeba306fb6fa1e6f7dda3e6f46dbfe6f00171f6edf4e626e9f89566e343bdc6e10f9a26e0003706dc14ccd6d93e7816d8a3f916cec78d46be914a76bc6626f6b9e39476b56edac6a571deb6a499e246a47e56569e83dcf69c2bbe969bfc517696179d26919bf1b68b508d468791d8767bfa23a67b49ae2668adf336652e82a663cb51465dbb60565d32eb065c03f2b65a26c69659bcf57657f115b64dd1abc64b1bd40
  | 6, 7 => 0x86729cf385e352e885c5c88985726eec85317dd18499f46184772c7d83a04a56838c5fcf8382e7eb8371f0ef82933ab78257fcb9821255da820ac9c381e907f4814cff4280f4f320807ac0b0806880a1800fdf2e7fe7b2547faaff727f8e66cb7f8d28957f328ce97ec7c7f27ea6be1c7ea621517e36eb8b7e2875837e006a3b7dff4c2b7d9eee117d971c727d8238c47d70d2c87ceb4f6e7c5270657bed93457b726ef37b0a09cf7ace0c657a8a78217a5371a779fa4f3a79c9fdec789afcba7848781d78169a8077641e36775e25da7752d9f0770f163a77047bcb769a3f397629e31d762057ba75e9fd4975c52825759c6b8a756940a774f1cf0974b12ad3
  | 6, 8 => 0x95bc98c39598bfc495506f359503a9b494898eae945bcfc3939c7c8693627eca93326db593273dda92dd7279928f9bbf92531d5b92280e7191fd5c1c91ba40e99193012a914601db91392f3a9109b2ef9108e8b190de743f909ce02b9093293e907e80cf906470f98ff6222c8fda472e8f87595d8f46d6808f2e05058e6d861b8e00feca8dd526a18dad3aab8d3166e28cf978fa8cdb9e198c94023a8c79da068c6564d18bf91e858be3cfb58ba96c8d8b86d5d48b4d80f28ac2c84b8aab932a8aa952a48a2eb07f8a1e15318a0841a38994888b895b68ab894891cc88a5917c885b23728805505487ee38ba87be316886b4123186a20b2b869040f58689714c
  | 6, 9 => 0xa8ea7d78a8e3982ba8cd56b9a8ccd5eba8c66965a87c0a8fa83a6e03a7974804a6930b97a5d6c3e5a4c6aa6aa49cbe29a480c0a3a46ff283a44788f9a3cb1e17a39799bda2db70b3a2b41e6fa24803b3a1c27acca19e7865a1400d4ea0ec4295a08802449f820ea29f42289a9f31061d9f0b8c159ec1564d9e6901fc9db5ee489d84e1dd9d5b01999d243e1e9cee11d09cbd47ac9c2bfb649c0895eb9be02c939b97bf779b5c88b09b3124409abec8099a92dc339a7962899a69847e9a63362b9a0b722499bb5dc699b3bb0f9983352f991d9d1f98ee0aab98a3f1e4989890ce98625d2498453c5c979fe34496b1f83596b17e449677b48e95c8a05c95c8774b
  | 6, 10 => 0xb9d908a0b98e9fadb8eb0fafb8d179e6b8408f8eb7930cc9b77d19b6b749e4c5b72476a8b6aed3f5b65de210b6367aa1b6121724b5e6f03eb55c92a1b536cc26b486f167b44fab33b42534f0b419599bb4168b53b3e81d97b3aefdb7b3a6b652b397669db2f2edc2b2e44c65b28e0b48b232ea42b222865ab213d9c1b209408ab1d7ee74b17f6901b14cfc7db049ead3b00b247cafbeb63baee82ba1aedb816fae5b6cfeae285759adf4fb33ad5401d0ad3ba4e2ad0611e9acd41746acd2ecf3ac77934fac584aceac5571c6abb0fb2caba8502cab98b88dab83590aaad99f9faaa0970daa3bdef8aa20e0baa9d166dca989cfa4a97e8755a96f8b15a934e455
  | 6, 11 => 0xcc40148dcc3baed7cc150180cbc49bc1cb72171ccb667cedcad9ad24c9244c02c869c340c82698dfc8159b34c7f527cdc7611707c73a58c1c6c97c86c693f278c6875967c684f638c5cd3481c5b14152c5334e28c519294bc5045770c4f09b2bc4a989d4c4a292cac49c7071c473aa56c44af3cfc405e489c3b24294c377fe61c358bf30c2ea456ac2ddc62ac222714ac2169552c13ec176c11c1da5c117aaacc115d336c0c96cdac0c4eb37c017680bc001035dbff1487ebfa0cedcbfa079a5bf9d968cbf89bae2bf88b40abf557c39be67bfb3bddeb357bc85ba67bc7ee91dbc7d3bf0bc3bed74bbf4a751bb89e49fbb78f357bb5c8c57ba70b8a0ba1ed40b
  | 6, 12 => 0xddfadac4ddd08ca0dd926ae1dd4f81a1dc9773bfdc3c4366dc0b05e5dbd89dc3db939e8edb5b1cc1db2f3410db2c14f1db202075dac7a674da371db2d98d43e4d98a2b1dd97d3147d9515897d9484237d8c26ee4d8a87a2bd8a5a76dd814a819d7fb25a5d7f5f276d6aeaa7fd69bc170d690940ed6861744d665eaccd611b7e6d5d89806d5c435bed5a4e72fd542a0a2d504ebffd4d15312d4bb5856d49bf7f7d496403ad4219938d3f0bc5bd37c7cffd2dac8fdd2b08db4d2670c24d2633b1ad1f6cd2cd1bf31c6d17cace1cff71b70cfa3cf33cf6fc35acf300138cf2c2103cf14226eced85d2fce76b92cce0a6e9cce05f1b4cd07a7d7ccddd534cc4f10cd
  | 6, 13 => 0xee23ad94ed635922ed2aab75ece4e190ecba25a9ec92936eebfde1b0ebc8bc5aeb8e52abeb8c244feb2bacb7eb15fe07eafd4952eaf16884eab0746aea72ebdeea642a05ea5adbd3e97b0cdee955181ae8e03a0ee858795be7f58856e7c32a27e7c2a966e78bef79e73df5bae704dad0e7021e2de6ddf209e6b78fa7e6659ba6e6144f7ce60523e9e58c9437e572819de53efd80e51c0c91e4e0b237e4b25618e47111bde38e072ae27974cbe20767a7e1f761bbe1eca8f9e1d0aec2e1c3b23fe1c12e11e1b35531e190cdb1e16a298de04ee5dadfd175e2dfc8fea3dfc73d46dfbbeddadfaa3793df836cd3df0c76ecdeb73361de8c8219de1e6cb2de185b06
  | 6, 14 => 0xfc8621c2fc51beaffc0faa5dfbccdfbdfb9b035bfb6f7492fb178140fabb7ec5faa28721fa8f8c86fa6a5a6dfa5b7062fa582d4cfa440f16f9c9532bf99ecad8f98fc09cf9415dbff8ed99a0f8ec9f20f87a8021f871c5d7f6e7672af6c4a64df6c145d3f63d4cfcf632e833f5fbb984f5f8dcf0f5c9b8dff52762daf4cc5335f4a61927f488f0c1f487dd19f47e6535f429befcf3c710f7f39b8267f39176f4f367b98af35188c8f2939fa5f27bba4bf24ed437f2494e65f22d7d56f1f3d3abf1b04c4cf1806284f14742a4f1110efaf106277ef0fe1195f02e0a33f01f549befa00302ef3094e3ef078f2feeccbec4eec73f62eec346e0ee74f9beee41ffd1
  | 6, 15 => 0xffdb689afefc7c14fee1d7d5fed3f6a6fea8b7f5fe2ce42cfe27dc0ffe1250ddfdde3aa1fd8c7851fd3d9fe1fd38be92fccbce81fcbc0ac5
  | 7, 0 => 0x843c5070822b4a30800c97f07d6e70707be912b0796f16d07750b400774de7f076e4670076b803c072f7f9a0708bd2506cbe99006bf61c406a902a1067f7f0d06702c4b066fe2c1064302cb06027b4b05ea56b805adbcb60582c91c054c74f805497206053cbe91052a474c051eb60d051052260508f76c04c074350484cc9b0461d6ad0461506103fe5c7e03ea242403dc441003c677840395af1e037872b202dd727602a8b1740285c8da02716344025d31940208e82501c1a20201a196cd01a15a890190c1370184b1d3017659a2015fc675014f1671014b17eb01308fbd012757430123871700ef0bbb00eab6cf00ce613700b4c46c00b196ef006590fa
  | 7, 1 => 0x1019c3b4100a26c50fbda5f70f9f0bbe0f843c970f1efc4f0f084d450ece09970ec94ff10ead73c50ea0b16a0e4ead210e4e2f900e47c8270e3a3c240e150fb00df507b40da76be70d261ffd0d0c48db0ceee1ae0ce1019a0ccb7c350ccb350e0caf91760c7135af0c52f9d40c51f0e90c50b1400c4eb3f30c2ff5d70bfe21200bda75390ba93cd60ba50d360b90d24c0b7efc6a0b7c04c20b7620ce0b5ddb490b04905b0af3449f0ae7b09c0ad93abe0ad840d80ad5ce650a8d926d0a6f8d7b0a6f002f0a43a2c80a35e04f097f32020966d82e0962ca5209380fd4092bdf03090fb24d090cab260901d23908f275e108ec678308ec05ad089eb4db0863fbfc
  | 7, 2 => 0x1828456b18015bb617fd77fe17c4581e17a5ba3617a518191739f21a1729445017105b501705552616e922311682525d166738141663478a166030cc16533940162e18341603e69b15ff762c15a9d4d51581d045157f923a155571751534b361152fb4ee151d6de014c74b72148e0461146abfbd141844ef14094de513f55a7913ce7c2713a9910b1390db40135329701307d16512eb761112e2be6d12c994d3129fe1ac127d755212705f9c125300e0124f85dd1246b2cf123c6cf712373fbc122f385d122014f91202f39811dea18211b81b0611b1fe8611a581a21155840010ffcc9c10f7246f10e9dfa110d9e80310c72d7c109581631072f9df102a1e84
  | 7, 3 => 0x1ef2b0f91ed7b4ba1ed5b76d1e4bb9171e402c7c1e2997161e22dc321e13dff21df599eb1df092531dbf4da21dbc7a0b1d9e8e231d8646611d803ecd1d7b5ee51d6cff801d3c2d0e1d3a79991d1043301d1005271cbc460c1c73e1761c5b8e121c546f011c463f541c2f00e41c1b4f211bf5e1041bf440b91be51b771bda33fb1bd7173a1bcbd4961b02b2151ab737381aa15aa41aa030a61a683ad21a416d9f19fbe1f919fa277c19dea58d19b2269119b0e46b19a67e7519a3723619780ef01967d9d5193dd47b193520121931313f19160c4e190ee44f190d105d190ade6f19011df918fd544d18f7261518c6294d18a9740018a355da1889c215185a2e4e
  | 7, 4 => 0x26007de825de164a25d2ce66258e4f99256e77962562d107254d36b02549d7b1251f633f2512917d24f4c5d324dc829c24d9719d24d91ab024d5e58a24b2ba8124ab03e12471e401245a4ce724115f1d23f828bc23f4142323daaaca23ca989123c1a61d237cdf7523367d3a22ee679722d0405f22b6e41b2290d028228a085622776461225eb2ef221fe48121fdaa3a21d4aab721b0ac882198568d219552502192358f217e80d721418a9c213bbbe82111477620f4c86620f2509120a9d5a320946edb20858d8a206a9523205b4efb2022f7f52014f6c61fc12f9d1fadc5b81fa05fb21f8d2c581f6805141f5a3e951f3b29621f295e471f21f6831f1e5348
  | 7, 5 => 0x2df7d7e62d920e5c2d9109ae2d7c1e082d72b0da2d725bdd2d64f8e22d48a0b12d3c4e342cdddd5a2cd2c1042cc663a72c6d3d172c6d3bcb2c5b5dee2c50a0012c44e2fd2c0bc31d2bfb61032bc41b672b8c9e672b570f3c2b4d2cc72b41ce8e2b30777a2b1def5c2adaad522ad468722aaf75172a9d14172a9beeea2a994cca2a9103df2a885f302a717a782a4e6ff52a4d2dfa2a23a6d429fc97fd29f70e1b29b5e45229b347112998f815297cc47229689b0729048b8928e7344628e2a5cc28a985ec2891e9e2285872932824022627f336c327b73d8827ac636b2798bc542771ba3f272841c326bde4b626b2557d267a268c2650a4c82617deba260ae951
  | 7, 6 => 0x35b17de6350dda1934b1ebf2347febe2347c9b2f345bccc63447d95a3437b0023422ace634169700341521d833cb2d2033ad2bb433a2557d33a0ac74337638023374073f333443b732baa1dc32b1dc4132a6ae7032a63d723289be9d328181fc32491c0d32483317321b92e731f8008331e7404631cb1f323187d181313e1e9630e893b330e0425130cf25fd30ceeb873096061d3095cba7307c9d6530773b9f3056d599304ca12c30437d8530166e862fd63d932fcd11ba2fc17d132fa440a72f9746aa2f2ce4cc2f1f38fd2f1221d92f0fa6db2edb727b2ed47f692ed347fa2eadf1a02ea2529b2e93880f2e678e912e50538c2e4e79162e0e66b52e079b2a
  | 7, 7 => 0x3e54ad6b3e5064343e4b1ee13e4a4b833e4508863e37de0c3e1ddb083db2c7903dac8adc3da1925e3d7d44913d6d90453d65af293d2edc593d11f7173d0d03423cdba6723cd132a53c67488a3c3901413c34fd663c1464d73c0edef13bb564ef3ba96b083b8824803b5b79613b0e936e3ad4262b3ac20c3b3a8df7aa3a837fd33a308e2f39ef9572398c0966395d73d239529d453925a0a0392590b83859d1e038548d833816df633816d6ff380d6a0d38095fd837f16c873792c40f3783c7cf377d4003376dc55637605f9c3756d8c2375336a0373c43c53720881d3675ac15366f70bd364941d436492c6d361a1b8d35fb6afd35d4556c35d2f73e35c81744
  | 7, 8 => 0x457be5ee454e55204539aabd4537fad1450b467e45079e5844f1f74244d475f444b3a2a5448f6a41446c5c82446036eb4432febd442d29ab43d8e3b5438de5084361a93f43354bb94329f26e431b0e09430a9a9242e2ed1d42c9e34242c406de428bfec1424d1e51422a4e424224088b4211d0224201d59841e4b4704167fe0c4141c2334131d7c84128b85840eef44540d57c9040c821be40adcddc4062af3140560b374043898640383abf401cbffd4009abcd3ff9b4543fefa2ee3fef074d3fdd1e233fda6e2d3fcf42193fc732ad3fbca9353f9f23633f561c583f49f5613f42bd483f399f763f0ebb2f3f0ca2f23ef440913ef259533ed7f0583e5784fc
  | 7, 9 => 0x4f746b474f475a144f471f9e4f3dc68f4eee4c044ee99bcc4edb41504ebea1d94ebdc10e4e99d64a4e60f9c54da5832d4d8909a54d5a5a094cbe08404cafc42b4c8d340f4c5e41fe4c55ecbf4c21138e4c17da7b4bd81aaa4bce8f284ba1a81c4b302ba04b2cd50c4b2a6c214b0558164aea61bb4ae382c04acb4e804abd17144a9105ab4a8d40f74a502a2e4a05c5f249e8480049da3a1a49c8bddb4982a83a494257d6493bd31c49312ce248dc376748d1af4748b82d5c4895113848649b0848471d1648404e56478ebddc47690df24748fd8e46d8366846d6bdf9465ba87e4652309a464014534630952b46163cbf45d260b645c4ca8f45acb326457e3ea0
  | 7, 10 => 0x598140e459775ad4595f39e2593f69f958fae6d358d6503158b86ea058990b0c586e969a586d1739582820de57efe95c57acf5a357a0d8535787245757864487575012605738079256fee7b256f8edde56e41d8b56b5802d56089bd155fdb33155e8acb955e5f96d55b1cac155acbb28557fc666550043dc54930cbc5439abb954357bce5428944e542658d053c4ce90533c5b15531b31dc52cd7b6552a82ea95297844d5293950c5285625452813cb3525156fe521dd4b851d60f3151c0a2f051b27c0b5192065251795ccd5143c95d50e884fe50e84a8850d0477950cd175d50c31e90507c835a50145d9c5000af914fd406c84fa7b8574f794c924f76e66f
  | 7, 11 => 0x624348ce620a28ee6204f91561fde9e961d3f54461c90dc861c4ca0961bb2db461baae6361a56128617088556145a553612f212e60cfa97160ad96c6607c51dc60504ce8601cf8465ff8b19b5feac0205fe8db155fcb905b5fca9f6f5fc218775fbf91bb5f722f0b5f2e7e875f04e61b5efaf1d35ec008105e7c3ecd5e2491bb5e1180a65e0501665dff09bd5dfc1d035dd12cc15d4dbf8f5d3e69435d3e28165c9f3be05c8af5e65c81875f5c5dded35c4f0a995c20172a5c09abb45bf3cfaa5bf1f1665bb8d1865b735ab45b71bd755b67d97d5b4dc6e35b4497435b43200c5b27104f5b0829275ac18af05aa9b1995a25d2055a04736659c7dc1a59a08386
  | 7, 12 => 0x6a0edf7b6a03785569ed824b69ec6b3769b07fea699823836970976e69571dc468e44eaa68e379ff68c2993a68a81a0368a60c946880bd9d68708496686eb7e9679e922067999f5d6787475667842c1d677801c767764c0967607f7d6740185f673f4c2866f34cfd66c35f8466b11b4b6661ca9866448b1d662799f5660b6b3d65dc3e3865a3f96a658f397f6587c2586580ca186546fc196524d4b46501abaa64e7d4c564e4a61b64b6bd49649a53fe6491c37b647ede6a647e4f74645e68b1645d12ab644a9cc8642b931f640b0b2163e67dd563d279b563ba729e6397d5a663794d076348960b6332664b632e89fc632d2c4362f9466b629a79386261d50e
  | 7, 13 => 0x72e28b2372d90d4872b53d747290e2c9725c159872494a16721def1671f9328571b92bee71b5da8571aaca1e70aa0b5c70a4d5f1709e4ee470988420708c04e0708712b0707c33a0705d79147036b5a8700c2cea6fe293926fc9fdd06fa4be1f6f9c4b736f9045706f7d7b846f79d35e6f6b9e3f6f46dbfe6f1ca3056f11f9606ed60e136eb8d1a76e7d7d3d6e6898a36e295eb96e0f0c176dfc4d186def1a866de910696dcc1fb66d7c20ac6d626d8c6d261d496d1c3e806cd8ee756cd3a45c6c8a5b1b6c3c06296bdbbe3f6bd422366b9b02e76b7f47c86b72f5f76b656d6b6b3af8f96b1e27486b12ba756abde7ce6a61d7f46a535c3f6a52a6e66a33f91d
  | 7, 14 => 0x7959983a793f96427928cf127911f3f07907e91678a97ba97895883d78705bc97846818078273e627821608f7817b83377d0a06477c838b377beaefb779fa38877911035778f12e87787a428776145807756cd0777322ee87713c9a176e5fd0376d76d80765476527645af66763c33367621fad2760a71ff75fe789e75d861e675a260a6758401bd7570c6d2755c96c1755ad77574f1cf0974df5a9c74d7c15a74ca4c4874b47f2074ad0fdc749c76a374912c68748405527480cfe8747cc2827477b3817473effc745316ca7442312e743b4e9573f4cb4673ed962373dd4e9e73c0b5f773bf77c173aa50e973a42ebe73a361e8735f4b237318b35072f128c1
  | 7, 15 => 0x81d0a8fd81cf36fd81076e8080b0623380761e008066030a803b51e3803a6913801ce8628011d5a48003830d7fff2a557ff58bb17fd6f3997fb9bcc77fa550d47fa18b017f7fd01e7f7740317f36ae8e7f27a60e7f16c98d7f0d5c5f7f0b4f9f7f0541c27ee8dfb77ed13a357ea8209e7e98b55d7e50645d7e1cc0b37e09bf007e01dd267e01ab587ddc7ee47d89d2c87d6c15fc7d65569f7d5f779a7d4c2e8a7d4a313d7d2b34e47d0a8db37cf1bac17cda5fb97c86d3a97c6485e27c43909b7c3918fc7bba585e7bb1d2817b8ad40a7b783ff27b6057077b508fd77b4e07a07b3f20127adc9bbe7ac700197a192d7479fd4f8379f6d08479f31e1879aec8e6
  | 7, 16 => 0x8850641c884a06e787e6404787c8caea87a3d9738794cdf6875bae16873b829a873708008735482587309c008717922586ecb3e486a10b93868e9052863263538627a000860231e385f6784b85f5a8f085df6f7d85b55512856ed5b2856b7e66853763cd853724fc8533bff685325e868524b87e8505c93884dbae9384c5786a848f9194848c588a848b7783846d645b84554d618412b88c8406884283e9d2f583e51be583d8973a83d55b4e83b5fb248395fa1283631c4283605431835c6a12833b97458329db73832734518323c835831cc39282f714d682d88f4982af60f18269d1828269970c821bcf63821748ea8215f47182052d4581f99a1681d7a2ad
  | 7, 17 => 0x8fc166988fb619a58fa5c91d8f8056418f7464008f66a2968f4736618f3131a38ef117358ea9d98d8e7e34e08e7b51c78e6a176b8e5374d58e44a2518e35f6e38e0bc07a8e0b82718df3f5888deb1aab8da15e9c8d9cc7348d4fec4b8d1b32188cfe832b8cd964bb8cc5ffdd8c83b5408c6ed1b08c41be0a8c384a368c2d62ba8c1f03558bfa2aae8bc699bc8ba7fbe18b9e866e8b720c8c8b1ab1fb8b018e928ac0eceb8aa093208a7e440e8a679fda8a49a06c8a45b2758a2c302289c1a69789a4f14a898c180c89693b0d895246698947aa3b8935f8e08916932e8903e7df88fcd90088fc8f4688c88d2d88b6c3db8896c6c1887ad88e887a3a628850a225
  | 7, 18 => 0x97c577bd97ad9c0c977eacbc9751f5ae97047a5c970002bf96f3ba5c96e6561b96ce4bb096cab05e96a184be963ad88e962f464a962b9e24961fefa2961813fc95a3c70c9574657795738f3a953633e19535f96b95301cd4952a403b94fee83894f312b594c5fc75948c30bf944ae9579414d4dc93e6e6b093c5aa7593c53f1393bd45449389155192fc5b0692c2555d92b5d6cb92ac29d292a8f0ed9240c04192165aca920424a691eef7d391e8810f91ca146791b24d6591945fd99184ceeb914601db911fb8d79113a2ba91132d5b90faa97290e37b6190bcace790b88627907e38e3905384b5902bd9f9901c7cb18ff38e718ff1716e8fe67b148fe4f708
  | 7, 19 => 0x9ec982f99ebf4db09eb466349e745e409e6e2e249e36c5729e2efdc59e03b6089dede79d9dca96289db9f8549d9ead6b9d9cb01e9d8d4f4a9d68ba619d5503c29d1992669d178ef69cf8b8919cc06a8a9ca0039b9c8dd2db9c54ffba9c542b6c9c0e61879bfd82819bfb85349bf03e879bd4d33a9ba7816d9b919ef39b451c189b14c1819b02a3d69aee68a69aa256fc9aa21c869a9532f49a552cae9a4fce649a2802309a09131199f0740999cff3319999bf87998ed80b9982f66d998078a6995bc4f1993a63059931892e98d1428798b5cf8698b30fcf98aea37a9879dadc986b602098640f42983b3811980f77d398007cd397fc851797d434ae97d22b97
  | 7, 20 => 0xa7fb68f1a7a7a77fa77c7965a74c6600a6c8dad4a6b5c5a1a6ae2a1fa69bd856a6920cd4a659c14ca658f42ca6240787a61c4c80a5c13268a5b70c88a5aa174da53f3a1ca531258da51ec3d5a51d5854a4e76e44a4c6aa6aa4ac97d0a46f8489a458f83ba454e127a4113575a4098776a3f10567a3af0e4da379b332a369c4b1a31a7acda30dd09ba2ff43dba2f9dd2fa2d5dac8a2d4b0bba2b2dd73a29e7d11a2939595a2853630a27a91eba25a383aa257c8cfa24cb8a0a23d1d1fa23a6db9a1d88848a1c7a69ca17bd436a1788b45a140f655a13bc272a133486ea0e76ba4a0aa0458a07ca7059fcf6de89f6b8a8e9f49f6609f2ea13a9f0b8c159ef5815a
  | 7, 21 => 0xafe7e7ddafa095e0af99b542af7371edaf6e00deaf489187af476e04af1d4396af153b88aea20834ae9d37c3ae5e3f5bae5b6cfeae0b79a9adf88a58adf3dd7dadd406afadc0bf04adadd4d7ad89a750ad76bce0ad62c5d4acbd1471ac9d4b7eac90168bac834b14ac671fd8ac56f6abac52b293ac42de03ac3cab66ac013418abe6ce7eabe58abcabda9852ab825eadaafa63baaac99f0faac48352aab5e9b8aaac9e19aa79fe6baa5ccc11aa3fcdf7aa32b848aa21dfdbaa193f6aaa142578a9f7702ba999d69aa994f206a960d11da934e455a8e3982ba8b96270a88f2e4da873e05ea872fa8ea85aec82a8564541a852ecffa84eb3eaa84c7657a815e587
  | 7, 22 => 0xb7c81ecdb7ae08a2b7a1f54db7255a9ab720f2d4b720ca91b7156339b7103733b6f5ea46b65761bdb610bb74b5f18713b5e3818eb5c738d6b5a043ffb594d415b580e0a9b57f9fa7b55bb435b532f323b5242b2eb4e29900b4d9d4e0b48f1b05b45d2689b44fab33b42a5025b4168b53b40f1e9bb400dfa0b3fc78b9b3bb282db398956eb37666b7b36ec44cb36e4be7b3540f91b33ac233b33107d2b3269d65b2fea8b3b2df2d80b2de4f3db294103bb285b9e4b23afff0b219fd43b218955db1e1068fb17be717b15d7dc9b10f2bc8b0eb1d55b0c8b557b099d506b096b845b07466e9b06e3ca0b0616476b0351cc0b026f67db0169701b0058a34afedd69d
  | 7, 23 => 0xc0d7dc08c08a4902c07bc497c07263b9c069eb2ac047c27ec040a2d1c038cd43c02f8b6bc00dcc38c0080741bfdbccd0bfba1f23bf9c7541bf9a88d3bf9a4e5dbf48003bbf16cc31becd9677bdfb4a57bdbb3942bda6d551bd816734bd767df5bd4c6710bd2f0dafbd2ab911bd280bd1bd166e26bd121792bcc14702bc2d337cbc1a0e58bbed526bbbe1e79abbc58c82bbb77328bb98cdc5bb85c4cfbb70eca8bb56366ebb144307baeeb9b1bad66485bab74564ba7e2584ba6fa9b5ba3d9ccfba227212b9ff00ceb9958695b94fde4eb8f069e6b8d4e1f6b8b7c9c7b8b68e23b89a4bd5b8814728b87a1d51b864182bb8635686b85bd90bb84bc6d0b7d3b3b2
  | 7, 24 => 0xc871bb24c861f688c7eaccb7c7cb54dbc776a080c7699c7ac72e71cbc70007e1c6f6fbe6c6d4cfb4c69de180c684f638c671ebdfc664f7cdc639282cc60be4cfc5fd6a31c5fbc126c5c6048cc5c52265c5753c92c56630fac541e07dc53766f3c519294bc5148c02c514518cc50f7df3c506b13dc4efdc34c4c2036ac4b0d4a0c4acd44ec482d40cc46dfcbac45e7420c45af3f8c4198dc8c377fe61c3383f1cc3272f9cc320d880c31dbbbfc2ed5498c2dfd697c2d18c7bc2538008c2440e51c20e9d17c1f0e1c2c1ef4465c1e6d52bc1d4f210c1a0336cc18604b2c16d9550c16d25e0c16ce0f6c168ad6cc1609695c1597586c151a5a3c13f69a4c10b3891
  | 7, 25 => 0xce88f500ce696cdece143b7dce0792d7cddc2cc9cddbf9b7cdbf9310cdb544b5cd97494dcd88a925cd867330cd83a7c3cd679067cd4ffd0dcd4a87e3cd12eb77cd05974acd0551eeccfe52ceccfbfe24ccddd534ccd5d24dccb10d92ccab5ddbcca9758ccca3d347cc9c47f9cc6544b9cc40148dcc27140fcc2601f3cc1c8a0fcc1679cdcc1419cbcbedf5bbcbe02928cbb32b5bcb8a6b6ccb48cbdbcb3ecd41cb214f4fcb084aa2cab28e00ca9be243ca87b853ca44272eca2b25afca0bde64c9dc9992c9acd8d0c984d3dfc97bb94fc95e316cc952a32ec951df9bc945605bc923c41cc8f23e91c8ec387fc8d006c4c8b97133c8a872edc8a132cbc8939b35
  | 7, 26 => 0xd74b9fccd7444a92d72631afd71006a7d6e6c563d69e9c4fd69aa0eed68507a9d66023efd646dccfd61c71efd600bbaed5e2862dd5ae3316d593bb34d543d74ad5402f24d4fc1c9ed4afa56ad49f808dd47d3335d46a2b94d4441355d443324ed425d7e5d40d082cd3e7f017d39a9d7dd33ec618d30e7a80d2f4a8c9d2d81975d2b6aafed2218c4dd1e233f0d1a91410d1a54692d1919bb5d1817556d17678aed16cd05cd15e68dfd103be3cd0b88e55d08f6cedd06dac55d040557ed03b8d8dd02833bad017bc1cd00cfc8bcffbb970cf81ad46cf526fa1cf4484edcf25ab24cf194fc1cf1008b0cf0cfdf0cf007eb0cefde20dcef0f6facebc9fcbce9f2a94
  | 7, 27 => 0xdf77c03adf5dfbe3df4b9a59df484d33df363b2bdf23b7b0deea97d0de9d7d47de8040dbde6b731ade672ca2de56cdcbde498628ddf0bf48dde10d77ddde13f9ddd94ee3ddb07f9ddda7b50cdd6e6fc5dcdc65ccdcc2863adcac5d46dc9f5b07dc3e8f5edc31a644dba1a2afdb8b9fa6db7db1afdb77149ddb6756b3db4ed989db3d6d18db38157fdb346d59db2f3410db22f287db1cada7dafef59fdafb4d79dae8fa02dad63222dad0a465dac18d80da208f12da175714da1282e3d9fa87a1d9ec8cf9d9be0e90d977ef1ed969bdaed94e5bbdd92f797bd8ff6506d8eccab6d8cb9a38d8c02ba6d8abe498d8263293d7f295bcd7d4ee3dd7c3d499d7bd41c1
  | 7, 28 => 0xe8cc06c2e8ba2c45e8a2ac88e8a21715e89fd68fe825346ae7dad2e7e7bdd7efe759c6e4e73c13c8e6f19e3ce651a75de64e4007e6036a68e5c35f4fe5affc6ae54b70f1e5326716e4d3fea7e4cb9d88e4c5d133e4ad151de485ba91e4802607e47ff537e428df9de3fe676ce3d9d697e3d65343e3d2522ee36d6b55e32ef265e3240b5ce317406de2ff0df0e27caca8e2383c5ee2279065e208b0c0e1ec5c4ee1ea5f01e190cdb1e182e072e16b748fe16874dae15cfaa1e14cbadce13cfe9de13232f2e123dac1e11730bce0f6db5fe0de10dce0c4e29ae0a1a07ae08bc2bae079ee87e0466f40e0452708e02ea024e00c9e04dff4de15dfdf4dd6dfa234ac
  | 7, 29 => 0xf008d9a9efd3f6e7efcd5287ef9507f1ef9432a7ef5f7cd1ef52fd91ef3eaf65ef2eccfeef1f004cef08e83aeed4f82aeec41471ee98a969ee61d45bee5d2287ee5af4e4ee451f0eee33b912ee232b98edbe51e7edb1d2a7eda552d0ed8889f2ed784389ed4b5bdbed458c3aed338530ec951fcaec92936eec75847febfefb4eebcbaa8cebc656c8ebc61c52eba3be96eb90f2afeb7d6d97eb7bb0d8eb73ce30eb267789eafa1bbceaf32d50eaf16884eabfdbbdeabd543cea9f905bea86bbddea6c5c33ea4e01d6ea4dbb54ea3b138ce9e591c1e9d91452e9d2a346e9c6fc6ce9b327c2e99e7a7be998f9fde9819e2ce96737fde92d4776e8faf1cee8d52a0a
  | 7, 30 => 0xf778a92bf777cc50f771dbe4f75f624af75b0221f74c5796f746a627f7231d4af7105cbcf6d31acff6a4da74f688aed3f6650233f635d0f0f6150826f5eb2474f55cdaabf53c4838f4e8e058f4a99a02f4a87c20f49f1bedf494a606f48dc47df45160bcf434d739f41bfdbcf417d57ff3e928d1f3e76425f3cdf776f3c42d46f3b31caef3991c26f383f695f37261b8f364dfb9f30929dff300aa8ff2ec0243f2c00dfaf2abee3ef264f621f25253aef2467e6df23573f8f1fdc921f1fb92f1f19ff405f1910b3ef18fb3b6f16fef0df167fef5f136cf2df0f52372f0ee59f1f0c94cbff0c02b36f0b53a11f0af8180f0a2ede2f05a6807f041f989f037576b
  | 7, 31 => 0xfe7020f5fe58c923fe4105c2fe3c9b84fe2ac210fddea10dfdc43424fda31b0afd6ce760fd5fb08dfd5bf050fd4457b6fd28e004fd1ae7a6fd1a809ffcb7da38fc6db308fc699d43fc5978d2fc4de239fc2589c2fc0faa5dfbdf0562fbb3eaeffbaa49f4fba8243bfba1f62ffba1586afb8aa4ccfb7fd8bffb7b65c8fb6e7974fb6c38eefb680d3afb517480fb3a3182fb33ed66faf6789afaf196c9fabc287efa89f122fa7ade33fa6b5027fa64b857fa61d661fa29fc7cfa002d80f9ff19d6f9b04996f96877c6f9632c00f91e09bcf8d8aad7f8d4fe3cf8c44834f88a6de2f87c35dcf822d7f3f81ec98df817d350f808d710f7e7fcb5f7aedcd5f7adaf7b
  | 7, 32 => 0xffe386e9ffd52eb8ff8f64d3ff797c13ff5f3e72ff369139fece8086fe980ceb
  | 8, 0 => 0xdcb36fc0dadfa5a0d8a5c370d82bce40d3268a60d22c3c10c773f860c5d09e50c54853d0c51f0e90c0d30c80bec28f30bc0d1c00b0609310ab4a1890ab35a530a7b81a90a6e173a0a39349c0a332f510a1fa6d609ec4ea909de22d109d68ccf09a77f1708f35af208a5a8d3089092cb08401f880833f0810819403207db97c807b6a0a6078c2302074f616d072f7f9a06d230d8069910f8068a022605ea56b805dedabf05a2ea150540d19f04dcbd2404d9263804c0635404802b8e0449746d03b7b653039fa6b5030b9f2e02c61e3b02bc143602aad2c5029f3d030208e82501c1a202012c9525011ae94c00ddf2a300cfb35b00be36b10028e6e600274461
  | 8, 1 => 0x1f598dcd1f1e53481e13dff21dedaf2f1d7b6f651d46315e1d29cf891d2527301cf51ab41cb620801c4f9d401c429a3b1c0a3f581b7a5e6c1b5837d81b23c1681afe2ed51ac0a6871a7c3e521a69146e1a23b7671a0a904719adf713190b69dc19056fde18d249fc180f4c4a17cf8c8b179aa9ed1795e897168f19c1168418b21654d04315ecdf7b1526407d14e4c63814a557e013e901b913b9b299137f559c13741cbf13172ba712afea60127e084312462f1e120d0f3e12034bf411f56dd811f2fca411c0a85811aa665d11a79e7d10cf47f7101f7d6e100673931000b2540fd78a7a0fccaf800fc3b1df0fb337cb0f0eb80d0e7cde9e0e6d5e210e0815b5
  | 8, 2 => 0x2f2a78582ee480802ecb0af82e5ad0f42e4d59812e0e189b2d85324f2d22a4ee2cd2c1042ccf18de2c7a59722c54b4db2c07c3d52b7606152b1fd4852adb030f2ace008a2abe246a2a92cbe42a709c152a4c6ab92a4594b82a4383fa2a2b821e2a134ad929fa667029cf964b29c1469029bd37e22946da27292cd5a028e43b1e285fa42627b71d742770017726eb8fd9263c19f42629e4ba2617efd52617deba2552014f254a64ef2512917d25050bbd24d9719d24bf5f03248a766324582c8424088cbf2406283b237cdf752337f35b22a83ace22a3ecd9224ab559218b9ba1211ed87820ed1b2620d44a15209f67772078320420413c611fdf7d941f5a3e95
  | 8, 3 => 0x416b83fa4167fe0c4129e34b4127055140fbaa5140bb737440883beb404f1c0b404bf1993f87c6973f7c6ae93e95daab3e5b36bf3dd5d1c13d6e44253d5f2e433d5b38783d4653de3cecc7523c5a87423c45f5d13c32dd5e3c0edef13b6409d33ac240543ab1dd713a93fdb63a91b2743a8df7aa3a5d6d8d394fb8b4392c4c5d3924c8dd38e13390379bce513794f8c73783c7cf37839df33758d8c136c21e2336b8da2f3665029135d682b235c8138a357fa902356cfdb33545ba56351f28e73517af45345e83af344f0f293415ef493396ca933320e7c33305fe5732f7a62632b1dc41325f8e1f321af598320ae77e31a90883316461b030f8a76830be6335
  | 8, 4 => 0x4fd860234fb656414f76e66f4f47666b4f3dc68f4f23b3f54f0792e54efcab694efaa39d4ef8d9b44eee4c044ee79c974ea4dd984d8b8bdc4d1f0d0a4c976bcf4c75e6344c3883bc4c197ce34beff0934b8bd0864b7de2204b68370a4a9813994a65c9ba4a3e1242498e80824982a83a493fdda948f6e8af48c49ed0488128734858a7fc47eda46b47aa8650479eb2bf4747e7a84729fcca4719203d4709c31946e797ba46710d20466ebc014642a8e1462e36a1460f732745ec0c41455186bb454ab35b44fac76444d475f444a1f912441a4f804328eb01431145a4430a9a9242cb515e42890576427924964273a13c4210a9cf41dca50e41c6a486417b749f
  | 8, 5 => 0x60de9ed760a19aec6057ee3b5fe8db155faa0f485f9641625f8fb3395f42f66a5f0070025ec4e5225e76f40d5e46c38d5e10b92b5df314645dd1ec855cf92bd15cd85bc05ccd19515c9f3be05c99a7b05c8529465c4f4d0e5c09abb45b642e405b61707b5b104e755af5aeb05abc8ed05a3189ca5a2a1e475a0e8d64595165e458e90c7558afec9558804da1587cebf45843ae2657071c3856f6dacc56e4d51856e41d8b560e573b55f54d6055cccda355ca6f1f55b56957557aa3be555817c955305970550bfba154faa4b654b7c9be549db724547a381d54686e2a52fb22a852f4ce4052c743405288adbf528778155285625451b693ab51800ebb500e80a3
  | 8, 6 => 0x736600f472f0848b723112c2722f1a6071996dbc71914781716e180b715d84107159ccc070c409cc70a561d7709f29e0709007b36ff842d26fe334a96f9045706f1baf6d6e9f6f316def1a866ddf9bf86dc9ac696d3d86646d0b84996ccba2d86c78d0ac6c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916b6945db6aad1ab56aa6156169a020e969982383686b79bd685e33e16801e39967fd978d67f4ec4c67c3833566a00faf6684927765dd194a65c925de65c4115665a3f96a658d4dec6589e6d065241277650d0185648b31c7640b0b2163edca6b63794d0762e4a8246256236e623d59bb61fde9e961c4ca0961aab76f61586c7561437d3a611f4c95
  | 8, 7 => 0x7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7ddf8e827dbe67387d7af2fe7d7277c07cf1bac17cacc4a47c6652a27c64cf447be7163e7be224367be06ce07b6dd1c67b6994847b560a617b508fd77b4f81ea7b34b1e67b0f0db17b0689127b0410d47a7d51517a72d5957a4a86af7a27f81c79eed83c79eac4a479cff73d798c6ec9796de2c7796cd8a3790dfdbf79026b7678964af57761408c7703944876f5200b76e81b3a76ad3d02769239d87645af66763302ef7610422375ae762f75a33844757c98e9757993917524f886750a489f7487d288744b2fc67433b9e773f5bfea73f2d57473d3da2d73c806ee739aba4d73691db5
  | 8, 8 => 0x9036465c9016997d8f8056418f7e85b78ee5c27c8eb3789d8eaf71d78dbb17a38d8d8c8c8d7d2b808cf9d90f8cb727038c922fad8c32cbff8bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38abc432d8a59084f8a08766889cff6a789b41fc0898adeb0891d8b73890870db8867fe638836d17687d3419a878f7c00878bfb77869920c38679d8ee863e8dca85f6784b85e9baae85d3a58185096e7584be5e83848e733984833e2e84554d6183f51b858379858d8315e72a82de9adb82912c53826e74648269d1828269970c821748ea8171cb7681544ac580f8674380f84f0980bf2f2980808c4180761e008059a2527fecd8c47fdacc907fd0a08c7f462742
  | 8, 9 => 0xa2ec0fa5a2dc573ea22ad984a1f93924a1227608a111ae0aa11191f4a0cdf1f5a0580e3aa01ea369a0191daa9fe86e8d9fdffdca9f7083209f665d639efa078e9eca81749ea809f79e6b37349e2240289d99e6009d88b8ae9d7dd3be9d5b548d9d4346a79cbba7049c2db8489bd97ee99bbc13659b8730c79b1796dd9af4a6149ac5a49b9a5bde5f9a41571d9a24df759a1ae87b99f3538199e605dd99a889eb9980045f98b61d0d98a02c33988a940b981db87e980b9786971b78fa971576b396bfd52d95a5e402941f9bb89415222e9403e07a93ef512a93ed392e93cd976f92e0a5cc925f47ca9250f5f5924c0e4491efe88a916cbbed90bdf75290bb5efa
  | 8, 10 => 0xb5384203b4cd11d0b3ddf453b398956eb36f1e86b3491b5db3294770b2eae545b29d1a79b2840b19b1935d20b0ba412eafe6373aafb0ccd5af22ab5caedf1bd4ae730745ae13f666adb40031ad8c9cebad50cfe1ad3efc7bad3ba4e2ad274163ac905a35ac857047ac4c2b00ac0707d9ac040c56ac03c689aba938e9ab623f55ab5143c1aaf8f363aaab0016aa5b6ceaaa15d0baa9e83c70a9dcb0daa920f00ca8f03e1ea8d2b317a850758ba8249728a7ed7759a7d6ccb2a7b45779a7a34756a787170ba77df1eca7325707a707e295a6e179b0a69ea38aa64c4c6fa6132c8fa5b90342a5979a20a437d960a4219285a3cc046ea390573ea34f92c2a2ff08ff
  | 8, 11 => 0xc5abd254c577fa23c56e85b2c4c8dfafc4c3a943c401c7bcc3cac511c3c94e1ec397ce49c368f1c3c35c2706c31a71ffc2501cf3c23db30dc1c961a3c1c7c6d9c19dc935c13f69a4c07263b9c058511fc0327cabc01f313fbffa6377bf5cbc94bf043721be91d0bebe9151c1be46a967be3fcc75be3cff8dbe33af47be137c31bdadf2e6bd501a59bd248dbdbceb6dddbce3f9d8bc61b383bbed526bbb533fbabaf6b536bab74564ba7e2584ba6412eaba5dd02cb9c254c7b957f782b94a176eb9344ae2b917cd8fb8df237ab8a6039ab87c35b6b7f3667ab7df36a2b777c4cfb76a8e48b7304f88b6e81122b6b87180b6ad522db640ec43b624cd16b5f3d32a
  | 8, 12 => 0xd8f8827bd8f8205fd8bf007fd8b1e2cdd8a058a1d83ae811d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd66023efd64c01abd5d6e2f0d5c491f4d5a17579d56e1b5dd5615f69d4faffb6d4cda1f0d46d5c29d4029aa7d3803890d3360f72d303e22ad2ef6187d2cc32a8d2c8fe18d18f0176d0dfde90d0deac72d0cad57cd0a04b2cd07be750cfb04a49cf7e006acf2bfc21cf1dfca2cd12eb77cd087d4bcbf8a2e1cbd11ae8cbc2a3a1cb9ed109cb4cccc0cb2b9d74caea6e3dcaa8a944ca44272eca2f2fbbc95ae30ec9317ce4c894752ec88e04d1c7b2b977c78ef939c78e6c5ac6ab8cbfc67942e0c664f7cdc647bb61c6273e97c5e83703
  | 8, 13 => 0xe819b351e815afe5e7b46f4be7484ecae682d354e646e807e60659a2e5c574c0e5c202e2e5b9d19ce5b3348ae55f5cede5439b84e54102c5e527729ee4f1973be4ee52bee48b24f7e47ff537e454469de3fb291be3bc4c74e2b31bb3e290784ce2699555e1daa23be145aa89e11b01c6e104526ce0c4e29ae08bc2bae071b020e009c248dfdf8bdfdfdf4dd6dfd4dfaadf752a01df632782df333469df3041e7df23b7b0deea97d0ded08536de8f0600ddcd7784dda70b2cdd836026dd5f96a2dd3decbedd2676c2dcdb46dbdcb51412dcae7700dc2cadd6db9cc1d4db9571fcdb30b50fdb22e5a3db1f1e4fdb1011a3dad0a465da3e4308d980a4dad92f797b
  | 8, 14 => 0xfa3b72c5fa227f4ff9cf5244f94f35b3f9117f60f886cad6f7705476f72286d7f6b1a46cf69a75cff6434feef605fcfef5fca222f5d284e5f5c31063f59dd27af589f083f515e49cf50052a3f4a9c41bf4a87c20f3f7ad9df3481209f2d80fa1f2d2750bf2721ab8f1b3c92ff19e7e90f18e3f7cf1551f9cf11dc1c5f11ca230f0fd7c3cf0f80b73f0c94cbff099d9e3f041f989f029c6c2efced22eefbcf3f8ef9e618def8f5aa1ef56e089ef463ff4ef3c85c6ef3b14b5ee9ef714ee936416edace6e2ed529dd5ed407379ecc251f9ec3b263cec02065ceba3be96eb9a0147eb6e52dfea37daa7e9c11186e98519f3e955a311e93f5a03e8a21715e8509b6c
  | 8, 15 => 0xff369139ff1600c5fe2ac210fe1aa226fdcbb131fdae81a5fd95197efd85449cfd78f5a3fd5e2e2ffd2dc5bcfcfd74c7fc959272fc566e63fc481500fbf0e057fbd7cab9fbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faae730745ac905a35aa83b7faaa179779a68b9523a31aba40a11191f49222e77085e9baae7c19601d7be7163e7b9511f576ad3d026aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e23343d60ba325f8e1f30be63352efa42272eaf12402a92cbe4227957f715d5932112859ef012462f1e120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc0ccc0ccc0ccc0cc00cc00cc00cc00ffff0000aaaa0000ffff0000aaaa0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ccc0ccc0cc80cc80cc00cc00cc00cc00ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa333f333f777f777f33ff33ff77ff77ff
  | 0, 1 => 0xeeeaeeeaaaaaaaaaeeaaeeaaaaaaaaaa8880888088808880880088008800880055555555555555555555555555555555ffff000000000000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ccc0ccc088808880cc00cc0088008800ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000
  | 0, 2 => 0xffffffff00000000ffffffff00000000ffffc0c0ffffc0c0ffffc000ffffc000555555550000000055555555000000000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff0f000000000fffff0f000000000f0f00000f0f00000f0f00000f0f00000ccc0ccc0c8c0c8c0cc00cc0088008800
  | 0, 3 => 0x88888888888888888800880088008800ffffffffaaaa0000ffffffffaaaa0000fff0fff0aaa0aaa0ff00ff00aa00aa00fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccc00000000cccccccc00000000ffffffffffff0000ffffffffffff0000333f333f333f333f33ff33ff33ff33ff
  | 0, 4 => 0xeeeeeeee00000000eeeeeeee00000000ffffffff00000000ff00ff000000000000000000cccccccc00000000cccccccccc00cc0088008800cc00cc0088008800cccccccc888888880000000000000000fff0fff000000000ff00ff0000000000ff00ff00ff00ff00ff00ff00ff00ff00eeeeeeeeaaaaaaaaeeaaeeaaaaaaaaaa
  | 0, 5 => 0xffffffffffffffff0000000000000000fcfc0000fcfc0000fcfc0000fcfc0000000f000fffffffff00ff00fffffffffffff0fff0fff0fff0ff00ff00ff00ff00cccccccccccccccccccccccccccccccccccccccc88888888cccccccc88888888fcf0fcf0fcf0fcf0cc00cc00cc00cc00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 0, 6 => 0xfff00000fff00000fff00000fff00000f0f0f0f0f0f0f0f0f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffff333f333fffffffff33ff33fffffcfffc00000000ffccffcc00000000ffffffffaaaaaaaaffffffffaaaaaaaaccccc8c888888888ccccc8c888888888aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 7 => 0xaaaaaaaaffffffffaaaaaaaaffffffffcc00cc00cc00cc00cc00cc00cc00cc00cccccccccccccccc000000000000000000000000ffffffff00000000ffffffffcccccccc88888888cc00cc008800880000000000555555550000000055555555ffccffccff88ff880000000000000000ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 8 => 0xfcf0fcf0f8f0f8f0cc00cc0088008800f0f0f0f0f0f0f0f0f0f0f000f0f0f000e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0000f000f000f000f00ff00ff00ff00ffcccccccc88808880cccccccc88008800eeee0000eeee0000eeee0000eeee0000ccc0ccc000000000cc00cc0000000000eeeaeeea00000000eeaaeeaa00000000
  | 0, 9 => 0xe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a088888888888888888888888888888888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffaaaaffffaaaaffffaaaaffffaaaafcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0c0c0c0c0c0c0c0c0c000c000c000c000fffffffff0f0f0f0fffffffff0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 10 => 0xffffffffaa00aa00ffffffffaa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fff0fff0fff0fff0fff0fff0fff0fff0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00ffccffccaa88aa88ff00ff00aa00aa00ee00ee00aa00aa00ee00ee00aa00aa00
  | 0, 11 => 0x33333333333333333333333333333333fff0fff0ffa0ffa0ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0fffafffa00000000ffaaffaa00000000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0fffff0f0fffff0f0fffff0f0fffff0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fff0fff088808880ff00ff0088008800
  | 0, 12 => 0xfff0fff000000000ff00ff00fff0fff0faf0faf0ff00ff00aa00aa00fff0fff000000000fff0fff000000000ccc8ccc888888888cc88cc8888888888ffc0ffc0ffc0ffc0ff00ff00ff00ff0033333333777777773333333377777777eeee0000aaaa0000eeee0000aaaa0000cccccccc00000000cc00cc0000000000
  | 0, 13 => 0xfffafffaaaaaaaaaffaaffaaaaaaaaaa33333333ffffffff33333333fffffffffffa0000fffa0000ffaa0000ffaa000000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00ccc0ccc088808880ccc0ccc088808880f0f0f000f0f0f000f0f0f000f0f0f000fff0fff0ccc0ccc0ff00ff00cc00cc00
  | 0, 14 => 0xffffffff000f000fffffffff00ff00ffaaaa8880aaaa8880aaaa8800aaaa8800fcf00000fcf00000fcf00000fcf00000ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888333333337777777733ff33ff77ff77ffffccffcc00000000ffccffcc00000000ccc0ccc000000000ccc0ccc000000000
  | 0, 15 => 0xaaaaaaaa00000000aaaaaaaa00000000eeeaeeeaeeeaeeeaeeaaeeaaeeaaeeaaffffffff33333333ffffffff33333333aaaa8888aaaa8888aaaa8888aaaa8888000f000f555f555f00ff00ff55ff55ffcccccccccccccccccc00cc00cc00cc00ffffccc000000000ffffcc0000000000fcfcfcfc00000000fcfcfcfc00000000
  | 1, 0 => 0xfffffff000000000ffffff0000000000ccc0ccc0ccc0ccc0cc80cc00cc80cc00cccccccccc88cc88cc00cc00cc00cc00fcf0fcf000000000fcf0fcf000000000ff00ff00aa00aa00ff00ff00aa00aa00eeea0000eeea0000eeaa0000eeaa0000fcf0fcf0a8a0a8a0cc00cc0088008800ffc0ffc0aa80aa80ff00ff00aa00aa00
  | 1, 1 => 0xffffffffaaaaaaaaff00ff00aa00aa0000000000ccc0ccc000000000cc00cc00ffccffccff88ff88ff00ff00ff00ff00ffffffff88808880ffffffff88008800ffffffffaaa0aaa0ffffffffaa00aa00f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0c0c0f0f0c0c0f0f0c000f0f0c000ccccccccccc0ccc0cccccccccc00cc00
  | 1, 2 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0aa00aa00aa00aa00ffffccc0ffffccc0ffffcc00ffffcc00ccc00000ccc00000cc000000cc000000ffffffffccc0ccc0ffffffffcc00cc00eee0eee0aaa0aaa0ee00ee00aa00aa00333f333fffffffff33ff33ffffffffff
  | 1, 3 => 0xffffffffaaaaaaaa0000000000000000cc33cc33cc33cc33cc33cc33cc33cc33c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f000f000f000f000f000f000f000f000ffffffffeeeeeeee0000000000000000ffff8880ffff8880ffff8800ffff880033ff33ff77ff77ff33ff33ff77ff77ffcccccccccccccccccc00cc0088008800
  | 1, 4 => 0xffff0000eeee0000ffff0000eeee000033ff33ff33ff33ff33ff33ff33ff33ffffffffff00000000cc00cc0000000000ffccffccffccffccff00ff00ff00ff0000000000cccccccc00000000cc00cc00ffe0ffe0ffe0ffe0ff00ff00ff00ff00ffffffffccccccccff00ff00cc00cc00f0f0f0f0f0f0f0f00000000000000000
  | 1, 5 => 0x333333333333333333ff33ff33ff33fff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffccccccccffffffffccccccccfffffffff0f0f0f00000000000000000ffffffffffaaffaa0000000000000000cccccccc88888888cccccccc88008800f0c0f0c0f0c0f0c0f000f000f000f000ffffffffff00ff00ffffffffff00ff00
  | 1, 6 => 0xffccffccffccffccffccffccffccffccff00cc00ff00cc00ff00cc00ff00cc00c0c0c0c0c0c0c0c00000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff0000000000000000000000ffffffffffffffffff33ff33ff77ff77ff33ff33ff77ff770000000000000000ffffffffaaaaaaaa
  | 1, 7 => 0xffffffffffffffffff00ff00aa00aa00ffffccccffffcccc00000000000000000f000f000f000f000f000f000f000f00cccccccc88888888cc88cc8888888888fc00fc00fc00fc00fc00fc00fc00fc00ff00ff0000ff00ffff00ff0000ff00ffcccc0000cccc0000cccc0000cccc0000333f333f333f333f333f333f333f333f
  | 1, 8 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00fa00fa00ff00ff00fa00fa00ffffffff00000000ffccffcc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000ff00ff00ff00ff0000000000000000cccccccccccccccccccccc00cccccc00ffffffffffffffffcc00cc00cc00cc00
  | 1, 9 => 0xff00ff00ff55ff55ff00ff00ff55ff55fafafafafafafafafa00fa00fa00fa000000ffff0000aaaa0000ffff0000aaaacccfcccfcccfcccfccffccffccffccfffff0ff00fff0ff00fff0ff00fff0ff00000000000000000000ff00ff00ff00ffffffffff33333333ffffffff33ff33ffffffffffcccccccc0000000000000000
  | 1, 10 => 0xffccffccffccffcc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaa0000ffff5555ffff0000ffff5555ffffff00ff00ee00ee00ff00ff00ee00ee00cccccccccccccccccc88cc00cc88cc00ffffffffffffffffcc00cc0088008800ffffffffffffaaaa0000000000000000
  | 1, 11 => 0xcccccccccccccccccc0ccc0ccc0ccc0cfff0fff0fff0fff0ff30ff30ff30ff30ffffffffffffffffff000000ff000000ffffffffa0a0a0a0ff00ff00a000a000aa55aa55aa55aa55aa55aa55aa55aa55ffffffffffffffffff00ff000000000033333333ffffffff33ff33ffffffffff00ff00ff00aa00aa00ff00ff00aa00aa
  | 1, 12 => 0xffaaffaaffaaffaaffaaffaaffaaffaafcfcfcfc00000000fcf0fcf000000000ccc8ccc8ccc8ccc8cc88cc88cc88cc88fffffff0fffffff0ffffff00ffffff00fff00000fff00000ff000000ff000000ffffffffffffffff3333333377777777eeeeeeee00000000eeaaeeaa00000000ffffffffaaaaaaaacc00cc0088008800
  | 1, 13 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0c000c000c000c000ccc8ccc888888888ccc8ccc888888888ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffc0ffc0ffc0ffc00000000000000000aaaa8888aaaa8888aaaa8800aaaa8800
  | 1, 14 => 0xfcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8c0c0c0c080808080c0c0c0c080808080000f000f000f000f000f000f000f000faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000ff00ff55ff55ff00ff00ff55ff55ffeeeeeeeeaaaaaaaaee00ee00aa00aa00a8a88888a8a88888a8a88888a8a88888eeeeeeeeeeeeeeee0000000000000000
  | 1, 15 => 0xfcf0fcf000000000cc00cc0000000000ffff0000fafa0000ffff0000fafa000000000000ffffffff00000000ff00ff00aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffccccffffccccffffcc00ffffcc00cccc0000cccc0000cc000000cc000000fffffffffffffffff000f000f000f000ffffffffffaaffaaff00ff00ff00ff00
  | 2, 0 => 0xaaaaaaaa55555555aaaaaaaa55555555fffff0f0fffff0f0ff00f000ff00f000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceeeeeeeeaaaaaaaa0000000000000000f00ff00ff00ff00ff00ff00ff00ff00ffffafffafffafffaffaaffaaffaaffaacfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 2, 1 => 0xfff3fff3fff3fff3ff33ff33ff33ff33ff00ff0088008800ff00ff0088008800ffffffffaaaaaaaaffaaffaaaaaaaaaacccccccc80808080cccccccc80808080ee00ee00ee00ee00ee00ee00ee00ee00ff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00fef0fef0fef0fef0ee00ee00ee00ee00
  | 2, 2 => 0xffff8888ffff8888ffff8800ffff8800ff00ff00ff00ff00aa00aa00aa00aa00ffffffff00000000cccccccc00000000ffff0000ffff0000fff00000fff00000ffffffff88888888ffffffff88008800eeeecccceeeecccc00000000000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fff00ff00ff00ff00ff00ff0000000000
  | 2, 3 => 0xfff0ffc0fff0ffc0ff00ff00ff00ff00eeeecccceeeeccccaaaa0000aaaa0000ffccffccff88ff88ffccffccff88ff88ffffffff00000000ffffffff00ff00ffccccc0c0ccccc0c0ccccc0c0ccccc0c0fafafafafafafafa0000000000000000ffffffffaaaaaaaaff00ff0000000000ff00ff00ff00aa00ff00ff00ff00aa00
  | 2, 4 => 0xfff0fff0fff0fff00000000000000000ffffffffffffffff0000000055555555cccccccccccccccc0c0c0c0c0c0c0c0cff00ff00ff00ff00ff00ff00aa00aa00cccccccccc88cc88cccccccccc88cc88ffffffff00000000ffaaffaa00000000cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 2, 5 => 0xffff0000ffff5555ffff0000ffff5555ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccc8888cccccccccccc8888fcf0fcf0fcf0fcf0fc00fc00fc00fc00ffffffffaaaaaaaaffffffffaa00aa00ffffffff00000000fff0fff000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0eeaa0000eeaa0000eeaa0000eeaa0000
  | 2, 6 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33303330333033303300330033003300f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffff0000a0a00000ffff0000a0a00000ff00ff00cc00cc00ff00ff00cc00cc00cccccccccccccccc8888000088880000ffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 7 => 0xcccccccccccccccccccccccccc00cc00eee0eee0eee0eee0ee00ee00ee00ee00f0f0f0f0f0f0f0f0f0a0f000f0a0f000ffffccccffff88880000000000000000cccccccc88008800cccccccc88008800f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fff0fff0fff0fff0cc00cc00cc00cc00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 2, 8 => 0xffffffff888888880000000000000000ffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fffffafaaaaaaaaafffffafaaaaaaaaaf0f0f0f0a0a0a0a00000000000000000ffccffcc00000000ff00ff0000000000
  | 2, 9 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c30000000000000000f0f0f0f0f0f0f0f0ffffccccffff8888ffffccccffff8888cccc000088880000cccc000088880000f0c0f0c0f0c0f0c0000000000000000000cc00cc00cc00cc00cc00cc00cc00cccfcfcfcfcfcfcfcf0000000000000000cccccccccccccccc8800880088008800
  | 2, 10 => 0xff00cc00ff008800ff00cc00ff008800ff00aa00ff00aa00ff00aa00ff00aa00030f030f030f030f33ff33ff33ff33ff003300330033003300ff00ff00ff00fffcfcfcfcfcfcfcfc0000000000000000ffffccccffffccccffffccccffffccccffccffccaa88aa88ffccffccaa88aa8800000000ffffffff00ff00ffffffffff
  | 2, 11 => 0xfff0ccc0fff0ccc0ff00cc00ff00cc00fcfcfcfcf8f8f8f80000000000000000cccccccc33333333cccccccc33333333ff00ff00ff00ff00cc00cc0088008800fff0fff0fcf0fcf0ff00ff00cc00cc00fff0fcf0fff0fcf0ff00cc00ff00cc0099999999999999999999999999999999fffff0f0fffff0f00000000000000000
  | 2, 12 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0ff33ff33ff33ff33ff33ff33ff33ff33fffffffffafafafa0000000000000000f0f0c0c0f0f08080f0f0c0c0f0f08080fffffffffff0fff0ffffffffff00ff00cccc8888cccc8888cccc8888cccc8888f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0000000005555555500ff00ff55ff55ff
  | 2, 13 => 0xfffcfffcfffcfffcffccffccffccffcc00cc00cc0088008800cc00cc00880088ffffffff00000000ffffff0000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0eeee0000eeee0000eeaa0000eeaa0000ffffcccc00000000ffffcc0000000000ccccccccc0c0c0c000000000000000000000000000000000cccccccc88888888
  | 2, 14 => 0xff00ff00ff00ff00ff000000ff000000ff0000ffff0000ffff0000ffff0000ff11111111555555551111111155555555ccccccccc8c8c8c8ccccccccc8c8c8c8ffff0000ffaa0000ffff0000ffaa0000a8a8a8a8a8a8a8a8a8a0a8a0a8a0a8a0aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffccccaaaa8888ffffccccaaaa8888
  | 2, 15 => 0xfcfc0000f8f80000fcfc0000f8f80000ff00ff00ff00ff00f000f000f000f000ffffffffccccccccffffffffcc00cc000000000000000000ccccccccccccccccfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000ffff0000aaaa0000aa00aa00aa00aa00aa00aa00aa00aa00
  | 3, 0 => 0xffffffff88888888ff00ff00880088000f0f0f0f0f0f0f0f0fff0fff0fff0ffffcfc0000fcfc0000fcf00000fcf00000fff3fff3fff3fff3ff00ff00ff00ff00fff0fff0fff0fff0ffa0ff00ffa0ff00fc00fc00f800f800fc00fc00f800f800000c000c000c000c00cc00cc00cc00ccccccccc0ccccccc0cccccc00cccccc00
  | 3, 1 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffffffffffffff0fff0fff0fff0ff0f0c0c0f0f0c0c00000000000000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffff5500550055005500ffffffffffffaaaaffffffffffffaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaa5555aaaa5555aaaa5555aaaa5555
  | 3, 2 => 0xffccffcc00000000ffccffcc55505550555055505550555055505550f0f0f0f0f0f0f0f0f000f00000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffff0f0f00000f0f0000ffffffff00330033ffffffff00330033ffffffffffffffffffffffffff00ff00ffffcc00ffffcc00ffffcc00ffffcc00
  | 3, 3 => 0xf000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f0f0f0f0f0f0f0f03030303030303030ffffffff0a0a0a0affffffff0a0a0a0affffffffffffffffffffff00ffffff00eeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffffffffffff33ff33ff33ff33
  | 3, 4 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cccccccccccccccccccffccffccffccffccccccccddddddddccccccccddddddddf0f0f0f0f0f0f0f0f0f0f0f0f0f00000fffffffffafafafafffffffffafafafaffffffffffffffff3300330033003300fcf0fcf0fcf0fcf0000000000000000000000000000000000fff0fff0fff0fff
  | 3, 5 => 0xffccffccffccffccfcfcccccfcfcccccfcfcccccfcfcccccfff0f0f0fff0f0f0ff000000ff000000f3f3f3f3f3f3f3f300000000000000000000000000000000fffffffff0f0f0f0ffffffffffffffff3030303030303030ffffffffffaaffaaffffffffffaaffaacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 3, 6 => 0x33333333333333333300330033003300ffff5050ffff5050ffff5050ffff50505555444455554444555544445555444400000000fcfcfcfc00000000fcfcfcfcffffffffffffffffffff0000ffff00000505050505050505050505050505050500000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 3, 7 => 0xffffffffffffffffffaaffaaffaaffaaffffffff11111111ffffffff1111111111111111111111111111111111111111ccccccccccccccccccc0ccc0ccc0ccc0ff30ff30ff30ff30ff30ff30ff30ff30000000000000000033ff33ff33ff33ff000000005f5f5f5f000000005f5f5f5fffffffffffffffffffffffffaaaaaaaa
  | 3, 8 => 0xff33ff00ff33ff00ff33ff00ff33ff0000005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffffffffff11111111111111111f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0000000000000000fcfcfcfcfcfcfcfcccccccc0ccccccc0ccccccc0ccccccc0
  | 3, 9 => 0xfafaf0f0fafaf0f0aaaa0000aaaa0000cfcfcfcf00000000cfcfcfcf00000000eeeecccceeeecccceeeecccceeeecccc0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03030303030303030303030303030303ffffffffffffffffaa00aa00aa00aa00ffffffff00aa00aaffffffff00aa00aa0000ffaa0000ffaa0000ffaa0000ffaa
  | 3, 10 => 0xcc88cc88cc88cc88cc88cc88cc88cc880000fcfc0000fcfc0000fcfc0000fcfcffffffffffffffff0c0c0c0c0c0c0c0cffff0000ffff0f0fffff0000ffff0f0fffffffffffffffff00330033003300333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffffff30303030ffffffff30303030
  | 3, 11 => 0xfcccfcccfcccfcccf000f000f000f000ff22ff22ff22ff22ff22ff22ff22ff22ffffffffffffffff000f000f000f000f00003333000033330000333300003333ffffffffffffffffffffffff00000000ffff1111ffff1111ffff1111ffff1111ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffff3333000033330000
  | 3, 12 => 0xffffffff000f000fffffffff000f000f00000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcffffffffffffffffffccffccffccffcccccccccccccccccccccccccc88888888ffeeffeeaaaaaaaaffeeffeeaaaaaaaacccccccccccccccccc88cc88cc88cc88fffffffffffffffff0f0f0f0f0f0f0f0
  | 3, 13 => 0xffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff03030303ffffffff03030303cccccccccccccccccc000000cc000000ffffffffffffffff00000000ff00ff00ffff0055ffff0055ffff0055ffff0055000000000000000000ff00ffffffffff33003300330033003300330033003300
  | 3, 14 => 0xcccccccccccccccccccc0000cccc000000000000fff0fff000000000fff0fff0ff11ff11ff11ff11ff11ff11ff11ff11fffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffff00000000ffff0000ff00ff00ff00ff00ffccffccffccffccffffffffaaaaaaaacccccccc88888888f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 3, 15 => 0xffffffffffffffff0f0f0f0f000000000000000000000000ffffccccffffcccccccccc00cccccc00cccccc00cccccc00ffffffffffffffffaaaaaaaaaaaaaaaa00000f0f00000f0f00000f0f00000f0ffaf0faf0faf0faf0aa00aa00aa00aa00fffffffff0f0f0f0ff00ff00f000f000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 4, 0 => 0xff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff03030000000000000000c0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffffffffff05050505050505050000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffffffffffffff0a0a0a0a0a0a0a0a
  | 4, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c800ff00ff00cc00cc00ff00ff00cc00cceecceecceecceeccaa00aa00aa00aa00ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffff3333333300000000cccccccccccccccc8888888888888888ffffffffffffffff3f3f3f3f3f3f3f3f
  | 4, 2 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f3f3f3f3f3f3f3f33333333333333333aaafaaafaaafaaafaaafaaafaaafaaafcccccccccccccccccc00cc0000000000cf00cf00cf00cf00cf00cf00cf00cf00ffffffffbbbbbbbbffffffffbbbbbbbbafafafafafafafafafafafafafafafaf
  | 4, 3 => 0xffffffffffffffff000000000f0f0f0ffefefefeaaaaaaaafefefefeaaaaaaaaffffffffffffffff0000000033333333ffff0a0affff0a0affff0a0affff0a0affccccccffccccccff000000ff000000ff00ff00ff00ff00fff0fff0fff0fff0000000000f0f0f0f000000000f0f0f0faaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 4, 4 => 0xf0f00000f0f00000f0f00000f0f000000330033003300330033003300330033ecececececececececececececececec000000000000000055ff55ff55ff55fffff0fff0f0f0f0f0ff00ff0000000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaafcfcfcfcf0f0f0f000000000000000000000000000000000ffffffffcccccccc
  | 4, 5 => 0xffff000fffff000fffff000fffff000fccccccccccc0ccc0ccccccccccc0ccc0ffffffff0000aaaaffffffff0000aaaaffffffffffffffff0000ff000000ff00eeeeccccaaaa0000eeeeccccaaaa00000000000055ff55ff0000000055ff55ff0000eeee0000eeee0000eeee0000eeeeffff0f0fffff0f0fffff0f0fffff0f0f
  | 4, 6 => 0xf0f0f0f0f0f0f0f0a0a00000a0a00000000000005555ffff000000005555ffff00cc00cc00cc00cc0000000000000000ffffffffeeeeeeeeffffffffeeeeeeee0000000000000000fff0fff0fff0fff0e0e0e0e0e0e0e0e00000000000000000000000ff000000ff000000ff000000ffffffffffa0a0a0a00000000000000000
  | 4, 7 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0fcfc0000f0f00000fcfc0000f0f00000eecceeccaa00aa00eecceeccaa00aa00ececececa0a0a0a0ececececa0a0a0a0fcfcfcfcfcfcfcfcfc00fc00fc00fc00ff33ff33ff00ff00ff33ff33ff00ff00ccc0ccc0ccc0ccc00000000000000000000000000000000000cc00cc00cc00cc
  | 4, 8 => 0xf0f0f0f000000000f0f0f0f00000000000000000000000000ffffff00ffffff000000004444444400000000444444440000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0f0000000f0000000ff00ff33ff00ff33ff00ff33ff00ff330e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000777777770000000077777777
  | 4, 9 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff0fff0fff0fff0fff0fff0fff0fff0fccccccccccccccccc0c0c0c0c0c0c0c0ffffffff00000f0fffffffff00000f0fffffffffffffffff00000f0f00000f0fffccffccccccccccff00ff0000000000ffffffff0f0f0f0fffffffff0f0f0f0f
  | 4, 10 => 0x5555ffff5555ffff00ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ffffffff33003300ffffffff33003300eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffccccccccccccccccffffffff33330000ffffffff33330000
  | 4, 11 => 0xf0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fffffffffffffffffffaaff00ffaaff000000000033333333000000003333333354545454545454545454545454545454ffffffffffffffff2222222222222222aaaaaaaa88888888aaaaaaaa88888888afaf0000afaf0000afaf0000afaf0000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 4, 12 => 0xffffffffffffffff0303030303030303cccccccc88880000cccccccc8888000000000000eeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ffabababababababababababababababab00ee00ee00ee00ee00ee00ee00ee00ee00ff00cc00ff00cc00ff00cc00ff00ccffffffff00003333ffffffff00003333
  | 4, 13 => 0xffffffffffffffff0000333300003333ff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccf0000000000000000eeeeeeeeeeeeeeee00550055005500550055005500550055ffffffffffffffff0f000f000f000f0033303330333033303330333033303330ffffffff00000000ffffffff33333333
  | 4, 14 => 0xfffff0f000000000fffff0f0cccccccccccccccccccccccc000000000000000000000000fffff0f0fffff0f0ffffffff22222222ffffffff22222222ffffccccffffccccff00cc00ff00cc00ffffffffffffffffcccccccc88888888ff03ff03ff03ff03ff03ff03ff03ff0344444444000000004444444400000000
  | 4, 15 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccccccccccccccc000c000c000c000f0f0f0f0f0f0f0f0a000a000a000a000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff88888888cccccccc88888888cccccccc
  | 5, 0 => 0xffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccceecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000
  | 5, 1 => 0xffffffffff000000ffffffffff000000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff0000000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffcc
  | 5, 2 => 0xffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 5, 3 => 0xffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa44444444444444444444444444444444
  | 5, 4 => 0xfffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffcc000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000ffffff00ffff0000ffffff00ffff0000
  | 5, 5 => 0x333333333333333300ff00ff0000000000ff00ff00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aafffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefefff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 5, 6 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 5, 7 => 0xffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0fafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffccccffff0000ffffccccffff0000ffffffffffffffffcccc0000cccc0000
  | 5, 8 => 0xf0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f0000050505050505050505050505050505050ffffffffffffff00ffffffffffffff00cccccccccccc0000cccccccccccc0000fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafa
  | 5, 9 => 0xffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00f0f0f0f0f000f000f0f0f0f0f000f000
  | 5, 10 => 0xffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeee00ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc
  | 5, 11 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc55005500550055005500550055005500faf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffff0f0f0f000000000
  | 5, 12 => 0xffffffffffffffffffffffffccccccccfffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x80a00414400c0a0041340481101c01400c0504001400c0203c0e40180501c0140180202801400c020280d40300b01c01400c0202801400c050280140240801c0140180501001400c02004004
  | 5, 0, 0 => 0xc0201c010954220080700414500c050900108d4030080f01c01500c2201c0104d41700c0202801505c0200418051403084020801f507803008070054030740202801505c030700706d4030081a01c0150640c0080700541700c0106013505c160080700540300807034155
  | 5, 0, 1 => 0x5c370d83500543400c0201c01500c2c0080a0054030cc0201c0150c8030080a00541700c07034135084020c4300bd4170b80201c01500c0201c010b5403074020ac01500c1d0142b00540c0b00b0ac01500c020a8290054030082801c01500c0209c070054030980201c015
  | 5, 0, 2 => 0x5c030080700541700c0501c01500c1d008070054170084201c01500c0201c410054030084001c01500c0201c3f0054060143e0043d500c0206801061403084020ec01500c02004180f1403084050ec01500c0201c010e94170080703414500c02090010e54170e00201c015
  | 5, 0, 3 => 0x5c030080713543400c0200418505c4c008070c141700c4b128015000030080a0050030081a01c0d500c0201c0d0f144900c0801c01500c2c0a80104d403014240043d505c03120070054030082a11c01505c031180700541700c4501c01500c020a8011114030b00210c015
  | 5, 0, 4 => 0xc1d0082b0354060082400423500c2c00828139403160020ac01515c030080700541700c0201c56500c550083b0054030082403423505c031500700541700c5301c0150c8030080700543200c0501c01505c030080714942c0082a00414500c510083e0054031404f1382f5
  | 5, 0, 5 => 0xc630082a0054030b0020046250846113c4e0bd4030080718001500c1d0080117d403084020ec0d50185e0142b005403174360ac01500c5c00807005406074020ac01505c030080716d4030082b02801505c5a0440700541700c0200418500c021040106141700c5901c015
  | 5, 0, 6 => 0xc6b0086a0054170dc0201c01500c0201c0a00541700c6901c01500c680081a0054060b0050ac01500c020f83b0054030080700467500c660142b005403194360ac4d505c370d82b1354030b00219001500c0201c41035403154360a80150c80300801061406084020ec015
  | 5, 0, 7 => 0x1d0030080700547300c0201c01500c5e0082a005403178050a801500c22008010614030840200472500c71008070054030087001c0150c803008070354031bc0201c01500c1d0082a005403008070046e505c6d008070054170180201c01500c020ec011b14031940201c015
  | 5, 0, 8 => 0xc2200807035403008410040e5018210147a00547900c0201c01500c780080700541700c0203418504803008070054030b0020a801500c2c0142a00547700c0201c0150482c0442b00541700c0204001505c03008071d94171d40201c0150c8060080700541701c0104c145
  | 5, 0, 9 => 0xc830083b0054020680700414505c022080700540201c010503c500c020ac81005403200020ac01500c1a01c0104d41700c0501001500c07004130f143200c0201c7f505c030087e03947d00c0201c01505c03008071f143200c0204001505c0302c070054030082b0047b5
  | 5, 0, 10 => 0xc020ec2400541700c8901c01500c210080a00540308802220015074020ac0105148700c0201c01500c020a80a00541700c0221801500c0201c010554170240201c01500c1d0ac0104d43200c05010015008240041408d40320c0221401500c84008070054030900104c235
  | 5, 0, 11 => 0xc8f0083500540320c051e80150080710401051403008070048e505c0301c0104d403174021e80150182c0082a005403198020a801500c071040104d40323402090015084020ec010514030b0020a80d5230030080700548b00c0201c01500c210ec0104d41700c8a01c015
  | 5, 0, 12 => 0xc020049908d4320080700414500c830149800549700c0201c01500c020a80700543200c0700413505c03258070054031bc020ac95505c940089300541700c360d44d500c650087a1354170dc021e84d52480300841005403008910ac01505c0201c0105140300807004905
  | 5, 0, 13 => 0x5c9a008070054090b0080ac015
  | 6, 0, 0 => 0x5c030847a03413605c4c0b0020ac3060c803084020ec01605c030f89d06c2f61d0030083e0043d600c2c0082b0680d600c210082a00439605c030089c01c01605c030080712801600c210082a0049b600c2a004131b02f6084021082a0042f61cc030083e0043d600c2c0082b0343c6124030b0080ac01605c210b8021e8016
  | 6, 0, 1 => 0xc021e83e294016000030081a01c01505c03008240043d60c803290020f801605c750083e0043d600c210142a0042f60c8060083e0043d600c210087a004a3605c030b0020ac4d605c03288480ac01600c212840206801600003008070043c500c2100828138a0600c830142b0049f605c030089e0042f605c3e004130503d6
  | 6, 0, 2 => 0xc020a03e1382f600c211202a0042f605c03008a90f80162a01700c0201c01629c210082a0042f605c03154360ac0d600c020a0501382f605c210087a0341460c8030b0020ac01605c38084021e80160c8030b0050ac01600c6b0082a0046c600c020a8012982f60c803084022140160082a0046c0502f605c030b0020ac526
  | 6, 0, 3 => 0xc780083e0043d6000030082400423500cb1008011882f62c003084020a801600c21008012bc3c6048030083e0043d600c2c0080710401600c212b82a0042f62b4030b00206801605c03004a604c3d6024210202b004ac600c830082b004ab600c210087a0043a605c9400c0201c01605c37270350042f600c6b084022a8016
  | 6, 0, 4 => 0xc2c0080117c3c605c02004a60503d62d0b30082a0042f600c210087a0fc01600c2123c020a80162c8030082a09001615c030b0020ac01600c55194360ac01600c830082b0042360c81700c0201c01605c031e83e00413605c03008070046c605c550dc360ac01605c030b0020ac56600c210081a004af605c030083501c016
  | 6, 0, 5 => 0x5c032ec021e801600cba0082b0042f62c8030842a00413605c592e43e0042f605c021e83e00414605c031ac02004b8605c032dc0201c01600cb60082a0042f600c21144020ac01605c030b0590ac01600c020683e004b5600c020a04e1b02f600c550081a1e801600c2c0081a0045f600c210082a1342f600c550087a0043c6
  | 6, 0, 6 => 0x5c03154360045f605c030083530001600c212fc020a801600c020ac240049f605c5a0b0110ac01605c030080801c01600c6b0081a0d401605c031e80104c6c605c21008421e801600c210082a004be600c6b008350043c605c031e80104cbd600003074020ac0150c803008240043d600c21008bc0042f600c210080d1882f6
  | 6, 0, 7 => 0xc2c084020a801605c030083e1f03d600c210082a0043d605c03084021e801600cc5084021e801605c2e2ecc40042f605c0330c021e801600c2100801188a0600c210142a0043d6084021841a1382f600c020ac070043c605c03084051e801600c210082a004c2600c21098023040162c8210082a00414605c030ac29004136
  | 6, 0, 8 => 0x3240308402004af605c5a00c0201c01605c03084451e801600c020683e004c8601821008011882f60c8030083e1fc3d600c210082a31c2f600c2109802004af600c210082a1582f605c021e8011b01461f4030083e0043d600c210082a0349f600c020ac1a01c01600c5c0b0020ac01600cc60142b0042f6018210142b0342f6
  | 6, 0, 9 => 0xc020f8011882f60c8030b00201c01605c03084ce0ac1b600c211642a0042f600c55098021e8016018210142b004a0600c1a0f80104c3d62481700c0201c016084020a8013342f605c03084481e801605c030b00233001605c020ac2900414605c0332c021e801600c3e004130f03d605c0300835004ca605c03084461e8016
  | 6, 0, 10 => 0xc6b098020d40160081a0f8010503d600c210081a1e80d605c030840234801600003084020ec01500c020ac2400423600c020a8d10900160083e004140f03d600c210087a0343c612403084081e801600c210082a004d0600c830142b0042f6018210082a0049f600ccf0082a0042f6024210142b0042f600c2123c021e8016
  | 6, 0, 11 => 0x5c032d8021e801600c020a83e0049f605c03084021e84d600c210082a03423605c030f80104cd76018050ac3e0042f605c030842b3582f605c03008070040d605c03084023541f605c030880201c016168210442a0042f605c4c084021e8306084050ac013502f600cd30082a0042f62c803084020a04e600c21068c41582f6
  | 6, 0, 12 => 0xc2c0082b00467605c020f801050d7600c02004a60f03d6018210140117c2f60c803084021e801605c030082b36c2f600c21368020a80160c803084051e801600c832b82b0042f605c03290020f80d605c030700201c01600c210087a004d9600c02004621b02f6084020a0611382f600c840083e0043d600c020a8013602f6
  | 6, 0, 13 => 0x5c0312c360ac01600c020a8011b09f600c021e83e0043c600c210082b380016018050ac011b02f605c030840237c01600c8f20c020ac016018210082a00423605c03378020045f600c21374020a801605c030b0020ac0d600c21370020ac01605c030080724c01600c02068012983d6000030080710401505c031203e1382f6
  | 6, 0, 14 => 0x5c03198020ac01605c370b0020ac01600cb10082a0042f600c020a83e00423600c830a80104c2f600c21098021e80d600c020f8010543d605ce438c020ac01605c03084021e856605c090083e0043d605c030b0690ac01605c030b0020041860001700c0201c01500c210080138862600c020687a0f801600c21008e11e8016
  | 6, 0, 15 => 0xc830142b0043d600c6b20c020a801605c03084021e8e8620c020a8010502f600c050ac240042f600c021e8011b03c605c6d0b0020ac01605c0339c0201c01605c210b8c41582f600cbf20c050ac01605c21164b91f02f605c03084591e801605c060b0020ac01600c21398021e801600c650b0020ac01605c030b002394016
  | 6, 1, 0 => 0x5c03084021e8ea600c6f0b0020ac01605c030083e004e96048210442b004a0600c020ac1a0a401605c5a084111e801600c020a8011b023600c210142a0342f600c210082b0ec01605c0308402004af600c020ac290043c600c830082b0349f600c2c0082b0046e605c030ac0104c44600c020687a0046c600c2c0880201c016
  | 6, 1, 1 => 0xdc210082a0042f6018830082b0049f605c0318c021e801600c210082a004a0600c210142a004a0600c21008ed0042f600c710b0020ac01605cec084021e801600c260087a0f80160c8030b0020ac0d600c210a8013ac2f605c03154021e801605c030b0020045f605c020ac011101462c803084020046260c80308402260016
  | 6, 1, 2 => 0xc8060b0020ac01600c021402a0042f60c803198020ac01605c2c0ac0104c14600c210082a004f0605c031ac020d40161d0030b0020ac01600c020ac07104016018210082a0042f62c806084050ac016018210142a0042f61cc030b0020ac0160003200c0201c01500c213bc2b0042f605c03154361e801605c0312c2b3b8016
  | 6, 1, 3 => 0xc2a0900104c2f600c210082a3d02f600c020ac013cc9f605c030082b01c01600c020f8010f0d7600c020a83e0042f605c030b00201c0d600c050a83e0042f600c210087a18001600c260087a0046c60641700c0201c01600c21008f20ac01605c03008070047f600c5d2702b0042f600c210081a3c42f605c0312c0201c016
  | 6, 1, 4 => 0xc210087a004fd605c032ecc41582f61dc030b0020ac0160c80308402004af605c030848a0acfc605c03154021e84d605cfb084023e801605c03008f90d401600c830080117c9f600cf8084020a801600c210086a0042f600c020683e004d7600c213dcf60042f605c0312cc031001600c2123c2b00413605c030087a004f56
  | 6, 1, 5 => 0xc803154021e80160c8030b0020045f600c210082813904600c050a8011b02f605c0340c2b0042f600c2c1e0020ac01605c034080201c01600c552702a0042f605c030f801404136048030b0020ac01605c03084021e90060848f0082b00414600c020ac293fc01600c6b0082a0900163f8210142b0042f60082a090010502f6
  | 6, 1, 6 => 0x5c030b0020a801605c0342c481382f600d0a009090043d60c8031ac020d401605c03009080ac01600c210082b41c2f600c6b0842a0041360842a004130502f60001700c0200418500c652702b1342f600c210082a0343d605c03084021e80d605c21418110ac01605c031ac020d44d600c020a8011b02f605c034140201c016
  | 6, 1, 7 => 0x5c03008012983d6000030880201c01500d0e0082a0042f600ca4084020a80160c8030082b01c01600d0d084020acfc6018210082a0043d605c06084021e801600c65084021e80161ac210082a00414605c030b00b0ac01600c210082a004e2605c37084021e801605c03154a90ac01600c2c088020ac0d600c024303e0042f6
  | 6, 1, 8 => 0x1f4030b0020ac01600c020a83e0043d60c8030f80104c3d600c210087a0046e605c030b0020ac7c600c83008011882f600c020ac1a004446018210ac014442f600c210142a1fc2f600c02090f60042f605c03440021e801605c03008070041b605c030840700413605c0343c020ac01600c830142b0342f600c020ac011103c6
  | 6, 1, 9 => 0x5d17084021e801605c030087a00516600c830082a0049f600c2c0ac1a004136018830142b0042f600c2c0ac0104c3c600c21009151e801605d14084360ac01605c210080700414600c830142b004a0605c0315402004af625c030083e0043d644c03084021e801600c210a04e04c2f60c8030b0020ac7f605c030083e005126
  | 6, 1, 10 => 0xb0020ac010503c605c1146c3e0042f605c03008351e801600c210082a0051a600c020a8011b0c2600c21464020ac01605c030087a004bd600d180082a0042f600c6b084020a04e6084020a04e0502f62c803084020a801600c71084021e80162c803084050a801605c2e0f8c40042f60c8020f8010503d60c803084021e80d6
  | 6, 1, 11 => 0x1700c0201c0d505c0347c590ac01600c050ac013cc2f61d021008b91f02f600c2100860004af605c030b0021e801600c2c088020045f61d003084021e801605c030083e0051e60b0020ac1a004146084021842a0042f600d1d008240042f60c8030b0020a801647003084021e80161cc03084021e801600c020a8011b03d6
  | 6, 1, 12 => 0xc550087a180016018214802b0042f600c830140117c2f60c803008012983d600c020683e004be605c030080700495600c210082a1f02f605c030080700430600c020f80d0543d60c806084021e801605c030b00222001600cf820c020ac01600c21008310042f605c030082b00418605c030082b0a401605c211e80104c146
  | 6, 1, 13 => 0x5c024a03e0043d600c0242c2a0042f605c03008b901c01600c210082a00527600c210082a00526600c021402b00504605c030703e06c3d605c030f80104d2560c8030087a0f801605c550d82b00414600d240082a0042f600c830082a0042360640c0083e0043d600c83009230042f600d22084021e801605c21009210042f6
  | 6, 1, 14 => 0x5c090b0020ac016018210092d0042f600c211e0021e801605c034b0020ac01605c030080700413600c020ac3e38001604803084021e80164ac03084021e801600d2a084021e801605c0308402034af6078030083e0043d605c034a4021e801605c03008360d401600c21008201e801600c02090011882f600c220082b01c016
  | 6, 1, 15 => 0x5c03008070044e621c030b0020ac01600c210082a034a0600c210082a34401600c020a8240049f600c210082a3000160c8030087a0046c600c210046204c2f605c03154021e80d605c030b0020345f64bc210082a0042f600c21098460ac01600c2c0082b00415605c031ac4b31001600c590683e0042f600c020a92e0042f6
  | 6, 2, 0 => 0xc210a80104c9f600c210a8014442f605c550dc021e801600c21008070043c600c6b0840200462608402004620502f605c031ac020d40d600cc60082a0042f6018210082a0342f600c830142b1fc2f600c220082b0049560c8030082b0a401600d320081a004c8605c030083e00531600c210689d06c2f600c210a8014c0136
  | 6, 2, 1 => 0x5c030082b01c0d6018210082a004a0600c020a83e0342f600c210087a1800d605c214d42b0042f64d0210082b0042f605c030083e004af605c03154360d401600c020a03e0043d64cc210142b0042f600c0209c3e0043d600c210081a01c01605c0318c020d401600c55194021e801600c020f8010943d600c210082a004ca6
  | 6, 2, 2 => 0x5c030093801c01600c830082a0042f60c803084021e87f600c651ac020d40162c80320c050ac01600c830142a0042f6024210082a0042f61f403084021e801605c03084014dc2f6084020a8010509f60186b084050ac01605c371ac020d401605c030b00200536605c2e0083e0043d605c03084021e87c605c030b08a0ac016
  | 6, 2, 3 => 0x18020a83e0042f605c03008012bc6c600c210082400423600c210687a004136084020a8013502f600c214e82a0042f600c2113c1a1382f600c211e80104c3c600c020a8012642f600c020a83e004a0605c030f80d04c3d605c030082b4e401600c21008600041f600c020a82400423622c030b0020ac01605c0300807004186
  | 6, 2, 4 => 0xc21098024fc01600c550d82b0043c605c030093e0ac01605c030853d0ac016084021e8010503c62b41700c0201c016000030b0020a801505c020f80d0503d605c380083e0043d600c210082a0053c600c210a80104c23600c020a80d1b02f60c8030083e004d7605c030300201c01600c210093b0043d605c030090b1e8016
  | 6, 2, 5 => 0xc2150c2a0042f6084020a801050236508210082b0c02f600c6b008351c001605c030083e12801600c020a8011b0a0600c214802a0042f600c020f8010e83d6018210142b00541600c550d82b06801605c032903e004136084020687a00414600c021e83e18001600ca4500020f801600c630082b06801600c6b084020ec016
  | 6, 2, 6 => 0xc021e8600046c605c030f80104d49600c210081a00548600d0e0082b00547605c030080d2983d600c020f83f0043d600c210082a00546605ca40083e00414605c03008070045f605c030854512801605c4c00c0201c01605c21510460ac01605c030b02b004136018020a8011b02f600c21074020ac01600c210082a005046
  | 6, 2, 7 => 0x5c021083e0043d600c020a8240042f600c2123c050ac01605c031ac0201c01605c09084021e801600c050a8240042f600c210082a004ac600cbf20c020a801605c030f8c41582f605c030087a0f80d605c2c0082b00414600c21098020acea600c210987a00413605c0330c360ac01600c210a04f1382f600c020a8015282f6
  | 6, 2, 8 => 0x2c803084020a80d600c830ac014442f6084021081a1382f600c210094e0a8016534210094c0042f600c210082a0ec016018210082a1fc2f600c55098360ac0160c8030082b004446084260087a00414605c030083e0054b600c210087a00415605c0332c360ac01600c830082a0043d605c0320c021e801600c2123c020ac016
  | 6, 2, 9 => 0xc8030b02b00413605c030b0960ac01605d5200c0201c01605c030083e00501600d510083e0042f605c0312c021e801600c210087a00550605c030087a0346c600c210a80104c2f605ce400c0201c01605c030854f0042f6024210202b004a0605c030083e0043d600c210082a00547605c030143e0043d600c830ac0104c9f6
  | 6, 2, 10 => 0x2c806084020a801600c6b084020a801605c030080700444605c030083e005546084020a8010502f600c6b084050a8016084050a8010502f625c030b0020ac01600c210082a00553605c031203e0043d605c03084360ac4d620c020ac010509f605c03084891e801605c030082b0a40d600c2c0082b0a801605c030f8c416c2f6
  | 6, 2, 11 => 0x2c8030082a0f801600c8d084020a801600c020683e0343d61f4030b0020045f600c21008071040160c82c0082b00414600c21008011889f600c020f80d0f03d6124030203e0043d600d320082a0042f600c211201a1382f605c030b0020d401605c03558021e801605c030848a1e801605c030082b00555605c0343c020045f6
  | 6, 2, 12 => 0xca40083e0043c600c210142a00541600c2c0082b034156048210442b00558600c211e0c41582f6018210142b0049f600c21008f90a80160840209c421382f600d570082a0042f60c80320c021e801605c030087a0054a605c030083e1343d600c210087a29401605c030b00700413605d520b0022e401605c4c0083e0c03d6
  | 6, 2, 13 => 0xc020a95c0042f600c210082a004c862c8030082a0046c605c0356c020ac01605c03568020ac01600ca40081a0f801600c020a8240043d605c2c0080700414605c030083e034d7605c0338c0201c0163f8210082a0042f605c031a0020ac01605c03084025642f600c210082a00541600c210087a0ec0160c8030143e0043d6
  | 6, 2, 14 => 0xc2109c481382f605c030847a00413600c21500021e801605c030b01c0ac1b61241700c0201c01600c2c0082b06801600c220082b00444605c03408020ac95605c03008290045f600d0d084021e801605c03008cc00444600c210080118823600c210082a00558600c210095d0042f60640c0b0020ac01600c2c0082b0043c6
  | 6, 2, 15 => 0x5c210087a00414600c2c0882b00413605c0318d0531001605c031643e0043d600c215842a0042f605c03008070043c600c210082b00560605c0357c020ac01605c0300807004146078030b0020ac01600c5013c2b0042f600c210082a0055e60302102c2b004a0605c030083e1583d600c6b084022f001600c210a80104c3d6
  | 6, 3, 0 => 0xb0220082b00414600c215902a0042f600c5523c020ac0160c8030840201c0160c80320c0226001658c1700c0201c01605c030080731001600c020a8c00f801605c030b0024e04e605c034c8021e801600c830082a0342f605c030087a01c01608402069620c02f605c030081a01c01605c03154360ac016084020a8010503d6
  | 6, 3, 1 => 0x20c050ac010502f600c2c008280ac01659c210442b0042f600c2c008270ac01605c030082b03444600c710083e004d7600d660082a0042f600c020683e1f02f600c2c098020ac01600c2c0082b00425600c830082a004a0605c030083e00525600c5d1ac020ac01605c030083e16c3d600c210082a00565605c5a0443e0043d6
  | 6, 3, 2 => 0xc21008281383d605c035b03e0042f60c8030847a00413605c210096b1e801605c034280201c01605c03008070040e605c2c0b8020ac01605c030d82b004f5600c2c0082b0042d65a803084021e801605c030082400423605c030083e00569605c03270351342f6018830082a0042f600c210082a5a001600c6b20c050ac016
  | 6, 3, 3 => 0xc020a8013cc2f65c021008b90042f600c330b0020ac01605c03084df00413600c551ac020a801605c030b02b03413605c035bc0201c01605cb6164b90042f600c020a8015b82f605c030083601c01600c21008011882f605c03154360ac4d625c03084021e801600c21014011882f65b403084021e801600c210082a1e8016
  | 6, 3, 4 => 0x5c380b0020ac01600c830142b005416018210142b0042f600c2c0081a01c01658c03088020ac0160001700c0700413500c2c008070043c605c03074020ac01600c651ac020ac4d60c803154360ac01600c210082a5c42f60c8210087a0041460c80318c020ac01605c371ac020ac4d605c03084360ad00600c210082a005306
  | 6, 3, 5 => 0xc020a8240342f605c032cc0201c016000170080700414505c031540201c01600c2c0082b0043a605d14084021e801605c750f8c40042f605c03378020ac01600c21015740042f605c21108481382f65cc210082a0042f605c03084021e972605c2c0082b03414600d320081a0043d600c210142a0049f605c0308402004186
  | 6, 3, 6 => 0x5e4210082a0042f600c210880201c0160c8030082400423605c030080700578600c2113c2a0042f605c37084360ac0160842e0082a0042f605c03178050ac01605c035dc021e801605c030080117c44605c16084021e801605d760082b0042f600c210087a03415600c21008360a801600c210084e5d42f600c2123c020ac0d6
  | 6, 3, 7 => 0x18020a8240042f608402068b91f02f605c030841c1e81b605c03598021e80160846113c2b0042f600c210081a1e801600c210083b0042f600c215ecc40042f600c020a824004a0600c210a80d04c2f60640c084021e801605c035e8021e801600c2c0082b0fc01600c210087a0043c600c210082a004ab605c03084012bc136
  | 6, 3, 8 => 0xc2c0082b10401600c6b084020a80d6084020a80d0502f60e0210082a0042f600c210a80104ca0605c370083e0043d605c21008012bc14605c03084020ec01607803084021e801605c030097e1e80165f4030840218001605c031547a00413600c210142a00423605c030b00117c1360182123c020ac01600c210097c0a8016
  | 6, 3, 9 => 0x5c020f801050b5605c031ac3500413605c550087a00414605c2c0080117c14600c2c074020ac01600c8f0082b0f8016018210a80104c2f605c030082b00581600c21008011883d605c03008293100160c803074020ac01605c060083e0043d605c030b00260001605c2c008420ac01600c650083e0043d60857f0082a0042f6
  | 6, 3, 10 => 0x186b084020a801605c030ac0700413600c2a0f80104c2f600c2123c020045f600c2123c020ec01600c211e86000413600c020f8011b83d605c030b105310016084020a801050a061dc030082b00444605c030b0050ac01605c030087e01c01605c030081101c01605c0360c020ac01600d820082a0042f600c210082a004d76
  | 6, 3, 11 => 0x5c031542b00586605c030b0480ac01600c21098021e801605c21614021e801600c210087a00425605c03290020d401605c03610020045f600c2c0081a0044e62c80320c020a80160c803178050ac01605c030083e00549605c030840201c0d605c030b0460ac01605c6b00835004146018210142b0043d605c0300807104016
  | 6, 3, 12 => 0xcbb0082a0042f605c020ac0700414600c6b0082a0f801605c210082b6202f60082a0f8010502f6084021e86000414600c710083e0043d605cb400c0201c01632403084021e801600c2161c020ac01600c21008281e80160c8030083e0343d600c8f0082b0046c600c21008271e8016
  | 7, 0, 0 => 0xc80320c050ac010bdc1700c21008081e801700c210081a0f8010f5c030841c0ac1a06c2f70c809084020ac010bdc1700c211202b1382f700c21009150045f0bdc03598020ac1a0042f70c8210082b0041427dc030082b0046e1b02f705c210082b0041435dc031ac210082b0043a762803084020a8010bdc030842b0fc0104c2f7084020ac010503a0bdc1700c216242b06c2f7
  | 7, 0, 1 => 0x320c020ac0127d803084020ac7a0043c700c210082b06801631c3200c020ac3e004a0705c030082b0f80d0f5c7400c020ac3e0042f70c803084020345f0bdc03084780082b0342f705c03084024b4010bdc1200c210082b0342f705c0308402304010bdc7300c020ac3e0042f700c210082b0058c0f1c3200c830082b0042f705c030082b0054a0bdc1700c210082b0358b7
  | 7, 0, 2 => 0x5c031549c0045f0bdc210082b0fc010502f705c032ec2b004130bdc03084020ac1a1e801700003084020a8010bd81700c210098f0042f700003084050a8010bd832084020ac013502f705c031ac2b0f80104dc1700d8e084020ac01700c020ad150046c0bdc3200c214e82b0042f705c2b0f80104c140bdc1700c21008012bc2f705c03084590ac01635c031c4210080117c2f7
  | 7, 0, 3 => 0xc210082a530010bdc1200c210082b004a0705c211082b004130bdc03084020ac010543d705c5a00c210087a005c7300c210080117c2f705c0320c020ac010f5c3200c020ac0d1b02f705c03009380f8010f5c031546b0082b0043c705c030080117c6c0bdc17640030083e0043d705c09084020ac010f5c171d4020ac3e0042f700c6b084020ac3f005c32018020ac3e0042f7
  | 7, 0, 4 => 0x5c031ac210045f04dc1700c210082a0342f705c210045f04c140bdd9200c210082b0042f70003200c2c0082b00581700c550087a0042f700c21009381383c0bdd9105c03084021e80170c803084020045f281c031546b0082b06801705c03084020345f0f5c03084780082b004a0700c210082b005300f1c7400c210080117c2f700c210082b0a80108dc031c4020ac011b02f7
  | 7, 0, 5 => 0x5c03084020ad960bdc1700c21514021e80170c806084020045f0bdc0320c020202b0042f705c032ec020ac0154dc1700c21009950ac0171cc030082b0046c0bdc1700d94084360ac01705c6b0082b0f801051c1700c210ac0104d93702421008080ac010bdc03084024e01a1382f705c03154020acc0005c1700c21009090043d700c210082b068014c1c03434210082b0042f7
  | 7, 0, 6 => 0x5c6b084021082b005c030857b0082b0042f705c031ac2b004132f5c03084020ac010f09f70c8030082b0046c281c1700c020ac0d1b03d70c803085200ac010bdc7400c020ac011b02f700ce7084020a8010bdc03084020ac0165c2f705c03030020f8010f5c1700c210ac0104c2f705c03084020ac0d469c1700c020ac0d1b0c2705c03290020ac3e005c172ec020ac010502f7
  | 7, 0, 7 => 0x12403084080ac012b1c1200c020ac3e0042f705c03084020a801281c1700c21009990ac0170c8060082b0046c0bdc1700c6b008350042f705c03660210082b005d4d00c210082a0042f72b41700c020f8010f5c03084020ac1a0049f70641700c2c0082b005c1700c2c0082b0047f705c031ac2b004131b1c3200c2150c2b0042f705c030ac01298130bdc170ac0104c6c0502f7
  | 7, 0, 8 => 0x2c803194210082b005c1700cc31ac020ac0170c803084020ac01519c1700c6b084050ac01705c03085053100154dc03084020d82b0043c705c210142b004140bdc1700ca4084020045f72c8170dc210082b005c3200c020f80117c2f705c03154020ac01329c031e0020ac3e0042f766803084260082b005c974cc210082b0042f700c2106801138130bdc171ac210080117c147
  | 7, 0, 9 => 0x5c03084020ac0167dc1700c210099e6742f71f403084020ac0d0bdc03084020d82b06801700c210087a180010bdc0005c030b00201c01605c03084020ac01671c210b8020ac010f02f705c03084021e801035cb205c06084020ac01705c031ac21414c4005c17018210082a0042f705c030840b0ac01281d9b00c210ac0104c2f700cc51ac210082b005c1708505310010502f7
  | 7, 0, 10 => 0x840206801138140bdc1700c6b084460ac01700c211e0020045f0bdc3200c210092d0042f705c0308505310012d5c03084260082b1e801700c2113c2b068010bdc1700ca40082b0046c704803084020045f0bdc17130030083e0043d705c030082b0f801685c3200c020ac015282f70842e0082b068010bdc1700c210082b005a0705c6b0082b0046c051c170082b004a60502f7
  | 7, 0, 11 => 0x5c034082c0082b005c030842b0680d04c2f705c031ac211202b005c17084480ac010502f705c03084020ac7c281c1700c020a83e0042f705c0332c6b0082b005c1700c210087a18001700c2120c020a8010bdc1700c210080117da272c803084020ac011b9c1700c21070021e801700c6b0840206801139c1700c020f80117c3d700c210ac0d04c3c0bdc7300d0e0082b0042f7
  | 7, 0, 12 => 0x5c030082b0054a309c0308402694010e82f705c4c0842b0c0130bdc1700c216902b0042f700c210082b5f0010f1c1200c020ac011b02f768c03084020a8010bdc7d00c210082b004a0705cb42cc2b004130bdc3200c210082b004ac705c210082b588300bdc1700c0242c2b0342f705c03084020ac0d49dc1700c2c414020ac01700c551ac260082b005c3200cbf20c020ac017
  | 7, 0, 13 => 0x5c032d82b004130bdc03084020054617c3c700c210093809c4e0bdc03084020ad7c06801700c6b0848f0082b005c1700c210ac4d04c2f700c21428020ac0127dc3200c830082b0043d70c8030080117c6c0bdc1700c020ac015283d700c780082b0046c0bdc1700c020ac3e0051a70c803084020ac7f281c3200c020ac240042f705c03085a8005a70bdc1700c6b08402698017
  | 7, 0, 14 => 0xc210081a0054617ddab05c03084020ac0172c83200c210082b035c1700c020ad2e0342f70c803084020a80d0bdc1700cb70f80104c2f70c803084025382b005c1700c210080117daa700c6b084020ac0d0f1c32018210082b1fc2f7124031ac210202b005c210082b034140f02f7124210202b004140bdda900c210082a0042f70e0210082b0043c0bdc030842b004130f0a07
  | 7, 0, 15 => 0xc210142b0a8010bdc1700c210080117d1a705c030080117c6c309c1700c210087a0342f705c030090b0ac01281cb200c71084020ac01700003084020a8010f580005c03084021e801600c6b084020ac1a035c1900c210082a0042f705c03598020054617dc210082b0680d0502f705c03084020ac01111c38084020ac1a0042f705c03084050ac01505c030842b0680104ca07
  | 7, 1, 0 => 0x5c031ac210082b135c9700c210142b0042f700c65084020ac0149dc17084020ac4d0502f705c030842b004132f9cb205c031549c0ac01705c03084020acc0035c1700c210080117dac700c210082b0043c35dc1700c020ac3e1f02f705c030080117c6c0f5c03084020ac2a0042f705c37084020ac0149dc171306b084020ac30705c03085060082b005c3200c210ac0104c2f7
  | 7, 1, 1 => 0x5cb70083e004140bdc1700c0242c2b004f0705c0339c020ad78281c1700daf084020ac017048210082b004300bdc1700c210ac0d4c01370c8030082b0f87f0bdc210082b004140f0a0705cb60082b004140bdc03085ae0081a0042f700c210082b0680135dcb21cc03084020ac0171cc03084020a8010bdc1700c216b4020ac0171f4030082b0f8010bdc1700c020a8011b02f7
  | 7, 1, 2 => 0xc8031ac210142b005c32084050ac010502f70c803084020ac0154dc03084020ac016c42f705c030842b00413309c1700c216c02b0042f72c8170842b00413051c0000c2c088020ac01600c2b0f80104c3c0bdc1700c21008350042f7084020ac1a00414281cad00c210680104c2f700c21098020d82b005c1700c020ac011b11a72c87400c210082b005c3200c210082a004a07
  | 7, 1, 3 => 0xc210a04f0ac010bdc17084020ac01050be705c03084020ac0d329c03084020ac016d02f76cc03084260082b005c030ac1a0f80104c2f705c030842b06db20bdcb20c806084020ac0170c806084020a8010bdc3200c6b084020ac017030210080b0ac010bdc1700c2c0082b0041b70c8210082b004140bdc1700ce7084021e801705c030b0210ac0104dc1700c210087c17c2f7
  | 7, 1, 4 => 0x2b4210081a004140bdc1700c020ac7c1b02f705c031ac21008016ddc3200c210082b004b5700c21414020a8010bdc5700c210ac0104c2f70000320c050ac010bd81700c210ac014041370c8034c8020ac010bdc17548030083e0043d70c803084021fc5f0bdc176d8210082b0342f705c03084020adb50bdc1700c210ac5604c2f71f403084020045f0bdc1700c020ac3e005277
  | 7, 1, 5 => 0x5c2c084020ac01051c030841a0045f04c2f70c8030082a0f8010bdc7400c210082b1f02f705c03084020ac016e9c4900c210142b0042f700c210082b005b90bdc7d00c020ac011b02f700c6b0082b0f8010f1c17084020ac01050c276e003084020a8010bdc020ac3e004140f02f705c03085610ac010bdc0308402069620042f700c210045f04c3c0bdcad00c6b08402068017
  | 7, 1, 6 => 0x5c031ac210082b159c17084020ac560502f705c030083e274010bdc17024210082b0342f705c03084020ac5654dc031ac020ac1a0f801705c030090b0045f0bdcad00d320081a0042f705c03084020045f49dc020ac1a0f8010502f705c035980117c130bdc1700dbb0080117c2f700cbb0082b0043c0bdc3200c020ac7f1b02f72c83200c020ac3e005c1700c21009a50042f7
  | 7, 1, 7 => 0x5c0308402139bd0bdc030082b4552e0042f705c03661660080117dc1700c6b084024fc01700c6b084260082b035c57084020ac010502f705d9a085440082b005c3200c21008f90ac01705c03084026f0010bdc1700d320082b0043d705c030083e310010bdc030ac0104c6c0f02f705c0320c020ac0d0bdc21008420ac010f02f705c030b0020ac07005c032ec020ac1a0042f7
  | 7, 1, 8 => 0x5c030092e0045f0bdc1700ce70097817c2f700c840082b0f8010bdc1700c2b0f8014c013705c030082b0046c49dc031ac210080117c3c72c81200c210082b005c03084020ac010e89f700c210082a090010bdc210080117c140f02f76f803084020ac010bdc030ac1a004131b02f705c031549c0ac0149dc1700c020ac3e034a07084021082b068010bdc03018210082a0042f7
  | 7, 1, 9 => 0xc21414c40043c0bdc000c803084021e801605c031ac211642b005c1700d661ac020045f705c211642b004140bdc17598020045f0502f700c6b084020680117dc1700c21704020ac01700c210142b0043c0bdc3200c210142b005417084020680117c140bdc1700c21009c00042f705c036fc210087a005c03084020ad0c0042f72c83200c210080117dcb200c211e0020ac017
  | 7, 1, 10 => 0x5c03084020345f281c1700c020ac3e004ca700c6b0082b0046c0f1c1700d660082b0042f700c020ac012983c0bdc1700c210082b005c3700c214141a310010bdc020ac011b0140f02f700c210082b00415281c1700c21008c00045f705c030842b005c20bdc03084050ac1a0042f705c0320c020ac01281c1700c21008351342f70c8fe084020ac010bdc17024210082b004a07
  | 7, 1, 11 => 0xc213dc020a8010bdc3200c210082b00558705c030087a0046c0bdc17084020ac307182f705c0620c020ac010bdc031ac020ac1a0046c700c020ac1a004a60bdc1700c210045f4c01370082b068011b0140bdc7300c210081a0042f705c03085c5005c40bdc0005c030b0020ac0d60c803084020ac01321ca800d0a0ac0104c2f72c83200c020ac011b1c3200c020a8011b02f7
  | 7, 1, 12 => 0x2b4030840206801321c171686b084110ac0170000005c030080700543200c210ac0104c3d705c030082b0346c281c17548b6008b90042f705c03084da0ac0104dc03084480ac010f02f72c81700c210082a005c3200c21008350042f705c030b0020ac01255c1905c03084021e801705c030091b0f8010bdc1700c2c0082b00430705c0371c020045f0bdc1700c210087a0047f7
  | 7, 1, 13 => 0xc020ac3e004150bdc1700c21008017285f7724030082b0046c0bdca8428020ac010502f705c210082b005c80bdc9700c210082b0043d705c090082b0f8010bdc1700c210080117cca705c210082b2e47c0bdc1700c2b0053004c6c700c211202b068010bdc1700c6b084020acea705c21009381084e0bdc1700c6b0847a00413700c210082b0a8010f5c1700c210082b1e8017
  | 7, 1, 14 => 0x5c21368020ac01051c1700c2c0082b2e401705c03084020ac0d519c1700c020ac011b0ca70c803085610ac010bdc1700c213100172c2f705c03084020ac014c1c1700c21008350043d705cec1ac210082b005c1754821008b9004be705c030083e0345f0bdc4905c030083e0043d700c6b098020ac3e005c1700c213742b00413705c031546b0082b005c3254821008b90042f7
  | 7, 1, 15 => 0x5c03009cd0f8010bdc7d00c210080117c3d705c09084020045f0bdc1700c551ac360ac01705c030083e004140f5c21008271082b0042f76a40320c020ac010bdc030850a0142b0042f705c6b084021e801051c4c084020ac300f02f705c210b82b310010bdcb42cc020ac010f02f70c80308402694010bdc1700c210ac017302f70c8210082b004140f5d1c00c210082b004ca7
  | 7, 2, 0 => 0x5c2e2ec020ac010bdc1700c210082b005cf700c217382b004130bdc1700c210142b0049f72c87d00c210082b005c3200c020f8c40042f700c21008010545f0bdc1700c2c0082b004137130210082b068300bdc3200c830082b0342f72d0b30082b068010bdc03084020ac4d0f02f705c0320c020045f0bdc1700c020ac0d5282f705c03290210087a005cb205c03084020ac7c7
  | 7, 2, 1 => 0x5c030083e0043c0f5c1700c210082b005d3700cb70083e0043c0bdc1700c020f8017482f705c030083e0045f281c1700c217442b0042f700c210082b0684d0bdcb20c803084020ac7f705c210442b46c010bdc032d8020ac010f02f70c803084020a87f0bdc1700c21414021e801774003084020ac010bdc031ac21098020045f705d52084022e4010f5c3200c020acc00f8017
  | 7, 2, 2 => 0x5c03084020ac0d2b1c030082b004151b02f70c803084020ac01595c0000c210082a0342f600c21008280ac010bdc1700c020683e0043d700cb70081a0f8010bdc1700c55008f90ac0172c8030842b004130f1c17750210082b0042f705c090082b0046c0bdc1700c210082b0051e705c03085381204e0bdc0005c0308402004af600cb60082b068010bdc03084020ac010942f7
  | 7, 2, 3 => 0xc210082a3d8010bdc1700c020ac290f801705c030840275c010f5c17084020ac017582f705c030083e310010f5c03084020ac0d0543d72c81700c0242c2b005c1700c21008360ac0170c80320c020ac01281c03084020ac010f0be705c030082b0054a281c1700c020345f1b02f700c6b084020ac60005cb200c210ac1a00413700c6b098020ac011b1c1700c210082b005d57
  | 7, 2, 4 => 0x2c8210082b004140f1c03084271202b0042f705c03084020045f761c17168210442b0055870c80620c020ac010bdc1700c210094e0ac0d705c030844f0ac010bdc0005c03154021e80160001700c2c0080117d81754821164b90042f700c210082b068012f9c17085050b8c40042f70c803084020f8010f5c1700c6b0082b004f5705c030b0020ac01139c3200d660082b0042f7
  | 7, 2, 5 => 0x5c03085ae310010bdc173ec03084021e80170c803084020ac7a005c03084020ac1a004c272c8210082b06801051c1700c020045f1b0a0705c030082b0f801519c1700c210ac0d04c2f700c2c084020ac010f1cb20c803084020a80170640c084020ac010f5c1700c551ac020ac4d72c81700ce70082b5e1c1700c027643e0042f700003084020a801281803084020ac010f0c27
  | 7, 2, 6 => 0x76c03084020a8010bdc03084020ac1a1582f705c03084021e80106dc03084020a8b90042f70001700c6b008350058030082b0f8a50042f705c031ac210082b401c17768210082b0042f705c030841c0ac1b0f5c1700c110f8c40042f700006084020a8010bd8031ac210082b004fd705c03598020ac010f5c030b0210082b06801705c030842b00413495c03084020ac560f02f7
  | 7, 2, 7 => 0x5c03085e00d82b005c03084590ac010f02f700d660080117c3c0bdc17084020ac0d0502f705c03084020054617dc1700c21009df0ac0170c803084020ac014c1c1700c210082b0355370c8030082b004f30bdc03084020a80104c2f705c03084ce0082b005c1e00c210082b0043d705c03778020045f0bdc3200c551ac020ac01705c03084020ac01775c17084022e4017702f7
  | 7, 2, 8 => 0x5c030840278c010bdc17018210ac0104c2f705c030080117d4a0bdc03194210ac0104c2f700c211642b068010bdc03598020680117c2f70001700c020ac0700581700c2c009380ac01705c030082b0f8012b1c0000c020a83e0042f605c370842b004130bdc0000c210087a18001600de2084020ac010bdc1700c21284020ac01705c0308402784010bdc1700c6b084020ac0d7
  | 7, 2, 9 => 0xc210082b005e60bdc1700c020ac017942f705c03790210087a005d7d05c03084021e80170c973084020ac010bdc1700c210ac0104cf0705c030082b005461b1c1700c55084360ac0171f40308402068010bdc3200c210142b0049f700c210082b0043a0bdc03474210082a0042f700c21098020ac013f1c03084050ac010e82f705c034c8020ac0d0bdc3200c830080117c2f7
  | 7, 2, 10 => 0x5c034c8020ac01281c031946b084020ac017194210082b004140bdc03084020a01a1382f705c030ac3e004130bdc03084020ac3f0e82f705c371ac210082b005c030842b0046e04c2f705c03084020045f2b1c5a084110ac010f02f705c030302c0082b005c0005c030f80104c3d605c03084020ac014c5cb205c030082b0f80d705c03084024e04e0f5c1700c025382b0f8017
  | 7, 2, 11 => 0x30082a0046c0bd81700c2112cc40042f705c03084025380117dde700c210082b0042f72c803084020ac01055c17084020ac01050f070c8210b8020ac010bdcb205c0320c020ac01705c0320c020a8010bdc1700c210082b3b80172b41700c2c0082b005cb205c09084020ac01705c03084023e42b035c3200c21008360ac017168210442b068010bdc170186b084020ac017
  | 7, 2, 12 => 0xc6b084020ac011b9c210082b0046e0502f70c803084020ac012adc1700c210082b004af7000170083e004140f581700c550083e0043d70001700c210087a035803084020a02b0043d70c979084020ac010bdc1700c210082b005e9700c21008270ac010f5c1700d66008017a02f72c81700c210080d17dc030842b4540104c2f705c030082b0046c2b1c03084020ac010943d7
  | 7, 2, 13 => 0x5c03084020ac0d321cb205c030082b0346c700c6b084020687a005c1700d052ecc40042f700c210082a004620bdc1700c210087a00430705c030094e0ac011b1c031c4210ac0104c2f705c020ac3e004140bdc03084020ac2a0342f700c210082b0043c7adc031ac210087a0043c70c8030842b034130bdc1700c020ac3e00553705c030840117c130bdc177a8210082b0042f7
  | 7, 2, 14 => 0x1cc030842b004130bdc03084024e02a0042f700c6b084020ad15005c170842e0082b1582f705c030ac0104c6c0bdc1700c550082b1e801705c03084023007a005c1700c2c0082b0045f7084020ad15004140bdc1700c210082b03558700c21374020ac010f1c3200c210082b5f00171cc03084020ac0151dc1700d98084020045f705c4c00c2c0082b005c170842e0082b0043d7
  | 7, 2, 15 => 0xc8031ac210082b035c32084020ac0d0502f700c210082b0a801281c1700c6b084020045f70c838084020ac010bdc3200c210ac0104ca0705c210080117c140bdc1700c210ac0d04c3d70c803084020054617dc7400c210ac0104c2f705c03084960ac01281c1700c210080117d53705c03084020adec005c03084dd0082b06801705c03084020d40d0bdc03428020ad090042f7
  | 7, 3, 0 => 0x5c034c8020045f0bdc1700c21008b91e801725c03084080ac010bdc1700c21414c40042f705def08402005ee0bdded00c210082b0042f705c0318c020acc4005c9700c210082b004a0705c03084050ac010bdc7d00c210080d17c2f700c711ac210082b005c1700c21044360ac01705c032dc020f80135dc71084020ac010502f705c03084020045f671c3200c830082b1fc2f7
  | 7, 3, 1 => 0x5c03084021e801329c170082b0046c0502f70c803084020ac0135dc1700c6b0082b0d401700c210082b7c4010bdc17084421202b0042f705c030082b0046c54dc03030210082a0042f705d52084022e40d0bdc171549c0ac010502f776c1700c210087a005c06084020ac2a0042f70001700c02004a60f583200c21009e30042f705c03085f00ac010bdc32018210ac0104c2f7
  | 7, 3, 2 => 0x5c03084460ac010bdc7400c6b084020ac0172c81700c020f80117dc32084020ac01050a072b403084020a8010bdc17084020ac0d0503d71d0210082b004140bdc170e0210082b0043d705c37084020d4010bdc03084020ac010f1f3705c03084021e80104dd1c00c6b084020ac01705c037c8210082b005c7300c6b084020ac01705c03084020d401281c73084020ac010502f7
  | 7, 3, 3 => 0x5c03290210ac0104dc1700c020f8c40342f764403084260082b005c030082b0a83e0042f70c8030ac3e004130bdc1700c211202b0042f700c210082b1e860005c0329021500020ac01705c037d4020ac010bdc171ac210ac0104c1471f403084020045f281c037d0210082b0042f70001700c021e83e00581700c02270350042f700c210082b005750bdc0319421008350042f7
  | 7, 3, 4 => 0xc210082b005f60bdc030848f0082b0042f705c03084ae0ac010bdc1700c020443e0043d705c03084020ac4a005c9700c020ac3e0042f705c030082b0f801321cb20c80320c020ac0170c80320c020a8010bdcb205c030082b0054a705c0308402698010bdc03084020ac010e83d705d52084022e401281c1700c020acc00f80d70c8061ac210082b005c1700c21008f90045f7
  | 7, 3, 5 => 0xc8030840117c130bdc03084780ac0104c2f705c03009f80f8010bdc1700c027dc3e0042f70640c084020ac0d0bdc1700c020d43e0042f700d221ac210082b005c03084020ac0d0f02f7048030842b004130bdc4c00c210082a0042f700c6b084260087a005c17390030b0020ac01705c03084021e801139c1700c55008360ac0172c01700c210082b005c1700c020ac3e005587
  | 7, 3, 6 => 0x5d5200c2c0082b005c03084020ac3f0043d705c030848f0082b005c1700c210083e0343d705c030082a090010bdc1700d660082b0342f705ca4084020ac01051c3200c6b0082b0f801705c03085f90082b005c03084020ac1a0342f705c030083e31001281c03084020ac0d054a070c8020ac3e004140bdc002c803084020a801605c030ac3e004130f5c03084020a80117c2f7
  | 7, 3, 7 => 0xc803084020ac0126dc1700d291ac020ac0170c8030ac0104c6c0bdc1700c210082b005fa70c821008420ac010bdc17548022e43e0042f705c036a03e004130bdc1700c210080117d58705c030842b00413525c7d00c210082b0054670001700c021e8011b187d00c020f80117c2f725c03084020045f0bdc3200cbb0082b0042f705c03084020045f321cb205c030080117c6c7
  | 7, 3, 8 => 0x5c030082b0046c321c211e0020ac010502f700c21008351c0010bdc1700c210045f04c3d705c0312c020acc0005c03084780082b00553705cb400c020f8010f5c1200c6b084020ac0174ac031ac210082b005c034a86b084020ac01700ccf0082b0043a0bdc12084020ac010502f70640c084020ac01281c1700c2c0082b00444705c210442b005fb0bdc030082b0a8011b02f7
  | 7, 3, 9 => 0x5c030841c0ac1b281c1700c210a80104c2f705c030842b310560bdc1700d660082b004a0705c03084027f4010f5c0005c030082b0a401605c030082b0f8016e9c170082b0f8010503d70c8031ac210080117dc1700c210082b1e80d700c6b084780082b005c03084020a9fc0042f70c8210080117c140bdc9700c020ac011b02f70dc210082b0043c0bdc1700c210082b005867
  | 7, 3, 10 => 0x5c030842b00413469c1700c2b004131b0c2700c210082b0043c3c1c030082b0f80d0542f700c6b084020a8010bdc1700c210ac0104e00705c03008350046c0bdc1700c210ac0104dff70c80308505310010bdc1700c55270350042f70c803084050ac010bdc177f803084020ac0170dc210082b068010bdc1700cbb0082b0043d7018210082b0043c0bdc1700c020ac011b1587
  | 7, 3, 11 => 0x5c03084020ac0180dc1700c210082b03530700c210082b068013c1c17084020ac018082f705c210082b006010bdc3200c6b0082b0046c70c8030082b004a60bdc320082b0046c0502f705c03084024e07a005c1700c21414017482f705c030ac0104c6c0f5c1e00c210082b004a0705c032ec020ac560bdc17084021082b0043d705c031546b0082b035c06084020ac1a0042f7
  | 7, 3, 12 => 0x5c03084020ae05005c0000c020683e0043d605c03084050ac010f5c19030020ac3e0042f705c031ac210082a005c1700d290083e0042f700c020ac3e0043c0bdc17548022e4011b02f705c210082a004140bdc3229c210082b0042f700c021402b068010bdc0000c020f8010f03d605c210080117c140f5c7d00c21008018102f705c0308402005b70bdc7d00c020045f1b02f7
  | 7, 3, 13 => 0x2c81700d320082b005c1700c020ac012983d705c020ac011b0140f5c1700c1c0ac3e06c2f705c030842b1f0130bdc17818210082b0042f705c03084020ac0d27dc17084020ac010511a705c020ac011b014309c1700c0c084021e801754874084022e4010bdc030082b0683e0042f705c03008c00f80117dc03084020341517c2f70c803084480ac010bdc1700c21414c40043d7
  | 7, 3, 14 => 0x2b41700c210087a005c03154651ac020ac0170c8030842b1fc130bdc17009280ac3e0042f705c03084020ac01405c1700c210093f0042f700c21098020ac0d0bdc1700c210082b00608705c03084024e04e281c03544210082b0042f71f4030842b004130bdc3200c212b82b0042f700c210082b034250bdc17154371ac020ac01705c0381c020ac010bdc1700c21414c41582f7
  | 7, 3, 15 => 0x5c03084480ac010f5c06084020142b0042f700c210081a006090bdc19030210080117c2f700c210080117c3c0bdc030082b034151b02f700c21008280ac0d0bdc0308402068011383d72a01700c020f8010f5c1700c020ac3e0058c705c030b0e30082b005c1e00c020ac3e0042f700c210082b300a5005d5200c210082a0042f700c21008270ac0d0bdc322c003084020ac017
  | 7, 4, 0 => 0x5c03084020ac01831c3200c2123c020ac01705c210082b1f0140bdc1700c2100938138f0705c210b8020ac0d0bdc1700c210082b0055470c8030082a090010bdc1700c210701b17c2f705c03084590ac010bdc1700d660080117c2f700c2100a0b0ac010bdc03084020680117c2f705c030082b1e83e005c1700c21008360ac0d705c210082b004cd0bdc1700c210080117e0a7
  | 7, 4, 1 => 0x640c0082b0046c0bdc7d084020ac010502f784403084020ac010bdc4905c030b0020ac01700c020ac011b03c0bdc03084020ac01094a0705c0342c2b004130bdc1700c210ac0104d2770001700c020f80135d81200c210082b00558705c030842b8420f0bdc1700c2100a0e0042f700c552702b0043c0bdc1700c020ac018342f705c031ac210082b1f1c322d0b30082b0042f7
  | 7, 4, 2 => 0xc210082b0343c0f5c4900c210202b0043d700c020ac1a0046c0bdc1713003084021e801705c038482b004130bdc03084020a02b004a0705c06084020ac0127dc3200c6b084020ac7f705c03084020058c17dc031549c0ac1a0042f700c21008270ac01281c32084020ac7f0502f707803084020045f0bdc1700ccf0082b0042f705c03650210087a005c7d00c6b084020ac017
  | 7, 4, 3 => 0xc8030842a004130bdc1700c210082b8502f705c0339c2b5e0130bdc03084020ac1a0343d705c030b0020ac01051c031ac210ac0104c3c70842b004130503c0bdc1700c210087a0045f705c032d8020ac012f9c1700c210082b84c0170c81700c020f8010f5c3200cb70083e0042f705c03009380f84e0bdc1700c020ac3e00530705c030702b06c6c0bdc3200cb60082b0042f7
  | 7, 4, 4 => 0x5c210082b0041449dc1700c211e80104c2f705c03084020ad7c035c030840209c2b004f0705c03084020ac01855c031ac210ac1a00413705c030082b0058c1b1c1e00c020ac011b02f70842b0680104c140bdc17130210082b0c03d705cb42cc020ac010f5cb200c210082b0a801705c210b8020ac01281cb20c8030842b00413705c03084020a04e0bdc1700c2b4b80104c2f7
  | 7, 4, 5 => 0x5c03084020354617dc030082b0f8010942f705c03084020045f4c1c1700c020ac013602f705c032d8020ac010f5c03008281402b0042f705c030082b1e8011b1c1700c210acc000413705c030082b0f80127dc1700c2c0082b0043c70c803084020ac012f9c1700c210082b1343d72c89700c210082b005c1700c551ac020045f700c2120c020ac0127dc170090b0ac010502f7
  | 7, 4, 6 => 0x5c020ad2e004140bdc32084020a8010502f705c03086170ac010bdc1700c218582b0042f705ce70082b5e0140bdc03008280ac3e0042f71ac210082b004140f1c03008270ac3e0042f70c803084bf0082b005cb205c03084020d401705c03084021e9fc005c1700cb70083e0043d700c260082b0f8010bdc1700c2c0082b06801705c38084020ac0d0bdc1700c210ac0d04ca07
  | 7, 4, 7 => 0x74003084020045f0bdc03084020ac0d0e82f705c030082b005301b1c1700c6b084021e80172c87d00c210080117dc1700c020d82b0f801705c210087a004140bdc3200c2c084020ac0171ac210082b06801051d6305c030b0020ac0170c803084050ac010f5c03290210082b0043c705c030b0020acc4005c3200c210082b004c270c8031ac210082a005cb20c8210082b004147
  | 7, 4, 8 => 0x320c020a8010bd803084020045f0942f72c81754821008b9005c1700c210ac0104cca700c210202b006190bdc17024210082b004ac705c210082b30001051c1700c020203e0043d705c2e0082b0f8010bdc03084020ae180042f70c803084020ac0d27dc03290210082b06801705c03084020ac0d35dc1700c024e04e1b02f705c03084020045f27dc1700c550d82b0042f7
  | 7, 4, 9 => 0x12403084020a8010bdc030082b0f8010f03d700c21878020ac010bdc03084020a00117c2f72b40308402068010f5c170842b0053004c14705c030842b005ca04dc030840209c0117c2f705c03084020ac01875c17870210ac0104c2f705c032d8590ac010bdc17084020ac0d050a0705c030861b0082b005c170e0210082b004a0700c21098020045f0bdc1700e1a084020ac017
  | 7, 4, 10 => 0x5c210b8020045f0bdc03084020ac3f0342f700c260082b0046c0bdc3200c211642b0042f70c803598020045f0bdc03084020ac010e8a0700c020ac1a0f8010f5c030082b0046c0942f700c210082b06801885c32084020ac013342f705c03084020d80117de2005c03084020ac01705c030ac3e034130bdd7000c210082b0042f705c030082b0046c27dc1700c210082b0061f7
  | 7, 4, 11 => 0x18210082b0043a0bdc1700c830ac0104c2f715c03084020ac010f5e2200c210082b0042f705c090842b004130bdc03084020ad3b0042f700c210082a004140bdc17168030083e0043d705c210082b004ca051c1700c020ad7c0f801700c020a02b0046c0bdc1700c211642b004be72c81700c020f8c4005cb200c210082b03415700c0209c2b0046c0bdc1700c210082b1583d7
  | 7, 4, 12 => 0x5c03084020ac01891c1700c210345f04c2f705c03086230082b005c1754821008b91f02f705c030b02100807005c031ac210982b00413700c210080117c3c0f5c3200c210082b004d0705c03008360ac011b1c17084020ac017281470c806084020ac0127dc030842b0041504c2f705d5200c210087a005c1700c2c428020ac0170001700c020ac0111183200ccf0082b0042f7
  | 7, 4, 13 => 0x5c03084020d40149dc1700cbb0082b0342f700c210082b0fc01281c1700c211642b0043d705c03598020045f0f5c1700c2c008360ac0172c819030210082b005c03084020680117c3d759c03084020ac010bdc1700c6b0082b0f80d700c210082a0043c0bdc170082b0f80d0502f705c380082b0f8010bdc1700c2b0f80104ca0705c2e0082b0046c0bdc1700c020f8015185f7
  | 7, 4, 14 => 0x5c030ac0d04c6c0bdc030082b0f8010e82f705c091ac210082b005c17084021082b0342f700c210082b004fd0bdc030082b0046c0f03d705c0308625310010bdcb205c030841c0ac1b72c81700d660082b005c03084020ac010f11a700c020ac011b03c309c1700c210097c0045f70c85a084110ac010bdc3200cd30082b0042f700c210082a068010bdc1700d6f0b0020ac017
  | 7, 4, 15 => 0x2c81e00c210082b005c170e0210080117c2f705c030840117c13281c3200c020ac013602f71ac21098020ac01051c1700c210702b06d1a700c020ac1a0046c0f5c031ac210082b00415705c030083e006260bdc210082b004150502f700c210082a310010bdc03084020ac1a0051a700c020ac1a0046c309c3200c020ac3e0049f705c830082b004140bdc1700c020ac3e004d77
  | 7, 5, 0 => 0xc210082b1f03c0bdc1700c020f8010343d70c803084da0082b005c1700c210087a3e801705c5a084110ac010f5c1700c21414c40342f704821008110ac010bdc1700c21008d51e801705c03084050ac0d0bdc1700cbb0082b004a0705c030082b5f0011b1c21008610ac1a0042f705c020ac3e00414281c1700c6b084020345f70001700c2c0ac0104d817084020345f0502f7
  | 7, 5, 1 => 0xc6b084020ac01541c1700c6b0082b0346c705c030082b0f8ee005c1700c020ac0d2982f700c020ac3e0fc010bdc170082b0346c0502f70c803084020045f27dc170e0020ac011b02f705c030ac0104c6c281c1700c020054617c6c705c03084020045f35dc1700c210082b00525705c0308402004620bdc3200c6b084021e801700c210080117c3a0bdc17084021082b004a07
  | 7, 5, 2 => 0x5c030b0b30082b005c7d00d660082b0042f700c210082b0062a0bdc3200c21374020ac01705c210082b006290bdc0005c2c0082b00414605c031542c0082b005c17084020045f050a0705c030842b004eb0bdc178a0210ac0189c2f705c0308402005e80f5c1700c4b0f8c40042f705c031ac4b0082b005c031c4210082b004d7700c210082b0687c0bdca800d0a0082b0043d7
  | 7, 5, 3 => 0xc210083f0045f0bdc1700c210ac0151813705c210082b004148b1c030850a0082a0042f705c03084480ac0d0bdc1700c21414c4004a0700c2100a2b0ac010bdc1700c3e0045f04c2f70c8030082b0046c27dc1700c020ac011b0d7705c21008420ac013c1c1700c210142b004a0700c020ac011b03a0bdc03084020142a0042f72c81700c2100938139c1700c1c0083e0043d7
  | 7, 5, 4 => 0xc210082b0680149dc178bc210082b0042f700c2c084220082b005c1700c210082a0049f7000030848f0082b00580000c020a8240042f605c06084050ac010bdc1700c2c0082b00578705c030082b004a6281c030090b0ac010f02f705c030856c0ac010bdc03084020ac010f1277084780b8020ac010bdc170082b0046c050a0705c03084028b8010bde2d084020ac010502f7
  | 7, 5, 5 => 0x1241700c210087a005cb200c21008270ac01700c020ac3f0046c0bdc1700c023003e31001712403084080ac0d0bdc9700c210082b0063072c803084020ac01095c0320c020ac2a0042f700c210081a0044e281c3200c830ac0104c2f705c03008c01e83e005c03174210082b0042f705c030ac0104d4a0bdc17008420ac3e0042f705c031ac212282b005c030090b0ac1a0042f7
  | 7, 5, 6 => 0x5c03084480ac018c9c172d0b30082b0342f705c03638210ac0104dc1700cbb0080117c2f700c2120c050ac010bdc17084020ac0151814700c020ad2e0043c0bdc172cc020ac018c42f705c031ac020f80117ddb300c210082a0042f72c803084020a02b005c170083e0045f0502f700ce70082b5e03c0bdc1700c211202b004a0700c21008280a8010bdc1700c21009740042f7
  | 7, 5, 7 => 0xc210081a274010bdc1700c0117c131b02f700c210081a1e8010bdda300c210142b0042f700c210082b300010f1cb205c210b8020ac01705c21008420045f0bdc1700c210087a00414705c038cc210082b005c1700c210ac0104cac705c034143e310010bdc030082b0692e0042f7000030842a004130bd81700c050ac3e0042f700c210087a0043c0bdc0339c020ac1a5e02f7
  | 7, 5, 8 => 0x8d003084020a8010bdc1700cb70083e0342f700c210ac014c0130f1c03084020ac1a30001705c031ac21008c1005c03085e00082a0042f700c210082b0343c281c1700cb60082b0342f712403084080ac01281c3200c6b20c020ac01705c03084480ac013c1c3220c020ac010502f705c031ac020ac01529c21008281842b0042f705d9a00c210087a005c170082b0054a0502f7
  | 7, 5, 9 => 0x5c03084020045f0bdc3200c210142b0342f705c4c084020ac30281c1700c6b08402004af70c803084020ac7f27dc172d0b30082b004a0705c03084050045f0bdc17008420ac011b02f700c210ac1a0053004dcb205c030842b03413700c210082b1fc3a0bdc030081a0f8011382f705c030082b0054a8d5c03084020ac1a034a0705c03084021e8010f1c1700c215382b004137
  | 7, 5, 10 => 0x5c03008012985f0bdc03084020ac013283c705c020045f1b0140bdc1700c2c008110ac0170c80308402004620bdc1700c210082b034be705c03084020ac4d281c03084b30082a0042f705c210082b004142b1c0000c6b084020a801605c031202b0f8010bdc00084020a8010502f605c030093842c4e0bdc1700ce70083e0043d700c55084020a8010bdc1700c210081a1e8017
  | 7, 5, 11 => 0x5c031546b0087a005cad00c210081a0342f705c03414c40046c0bdc3200c210ac013ac2f700c65084020ac4d0bdc03084020ac1a004ca700c210082b005ca0f1c1700c050ac011b02f705c032dc020f801281c1700c210082a00423705c032d8020ac01281c170dc210082b1342f705c03084021e8c4005c1700c21009230042f700c210082b006360bdc1700c6b0080117c6c7
  | 7, 5, 12 => 0xc020ac1a0f80d0bdc1700c210ac0104d53705c030b0210082b035c1700c211200117c2f70c803084050ac01281c034346b084020ac01705c03084020ac0d309c03084020ac1a005ca72c817084020ac0d051c030082b0f80d0f02f705c03084020ac018e1cb205c38084020ac01705c03084020ac018ddc4900c080ac3e0042f747003084020ac010bdc17084025382b004147
  | 7, 5, 13 => 0xc830082b0043c0bdc32018210082b0042f72c803084020ac010e9c1700c218ec020ac01700c210082a0043a0bdc030081a0044e1b02f70c806084050ac010bdc09084020ac010f02f705c4c0082b0f8300bdc1700e3a0080117c2f705c03084020d4018e5c1700c3e3100106c2f705c031ac210ac0104dc170842b004130502f70c837084020ac010bdc030082742c2b0042f7
  | 7, 5, 14 => 0xc210081a0345f0bdc03084260087a0042f70c803084025d0010bdc030082b0f8010f0a0700c830082b068010bdc03084020345f0f02f712403084080045f0bdc3200c210082b004f0705cb400c2c0082b005c1700c480ac011b02f70001700c21008070058ad00c210081a004a0705c034c82b004130bdc09084020ac1a0042f705c030082b0f84d0bdc3200c210082a0049f7
  | 7, 5, 15 => 0xc8030142b0f8010bdc1700c210082b158a0705c4c084020c05f0bdc171ac210082b0041470863e0082b068010bdc172d0b30080117c2f72c81700c2b0f80104dc031e0bb0082b0042f700c2100a3d0ac010bdc03084028f02b0042f70003200c020f8010f58170dc210082b0043d705c210082b0041454dc030082b0683e004a0705c03084590ac0d0bdc1700d660080d17c2f7
  | 7, 6, 0 => 0x5c03084020d87a005c5700c210082b004a0705c032702b004f50bdc1700c210084d17c2f700c210082b006400bdcb200c210082b0fc01700c020ac0d1b03c0bdc7d00c21008015185f700c6b084021e860005c1700c218fc2b0042f705c030b0022702b005c4900c080ac011b02f705c06084020ac010f5c0000c21008281382f60c8030082b0f8010bdc03194210082b0043d7
  | 7, 6, 1 => 0x5db300c210087a005c03084020442a0042f700c06084050ac010bdc3200cf8084020ac01705c4c0082b0c06c0bdc1700e420082b0042f7000030b0020ac010f181700c21098021e801700c020ac1a0346c0bdc03084020045f0f0a0705c032d8020045f0bdc1700c213e42b00413705c030842b006410bdc174c8020ac010502f700c020ac2a090010bdc1700c020ac3e004be7
  | 7, 6, 2 => 0xc803084050045f0bdcb205c020ac3e00414705c030082b1346c0bdc03084020ac011b83d701821008080ac010bdcb205c030840117c1370641700c020f8010f5c032dc710083e0042f7000030b0020ac1a00581700c211642b004a0705c03598020045f281cad00c020683e0042f705c031549c0ac4d0bdc1700c020f8011fc3d700c210081a0045f281c1700c4b0083e0043d7
  | 7, 6, 3 => 0x5c030082b0f8560bdca800d0a0082b0342f700c83008050ac010bdc030842b0a80104c2f700c210082b006450bdc1700c210080117cbe72c81700cbb0082b005c030082b0046c0f0a0705c030b0020ac3e005c1700c21910020ac01700c21098020ac01329c0005c030847a00413600c2141478310010bdc3200c210080117c2f705c5a084110ac0d0bdc1700c2100a430ac017
  | 7, 6, 4 => 0xc8030142b0046c0bdc1700c026a03e0042f70c8031549c0ac010bdca805c030b0020ac01725c030842b004130bde4800c210ac0191c2f705c030842b00413321cb205c030ac0104c6c70c803084020a80108dc1700c21780021e80172c817084021082b005c1700c210082b0064671d0032d8020ac010bdc17084023e42b00414700c020ac1a0046c281c3200c21009230042f7
  | 7, 6, 5 => 0xc803084020ac0d0f5c03084020ac015183c705c0308435004130bdc1700c21368020ac0d705c5a084110ac01281c1700c830082b0049f705c030082b0046c2f9c1700c210080117cc272c817084020045f051c030083e0045f0f02f705c030842b00413561c1739c380082b5e02f700c020acc00f8a5005c3200c020ac011b02f700c210082b06801411c03084020ac014983a7
  | 7, 6, 6 => 0xc71084020ac010f5c7400c210082b004be792c03084020ac010bdc1700c590ac3e0042f70001700c550d82b0058b205c03084050ac01705c031ac210087a035c1700c210142a0042f700c020683e0045f0bdc1700c210082b005aa72d003084020a8010bdc1700c210082b0064a700017084021e80105181700c21924020ac01705c03154210087a005c1700c2c084020045f7
  | 7, 6, 7 => 0x1f4030840117c130bdd6d00c6b084020ac0172b4030081a0046c0bdc1700d660082b00546705e4e084110ac010bdca800d0a0082b004a0700c6b084020ac2a005c03084020ac1a00546705c03084021585f0bdc1700e4d0ac012f42f7084020ac2a004140bdc3200c6b0842b0041372c81700c21414c4005c1700c020fa4c0042f70c8210ac0104c140bdc1700c210082a0042f7
  | 7, 6, 8 => 0x5d52084b9004130bdc7300c210082b0043d74bc210082b0043a0bdc1700c2c0082b0046c705c03084dd0082b035c9700c6b084020ac01705c03414020f8010f5cb205c030082b004a6725c210082b004140bdc1700c2193c2b0042f705c210082b00414321cb205c020ac011b014715c03084020045f0bdc1700c552702b0043d705c036fc210082b3f1c030082b0054a0f02f7
  | 7, 6, 9 => 0x5c210ac0104c140f5c1700c211640117c2f705c031ac2100835005c17084020d4010502f705c034c8020ac01321e5205c030083e0043d705c030842b2741b0bdc1700c020ac561b02f71d003084020ac010f5cb200c210081a0044e700c2100a510a8010bdc03084022702a0042f70c81700c2c0082b005c17084020ac0105158700c020ac1a0054a0bde5000c210080117c2f7
  | 7, 6, 10 => 0xc210ac0d054130bde5400c210080117c2f700c210082b068012b1c1700c0294c3e0043d71f4031ac210080117dc3200ca4084020ac0171f4210080117c140bde1100c210080117c2f70c806084020ac010f5c030080117c6c0f02f705c030082b0f85b0bdc17168110ac3e0042f70c86b084020ac01051c03084020ac010f0ac72c81700c211202b005c1700c210d82b0041b7
  | 7, 6, 11 => 0x2c803084020ac0d0f1c170084242c2b0042f72c84900c210202b005c1700c020ac019582f705c0308402006550bdc3200c210142b1fc2f705c03084020ac07005c03084025382b0043c71f403084020ac010bdc03084020a83e0042f705d521ac21008b9005c1700c590ac011b02f705c032dc2c0082b005c030081a0045f1b02f705c030acc00f80104dc1700c3e3100104c2f7
  | 7, 6, 12 => 0x2c8172d0b30082b005c1700c21008a90ac0170c8030082b0f8010f5c19030210ac0104c2f705d141ac210082b005c030842b004130f02f705c03084020061517dcb200c210082b0680d72a003084020a8010bdc17168210440117c2f705c03084021e8012bdc03084025382b06801705c210ae59004130bdc1700c219602b06c2f705c03084020ac0195dc7400c211642b0042f7
  | 7, 6, 13 => 0x5c03084020045f96dc1700c6b0083e31001700c6b084020ac0d055c0000c21008011882f605c035982b004130bdc1700dbb0082b0042f705c020f8c4004140bdc210082b034150502f72a003428020045f0bdc03084020a02b00504700c210ac1a004130bdc03084020a02b1382f72c817130210082b0c1c1700c2c008080ac01705c031ac021e83e005c0308402068019682f7
  | 7, 6, 14 => 0x5c03661660082b005c1200c210082b0043d72c81700cb70083e005d5200c020683e0042f762806084020ac010bdcb205c032d8020ac01705c03084020447a005c17168110ac011b02f705c03084020ae5c0bdc1700cbb008c40042f705c031ac21009bc005cb205c03084020ac4d705c030083e0041b0f5c1700c210f80104c3d705c03084020ac01499c170082b3003e004147
  | 7, 6, 15 => 0xc803084050a8010bdc190306b084020ac01700c210082a0046c0bdc1700d7a1ac020ac01705c030083e005c40bdc031ac210082b0043c7084020ac010503c0bdc3200c210080117c3d700c211e0020ac010f5c03084020ac010f153705c03084da0080117dc3200c830082b0049f705c030083e310012d5c1700c210ac0163013700c830082b0043a0bdc1e00c210ac0104c2f7
  | 7, 7, 0 => 0x5c210083e004140f5c170841c0ac1b0502f705c035986b0082b005c030853a0ac010e82f705d660082b004140bdc031ac210082b0680170c803460020ac010bdc210082b068010502f705c03978210082b005c03084780082b1582f705c5a00c2c0082b005c0308402068019742f700c210082b0680154dc1700c210ac7a0041370c803084020a8010bdcb20c803084050ac017
  | 7, 7, 1 => 0xd320082b068010bdc1700c6b0087a0046c705c031546b0ac0104dc3200c020ac011b03d700003084020a80127d81700c020ac019842f705c03084dd0080117dc3200c210082b0051a70c8030082b0046c309c00018210142b0042f600d320082b0043c0bde6000c210082b0042f705d2f084020ac010bdc1700c6b0841c0ac1b705c0342c480ac010bdc1700c210ac0197c2f7
  | 7, 7, 2 => 0x5c03084020a8010f5c032dc210082a0042f705c37084020ac0d0bdc1700c214e04e04c2f705cb400c210087a005cb200c020ac3e0043c700d0a0082b006640bdc1700cb60082b1f02f705c030842b0053004dc1700c02310012982f705c03084020ae630bdcb22b4030840206801700c210082b068012d5c1e00c6b084020ac01705c030082b006620bdc03084020044e1b82f7
  | 7, 7, 3 => 0x5c03084020ac7c2f9c171546b0082b0041472c85700c210082b005c1700c210082b004ca705c030842b0041327dc1700c210ac014442f705c03084020ac0d3c1c1700c211a42b004a0700c21008f90ac010f1cb205c03084020ac56700c210082b006650bdc17018210082b0342f72c8030082b0683e005c03194210082b0342f705c211642b2e4010bdc17084020ac7a004147
  | 7, 7, 4 => 0x1700c020f80d0f58170dc210082b004a0700c210982b004130bdc17084020ac014c014705c03154a40082b005c030842b004130942f72c803084020045f0f1c1700c210082b1352770c80308402006550bdc1700d660083e0042f700c210082b998010bdc176d8210082b0042f700c21008080a8010bdc1700c2100a511e801700c21008f90ac1a005c1700c210087a128017
  | 7, 7, 5 => 0x5c06084020ac01281cb205c03084590ac0172c81700d660080117dc1700c020ac3e0342f70c803490020ac010bdc03194210082b004a0700c210a02b004130bdcb200c210081a0045f705c030b0020ac01035c03084270ac0104c2f705c030b0220082b005c0000c210087a0043c605c031ac2100938139c03084020ac0d1b82f716812084110ac010bdc17084024e04e0502f7
  | 7, 7, 6 => 0x5c210082b0041427dc3200c210082b0052770c803084020ac01499c1700c21008012e02f700c210082b0043c321cb200c020ac011b03c705c03084020ac01521c1700c21008019a42f79a003084020ac010bdc1700c210082b00667705c03084360ac0104dc1700c210082b1f03d719437084020ac010bdc0000c210081a1e801605c030083e004300f5c1700c210ac0104dd57
  | 7, 7, 7 => 0x84260082b004140bdc1700c21009a6004ca700c6b084020ac01095c5a00c210082a0042f7084020ac01050250bdc03084020ac1a004c872c8030082b068011b1c3200c210082b1fc3d700003084020a80108d803084020ac010f158705c030b01c0082b005c1700c830142b0042f700c210082b4540d0bdc7d00c210082b0043d70c8030090b0ac010bdc170842e0ac0104c2f7
  | 7, 7, 8 => 0x5c03084029b4010bdc1700c2100a6c0ac01705c03084021e8013f1c031ac21008280ac01700c210ac0104c3c0f5c21008280ac010502f72a01700c210087a005c031ac21008270ac01705c03084020345f0bdc03084020ac1a0055870840209c2b004140bdc1700c020ad789ac2f705c030842b004139a9c03084020d4010f02f700c6b084260082b005c03084020ac011b8a07
  | 7, 7, 9 => 0x5c060082b0f8010bdc170842e0082b00553705c03084590ac7c0bdc1700c022e43e0043d700c650082b0f8010bdc030842b0680104c3d705c21008360ac01051c1700c210082b0066f70001700ca40083e00583200c020ad2e0042f72c817168210442b005c1700c214e82b0042f705c039b8020ac010bdc170dc020ac3e0042f700c71084020ac0d0bdc0308402068350042f7
  | 7, 7, 10 => 0xc803084020acc0005c1700c020ac3e004f071f403598020045f0bdc1700c210ad7c00413705c030082b0346c0bdc03084020ac011882f754821008b90043c0bdcb22a003428020ac01705c6b0842e0082b005c324bc210082b0042f700c2100a720a8010bdc1700e710082b0042f705c031549c0ac0d0bdc3200c210087a0042f705c030090b0ac010f5c03084020ac0d9c02f7
  | 7, 7, 11 => 0x5c380842b004130bdc031c4210082b004a0705e7500c210082b005c1700c210054617c13705c37084020045f0bdc3200c210ac014c013705c21008420ac4e0bdc210082b004140f03d705c03084021e80107de7400c210080117c2f705c03086730082b005c3200c210082b034a071d003084020ac0d0bdd5208402068b90042f700c210081a0059d0bdc1700c020f80104c3d7
  | 7, 7, 12 => 0xc020f8c40043c0bdc3200cc60082b0042f705c031549c0ac01281c32018210082b0342f705c06084020045f0bdc1700c029d83e0042f7084020ac1a004140f5c03194210080117c2f712409084080ac010bdd4200c210082b0042f700c020ac3e0046e0bdc3200c210082a0043d70c81700c210087a005c1700c6b0842b03413705c210ac0d04c140bdc1700ce70082b5e03d7
  | 7, 7, 13 => 0xc8030842b0041327dc03030210142b0042f700c020683e310010bdc170dc020ac011b02f705c030842b0041335dc030842b004130e82f70c8030842b005110bdc1700c210082b0a40171cc03084020ac01281c17154372702b0042f700c210082b006770bdc17084020ad7c00414705c03084020045f3c1c1700c551ac020d401700c020acc00f8010f1c1700c214802b0042f7
  | 7, 7, 14 => 0x5c03084020ae7a0bdc03194020ac011b02f7030210082b006790bdc1700c020f8011383d700c020ad150f8010bdc0000c21098021e80161d003084020ac01281c1700c212282b0042f700c551949c0ac010bdc03084020ac2a0049f700c210082b006780bdc030082b068c00f801705c03085440087a005c0308402069d70042f705c03085430ac010bdc3200c210082b004ca7
  | 7, 7, 15 => 0xc8030082b0f80d0bdc030841c0082a0042f705c030082b0046c3c1c1700c210082b9f001705c030083e0045f0bdc1700c6b0840278401705c03084020ac019edc171ac210082b03414705c381ac210082b005c1700ce70b0020ac01705c032dc210087a005c03084020046e17c2f705c210ac0104c14281c1700c020f8018242f705c21008015185f051c17018020ac011b02f7
  | 7, 8, 0 => 0xc210083e0043c0f5c030841c0ac1b0f02f700d660082b0043c0bdc1700c219f42b0042f700c710082b0f8010bdc1700c210082b00546705c03290210082b035c32018210082b004a07
  | 8, 0, 0 => 0x5c03084020142b0042f82a003084020ac010f02f805c039fc210082b0042f805c03084020ac017702f800c210082b0683e0042f805c03084020044e17c2f82b41700c210082b0342f80003200c830082b0042f70001700c020ac015282f705c03086580082b0042f800c210082b0f8010f02f805c030842b0040d04c2f805e7e00c210082b0042f805c03084024e02b004a0805c03030210082b0342f805c030082b004131b02f8
  | 8, 0, 1 => 0xc803084020ac010502f805c0308402a042b0042f805c03084020ad9e0042f80001700c020045f1b02f705c031ac210082b0040d805c210082b0040d0502f805c030082b0044e1b02f80000000c210082a0042f605c0308402a002b0042f805c03030210082b004a082a003084020ac1a0042f805c03084024e02b004f0805c03084020ad1b0042f805c030841c0ac0104c2f81243200c210082b0042f805c0308505008c40042f8
  | 8, 0, 2 => 0x5c21070020ac010502f8000b205c03084020ac0d705c03084020ac0d17c2f805c03084020a02b0042f800c210082b0046c0f02f81241700c210082b0043d805c03086820082b0042f805c03084021202b0042f80001700c210094e0ac01705c4c00c210082b0342f805c03009380ac3e0042f805c03084020ac010942f805d9000c020ac3e0042f805c03598210080117c2f82b41700c210082b004a0805c03084020d82b0042f8
  | 8, 0, 3 => 0x5c03084024e00117c2f805c03084020ae850042f805c03030020ac3e0042f805c03084020ae100042f805c03084027342b0042f805c03084020ac010503d82c81700c210082b00430805c03a10210082b0042f80c803084020ac1a0042f80001700c210ac0104c2f705c03084020ad090042f805c5a00c210082b00558800c210082b068011b02f805c210082b00414a0c2f805c031ac21070020ac0180c803084020ac010f02f8
  | 8, 0, 4 => 0x5c03154210082b0042f805c03084020ac1a0043d805c03009380ac011b02f800cb7084020ac1a0042f805c03084020ac01a1c2f805c03084020ac010f03d800cb7084020ac010f02f82b41700c020ac3e0042f88d01700c210082b0042f805c03084020ac017482f805c03084020adfc0342f805c03084020ac0117ca0805c210082b00414a182f80c803084020acc40042f805c4c00c210082b004a0812403084020202b0042f8
  | 8, 0, 5 => 0x5c4c00c020ac3e0042f82c81700c210082b0041382b41700c210080117c2f805c03084020ac018642f80001700d320082b0042f705c03084020acc40043d805c03084020ac01a282f805c03086890082b0042f82c81700c210082b2e401805c0339c210ac0104c2f805c03030210080117c2f805c031ac210082b0342f80001700c6b084020ac01700017084020ac010502f705e8800c210082b0042f805c03084020054617c2f8
  | 8, 0, 6 => 0x5d5200c210082b0342f805c03a2c210082b0042f80001700c21008f90ac01716803084020ac010f02f80c81700c210082b0049f805c03084110acc40042f805c03084020ac010e82f805c0339c6b084020ac0182b41700c020ac011b02f805ce7084020ac010502f80c8030850a0082b0042f8000b205c030082b0f801705c030082b0f80117c2f805c03084020add90042f805c03030020ac011b02f80c803084020142b0042f8
  | 8, 0, 7 => 0x5c4c00c020ac011b02f80003200c210ac0104c2f70000005c03084021e80169201700c210ac0104c2f805c030850a0082b0043d80c9b300c210082b0042f805c03084020ac013d42f805c030082b0f9fc0042f8000b205c03084020045f705c030868e0082b0042f82c81700c210082b0044e805c030868d0082b0042f816803084020ac1a0042f805c4c00c210080117c2f805c03934210082b0042f805c0308402a302b0042f8
  | 8, 0, 8 => 0x5c036fc6b084020ac01805c030842b0047f04c2f80001700c21008350042f705def00c210080117c2f805c03084021642b0042f88d03200c210082b0042f805c03084027f00117c2f80c803085e00082b0042f8a3c1700c210082b0042f80009700c210082b0042f7000b205c030082b0046c705c030082b0045f1b02f805d5200c210082b004a0805c03154210082b1342f805c031ac020ac3e0042f800003084020ac2a0042f7
  | 8, 0, 9 => 0x5d5200c020ac3e0042f80001754821008b90042f72c81700c21009380ac01800c210082b068010342f805e9100c210082b0042f805c030082b7f0011b02f805c03084020ae900042f80007d00c210080117c2f70c803084b30082b0042f800c210082b0040d0f02f80003200c6b084020ac01705c031ac210080117c2f800032084020ac010502f70c803154210082b0042f80001700c210ac0104c3d70641700c210ac0104c2f8
  | 8, 0, 10 => 0xc21070020ac1a0042f805c03084b30082b0043d805cb400c210082b0042f800c210082b0043ca502f80641700c6b084020ac01800017084020ac010503d705c0308402a4c2b0042f805c03154210082b0043d806417084020ac010502f805c031ac210082b0047f805e9200c210082b0042f805c210082b0047f0502f805c03084026242b0042f805c5a084020442b0042f800c21070020ac010f02f805c031ac020ac011b02f8
  | 8, 0, 11 => 0x5c0308402068011382f81241700c210082b0342f82c8ad05c03084020ac01805c03085050ac0104c2f805c03084020ac0da602f805c03084020ac015e03d805d5200c210080117c2f80001700c020acc00f80170001700c020f8c40042f700003084020ac0d0542f70c803084020ac010e82f82c81700c0c084020ac01805c03a5c210082b0042f805e9600c210082b0042f805c03084020ac019742f805e9500c210082b0042f8
  | 8, 0, 12 => 0x5c03084020ac0d0f02f81241700c210082b004a0805c031ac21414020ac01805c21414020ac010502f805c03085050082b0055385487400c210082b0042f80001700c210083e0043d70001700c210702b06c2f70001700d660082b0042f700003084020ac1a0042f705c03084020ac0d0502f805c032dc210082b004d7805c0308402a642b0042f805d5200c020ac011b02f800019030210082b0042f700003084020ac010f02f7
  | 8, 0, 13 => 0xce7084020ac1a0042f805c03084020acc40342f805c03084020ac017ec2f805c03084020ac01050a080001700c210082b1e801700ce7084020ac010f02f805c03084020ac01a6c2f82a01700c210082b0042f805c03084020ac1a0342f82c81700c210082b0045f805c030869a0082b0042f805c030093842c2b0042f80001700c210082b0058c70001e00c210082b0042f70c803084020442b0042f82c81713003084020ac018
  | 8, 0, 14 => 0x5c03084027e02b0042f805c03084020adf70042f805c03084020ac350042f80001700c21009381382f71241700c020ac3e0042f805c03084020ac1a004a080001700c210082b00530705ea000c210082b0042f805c03a7c210082b0042f805c03084020442b0043d805c030842b0041b04c2f805c03084020ac010f0a080001700c551ac020ac01705c03084020ae9e0042f800c210082b0043ca742f805c03a70210082b0042f8
  | 8, 0, 15 => 0x1241700c210080117c2f800003084020ac010942f705c03084020ac01a8c2f805d52084020acb90042f805c03085a80ac0104c2f8a881700c210082b0042f805c031ac210082b0041b805c210082b0041b0502f805c03084020045f7b82f81f403084020ac0117c2f805c030082b0f8010502f805c0308402a842b0042f805c03084020acc4004a080c81700c210082b0042f80c81700c210142b0042f80c8b400c210082b0042f8
  | 8, 1, 0 => 0x1241700c020ac011b02f805c03084020ac01a982f80001700c21008360ac01705c03084020045f0502f805c030082b0683e0042f805c032dc210082b0042f805c03a94210082b0042f800003084020a02b0042f705cb400c210082b0043d8000030840209c2b0042f705c030082b0f8010f02f805c030850a0082b0342f8a901700c210082b0042f800003084260082b0042f70c803084029442b0042f80c803084022702b0042f8
  | 8, 1, 1 => 0x5c037906b084020ac01805c030850a0082b004a0805db300c210082b0342f805c03084020045f0f02f805c03084020ac019e42f82c81754803084020ac01805c030842b0041369c2f80c803084020ac3e0042f805c03084022702b0043d805c03084020add70042f815c1700c210082b0042f805c030082b0f8c40042f805c03aa0210082b0042f805c03086a70082b0042f8000170842e0082b0042f705c03084021a42b0042f8
  | 8, 1, 2 => 0x5c03084020ac3e0043d80001700c210082b5f001705c03086a90082b0042f805c03085e00082b0342f805c030842b0043004c2f805c030082b0046c0f02f805c03084023100117c2f800003084020ac1a0043d706403084020ac1a0042f805c034a4210082b0042f82a03200c210082b0042f80001700c210ac0d04c2f705c03084020680117c2f800003084020ac010f03d706403084020ac010f02f805c030082b0046c0502f8
  | 8, 1, 3 => 0xaac1700c210082b0042f805c03084b30082b0342f80001700c6b084020ac0d705c030082b310011b02f800017084020ac0d0502f705c03154210082b0342f8000170e0210082b0042f70001700c210ac0104ca072a01700c210082b0043d86441700c210082b0042f80001700c21008015185f705d5200c210082b1f02f805c03084020ac016c82f805c5a00c210082b0042f805c030082b068011b02f805c210082b00414aa82f8
  | 8, 1, 4 => 0x5c03084b30082b004a0805db300c020ac3e0042f805c030850a0080117c2f800017084020ac01050a0705c03154210082b004a0805c030082b0046cab02f800c21414020ac1a0042f80003200c210082b0049f776c1700c210ac0104c2f800c21414020ac010f02f805c030842b2e40104c2f805c031ac210087a0042f800003084020ac010e82f705c03084da0082b0042f805c031ac210082b0043080c803084020ac011b02f8
  | 8, 1, 5 => 0x76c1700c6b084020ac01876c17084020ac010502f805c03084020ac015e0a0805c031ac210082b2e401800003084020ac3f0042f705c03084026780117c2f805c03154022702b0042f800c55194210082b0042f80001700c2b0f80104c2f70c81700c210082b0043d80c8032dc210082b0042f805ce70e0210082b0042f805c03084024e02b1382f805c550dc210082b0042f805c03084020ac011b03d805c03084dd0082b0042f8
  | 8, 1, 6 => 0x1700c6b0082b0f801705c030082b0046cab82f8000170082b0f8010502f705ead00c210082b0042f805c03154020ac3e0042f805c030841c0082b0042f80001700c210045f04c2f705c030842b0044e04c2f805c032dc210082b0043d82c84905c03084020ac01805c031ac210082b00413805c210082b004130502f805db300c210080117c2f80c803084020202b0042f805c031ac210082b004ca805c03780020ac3e0042f8
  | 8, 1, 7 => 0xac41700c210082b0042f800c210082b0680106c2f80c85a00c210082b0042f80001700c2b004131b02f705c03084020442b0342f805c03084020202b0043d800017084021082b0042f705c03086b00082b0042f800c210082b0041b0f02f86281700c210082b0042f805c03085e00080117c2f82c81700c210082b00414805db300c020ac011b02f805c03084020ac0172c2f80001700cbb0082b0042f705c03084020ac01abc2f8
  | 8, 1, 8 => 0x5c03154020ac011b02f805c03084020442b004a082c81700c210082b31001805eb300c210082b0042f80001700c21414c40042f705c03ac8210082b0042f80001700c210142b0042f72c81700c210082b06801805c03780020ac011b02f805c03084b30080117c2f80001700c6b084020045f700017084020045f0502f705c03154210080117c2f805c031ac210082b0044e82c81700c210082b0043c805c210082b0044e0502f8
  | 8, 1, 9 => 0x5c0339c210082b0042f805c210082b00414ad42f80001700c211202b0042f705e2800c210ac0104c2f805c03084020ac015185f80000308402068011382f705c0308402ad02b0042f805c214142e0082b0042f805cb400c210082b0342f805c03084020ac018c42f805c03085380ac0104c2f80001700c6b0082b0046c70001700c020ac012982f705c5a00c210082b0043d8000170082b0046c0502f705c03084020057817c2f8
  | 8, 1, 10 => 0xc8030841c0082b0042f82c81700c21428020ac01800003084020ac0d0f02f72b41700c210ac0104c2f80004900c210202b0042f705cb400c210082b004a0805c03008110ac3e0042f805c03084020ac018982f805c031ac21009380ac01805c03085ae0082b0042f805c21009380ac010502f805c03084029442b0342f805c03adc210082b0042f805c03084022702b0342f805c03030210ac0104c2f805eb600c210082b0042f8
  | 8, 1, 11 => 0x1700cb60082b0042f705c03084020aeb80042f805c03084020440117c2f80001700c210082b1342f700c210082b068010c02f86283200c210082b0042f805c03084020ac3e0342f805c030306b084020ac01805c03084022702b004a0800017130210082b0c02f705c03084020ac010343d805c03084020045f8102f8000172d0b30082b0042f700c210082b004300f02f805c030840202c2b0042f800003084020ac1a0342f7
  | 8, 1, 12 => 0x5c03008110ac011b02f8000b205c030842b00413705c036fc210082b0042f89201700c210082b0042f805c030842b0045f04c2f805cb400c020ac3e0042f800003084020ac1a004a0705c030841c0082b0043d80001700cb70083e0042f705c4c00c210ac0104c2f805c03084020ad620042f82a01700c210082b0342f82b41700c6b084020ac01805c030842b0041389c2f82b417084020ac010502f800003084020ac010f0a07
  | 8, 1, 13 => 0x6a41700c210082b0042f8ae403084020ac1a0042f805c0300a510ac3e0042f800c210082b004130f02f82a01700c210082b004a0805c036506b084020ac01876c03084020ac1a0042f800c210082b068b90042f876c03084020ac010f02f868c1700c210082b0042f800c210082b2e4010f02f805c03084020ac3e004a080003200c210082b0042f705c03084020adfd0042f80003200c210142b0042f72b41700d320082b0042f8
  | 8, 1, 14 => 0x2c81700c212cc020ac01805c03084020ac019ac2f805c031ac210082b0045f8000b205c210082b00414705c030844b0082b0042f8000030082b0f8010f02f72c81700c55084020ac01805c210082b0045f0502f800c210082b0680104c2f80c81700c210082b0342f805c030842b7f00104c2f8000ad00c210081a0042f705c03084020ac0d1b02f805cb400c210080117c2f805c4c00c6b084020ac01805c4c084020ac010502f8
  | 8, 1, 15 => 0x2c81700c210082b0057881cc1700c210082b0042f805c03084029440117c2f805c03084022700117c2f805c03086bb0082b0042f805cb400c020ac011b02f805c0308402ae82b0042f80001700c210082b1582f705c031ac210ac0104c2f805c03085050acc40042f80c80339c210082b0042f8000030082b0683e0042f700c2100a510ad150042f812417024210082b0042f80001700c2c084020ac0170641700c210082b0042f8
  | 8, 2, 0 => 0x2b41700c210082b004c880001700c211642b0042f70001700d660080117c2f700003084020680117c2f700c210082b068011382f82a01700c020ac3e0042f805c210082b00414af02f805c031ac210082b7f001805c210082b7f0010502f80c81700c210082b004a0800003084020045f0f02f705c032dc210082b0342f805c03084020ac011b0a0805c03414bb0082b0042f800c210082b0044e0f02f80005700c210082b0042f7
  | 8, 2, 1 => 0x5ebf00c210082b0042f82a01700c210080117c2f805d5200c210ac0104c2f8000030082b068011b02f705c03085050082b0042f805c032dc210082b004a0805c03084020ac01af82f805c03084020ac014c013805c03084020202b0342f805c03086bd0082b0042f8000030082b0046c0f02f705c03084020f80117c2f805c6b084020ac010502f80c817018210082b0042f805c0339c210082b0043d805c0300a510ac011b02f8
  | 8, 2, 2 => 0x5c030840294c2b0042f8000a800d0a0082b0042f700c21009380ac010f02f805c5a00c210082b0342f82a01700c020ac011b02f805c03084020202b004a0868c3200c210082b0042f805c030842b3100106c2f805c03154210082b00527805ec000c210082b0042f800017168210442b0042f70c81700c020ac3e0042f89481700c210082b0042f80c803084830082b0042f86e01700c210082b0042f805c03084020ac015282f8
  | 8, 2, 3 => 0x5c5a00c210082b004a0805c03084020ac019902f80001700c6b084021e801705c03084020ac017182f80003200c210082b0043d70643200c210082b0042f80001700c21368020ac01705c032dc020ac3e0042f80c81700c210080117c2f805ec100c210082b0042f805c03084020045f1b02f86a43200c210082b0042f800c21009380ac1a0042f805d5200c6b084020ac01805d52084020ac010502f82c81700c21008110ac018
  | 8, 2, 4 => 0x5c032dc020ac011b02f805c03084020aec30042f80641700c210082b0043d800cb71c4210082b0042f81241700c210082b004ac82c8172d003084020ac0182b403084020ac1a0042f805c03084020ac011fc3d805c032dc210080117c2f805e4e00c210082b0042f80001700c21374020ac0172b403084020ac010f02f805c03008080ac3e0042f80c81700c020ac011b02f805c03084020045f6742f8b081700c210082b0042f8
  | 8, 2, 5 => 0xb181700c210082b0042f86e03200c210082b0042f813003084020ac1a0042f81241700c210ac0104c2f8000b200c210082b0043c705c03790210082b0042f800c210082b0045f0f02f805c03084020ac01b142f805c030841c0082b0342f80c803085050082b0042f813003084020ac010f02f805c03084026a02b0042f805c5a00c020ac3e0042f82c81700c210089c0ac018b101700c210082b0042f805c03084020200117c2f8
  | 8, 2, 6 => 0xc803018210082b0042f805c03084020ac0169c2f805c03084020ac01aa82f805c03085050082b0043d82c81700c210082b0f80181f41700c210082b0042f800c210082b0043cb1c2f805c030842b004130502f805c5a00c210080117c2f800c210093809c2b0042f805c03084020ae4c0042f805c03598020ac0117c2f8000b200c210082b06801700c210082b0680117c2f805c03084020ac01034a0805c03008080ac011b02f8
  | 8, 2, 7 => 0xc21b2c020ac1a0042f805eca00c210082b0042f800c6b084020ac010f02f805c030842b0680104c2f805c5a00c020ac011b02f800c210082b069fc0042f80001700c210082b0342f705c03b24210082b0042f805c030842b004130f02f82c8a805c03084020ac0181241700c6b084020ac01805c03085050082b1582f812417084020ac010502f800c210082b7f0010f02f805c0308402b202b0042f805c030841c0082b004a08
  | 8, 2, 8 => 0x5c030842b0053004c2f805c4c084020442b0042f82c83205c03084020ac0180c81700c210082a0042f805c03070020ac3e0042f82c81700c210082b0046c805c031ac210082b0043c805c210082b004140f02f805c03084020ac01b302f805c03084020acc00042f805d9a00c6b084020ac01805c030842b3100104c2f800c6b084020ac1a0042f805c03085c50082b0042f805c031ac210082b00414805c030082b0f8010342f8
  | 8, 2, 9 => 0x5eb900c210082b0042f805c0300a510ad2e0042f854803084020ac010f02f805c03084020ac0106c3d805c031ac210082b31001805c5a084020ac010c02f805c210082b310010502f800017018210082b0042f705c031ac210082b1e801800003194210082b0042f705ecd00c210082b0042f805c03084020040d17c2f805c031ac210082b06801805c0339c210082b0342f805c210082b068010502f8000170dc210082b0042f7
  | 8, 2, 10 => 0x1700c020ac3e0042f705c03084020ac017102f805c030850a0ac0104c2f800003084020ac011b82f705c0339c210082b004a0805c03084020ac017282f80000005c030083e0043d605c03084020acc4004b5805c03084020ac0104c2f82c81700cb7084020ac01854803084020ac1a0042f805c030841c0080117c2f805ecf00c210082b0042f805c030082b0040d1b02f805c03084020ac013282f805c03084020ac01b382f8
  | 8, 2, 11 => 0x5c0339c020ac3e0042f8000031c4210082b0042f70003200c210082b0342f70001700c210080117c2f705c21428020ac010502f800c6b084260082b0042f805ed200c210082b0042f805db300c210ac0104c2f805c03084020f8c40042f805c03b44210082b0042f800003084020ad150042f72c81700c21008080ac01805c03070020ac011b02f805c03084020ac016f42f81681200c210082b0042f805c0308402b402b0042f8
  | 8, 2, 12 => 0x7400c210082b0042f70641700c210082b0342f805db300c6b084020ac01805db3084020ac010502f805c03598210082b0042f805ed300c210082b0042f80007300c210082b0042f70001700c020ac011b02f705c031ac21098020ac01805c03085e00ac0104c2f82c81716803084020ac0180001700c552702b0042f705c035e8210082b0042f805c031ac21008360ac01805db300c210082b7f001805c030842b8400104c2f8
  | 8, 2, 13 => 0x5d9000c210082b0042f80c9db00c210082b0042f805c031ac21780020ac01805c21780020ac010502f80c803084020acb90042f805c030082b0046cb502f800032018210082b0042f705c03084020ac010c03d805c03084b30ac0104c2f80001700c6b0842b004137000170842b004130502f705c03154210ac0104c2f805c0339c210080117c2f805c21009381082b0042f80003200c210082b004a070001700c210082b0343d7
  | 8, 2, 14 => 0x1700ca4084020ac0170003200c020ac3e0042f7000171ac210082b00414705c031546b084020ac01812403084020ac1a0042f805c55084020ac010502f805e2800c210082b0042f80c803084020ac0104c2f805c03084022582b0042f80641700c210082b004a0812403084020ac010f02f805c030842b0057804c2f805c03084020ac011fca0805c0339c020ac011b02f805c03084028942b0042f805c03084024e02b0042f8
  | 8, 2, 15 => 0x2c81700c21070020ac0180001200c210082b0042f72b41700c210082b0042f805c03084020ac0104c3d8b5c1700c210082b0042f805c210082b005780502f805c03085381202b0042f805c03934210ac0104c2f800c210082b0043cb582f800c210082b068010502f805ed500c210082b0042f805c03085050082b0342f805c03084020acb90043d805c03084020ac015182f82c81700c210082b0040d800c210082b004140f02f8
  | 8, 3, 0 => 0x5c03650210082b0042f80003200c020ac011b02f700c210082b068c40042f805c0308402b602b0042f80c81700c830082b0042f805c03085050082b004a0800c210082b310010f02f805c03084020ae760042f805c030842b0041391c2f805c030841c0082b0051a80001700c020ac3e0043d70641700c020ac3e0042f80003200c210080117c2f700003084780082b0042f705c030082b0f8011fc2f805c0312c020ac3e0042f8
  | 8, 3, 1 => 0x5c03086d90082b0042f805c03084020ac01b1c2f805c03414020ac3e0042f80001700c020ac011b03d70641700c020ac011b02f805c030082b0047f1b02f80001700c020ac011b0c270001700c210082a0042f705c03084020ac0117c2f805c03084020ac018242f80001700c210080117c3d705c4c00c210082b0042f80641700c210080117c2f805c03084020047f17c2f805c03084020ac011383d805c03084110ac0104c2f8
  | 8, 3, 2 => 0x5c03085050080117c2f800c210082b0043c0942f805c03084080ac0106c2f80001700c210082b1f02f705c03084020ac0106ca0805c03086cb0082b0042f82c81700ce7084020ac01805def00c210082b0042f805c030841c0082b06c2f805cb400c210ac0104c2f805c03084020ac0db682f805c03084020ac01af02f89481700c020ac3e0042f805c0315421008350042f80c803084024e02b0042f805c031ac21008110ac018
  | 8, 3, 3 => 0x6cc03084020ac1a0042f805cb400c6b084020ac01805cb4084020ac010502f800c21008280ac1a0042f805c030082b0046caf82f82b43200c210082b0042f805c03086510ac0104c2f86cc03084020ac010f02f8b6c1700c210082b0042f805c030849c0ac0104c2f80003200c210082b1fc2f705c03084020ac0db142f80007d00c210082b0042f705c03084024e02b0043d805c0300a530ac3e0042f80c803030210082b0042f8
  | 8, 3, 4 => 0xc21780020ac1a0042f805c2100a510ac010502f805c210089c0ac010502f805c030082b0f80106c2f805c030842b0f80104c2f800c210082ba141a0042f800c21780020ac010f02f80001700c0242c2b0042f705c03030210082b0043d805c030082b0046c5282f805c03b74210082b0042f8b701700c210082b0042f8000030842b0680104c2f705c030842b0041383c2f805c03414020ac011b02f8000030842b004130f02f7
  | 8, 3, 5 => 0xb20c803084020ac0170001700c020ad2e0042f70003200c210082a0042f70c803084020ac0117c2f80001700ce70082b5e02f700c212cc020ac010f02f82a01700c210ac0104c2f805c03b78210082b0042f8000031ac210082b0043c7000210082b004140f02f700c55084020ac010f02f80c84c00c210082b0042f805d5200c210082b0042f82b41700c210082b0043d805c03084023e42b0042f805c031ac2100a510ac018
  | 8, 3, 6 => 0x2a017084020ac010502f805c030842b004132f42f80001700c210ac014c013700c210082b068015e02f805c4c00c210082b0043d80001700c210082b034a0700c210082b005780f02f80001700c210082b30001705c210082b0f8010502f805c03084020041b17c2f805c03084020ac01b7c2f80001700c210087a0042f700c212cc020ac1a0042f8000031ac210082b068017000210082b068010502f700c55084020ac1a0042f8
  | 8, 3, 7 => 0xc8031ac210082b0042f825c1700c210082b0042f876c1700c210082b0342f805c03084020acb90342f805c03084020ac2a0042f80c81700c210ac0104c2f805ee000c210082b0042f805c03084020ac010c0a0805c031ac210082b004fc805c030082b0041b1b02f805c030842b004131b02f80c803084020adfc0042f82c81905c03084020ac01805c03084020ac0117c3d82a01700c6b084020ac0182c81700c210082b0047f8
  | 8, 3, 8 => 0x5c030082b0f8010c02f805d5200cb60082b0042f81f41700c210080117c2f805c03084020acb9004a080c81700c6b084020ac0180c817084020ac010502f80001700c020ac3e0342f705c032dc210ac0104c2f805c210082b0046c0502f80001700c210082b005ca705c03084020ac0d04c2f805c0330c210082b0042f805c03b84210082b0042f800e8b084020ac1a0042f80001700c210082b004ca700c21414780082b0042f8
  | 8, 3, 9 => 0x5c03086e30082b0042f800c21008110ac1a0042f80001700c210080d17c2f70c95200c210082b0042f8000031ac21098020ac01705c030082b3003e0042f805c03084080ac0104c2f805c031ac21510020ac01800003084020ac010542f7b881700c210082b0042f800c21008110ac010f02f82c81700c21414020ac0180001700c830082b0042f705c03084020ac0104ca0805c0332c210082b0042f800017024210082b0042f7
  | 8, 3, 10 => 0x5c21008080ac010502f876c1700c020ac3e0042f805c03084020045f7a02f805c030082b2e43e0042f80001700c020ac0d1b02f705c03084020ac0d0542f805c03085c50080117c2f8b941700c210082b0042f805c03084020043017c2f805c03084020ac0db902f81241700c210082b0042f805d5200c210082b004be805c032dc6b084020ac01805cb7084020ac010502f80001700c020ac3e004a0705c03084020ac01a602f8
  | 8, 3, 11 => 0x76c1700c210080117c2f80001700c020ac011b0a0705c03084022e40117c2f80c803084020ac2a0042f82d003084020ac1a0042f805c03084020ac016302f82d003084020ac010f02f805c030082b0f80104c2f805c030082b004301b02f80000005c030b0020ac0160001700c210080117ca0705d5200c210082b0043d805c5a00c210ac0104c2f805d9a00c210082b0042f805c031ac21008080ac01805c03084020ac01138a08
  | 8, 3, 12 => 0xc2100a510ac1a0042f86441700c6b084020ac01800c210089c0ac1a0042f8b981700c210082b0042f80781700c210082b0042f805d5200c211642b0042f805c03084020045f04c2f805c5a00c6b084020ac01800c2100a510ac010f02f805c5a084020ac010502f805c03084020acc40042f800c210089c0ac010f02f82c81700c210082b0041b805c03084024e02b0342f805c03084020ac9d0042f805c03084020ac7a0042f8
  | 8, 3, 13 => 0x1700c210082b00546705c03084020ac014c02f80001700c020f80117c2f776c1700c020ac011b02f805c03084020045f7102f805c030082b2e4011b02f805c031546b0082b0042f805c030082b0f8011382f8
  | 9, 0, 0 => 0x5c03084020ac3e0042f800003084020ac1a0042f700003084020ac010f02f705c03084029442b0042f805c03084022702b0042f805cb400c210082b0042f805c03084020442b0042f805c03084020ac015e02f805c03084b30082b0042f80001700c6b084020ac01700017084020ac010502f705c03154210082b0042f805c03085e00082b0042f80001700c210ac0104c2f705db300c210082b0042f805c030850a0082b0042f8
  | 9, 0, 1 => 0x5c03084020ac0106c2f805c03085050082b0042f80001700c210082b0043d70641700c210082b0042f805c03084020ac011fc2f80003200c210082b0042f705c0339c210082b0042f80001700c210082b0042f705c030841c0082b0042f805c03084020ac010342f805c5a00c210082b0042f805c03084020202b0042f805c032dc210082b0042f80c81700c210082b0042f805c03084020ac011b02f82a01700c210082b0042f8
  | 9, 0, 2 => 0xb205c03084020ac01705c03084020ac0117c2f805c4c00c210082b0042f82b41700c210082b0042f805c03030210082b0042f805c03084024e02b0042f80001700c020ac011b02f70001700c210080117c2f705c03084020ac011382f80001700c020ac3e0042f705c03084020ac0104c2f876c1700c210082b0042f805c03084020acb90042f80001700c210082b004a0705c03084020ac010c02f80001700c210082b0342f7
  | 9, 0, 3 => 0x5c03084020acc40042f805c03084020ac1a0042f805c03084020ac010f02f805c03084020ac010502f81241700c210082b0042f805d5200c210082b0042f805c031ac210082b0042f805c03084020adfc0042f8
  | 10, 0, 0 => 0x1700c210082b0042f7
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
  | 0, 0 => 0x9de7efeddb7de794feeed26f5fff9107ffc823fff2117ff90ae6be9df2efcf79ebd3f72df9e9de7efeddb7de794feeed26f5fff9107ffc823fff2117ff90ae6be9df2efcf79ebd3f72df9e739c7b377df7dc7b8f9b7fbff621810122482186b01112d90a
  | 0, 1 => 0xfffffffffffffffffffffffff11846b255975c4108e8a522f58c6384c882082384706480400fff9104880003fff211480000e6be9df2ee8a39ebd3f72dd0a9de7efeddb7de794feeed26f5fff9107aec823fff2117ad90ae6be9dc0820839ebd3f400400
  | 0, 2 => 0xffffffc882083ffffffc80400ffff9dffffcf7ffff3f7fff9e8c6384c8820823847064804000006ef80037dc000dee8006f51941620d103086142c08d2061ffff9dc882083ffff3f480400e6b81072ec8239eb01172d90a9de7efeddb7de794feeed26f5
  | 0, 3 => 0x11846b255975c4108e8a522f5fffffffffe8a3fffffffffd0affffffffffffff95feeff27f5f7befff7fffffdfbdfff7ffff629c19326dc7586b83932db9e9de7efc8820827dcffec80400fffffffffe8a3fffffffffd0a621810122482186b01112d90a
  | 0, 4 => 0xffffffc882083ffffffc80400ffffffc882083f95feec80400000000255975c00000025b2fd9947e26d1370a694fcaed26e59de7efeddb7dc100024000010ffffffc882083f95feec80400f94fe27f13f0be95fcaff27e5fffffffffffffffffffffffff
  | 0, 5 => 0xffffffffffffc100024000010fff9107ffc823fff2117ff90a000000377df7c06a01137fbffffffffffffffff95feeff27f59de7efeddb7de7dcffeedb6fd9de7efeddb7de7dcffeedb6fdffffffffffffe794feeed26f5fffffffffffffffffffffffff
  | 0, 6 => 0xfff9107ffc823fff2117ff90ae6be9df2efcf7981d2e7207949de7efeddb7de7dcffeedb6fdffffffdaa68a3ffffffdadd0affffffc882083fddffec80400fffffffffffffffffffffffff9de7efeddb7de7dcffeedb6fd739810377c821c7b01137f90a
  | 0, 7 => 0x739c7b377df7dc7b8f9b7fbff9947e26d1370a694fcaed26e59de7efeddb7dc100024000010000000377df7c00000037fbff9de7efeddb7de794feeed26f50000000000000000000000000fdefefffdbfdc100024000010fbd9107f7c823eff2117ff90a
  | 0, 8 => 0xffffffffffffe794feeed26f5e6be9df2efcf79ebd3f72df9ee6be9df2efcf79ebd3f72df9e000000000000006a01100d80a9de7efeddb7de7dcffeed26f5fff9107ffc823fff2117ff90a9de7efc882082794feec80400ffffffc882083ffffffc80400
  | 0, 9 => 0xe6be9df2efcf79ebd3f72df9e11846b255975c4588f8a5b2fd739c7b377df7dc7b8f9b7fbfffffd7b7ffdf7ffffaf9fffbfffffffffffffffffffffffffff84a68de0cb4d6180d2e600694fffffffaefcf7fffffffadf9ee6be9df2efcf79ebd3f72df9e
  | 0, 10 => 0xffffffff93f8bffffffff27e5739c7b377df7dc7b8f9b7fbffffffffffffffffffffffffffff7befff7fffffdfbdfff7ffffffff9dffffcf7ffff3f7fff9e739c7b377df7dc7b8f9b7fbfffdefefffdbfdff95feeff27f5f94fe27f13f0be95fcaff27e5
  | 0, 11 => 0x6218101224821823001124902ffffffffffffff95feeff27f5fffffffffffffffffffffffffffffffc882083ffffffc80400739c7b377df7dc7b8f9b7fbffffff9dffffcf7ffff3f7fff9ee6be9df2efcf79ebd3f72df9effffffeddb7dff95feeed26f5
  | 0, 12 => 0x377df7c0000003723f5ffffffffffffff95feeff27f5ffffffc882083ffffffc804009de7efeddb7de7dcffeedb6fdfdefefffdbfdff95feeff27f56218101224821823001124902fff9107ffc823fff2117ff90a9de7efc882082794feec80400
  | 0, 13 => 0xfffffffffffffffffffffffff621810377df7d82300137fbfffff9107ffc823fff2117ff90a06b01d80ec0f416a03500d81affffffffffffff95feeff27f59de7efeddb7de7dcffeedb6fde6be9072efc239ebd1b72df8effffffeddb7dff95feeed26f5
  | 0, 14 => 0xffffffc882083ffffffc8dc0a739c7b377df7dc7b8f9b7fbfffff9107ffc823fff2117ff90affffffc882083ffffffc80400ffffffeddb7dfffffffedb6fd621810122482186b01112d90afdefefc882083fddffec804009de7efc8820827dcffec80400
  | 0, 15 => 0x739c7b0000001c7b8f9800000fffffffffffffffffffffffffffffffdaa68a3ffffffda4d02739c7b377df7dc7b8f9b7fbff000000000000006a01100d80a9de7efeddb7de794feeed26f5ffffffc882083ffffffc80400ffffffc882083ffffffc80400
  | 1, 0 => 0xffffffc882083ffffffc804009de7efeddb7de7dcffeedb6fd9de7efeddb7de794feeed26f5ffffffc882083ffffffc80400f94fe27f13f0be95fcaff27e5fff9107ffc823fff2117ff90affffffffffffe794feeed26f5fdefefffdbfdff95feeff27f5
  | 1, 1 => 0xffffffffffffff95feeff27f5000000255975c0000002522f5fdefefffdbfdff95feeff27f5ffffffeddb7dfffffffed26f5fffffffffffffffffffff27f5e6be9df2efcf79ebd3f72df9ee6be9df2efcf79ebd3f72df9e9de7efeddb7de7dcffeed26f5
  | 1, 2 => 0xfffffffaefcf7fffffffadf9ee29e99726fc778ebd3b72df9e739c7b377df7dc118e8b723f5fffffffffffffffffffffffff9de1006dd80027942006d2000ffffffeddb7dfffffffed26f5ffffffffffffff95feeff27f5621810377df7d86b01137fbff
  | 1, 3 => 0xffffffffffffc1000240000109b57f26d3772a6b6fcbed6ee795a6efe5db7de5d8dfee5b6fde00e807203c03881d0a720784ffffffffffffc100024000010fffd7b7ffdf7ffffaf9fffbff66b81d92ec8f596b03512d91a9de7efeddb7de794feeed26f5
  | 1, 4 => 0xfff9107ffc823fff2117ff90a66b81d92ec8f596b03512d91affffffc882082794feec80400fdefefffdbfdff95feeff27f5000000255975c0000002522f5ffffffffffffff95feeff27f5ffffffeddb7dff95feeed26f5e6be9df2efcf4100024000010
  | 1, 5 => 0x621810122482186b01112d90ae6be9df2efcf79ebd3f72df9effffffeddb7dfffffffedb6fdfffffffaefcf4100024000010ffffffffffffc1000240000109de7efeddb7de7dcffeed26f5e4ae8df2cbcd7981d2e720794ffffffff93f8bffffffff27e5
  | 1, 6 => 0xfdefefffdbfdffddffeffb7fdf94fe27f13f0be95fcaff27e584a68de0cb4d4100024000010fffff27ffff2bffffdbffffeff949007f10803e952007f21000000000000003efffdbffffeffb5ff27f37f2beb7fcbff6fe70000000000003efffdbffffef
  | 1, 7 => 0xffffffffffffff95feeff27f5ffffffffffffc1000240000101941620d103086142c08d20619de7efeddb7de7dcffeedb6fdf94fe27f13f0be95fcaff27e5f94fe2486e077e95fcac8dc1a9de1006dd80027dc2106db0086218101224821823001124902
  | 1, 8 => 0x739c72377df29c7b8d9b7fbeff94fe27f13f0be95fcaff27e5ffffffc882083fddffec8040084a68de0cb4d61c8d3e60969cfbdffb7f7ff7feffffbffffff06b01d80ec0f41000240000109de7efeddb7de7dcffeedb6fdffffffffffffe794feeed26f5
  | 1, 9 => 0xf94fe27f13f0be95fcaff27e5f7befff7fffffd91deef727f50006ef80037dc000dee8006f59de7efeddb7de7fefffedfefffffff27ffff2bffffdbffffef000000000000006a01100d80affffffdaa68a3ffffffdadd0affffffeddb7dc100024000010
  | 1, 10 => 0xfdefefffdbfdc1000240000106add193a6dc75a6fa393adb9efffffffffffffffffffffffff0006ef80037dc000dee8006f5f94fe27f13f0be95fcaff27e59de7efeddb7de7dcffeedb6fdffffffffffffe794feeed26f5ffffffffffffc100024000010
  | 1, 11 => 0x9de7efeddb7de794feeed26f5ffffffffffffffb7fefff6ff7ffffffffffffff952247f2110fffffffaefcf7f95feefa0794752c66b791f89d118ccb723e5ffffffffffffff95feec80410621810377df7d86b01137fbff06b01d80ec0f416a03500d81a
  | 1, 12 => 0xfbdffb7f7ff7feffffbffffffffffffc882083ffffffc804009de7efeddb7de7dcffeedb6fdffffffffffffffffffffffffffff9107ffc823f952007f2100ffffffffffffd923025124912ffffffc882083ffffffc80400ffffffffffffe794feeed26f5
  | 1, 13 => 0xe6be9dc59238b9ebd3f452461e6be9df2efcf6180d2e6006949de7efeddb7de7dcffeedb6fdfff9107ffc823fff2117ff90a1941620d103086142c08d2061739c7b377df7dc7b8f9b7fbfffdefefffdbfdc100024000010739c7b377df7dc7b8f9b7fbff
  | 1, 14 => 0xfffffffffffffffffffffffff84a68de0cb4d61c8d3e60969c0000000000000000000000000739c7b326dc75c7b8f9b2db9e06b01d80ec0f416a03500d81affffffffffffff95feeff27f5739c7b377df7dc7b8f9b7fbffffffffffffffc100024000010
  | 1, 15 => 0xffffffc882082794feec80400fff9107ffc823fff2117ff90a000000377df7c0000003723f5739c7b377df7dc118e8b723f5fffffffffffffffffffffffff9de1006dd80027942006d2000fffffffffffff981d2e720794ffffffffffffff95feeff27f5
  | 2, 0 => 0x739c7b0000001c7b8f9800000ffff9dffffcf7f95f2e7f2794fffffffffffffffffffffffffffffffffffffc100024000010e00e807203c03881d0a720784fffffffffffffffffffffffff9de7efeddb7dc7142e48d2071739c7b377df7dc7b8f9b7fbff
  | 2, 1 => 0xffffffffffffffb7fefff6ff7f94fe26d1370be95fcaed26e5fffffffffffffffffffffffff9de7efe8cb4d67dcffee8969cf94fe27f13f0be95fcaff27e5f94fe24802003e95fcac804009de7efed9378a7dcffeed26e5ffffffffffffff95feeff27f5
  | 2, 2 => 0xfffd7b7ffdf7ffffaf9fffbfff94fe27f13f09c118c8b723e5ffffffc8820827dcffec80400fff9107ffc823fff2117ff90affffffeddb7dfffffffed26f5ffffffffffffc1000240000101941620d103086142c08d2061f94fe27f13f0be95fcac80400
  | 2, 3 => 0xffffffffffffff95feeff27f5ffffffffffffdd7b03537f91afdefefffdbfdffddffeffb7fdffffffc882083ffffffc8dc0a9de78deddb4d67dcf3e6db69cf7befff7ffffc100024000010ffffffffffffff95feec80410f94fe27f13f0be95fcaff27e5
  | 2, 4 => 0xffffffffffffc100024000010ffffffffffffc1000240000109de7efeddb7dc7142e48d2071f94fe27f13f0be95fcaff27e59de7efeddb7de7dcffeedb6fdffffffc882083ffffffc804009de1006dd80027dc2106db008e6be9df2efcf79ebd3f72df9e
  | 2, 5 => 0xfff9107ffc823fff2117ff90af94fe27f13f0a694fcaed26e59de7efeddb7de7dcffeedb6fdffffffffffffff95feeff27f5fffffffffffffffffffff27f5ffffffc882083ffffffc80400fdefefffdbfdffddffeffb7fdfbd9107f7c823eff2117ff90a
  | 2, 6 => 0x7b59721f34b29e372c19f69636218101224821801000120100e6b87272ecb2b9eb0d1f2d96bfff910488175ffff2114802f5fff9107aec823fff2117ad90af94fe26d1370be95fcaed26e59de7efeddb7dc55803425b018ffffffffffffc7142e48d2071
  | 2, 7 => 0x9de7efeddb7de7dcffeed26f5ffffffffffffff95feeff27f5e6be9df2efcf79ebd3f72df9effffffffffffc1000240000109de7efed9378a7dcffeed26e5e6be9df2efcf79ebd3f72df9effffffffffffe794feeed26f5fffffffffffffffffffffffff
  | 2, 8 => 0xffffffeddb7dc100024000010ffffffffffffd923025124912ffffffffffffffffffffffffffff9107ffc823f952007f2100e6be9df2efcf79ebd3f72df9efffffffffffffffffffffffffe6be9df2efcf4100024000010fdefefc882083f95feec80400
  | 2, 9 => 0x84a68de0cb4d61c8d3e60969c00000000000038ebd1b72df8efffffffffffffffffffffffff9de1006dd80027dc2106db008e4ae8df2cbcd410002400001004a00d80c80d41480340090189de7efeddb7dc1000240000109de7efeddb7dc5108eca522f5
  | 2, 10 => 0xf94fe27f13f0be95fcaff27e5f94d627f11f0be95ac8ff23e5000000000000186b01112d90a021010002402006a01100d80affffffffffffc100024000010ffffffffffffffffffffffffffdefefffdbfdffddffeffb7fd000000377df7c06a01137fbff
  | 2, 11 => 0xffffffffffffff95feeff27f5ffffffffffffc1000240000109de7efdaa68a27dcffeda4d02f94fe27f13f0a694fcaed26e5ffffffffffffff95feeed26f5ffffffffffffff95feeff27f511846b255975c4588f8a5b2fdffff9dffffcf4100024000010
  | 2, 12 => 0xffff9dffffcf7ffff3f7fff9efb5ff27f37f2beb7fcbff6fe7ffffffffffffc100024000010e6be9df2efcf79ebd3f72df9efffffffffffffffffffff27f59de56b6dd975e7dcaf8edb2fde6be9df2efcf79ebd3f72df9e000000000000006a01100d80a
  | 2, 13 => 0xffffffffffffffddffeffb7fd04a00d80c80d4148034009018ffffffc882083ffffffc80400e6be9df2efcf79ebd3f72df9efff9107ffc823fff2117ff90affffffc882083ffffffc804009de7efe8cb4d410002400001000000000000026dcfdaedb6ed
  | 2, 14 => 0xf94fe27f13f0be952007f2100f9490dff108d7e952247f211000000000000000000000000009de7efeddb7de7dcffeedb6fdfff9107ffc823fff2117ff90a739c7b377df7dc7b8f9b7fbff739c7b377c821c7b8f9b7f90afffffffffffffffffffffffff
  | 2, 15 => 0xfff9107ffc823fff2117ff90af94fe27f13f0b881d0a720784ffffffeddb7dfffffffed26f500000000000026dcfdaedb6edfffffffffffffffffffffffffffffffff93f8bffffffff27e5fff9107ffc823fff2117ff90a710c623711f09c118c8b723e5
  | 3, 0 => 0xffffffeddb7dff95feeed26f51941620d1030867e2d18df86bfff9107ffc823fff2117ff90affffffffffffff95feeff27f5ffffffffffffffffffffffffff94fe27f13f0be95fcaff27e500000000000000480100090089de7efeddb7de7dcffeedb6fd
  | 3, 1 => 0x9de7efeddb7de7dcffeedb6fdffffffffffffff95feeff27f5e6be9df2efcf4100024000010ffffffffffffdd7b03537f91affffffffffffe384726480410ffffffffffffffffffffffffff7befff7fffffdfbdfff7ffff739a94b77e8a1c7b51737fd0a
  | 3, 2 => 0x3759f5c00000037b3fd8c6384c882082384706480400e6be9df2efcf7981d2e400410fffffffffffffffffffffffffffffffffffffc7142240d2010ffffffc8a60a3ffffffc84c02fffffffffffffffffffff27f5fffff27ffff2bffffdbffffef
  | 3, 3 => 0x6a01100d80a739c7b377df7dc7b8f9b7fbff6218101224821823001124902e6be9df2efcf5923025124912ffffffcd9238bffffffcd2461fffffffffffffffffffffffffffffffffffffff95feeff27f5ffffffffffffffb7fefff6ff7
  | 3, 4 => 0x1941620d103086142c08d20619de7efeddb7de7fefffedfeff9de7efeddb7de7dcffeedb6fde6be9df2efcf79ebd3f72dd1afffffffffffffffffffffffffffffffffffffd901024120110ffffffffffffc100024000010000000000000067e2d18df86b
  | 3, 5 => 0x3eddfdaffb7edfffffffffffffffffffffffffffff9dffffcf7f952247f2110e6be9df2efcf41000240000100000000000003efffdbfadf8effffffffffffd923025124912fffffffffffffffffffffffff9de7efeddb7de7dcffeedb6fd
  | 3, 6 => 0x6218101224821801000120100fffb94fffe8a3fff7177ffd0a8c6384c882082384706480400000000377df7c00000037fbffffffffffffffffff2357ff91a0841000800000204200080000000000377df7c00000025b2fde6be9df2efcf79ebd3f72df9e
  | 3, 7 => 0xfffffffffffffffffffffffffffffffc882083ffffffc8040000000000000000000000000009de7efeddb7de7dcffeedb6fdfb5ff27f37f2beb7fcbff6fe7000000000000186b01112d90a0000000510308000000052061fffffffffffffffffffffffff
  | 3, 8 => 0xfb5ff27f37f2beb7fcbff6fe70002848002080000506000400e6be9df2efcf79ebd3f72df9e6218101224821823001124902ffffffffffffc1000240000101941620d103086142c08d20610000000000003efffdbffffef9de7efeddb7de7dcffeedb6fd
  | 3, 9 => 0xf7be9df7ffcf5d7b03537f91a9de7efc8820827dcffec80400fffffffffffffffffffffffff1941620d103086142c08d20610000000000000000000000000ffffffffffffdd118ecb723f5ffffffc8ee0f7ffffffc8dc1a0006eb000375c000dea8006f5
  | 3, 10 => 0x99c7eb6d5b75e6dcffaedb6fd0006ef80037dc000dee8006f5ffffffffffffc7142e48d2071fff9107ffcb2bfff2117ff96bffffffffffffc1220250048127b59721f34b29e372c19f6963e6be9df2efcf79ebd3f72df9effffffdaa68a3ffffffda4d02
  | 3, 11 => 0xfdefefffdbfdf981d2e720794fb5ff27f37f2beb7fcbff6fe7ffffffffffffc1000240000100000000000000000000000000fffffffffffffffffffc80410fff9107ffc823fff2117ff90a9de7efe8cb4d67dcffee8969cffffffffffffd923025124912
  | 3, 12 => 0xffffffc882083ffffffc80400000000377df7c00000037fbff06b01d80ec0f416a03500d81affffffffffffffddffeffb7fd9de7efeddb7de7dcffeedb6fdfffffffffffffffffffffffff9de7efeddb7de7dcffeedb6fdfffffffffffff9ebd3f72df9e
  | 3, 13 => 0xfff9107ffc823fff2117ff90a6218101224821823001124902ffffffc882083ffffffc804009de7efeddb7de7942246d2010ffffffffffffc1000243723f5fff914fffc8a3fff2157ff90a000000000000006a01137fbef6008001200801801000120100
  | 3, 14 => 0x9de7efeddb7de7dc2346db018000000377df7c00000037fbfff94fe27f13f0be95fcaff27e5fffffffffffffffffffffffffffffffffffffc10002437f91af94fe27f13f0beddfdaffb7edffffffffffffe7dcffeedb6fde6be9df2efcf79ebd3f72df9e
  | 3, 15 => 0xffffffffffffc7142e48800100000000000003efffdbffffef9de7e26ddb70a7dcfdaedb6edffffffffffffdd7b8fdb7fbff00006200003080000c0800061f7befff7ffffdd118ecb723f5fffffffaefcf7f95feefa0794e4ae8df2cbcd79c9d3e72979c
  | 4, 0 => 0xf94fe27f13f0beb7fcbff6fe7fff9107ffc823fff2117ff90a00000000000020c8d1a60968c6218100000001823001000000ffffffffffffc3042240800100006ef80037dc000dee8006f50006ef80034d4000dee800694ffffffffffffc5100e4852071
  | 4, 1 => 0x11006205103084100c08520619de7efeddb7de7dcffeedb6fd06b01d80c80d416a035009018fdefefffdbfddd118ecb723f5fffffffffffffffffffffffffffffffffffffd9230250000109de7efeddb7dc5588fca5b2fdffffffffffffdf372e59f6973
  | 4, 2 => 0xe6be9df2efcf79ebd3f72df9ee6be9df2efcf79ebd3f72df9ee6be9df2efcf5923025124912739c7b377df7dc7b8f9b7fbff9de7efeddb7de794feec804109947e26d1370a694fcaed26e5fffffffffffffffffffffffff7bdd7b3f7df7de7faf9bffbff
  | 4, 3 => 0xffffffffffffc100024052071fffffffffffffffffffffffffffffffffffffc100024124912fff9727ffcb2bfff2d1fff96bfdefefffdbfdff952247f2110f94fe27f13f0befffdbffffef0000000510308000000052061739c7b377df7dc7b8f9b7fbff
  | 4, 4 => 0x1941000d100006142000d20000210100024020022001004802fffffffffffffffffffffffff00000000000022ee71348dc0afffffffaefcf7f95feec80410ffffffffffffffffffffffffffffffffaefcf41000240000100000000000003efffdbedb6ed
  | 4, 5 => 0xfff9107ffc823fff2117ff90a9de7efeddb7de7dcffeedb6fdffffffc8837dfffffffc806f5ffffffffffffc100dee8006f5fffffffffe8a3fffffffffd0a000000006c07400000000d81a0006ef80037dc000dee8006f5fff9727ffcb2bfff2d1fff96b
  | 4, 6 => 0xe6be9df2efcf596b03532d91a000000000175c0000000002f504a00d80c80d4100024000010fffffffffffffffffffffffff0000000000003efffdbffffefe6be9df2efcf410002400001000000d80000d4000024000010fffffffaefcf4100024000010
  | 4, 7 => 0xe6be9df2efcf79ebd3f72df9efff9107aec823fff2117ad90afdefefff93f8bfddffeff27e5fffffffaefcf7fffffffadf9effffffffffffff95feeff27f5fb5ff27f13f0beb7fcbff27e59de7efeddb7dc1000240000100000000000000048010009008
  | 4, 8 => 0x19416208000006142c0880000000000000000006addb80deef00000000000000000000000000000000000003cfbddbf7ffefe6be9df2efcf7981024720110f94fe27f13f0be95fcaff27e51941620d103086142c08d20610000001224820000000124902
  | 4, 9 => 0xe6be9df2efcf79ebd3f72df9effff9dffffcf7ffff3f7fff9ef94fe27f13f0be95fcaff27e59de7efeddb7de1c8d3e60969cffffffc88238bffffffc80461ffffffffffffc1000e4800071fdefefeddb7dff95feec80410ffffffcd9238bffffffcd2461
  | 4, 10 => 0x2284fcac806e506b01d80ec0f41480340090186218101224821823001124902ffffffda82883ffffffda0500fbdffb7f7ff7feffffbffffffffffffed9378bffffffed26e5ffffffffffffe7dcffeedb6fdffffffdaa68a3ffffffda4d02
  | 4, 11 => 0x1941620d103086142c08d2061fffffffffffffffffffffffff00000012248200000001249028c6384c882082384706480400ffffffffffffd923025124912739c7b255975dc7b8f9a5b2fd7bd9103f7c821e7f2113ff90af7befff7fffffdfbdfff7ffff
  | 4, 12 => 0xffffffffffffc1000240000109de7efedda0827dcffeedb408000000377df7c00000037fbff000000006c07400000000d81a739c7b377df7dc7b8f9b7fbff06b01d80ec0f416a03500d81a06b01d80ec0f416a03500d81affffffc882083ffffffc80400
  | 4, 13 => 0xffffffffffffc100024000010f94fe27f37f2be95fcaff6fe79de7efeddb7de7dcffeedb6fd0000000000003efffdbffffef0420048080080100004000000ffffffffffffc7142e48d20716218101224821823001124902ffffffc882083ffffffda4d02
  | 4, 14 => 0x377dc7400000037fb9e9de7efeddb7de7dcffec804100000000000003efff1b7fff8effffffdaa68a3ffffffda4d02ffffffffffffff95feeff27f5ffffffffffffe7dcffeedb6fdf94fe27f13f0be95fcaff27e58c6384c882082384706480400
  | 4, 15 => 0xfbdd7b7f7df7feffaf9fffbfffffd727ffdf2bfffad9fffbefe6be9df2efcf79ebd3f72df9e9de7efeddb7de180d2e600694e6be9df2efcf590182c320394739c7b377df7dc7b8f9b7fbff000000000175c0000000002f511846b255975c4588f8a5b2fd
  | 5, 0 => 0xdca8006e500046b000175c0008e88002f5ffffffffffffe7dcffec80410fffffffffffffffffffffffff0006ef8002080000dee800400fdefefffdbfdffddffeffb7fdfdefefffdbfdffddffeffb7fde6be9df2efcf79eb03572d91a
  | 5, 1 => 0xffffffff92883ffffffff2500f39efb777ff7fcfbdfbf7fffff7befff7fffffdfbdfff7ffffe6be9de0cb4d79ebd3f60969cfdefefff93f8bfddffeff27e50000000000002284702480400f7befff2efcf7dfbdfff2df9efffffffffffffffffffffffff
  | 5, 2 => 0xfdefefffdbfdffddffeffb7fdfffffb7ffff7ffffffbffffffffffffffffffffffafdfffbff000000377df7c00000037fbfffffffffffffffffffffffffffffffffeddb7dfffffffedb6fdffff907fffc23ffff1b7fff8effffffffffffe1c8d3e60969c
  | 5, 3 => 0xfffffffffffffffffffffffffe6be9df2efcf61c8d3e60969c000000377c82000000037f90afffffffaefcf7fffffffadf9e00000000000006142c08d2061ffff9dffffcf7ffff3f7fff9efffd7b7ffdf7ffffaf9fffbff8c6384c882082384706480400
  | 5, 4 => 0xfffffffffffffdfbdfff7ffffe6be9df2efcf596b83d32db9effffffffffffffff235480010ffffffffdbfdfffffffffb7fd000000000000000000037fbeffffffffffffffffffffffffffe6be9df2efcf79ebd3f400410fffff27ffe823ffffdbfffd0a
  | 5, 5 => 0x182300112490206b01d808008016a035000000fffd7b7ffdf7ffffaf9fffbff029019006c07406a03100d81affffffffffffffffffffadf9e00068d80034d4000d2e000694fffffffffffffffffffffffffffff9dffffcf7ffff3f7fff9e
  | 5, 6 => 0xfbdffb7f7ff7feffffbfffffffffffffffffffffffffffffff0006e20003708000dca8006e5e6bc1972edc779eb83972db9effff9dfffe8a3ffff3f7ffd0af9cfeb7f5bf5feddffaffb7fdfffffffffffffffffffffffffffffffeddb7dfffffffedb6fd
  | 5, 7 => 0xfffffffffffffffffffffffff06b01d80ec0f416a03500d81af7be9df7ffcf7dfbd3f77ff9e0006ef80037dc000dee8006f5ffffffffffffffffffffffffffffffffffffff9eb03572d91afffffffffe8a3fffffffffd0affffffffffffe7dc2346db018
  | 5, 8 => 0x326dc7400000032db9efffffffaee8a3fffffffadd0a842284c082082180506400400fffffffffffabffffffffffef9de7efedda0827dcffeedb408fffffffa83c83fffffffa0784fffd7b7ffc823fffaf9fff90afffffffffffffffffffffffff
  | 5, 9 => 0xfffd7b7ffdf7ffffaf9fffbffffffffffffffc5588fca5b2fdfffd197ffdc77fffa397ffb9effffffffffffdd7b8fd800010fffffffaefcf7fffffffadf9effffffffffffffffffffffffffdefe27fdbf0bfddfdaffb7ede6be9df283c839ebd3f720784
  | 5, 10 => 0xffffffffffffffffffffffd1a0000003711f080000003723e5fffffffffffffffffffffffff06b01000ec02016a01100d80afffffffffffffffff3f7fff9efffff27f93f0bffffdbff27e5fbdffb7f13f0beffffbff27e5ffffffeddb7dfffffffedb6fd
  | 5, 11 => 0xffffffffffffd96b83d32db9efdefefeddb7dffddffeedb6fdfbdff27f7ff2befffdbffffefffffffedda083ffffffedb408fffffffffffffffffffffffff8843804802002284702480400f7befff7fffffdfbdfff7fffffffffffffffff9ebd3f400410
  | 5, 12 => 0xfffffffffffffffffffedb6fdffffffffffcf7ffffffffff9e8c61004880002384200480000f7bc7b77fdf7fdfb8f9f7fbffffffffe8cb4d7ffffffe8969cfffffffffffffffffffffffffffff9dfaefcf7ffff3f7adf9e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c06cc32c00003806c0640fff000031c003ffe000033800c60e1c0000c331e1c3f00019e0001c06c032000003806c0640fff0007ffc003ffe0007ff800c60e1c70e3cf31e1c3f70c79e319c3b031cd3cc1b8798339bffffe3fffffffffffc7fffffff
  | 0, 1 => 0x319dfb031cd3cc1bbf98339bf0000000000000000000000000ce63c4fce32c33e47867cc640fff0000000003ffe000000000c60e1c70e00031e1c3f70c0000001c00000000000380000000fff00070e0003ffe00070c000c60e1c00000031e1c3f000000
  | 0, 2 => 0xffffff8000003ffffff800000fff0007fff0c3ffe0007ffe00ce63c480000033e4786000000000fff8003ffc001fff8007ff39f1e38f1c30ce1e3c08f3861fffe1c0000003fffc3f000000c6000070e00031e000070c0000001c060c30c0000380000000
  | 0, 3 => 0x18003001800c000000000000ffffff831c003ffffff833800fe0ffc0300d33e01fc00301a0f79e3f73ffdffdfbc7ff3ffbf000c180000c3000183900019e01e1c380000001dc3be800000fffffffffc003fffffffff800fffe3f933cd3ffffc7f93f9bf
  | 0, 4 => 0x31fdfb8000000ddfbff800000ffffff8000003e01fc00000000000006cdb2cc0000006cb65d0001c0000000000038000000001e1c3801800c000000000000fe0ffc0000003e01fc0000000f80fe07f03f03e01fc07f07e031fdfb831cd3cc1bbf98339bf
  | 0, 5 => 0xffffffffffffc000000000000c7e0007cf80031fc0007cf00001f003ffffffc1fe03ffffffffe0ffc7fe3ff3e01fc07f07e001e1c3ecdb2cc1dc3beecb65d01e1c3801800c1dc3be80301dc60fdc7ce3ef00003806c064031fdfb831cd3cddfbff8339bf
  | 0, 6 => 0xfe00007fe0003fe00007fc000c60e1c70e3cf3001c007007800001c06cc32c01c03be6c865cffffff933cd3fffffff93f9bfffefff8000003fddffe800000ffffff831cd3fffffff8339bf01e003001800c1dc03e80301d319000031c000c1a000033800
  | 0, 7 => 0x319c3b7fffffcc1b879ffffff0001c06c032000003806c064001e1c3ecdb2cc0000000000000000007fffffc0000007fffff01e1c3801800c0003800000000000007ce32c00000007cc640f9efe3ff1bf0c000000000000f990007f1c003e1a0007f3800
  | 0, 8 => 0xc60fdc70e3cf0000380000000c60e1c70e3cf31e1c0070c780000c1860c3cf000183960079e01f003801c00c1fe03f80f81f01e1c380000001dc3be80000031f0006fdc000dde0006fb8000001c00000000000380000000319dfb0000000c1bbf9800000
  | 0, 9 => 0xc180000c301c183f00019e018003001800c01803880301d300c380300d30c018790301befffc3b7ffcd3ffff879fff9bfc60fdc7ce3ef31e1fbf7cc7de00000060c30c0000000600600fffffff0e3cf3fffffff0c79e000c1860c3cf01c183f60879e
  | 0, 10 => 0xffffff8300d03ffffff8301a0018c1b0018c3c01983980319ffe0ffc7fe3ff3fe1fff7fc7fec60e1c70e3cf31e1c3f70c79ec60e1c7ce3cf31e1c3f7cc79e319c38031cd30c1b8400339a0f9efe38318d0fe01fc00301a0300de00300d00c01bc00301a0
  | 0, 11 => 0xfe1e3c1324d33e23c411349a2fe0ffc7f03f33e01fc07f07e0fe0ffc0300d33fe1fff0301beff9fff0000003e1bff9800000000c180000c3000183900019efffe1c7fffcf3fffc3f7fff9ec6000070e30c31e003e70c61cfe0ffc0000003e01fc0000000
  | 0, 12 => 0x7fe3ff00000007f07e0fe0ffc73e3df3e01fc00301a0fe0ffc0000003fe1fff0000000181c3001800c0183b880301df80fe07fc3fc3e01fc07f07e0fe1e3c7fe7ff3e23c417fcfe231f000031c000dde00003380001e1c38000000000380000000
  | 0, 13 => 0xff9fff031cd3fe1bff98339bffe1e3c7ffffffe23c417fffffff90007ffc003e1a0007f380007f01f80fc0fc1fe03f80f81ffffffffffffffe01fc07f07e00001c000000001c03be00001cc60e0070e3c031e1c0070c780fe0ffc6cc32c3e01fc06c0640
  | 0, 14 => 0xffffff801c00fffffff80f81f319000031c000c1a000033800c600007ce00031e00007cc000fff1c38000003ffe3be800000ffffff801800fffffff80301dfe1e3c7fe7ff3fffc7ffffffff9efe38000003fddffe8000000001c000000001c03be000000
  | 0, 15 => 0x319c3b0000000c1b879800000319dfb6fdfffcc1bbf9ef3fffffffff9324d33ffffff9349a2319003031c00cc1a03883381d01f003fcff2cc1fe03ffcfe5f01e1c3ecdb2cc0003806c0640fff1c00000003ffe380000000c7efdf80000031fdfbf800000
  | 1, 0 => 0xfffffc0000003ffffc00000000001c06cc32c00003806c064001e1c3ec1b20c0003806c0640c60fdc00000031e1fbf000000f80fe00300d03e01fc00301a03190006fdc000c1a0006f3800c60fdc0000c30000380000000f80fe00300d03e01fc00301a0
  | 1, 1 => 0xffffff831cd3fe01fc00301a00000006cc32c00000006c0640f9efe3ff1bf0fe01fc07f07e0ffffff8000003ffffff800000ffffff8300d33ffffff8301a0c60e1c70e3cf3001c3970079ec6000070e30c31e000070c60001e1c3ecc32c01dc3beec0640
  | 1, 2 => 0xffffff8000c33ffffff80019ec00e187003c33001c3970079e300c380300d30c018400301a0fff1c07fff2c3ffe3807ffe400000006cc00000000006c0000ffffffecc32c3ffffffec0640300df80300d30c01bc00301a0fffe3fffffffffffc7fffffff
  | 1, 3 => 0xffffff831cd3c0000000000000611dc6c272300223816c4e4201800360db0cc1d803ee0b61dc00e007003c03001c00700780ffffffefdfffc000000000000fff0007ffc003ffe0007ff800fffe3fffffffffffc7fffffff01e1c3ecdb2cc000380000000
  | 1, 4 => 0xfff0006fdc003ffe0006fb800fffe3f93fcdfffffc7f93f9bfffffff8000000000380000000f9efe3ffdbfcfe01fc07f07e00000006cdb2cc0000006c0640f80ff87fc3ff3e01fc07f07e0ffffffecdb2cfe01fc06c0640c60e1c70e3cf0000000000000
  | 1, 5 => 0xfe1e3c1324d33fffc7f93f9bfc60e1c7003c331e1c3f70079effffffecdb2cfffffffecb65dfffffff0e3cf0000000000000ffffffff1ff3c00000000000001e1c3801800c1dc3be800000c00e0070c3cc3001c00700780ffffffff03f03ffffffff07e0
  | 1, 6 => 0xf9efe3ffdbfcffddffeffb7fdf801c07f03203e003807f064000000060c30c0000000000000ffffe07ffff03ffffc07fffe0f800007f00003e000007f00000000000000003fffffffffffffe1ffc7fe7ff3e23fc17fcfe20000000000003ffffff8339bf
  | 1, 7 => 0xfffffffffffffe01fc00301a0fff1c3ffff2cc0000000000003801e00f00300e003c00f006001e1c3801800c0183b880301dc00fc07c03e03001f807c07c0f80fe000fc0ffe01fc000f81f01e0006cd80001dc0006cb000fffe3f933cd3fe3fc419379a3
  | 1, 8 => 0x319c20031cd00c1b8400339a0f80fe07303d03e01fc07307a0ffffff8000003fddffe80000000000060c30c01c003e60861cf80ff87f03f33e01ff97f07fe07f01f80fc0fc00000000000001e1c3ecdb2cc1dc3806cb640ffffffffffffc0003806c0640
  | 1, 9 => 0xf80fe07fe3fc3e01fc07fc7e0f79e3f73ffdffc01c407307a0000fff8000d3c001fff8001bf01f1c3ecdf2cc1fe3bfecfe5ffe0fe07fe3f03fe1fc07fc7e000000000000001fe03f80f81fffffff9324d33ffffff93f9bfffffffecdb2cc000000000000
  | 1, 10 => 0xf9efe3ffdbfcc000000000000086dd88c00e30205bb90c01de31fdfbefdfffcc1bbf9ef3fff000ffffce3ffc001ffffcc7fff80fe06f03f03e01fc06f07e001e1c3ecdb2cc0183806c3640ffffffffffffc000380000000fffffffffcd3c000000000000
  | 1, 11 => 0x1e1c3ecdb2cc01c380ec3641fe0ffc7fe3ff3e21fc17f47e2fffffffffffffe000007f0000ffffff8000c33e01fc0000180366c2483e0dc0de584603c1a0fffffffffffffe01fc0000000fe1e3c7fffffffffc7fffffff07f01f801c03c1fe03f80381f
  | 1, 12 => 0xf99ffb7f1ff3fe1bff9ff3fffc7efdf80000031e1fbf0000000181c36cdb2cc0183b8ec365dfffffc7fffff3ffffc07fffe0fe00007fe0003e000007f0000fffffffffffffe23c417fcfe231fdfb8000000c1bbf9800000ffffff831cd3c000380000000
  | 1, 13 => 0xc60e1c0f1c30f1e1c3f0f3861c60e1c70e3cf00000006006000181c3001800c1d83be80301dfff0007ffc003e1a0007f380039f1e3831c10ce1e3c0833821319c3b031cd3cc1b8400339a0f80fe07fc3fc0000000000000319003031c00cc1a000033800
  | 1, 14 => 0xc7efdff0fbcff1fdfbff0f79f00000000000001c003e00001c01f003801c00c01e000803801319c3b0000c30c1b87980019e07f01ffcff2fc1fe03ffcfe5f31fdfb831cd3cc01bc00301a0018003001800c01803880301d31fdfbefdfffc000000000000
  | 1, 15 => 0xc60fdc0000000000380000000fff00073fc003ffe00073f8000000007fffffc0000007f07e0319c3b031cd3cc018400301a0fff1c3ffff2cfffe3807ffe4001e0006cd80000000006c0000fffffffffffff001c00700780ffffffff1ff3fe01fc07f07e0
  | 2, 0 => 0x319c3b7ce32c0c1b879fcc640fffe1c7fffcf3e01c007f0780c7efdffcfbeff1fdfbffcf7df31fdfb831cd3c000000000000c1fe03f01fc0f01fc00f03f81ff9fff7ffffffe1bff9ff3fff39f1e3efdf3cce1e3c08f3861319c3b031cd3cc018790301be
  | 2, 1 => 0xfe1ffc7fe7ff3e23fc17f4fe2f80fe00000003e01fc0000000ffffff831cd3fe1bff98339bf01e1c380000001dc3be80001c300de06f03f00c01bc06f07e0f80fe00000003e01fc000000001e1c3ec032001dc3beec0640f60ffc7fe3ff0c01bc06f07e0
  | 2, 2 => 0xfff0037ffc00fffe0007ff800f80fe07f03f00c018400301a0ffffff80000001dc3be800000fff0007ffc003fe00007fc000ffffff801800fffffff80000031f1c3efdf2cc00000000000039f1e3ffff3cce1e3c0fffe61f80fe07f03f03e01fc0000000
  | 2, 3 => 0xfe0fe07fe3fc3e01fc07f07e031f1c3efdf2ccc1a000033800f9efe3ff1bf0ffddffeff37fdffffff8000003ffffff80f81f01e0006cdb0c01dc03e6cb61cf79e3f73ffdfc000000000000ffffff831cd3fe01fc0000000f80fe07f00d03e01fc07f01a0
  | 2, 4 => 0xfe0ffc7fe3ff0000000000000ffffffffffffc0000007cc64001e1c3ecdb2cc01c3808c3041f80fe07f03f03e01fc00301a001e1c3ec1b20c1dc3beec365dffffff8000003e1bff980000001ee3c6cd8d301ddc416cb1a2c60e1c70e0c331e1c3f70c19e
  | 2, 5 => 0xfff0007fff2c3ffe0007ffe40f80fe07f03f000003806c064001e1c3ecd800c1dc3beecb01dc60fdc7ce3ef3001f807c07c0ffffff831cd3fffffff8301a0ffffff8000003fe1fff000000f80fe07fc3fc3fc1ffe7f87fc3190006f1c000c1a0006f3800
  | 2, 6 => 0xc7efdf9c38e3f03df819c71c3fe0e3c1320d33e01c401301a0c601e3f0e030f1e03c0f0c061fff0000003fffffe0000007fffff0000000003ffe000000000f80fe06c03203e01fc06c064001e1c3ecdb2cc018000003000ffffffffffffce1e3c08f3861
  | 2, 7 => 0x1e1c3ecdb2cc1dc3beec0640300df86fc3ff0c01bc06f07e0c60e1c70e3cf3001c00700780fff1c3fffc00c00000000000001e1c380000001dc3be800000c60e1c7ce3ef31e1c3f7cc7defe0ffc7fe3ff00003806c064031fdfbefdfffcddfbffefbfff
  | 2, 8 => 0xffffff801800c000000000000fffffffffffffe23c411349a2c7efdffcfbeff1e1fbf7cc7defff0007ffc003e000007f0000c60e1c70e3cf31e1c3f00019efffe3f031cd3ffffc7f8339bfc60e1c0000c30000000000000f9efe38000003e01fc0000000
  | 2, 9 => 0x38102063c71c0fc207e638e3c00000000000031e1c3f70c79efff1c3fffc00fffe3befff81d01e00000180001dc000003000c00e0070c3cc000000000000001e00380d80cc1dc03e80b01d39f1e3efdf3cc00000000000001e1c3ecdb2cc000000000000
  | 2, 10 => 0xf801c07f00003e003807f0000f80c207f00d03e018407f01a039f023831c10ffffc7f93f9bf06101c00240301fe03f80f81fc7efdffcfbefc000000000000fff1c3ffff2cfffe3befffe5df9efe38318d0ffddffe8331bd0000007fffffc1fe03fffffff
  | 2, 11 => 0xfe01c07fe32c3e003807f0640c7efdff0fbcfc00000000000001e1c39324d301dc3be9349a2f80fe07f03f00000380000000fe0ffc7ce3ef3e01fc06c0640fe0fdc7fe3ef3e003807f0640cf8207103800f23843890701dfffe1c7fffcf0000000000000
  | 2, 12 => 0xfffe1c031cc33fffc3f03399efe1ffc7f27f33e23fc17f4fe2fffffff3ffdfc000000000000c6000070e00031e003e70c01cffffffffe3ff3ffffffff07e001e0036cd800c1dc038ecb01dc60e1c60c3cf31e1c3f60879e0000007ce32c01fe03ffcfe5f
  | 2, 13 => 0xffeffffffbffffddffeffb7fd01e003801800c1dc03e80301dffffff8000003ffffc000000000000060c30c01c003e60861c31f0006fdc000c1a0006f3800fff1c38000003ffe38000000001e1c3e0c30c000000000000000000000000001dc3be80301d
  | 2, 14 => 0xf80fe07f03f03e000007f0000f8001fff000ffe0003fff001fce02047ce32c32204007cc64001e1c3e0db0cc1dc3bee0b61dfff0007f1c003ffe0007f3800018c1b0018c3c00183900019e319c3b031c000c1b879833800fff1c3831c00fffe3be83381d
  | 2, 15 => 0xc7e00070f80031fc00070f000f80fe07f03f03001c00700780ffffffecdb2cfffffffec064000000000000001dc3beecb65dc7efdf8018c3f1fdfbf80319ffe0ffc7f03f03fe1fff7f07e0fff0007ffc003ffe000033800300c200300d00c018400301a0
  | 3, 0 => 0xffffff801800fe01fc000000039f1e38f1c30cffe3ff8ff87fc7e0007cf80031e00007cc000fe1ffc7fe7ff3e01fc07f07e0fe0ffc7fe3ff3e01fc07f07e0c00fc07003c03001f8070078001e003801800c1dc03e80b01d01e1c06cdb2c01dc3806cb640
  | 3, 1 => 0x181c36cdb2cc1d83beecb65dfffffffffffffe1ffc0ff3fe1c6000070e30c0000000000000ffffffffffffcc1a000033800fffffffffffff2007807c0640fffffffffcd3ffffffffff9bf319c3b63dfdfcddb87fe3bfbf3193c4831f2c0c1a786033e40
  | 3, 2 => 0x7fdbfcc0000007fb7fdce03c47ce32c33e07867cc640c60e1c70e3cf3001c00000000ffffffffffffffe1fff7fc7feffffffffffffce1e0000f3800ffffff8024033ffffff804802fffffffffffffffffffff07e0fff1c07fff203ffe3807ffe40
  | 3, 3 => 0x1e003f00c01eff9e3f133cd3fe3bc799379bf301c380304d30c038410309a2c60e1c70e3cf3021c01104182ffffff831c10fffffff833821fffffffffffffffffc07fffe031fdfbefdfffcc01bc06f07e0fffffffffffffe23fc17f4fe2
  | 3, 4 => 0x1e1c38c1820c01c3808c304101e1c3ecdb2cc1fe3bfecfe5f01e1c3fcfb2cc1dc3befcf65dc60e1c70e3cf31e1c3f70c000fffffff3ffdfffffffff3ffbffffffffffffffe01c401301a0c60fdc7ce3ef00000000000000000000000000ffe3ff8ff87f
  | 3, 5 => 0x3fddffeffb7fdc7e1c3fcfb2cf1fc3befcf65dfe0e1c7fe3cf3e000007f0000fe1e3c73e7df00000000000000000000000003fffffff0c79efffffffffffff021c01104182ffffffff1ff3fffffffff3fff39f1e3efdf3ccfde3feefbe7d
  | 3, 6 => 0xfe1e3c1324d33e01c401301a0fff2047fff0c3ffe4067ffe00ce61c0fce32c33e43867cc6400000007cfbefc0000007cf7dffffffffffffffffe0007ff8000861c08c002002043800c00400000007fffffc0000006cb65dc60e1c70e30c31e1c3f70c61c
  | 3, 7 => 0xfffffffffffffe1bff9ff3fffffffff9020003ffffff904000ce0204102000322040010400001e1c3ecdb2cc1c03be6c865cfe0ffc7f23f33e21fc17f47e20000000000003fffc7f93f9bf0000007fff3cc0000007ffe61fffffffffffffffffff8339bf
  | 3, 8 => 0xfe1fe07f27f03e23fc07f4fe00003c480032c0000786000640fe1e3c73e7df3fe3c7f73cfbec60e1c1020c33021c01104182fffffffffffff220400104000fff3e79f3c30fe3e7c09f786100000000000031fdfbffcf7df01e1c06cdb2c01dc3be6cb65c
  | 3, 9 => 0xf79e1c73ffcf0c1a00003380039f1e38000000fde3fe80000031f1c3efdf2ccdde3beefbe5d39f1c38f1c20ce1e3808f38413810200304100e02040030820ffffffffffffcc018400301a0ffffff801c03fffffff80381f000ffb0003f3c001ff98007ff
  | 3, 10 => 0x181c36c1b20c0183b8ec365d000fdf8003efc001fbf8007dfffffffffffffc01c3808c3041fff0007ffc30fffe0007ff861ffffffffffffc022001004802ffffff9f3cf3fe3ffc19f79e3ce0e1c70e3cf33e1c3f70c79effffff9020c33ffffff904182
  | 3, 11 => 0xc1efc3fcdbecf001c00700780f81ff87f07f33e03fc17f0fe2ffffffffffffc01e000803801000e3c0000d30001c410001a2fffffffffffffffffff800000fff2047ffc003ffe4007ff80001e1c3e0c30c01dc3bee0861cfffffffffffffe22000134800
  | 3, 12 => 0xffffff801c00fffffff8038010000007fff2cc0000007ffe5d07e01f80f80fc1fc03f80f01fffffffffffffffddffeffb7fd01e1c3ecdb2cc1dc3be80301df9fffb831cd3ffdffff8339bf01e1c3ecdb2cc0183b8ec365dfffffffffffff1e1c3f70c79e
  | 3, 13 => 0xfffe3c7ffcd33fffc417ff9a2fe10001324003e22000134800ffffff8304103ffffff83082001e1c3ecdb2cc0000006c0000ffffffffffffc0000007f07e0fff004fffc0c3ffe0067ff80000000000000001fe03ffffffff80e201300d03e01c401301a0
  | 3, 14 => 0x1e1c3ecdb2cc1dc0006cb0000000007fe3ff00000007fc7fefe0fe47f23f03e21fc07f47e0ff9fff031cd3fffbfff8339bfffffffffffffc0000007ff800f80fe07f03f03fddffeffb7fdffffff831cd3c1dc3be80301dc00e1870c3cf31c1c3f70879e
  | 3, 15 => 0xffffffffffffce1e3c08000000000000000003ffe3befffe5d01e1c06cdb2001dc3806cb640ffffffffffffcc1b8798339bf0001e3800030c0003c0800061f60e3c73e3df0c018400301a0fffffff0e3cf3e01fc0700780c00e0070c3cc31c1c3e70879c
  | 4, 0 => 0xf80fe07f03f03e23fc17f4fe2fff0207ffc103ffe0407ff82000000000000001c003e60861cfe1e3c0000003e23c41000000ffffffffffffc2043800c0040000ffc0003ff0001fff0007fe000fff8003cf0001fff80079effffffffffffcc1a040833821
  | 4, 1 => 0x319023031c10cc1a04083382101e0036cdb0cc1dc03eecb61d07f01f80d80cc1fe03f80b01d31ede3efdbfccc018400301a0ffffff831cd3cddfbff8339bffffffffffffffe23c4100000001e1c3ecdb2cc01803880301dfffffffffffffe3ffc19f79e3
  | 4, 2 => 0xc60c1870e3cf31e183f70c79ec60e0070e3cc31e1c3e70c79cfe1e3c73e7df3e23c411349a231fc3b831cd3cc1f8798339bf01e1c3ecdb2cc0003800000003801e06f03300e003c06f0660ffffff933cd3fffffff9379bf39fdfb8f1cf3ce1fbf98f39ff
  | 4, 3 => 0xffffffffffffc0000000f3861f7ffff831cd3fdfffff8339bfffffffffffffc0000001349a2fff0237ffc10fffe040fff821f9e1c3ffdb2cfe000007f0000f80fe07f03f03fe1fff7fc7fe0000000f1c30c0000000f3861319c3b6fdfffcc1b879efbfff
  | 4, 4 => 0x39f0000f1c000e1e0000f380006101c002403002200100480201eddbecdbefc1ddbbfecb7df00000000000033fe7bffcfe5ffe0ffc70e3cf3e01fc0000000fffdfb831cd3ffffbff8339bfc7efdff0e3cf00000000000000000000000003ffffffecb65d
  | 4, 5 => 0xfff003fffc00fffe000fff80101e1c3ecc32c01dc3beec865cffffff8000d3fffffff8001bfffffffffffffc001fc00007e031f1c3831c000dde3be8338000000007cff2fc0000007cfe5f000dfb8003ffc001bff8007fffff1e3fffc30fffe3c0fff861
  | 4, 6 => 0xc60e1c70e3cf00000000000000000007ce3ffc0000007cc7ff01e00380d80cc000000000000ffffffefdffffffffffefbfff0000000000003fe1fff7fc7fe000c1860c3cf000000000000000001f80000fc00003f80001fffffff8000c30000000000000
  | 4, 7 => 0xc60e1c70e3cf01c183f60879ec7e00070e00031fc00070c00031ede38300d00dddbfe8301a001eddb8000c301ddbbf80019ec7efdffcfbeff001f807c07c0fe1ffc7f03f03e23fc17f07e00001c06cc32c000000000000000000000000001dc03e80b01d
  | 4, 8 => 0x39f1e38000000e1e3c080000000000000000001fffff80ffff0000006cc32c00000006c86400000000000003dfbc7ff3ffbfc60e1c70e3cf3000000700000f80ffc7f03f33e01fc17f07e231f1e38f1c30cc1e3c08f38610000007fe7ff00000007fcfe2
  | 4, 9 => 0xc60e1c70e3cf31e003e70c61cfff0007fff0c3ffe03e7ffe1cf9ffe3ff1ff0fe1ffc0ff3fe101e1c3ecdb2cc1c003e60861cffffff800030fffffff800061ffffffffffffc0003c0800061f9efe3ecdb2cfe01fc0000000ffffff8f1c30fffffff8f3861
  | 4, 10 => 0x33e5ffffcc7ff07f01f80fc0fc1dc03e80b01dfe1e3c0304d33e23c410309a2ffffff9300d03ffffff9301a0319dfb6f1ff3cc1bbf9ef3fffffffffec03203ffffffec0640ffffffffffffc1dc3beecb65dffffff9324003ffffff934800
  | 4, 11 => 0x39ffff8f1cf3ce1ffc18f39e3fffffffffffffe1bfc07f3fe00000001324d300000001349a2c663c4fce32c31e47867cc640ffffffffffffcc038410309a2319c3b001800cc1b87980301d39f0000f1c000e1e0000f3800f79e3f031cd3fdfbc7f8339bf
  | 4, 12 => 0xffffffffffffce0204003082001e1c380180001dc3be8030000000006fdfffc0000006fbfff00000000fc0fc00000000f81f399c3b031cd3ce1b8798339bf01f01b80dc0fc1de03f80b81f07f00380fc0cc1fe03e80f81dffffff8000d33ffffff8001a2
  | 4, 13 => 0xffffffffffffc001c410001a2f80fe07f27f33e01fc07f4fe201f1c3ecdf2cc1de3beecbe5d0000000000000ddfbffefbfff06600480e00c01e400600c000ffffffffffffce003c00f0060fe0e3c1320d33e21c411341a2ffffff8000003ffffff9349a2
  | 4, 14 => 0x7fffcf00000007fff9e01e1c3ecdb2cc1dc3be8000000000000000003fffc3f7fff9effffff8304d33ffffff8309a2fff1c3ffff2cfe003807f0640ffffffffffffc1dc3be80301df81fe07f07f03e03fc07f0fe00061c080000001c4386000000
  | 4, 15 => 0xf99c3b7f1cd3fe1b879ff39bffffc207ffcd03fff8407ff9a0c60e3c70e3df31e1c7f70c7be01e1c3ecdb2cc000000600600c60e1c70e3cf0001800000180319e3f031cd3cc1bc798339bf0000000003ffc0000000007ff0180036cdb2cc018038ecb65d
  | 5, 0 => 0x1fff8007ff000c3b0000d3c0018798001bfffffffffffffc1dc3be800000ffeffffffbfffffdffffff7ff000fff8000000001fff800000c1efc3fcdbecf1ddfbefcb7dd31ede3efdbfccdddbfeefb7fdc60e1c70e3cf31e000070c000
  | 5, 1 => 0xffffffff00003ffffffff0000f19e3b731fd3fc1bc79f33fbfc78e1f70fbcff1f9c3ff0f79fc60e1c60c30c31e1c3f60861cf9efe3ff03f03fddffeff07e000000000000033e47867cc640f79e3f70e3cf3dfbc7ff0c79effffe3fffffcffffffefffffd
  | 5, 2 => 0xf9e1c3ffdb2cffdc3beffb65dfffffb7ffff3ffffff9ffffffffffffffffffffff879fff9bf000000031cd3c0000000339bfffffffffffffcddfbffefbffffff1c3ecdb2cfffe3beecb65dfffe007fffc03fffc007fff80ffffffffffffc1c003e60861c
  | 5, 3 => 0xf9fffbffdfffffdffffffbfffc60e1c70e3cf01c003e60861c0000007ffc0000000007ff800fe0ffc70e3cf3fe1fff70c79e0000000000000e1e3c08f3861c7ee1c7cfbcf31fdc3f7cf79e31fc3b6fdcd3cddf879efb9bf0061c0ecc32c01c43866c8640
  | 5, 4 => 0xfffffffffffffdfbc7ff3ffbfc60e1c70e3cf000183900019efffffffffffffffe000000000ffffffffdbfcfffffffffb7fd00000000000000000007fffffffffffffe3ff3ffffffffc7fec60e1c70e3cf31e1c3f000000ffffe07ffc003ffffc07ff800
  | 5, 5 => 0x3e23c411349a207f01f80000001fe03f800000fffc3b031cd3ffff8798339bf01901b001c03c01a03980381fffffffffffffffffffff0c79e000e1c0003cf0001c3f00079ef7fffffffffffdffffffffffffe0e1c7fe3cf3fe1c3f7fc79e
  | 5, 6 => 0xf99ffb031cd3fe1bff98339bfffffdfffffeffffffbfffffdf000fe00003f00001fc00007e0c60c1870e0c331e183970c19efffe1c7ffc003fffc3f7ff800f98fe37f1bf0fe19ff8ff37fdffffffffff2cffffffffffe5dc7efdfecdb2cf1fdfbfecb65d
  | 5, 7 => 0xfffffffffffffffe3befffe5d06001c00e00f01e003f00c01ef79e1c73ffcf3dfbc3f73ff9e0001c380032cc0003be80065dfffffffffffff1fdfbffcf7dffffffffffffff1e000070c000fff1c3fffc003ffe3befff800ffffffffffffc1dc0006cb000
  | 5, 8 => 0x70e3cf000000070c79efffffff0e0003fffffff0c000c6020470e30c31e040670c600fffffffffff03ffffffffffe001e1c3ecd80001dc3beecb000fffffff003c03fffffff00780fffc3b7ffc003fff879fff800fffe3f7fffdfffffc7fffffbf
  | 5, 9 => 0xfff0037ffc00fffe038fff81dffffffffffffc01803880301dfffc187ffcc33fff8397ff99effffffffffffcc1b879800000c7efdff0e3cf31fdfbff0c79efffffc7fffff3ffffff7ffffef9efe07fdbf03fddfc07fb7e0c60e1c7003c031e1c3f700780
  | 5, 10 => 0xffffffffffffffffffffff8000000007f03f000000007f07e0fffdfbffffffffffbffffffff07f00000fc0001fe00000f800ffffffffffffffffc3f7fff9effffe07f03f03ffffc07f07e0f99ffb7f03f03e1bff9ff07e031fdfbecdb2ccddfbffecb65d
  | 5, 11 => 0xffffffffffffc00183900019ef9efe3ecdb2cffddffeecb65df99fe07f1ff03e1bfc07f3fe0ffffffecd8003ffffffecb000fffffffcfbefffffffffcf7dfc803c07c032032007807c0640f60e3c73e3df3de1c7f73c7befffffffffffff1e1c3f000000
  | 5, 12 => 0xfffffffffffffffffffecb65dffffffffffcf3ffffffffff9ece60007ce00033e40007cc000f79c3b73fcd3fdfb879f3f9bfffffffe0c30c3ffffffe0861cff9fff7ffffffffbffffffffffffe1c70e3cf3fffc3f70c79e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 743 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 743 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 743 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 743 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 118
  | 7 => 717
  | 8 => 489
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbaa15f5e9d0e9416749116ed7116300f29fb3cc519c8b6f10f8615c0043de82e
  | 6, 0 => 0x8cd45e178b376f4d8a2145cb875b9bc987193fc283aa9bdd8187c64a817ea616800be0917e4795ae7e31b1cb7cc5df307cb74b547bba585e7a192d7478ffb2847876937672f6e02471aaca1e70eb76cf6a9a61ba68a60c9466d7ccf2644967b55b67d97d5abe7b51594646eb55acbb285335068b4db39cd44aa0b8474679e48c45644486445c0c24442f1a90431b0e0940ecb4803e54d7493b3b3a7e34b203a13310d8b72f5ee0492c74f9a42c5aabf92ac30d02277c7391275f8d97269b0f2b24f53530249da48b1ffc2b2d1ec797951bd8e0cd145f84c013576d1e12cd85e10ea4666b0d3634810c14c03307bce5b305ea56b80461d6ad02ad19850264b711
  | 6, 1 => 0xfdd00325fd4958d4fd1d55e3fc6f1b66faee275ffa678170f69a75cff2c00dfaf1748bdbf1545488ef2eccfeeeeafad2ede9e137ea6c5c33e83bd144e75f169de5599943e2d1df8fe2383c5ee21ae2cdd821c496d501223bd2e88a5dd28d3794d0057d30cbead102c8a0f181c6ad6d30c2ec592cc151a5a3c0080741bd2ab911b8578ceab7611bdcb45ddc0ab3de6e0bad26dcf8ab85b20eaa162c93a9ce6d90a90e71e0a4d37f75a483d2e1a36407769e8430ac9e55ce389ce305c29a4a169c9a12912e99a82f5098201fc4925165f39142cf4b9113f80d
  | 7, 0 => 0x1cf51ab41caf01861c885ade1bedc4cd1aefe2661a9153da1a8af6b41a7c3e5219f69888199cc2f118b3dcfc17e67a6017cf8c8b1720c066165ad6cc159665bf15579fc71546b92b14a557e014a4f285146ac20b1451c209143262e0142e7a59137d159a12a98643127e368512462f1e12380e42120d0f3e118dea88105286ac0f18b4820c6a32600c3741000b9c330c0b1c73410afc95d40aa1d2650a6e173a09a77f170981066008edeab10891d3ec077ff9f80754c31706da1c160630f1ee060a6a3f058dcbef04c274a204bc783903ab2eb502d6b59702ca036002608f560234318501c0a2e701a834d5019b0ddb0145ee0800e3454100ddacaa0013caee
  | 7, 1 => 0x324dfdd230f8a76830c1874830be633530b42ec8305d900f2f817f762f3605002e69e6642dc727c82dab7bbd2d22a4ee2ccf18de2c5edd722bb7946e2bad2e682bac62152ba14e5f2b7ceedd2b3d77062ae907422aafe87f2a4594b82a1076d729e34875293a71f928e452cd28b3d5f427b71d742798e54f276891f8274327e326a92c182604191425018efc24a340dd248a7663244f18fe23c5bc462398168023283cb82311530a231151c222b08441228a465f224177ba21cb556f21b98bda21833ea1211c5a1e20ed1b2620e0c95520de8aeb20d44a152086e9f0201b7f3d200418631ef55c2e1ecc99401ebb6f221ea81b311e6efb511de7cc691d9e8e0a
  | 7, 2 => 0x48f6e8af48eba98648a9b29048a6f855485aadf0484c0b61483e998a47544eb14754165346ec3db94679e48c45ec0c4145c4088545553f8845243655449cab7f43e5b3e242c2f6f7428905764262d82b42502cdc420c42fc41e5ec0041dca50e40f555e2408f4223407d2a90406ff8b6402ec0493ffabab13ec17a323ea76fab3e02b9c43dcec4d33dab0aa53d204f483c7aba583c5a87423bf15eaf3bdd40a63bd957e83b006796399693b2397d097439781cf53976a0a9390c942a38cc6d3638ae67c7386169bc383f350d36e9b4de36276278357fa902356cfdb334ee499234ca074934a481ec349c32e3342c63853382461d3315346132f7a626325f8e1f
  | 7, 3 => 0x5d2a089a5cd85bc05ca815a85be0692f5bcfa0de5bc1c96e5b8cfa695b5bdba75b0219fb5acaf7bb5a8e3aa05a7504915a152a8859f28e5759b50b985843ae26581a0381577cac46572ff9b5571c0e965660ed8c55cfd6a554fc940f54b7c9be54907275548979ee5476faa353e2c52953d4c4fe53d4993e538940e052fb22a852c2d720528857185281be2b52571e1d52339a145205269551e8fd0351a279505105728150833f635046531d5004d0004fd735c54f26e9a14f0792e54efcab694e9db42a4e04f6154d5c30024d2550e94d0f6d064c81eae24c3883bc4c30b8a94c2bc0e04c040cee4bd606374bc55e5d4a9813994a77870c49dd75b7493c1125
  | 7, 4 => 0x736600f472b06053729db504722f1a60715367b170f82e5c70c409cc709007b37042c6b670045ed56f2fc79b6e21c6c16e13287e6e1219f96dc9ac696d80e6b96d61ebe76d53d52f6d3201b06cf2899a6cab3c426bc0c0fd6b7def1f6af397156a5d6d8d69374aad68ee89f3683bdcb16834ef7c6810395f6806ec1e6801e39967292f506633502565dd194a65cc2a0565c925de651dc5fb650f5a92650e6af464db244e64b509b764b2fce363ede77363e0daa363d7187c621c3cdc61f39bf961c56d4a613ae8b16062d4eb601628c45ff1b3485fe9cc695f8fb3395f57bf115f305d605f2df20a5e8f29885e542e935e1dd2775dd1ec855d81b6995d2e2553
  | 7, 5 => 0x8abfe65b89fac67789a815928955c375890870db88db1f0e87ef607b87da982a8750769e869ce88385ad787d8556118284fb7cbf84875f8e847892e4846045eb8415ca21840328a083b3d10983906c2b830f2915823ec0d781ab1ba08159c9f080e9106e80d322cb805cd3f87faa3df27fa338027f4627427eea365f7ebd748f7e0913087ddf8e827d7f39fa7d6d98b07cfd474b7c64cf447c19601d7bc69a0f7b92d5907b8712767b7562417b6994847b204e117add5adb7aad131c7aa3ab5d7a7d51517a49d83879a807f878fe9bf578acf00c788a676f78550c66782b5af07809dc7f77b1e1af76ad3d0275ae762f750a489f748a805b744b2fc673691db5
  | 7, 6 => 0xa5329aeaa4bd6869a46037bda39bba2ca363877ba3017503a25a43c8a20951b7a1bba7cca1af4b50a18251f9a17cfcbda11191f49fa0f0629f0023059ee8402f9ee3386b9e814a4f9dbfc3e49da1da419d693aad9d65f69e9ce06c6b9cb4cce79bbc13659adddd159a9a9c9d9a1ae87b99e8769b99c1889d99a96ef698fcac05982273e19805368397acbdb1979656a2975e2bd397332a149721c5ad95e03e7795cf48e895cdaa42943f0d8693b6f3a19334d6a192bfb6279250f5f5913362cd90e9361a90e6a43090abf0e19058e3418fd7ef328fba4dc08ee5c27c8eaf71d78e44e05a8e112fb38dda7e7c8d86bf6a8d44168d8c5bedf68b7973b78b313f37
  | 7, 7 => 0xb957f782b94a176eb9344ae2b8ae403cb87864a6b7df36a2b7df0f36b777c4cfb73af671b710088cb6b87180b69375f5b678c9cab6595b28b6038571b5ffd66bb5f12616b57eb9e2b5422f97b515d06eb4cd11d0b4b711f8b437547eb3ddf453b2998481b2754e97b235eed2b1af9acab1a7239cb1935d20b0f637fbb03607c1aee6cad0ae730745adfcfdb1ad8c9cebad737e07ad3ba4e2ac5bd2c7ac484c9dabb3a396ab45247eab3b19a6ab392a54aaaa1b96aa7886beaa45d443aa446650aa1d5a1ca9c19100a920f00ca914f507a8d2b317a8be96eda890d603a81cbdcfa80d0559a7a34756a7732e94a68b9523a6692e3fa610798ba5797caba53f5e32
  | 7, 8 => 0xd0089870d0057d30cff60aedcfe83e24cfb04a49cfa78bf2cf1ff9efcf1dfca2ceb9b6ddcdffb548cdd53e1bcda8431ccd886acdcd3d5fe9ccb8a43fcc443e01cbd11ae8cbae194acacb059fca351ed0c9d853e4c9cbe29ac94815a8c929dab5c807e7f0c7cf4429c768f881c71ad989c6ab8cbfc6745f39c647bb61c61e73d1c5786091c577fa23c55a2346c5321e52c3f7ecd5c383d462c313fc70c30aac5bc2ac82fec286c8d3c25b0dedc254dd41c1e4bbe9c19dc935c10650aabfa908e1bf96f89dbf75ef3abf2e94b3beb6a4dfbe31eb63bdc8b60dbd9f5e6abd9e1530bc76de93bc2d3522bbe8538dbbe2b39abbc864ccbb8f9513ba89de1ab9a197a3
  | 7, 9 => 0xe6377d56e5e7e021e5d3c32de575d4bfe49b4d37e48d0c5be479324de478c387e3bc4c74e3abdd9de399324ee362e40fe2989782e290784ce2465c03e2352859e129fe06e11b01c6e0f0d7fce0277a65e009c248dfdf8bdfdfc27458dfc005fcdf752a01dee8a5fddedfcd84dede61eadea8297cde2a1898de12c691de0c4de9dd6e5937dce32297dcd3cf97dca5f28adc13efbcdbf4f892dbef145fdb9571fcdb78bcafd9c529f5d9419e79d91e700dd8ecfbaed8c49050d79fc674d72e01d5d70629ebd6aa6eaed643a4f7d633f60ad5669d3bd50dcc4dd4faffb6d4a27a0dd40c3cd4d3ec0409d3d42060d2dd116ed148b6dcd130158dd0ecd712d0d10c6c
  | 7, 10 => 0xfada76a0faa06856fa87ee04fa765872fa227f4ff9fe96e8f982b92ff9538740f905cab7f85763bff8181159f7752393f72cb833f69a75cff6434feef5bee625f5aa601df55246cef50fedf3f4b52652f477ebd1f43e17a0f3de8239f37b5fc6f2facd6ff2f4103cf2eaf353f2801299f27a2297f24aac94f2418c60f209b1aff1eb37aef11dc1c5f0efa983f09c7637f0894f13f003e6a9efe078cdef9e618def3c85c6eef2645fee9af336ee936416ee8ec002ee706609ee5c41c7ee587d50edbd5e8cedaa811fecb0f16cebfda99aea5c1cf0ea37daa7ea2a57a9e975650de91376f1e8e2178fe8967900e82e1b78e80056d4e7c76215e69c1567e668c321
  | 7, 11 => 0xfeff169ffea8a097fe3e28e3fe0b8f24fd043d06fcef2995fcebcafdfc4ff928fc419340fbbdb718fbac7233fb52b4dffaf53487
  | 8, 0 => 0x1f6c42e51f54e0291f1de2f31d6cc1251cca14431bfa5e071b097c1b1aea0a4d1a8a871e19d9378519cec221194af0fa191da05117f80b7217beeb92179e925317876dcb166637bb165c07191602447c15dc6f6415d5932115c9f8f41569c54315579fc7153db50e143b447a13e03d4013d5d67113753dcd12859ef01203cd3d118dea881133706110fb98ac0ebf39420ebc67fb0dd52f760d9f356d0bfe0a830a944c7d0a7c280e0a79ceff0a254d1409b19a3509362f25090539cd087bdfb407c4f17b06f173f90674480d0630f1ee0542e9eb053879fc036b93e80335e21d02ca036002364b0c0207384501dbcf0801203cb500e490f200e34df1004957c7
  | 8, 1 => 0x3ea9d6383e8e344a3e70b6583e5133443d421e443c82caf53c1a0eb13bef7fd43b7a38d33ad1ad2e3ab903833958a0f338b5980338116a73378e462f375cae6736e56d9c3674907336703f893625abf5360b263135758c3a353ad8eb34f24128343d60ba340a2dc33380ffa73375fbca326090e231e4c1ee31cd2cc231caa44b316d48f431579351313adfc03011811f2efa42272eaf12402e8161812dc2dfc42dbc729b2ca599e42b6edaf12b61d08529dfd53629d9da5e299e18fb298a64c9295bd35828c93b4a28a1f580281f543526f7bebc2641a02c260db4f02603f20d24ebbc0223c8f7f122b25479227957f7224177ba2197367120e76f1520e0c955
  | 8, 2 => 0x632cf89862c0d36d619d587e615fcb7160e283726067bfc35ec335395eb5aa6d5e9808fb5e076a6f5d9313835d220a4f5d17cb925cd9d4965bc59d035ab1743c5a659f5158d9d417586cdc5d5843cc145709eed656cab36256bc14ea55eec6f454e8561753af9a6d53a138d5536d36bc53064a7252d9dbb352c2d7205259d3f651ece45051e8ca485169f3c25146eedb50a5f51e4fd5168d4f2f27f34d654bd94d24897f4a13c5714999d4f84927937348729a87475dbbe84732c7a14518904744bce07c449706aa4464ac9d4333e52643007ac4426ce24241bedf3841a5e61041579f7d41063c8740f5ba4240c7e707402ec0493ff68f7c3f3c68383f2081f1
  | 8, 3 => 0x7c5cd0ed7c5139427c19601d7bf5a68f7ba151157b9511f57b8712767b71e4607a915ed17a73dcc57a22dfb979413ee2791f4af378bbf1df789c2ad678684b4e781bbe8877b1e1af775fe21d7656ba3b758352767546e97a7506df3b74b9889f74b531aa74a6dd50748f851c7432ac4a73d6544571a4fca7712eded3712464307042c6b66ffb47d66ffad12e6fdeeb236efb5b9c6ee24f846ecbe70b6db13d6a6d7021b16ce1db266c7230226be59fe46ba28d866b393ebc6992b6f76990f250698745fb696c7d4d6905f1de68cac957687be4eb670c27f96673a3f36633c4bb661c891c65a9e554657e3cb1653f837664fe0ced646b6427644e532663e0daa3
  | 8, 4 => 0xa3bc95ada31aba40a310e41ca2856c09a02f27be9ee3386b9eb37de09e7fde839e2ebeaa9d74f3089cdd70839c702a6a9c2c93259a6fb15599563c299953801d9856c76d973ed5bb96d0746a95f6170295cf9faa95beaa369575775e92e93b1e92b76c1d92271bc392251e769222e7709176e3119107494b904481bd8fd5b8278ed83cbc8e6174548d7050208d2efb318cf5db518cbc55858ca08ee28c564a1f8bfe1f158a80765f8a31c07589b2ae93887fc31787d44ae6873abcfc86ca8c4985d2e5c485ab354485618e77855611828552cf17847d64f584515c628245fc6c822072d18216ab9881a96b4a81825f16805cdfa17f4e6f717df89e587c5f1956
  | 8, 5 => 0xc74fc98cc749d4ecc6961c3bc665ab70c5bf7a59c4fea445c43ae79cc2f82f95c2bc3d74c28895cfc2838668c25b793ec24a4dcbc1da9248c1a17268c1162fb5c0eaf36bc0b1d38bbf932072bf203be4beaa9bedbd29a123bc493651bbec2fc5bbe65413bb73ec4ebac7e909b94a71c2b91526ddb8d96746b8c5c946b873dd03b6c6f64cb5e71c9fb54ee1f2b5416367b424e399b3a83e66b3a73663b359fd8cb2f317fab2ecfe63b270e6dfb1c03c6db1b9b89cb1835a13b12b8a76aec60e88ad485a32ad2b887fabcd1555aba72f48ab8343f3aaaa1b96aa8f5ebaaa83b7faaa179779a9167427a854886da7451c10a6c36e48a68b9523a54897d8a4ef49cf
  | 8, 6 => 0xe98d012ee90c618ae8ec87bde857eb01e7919837e6c9add1e6b6c017e54a75efe548998ee42a6347e3e7eb29e3db6be9e39c45fae2a2b535e1f3f149e1b418c1e086faa7e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6dfdc66f4dfb223dddf995cf2df7e4a35df4c7c1bdef13f23dec9a6b6de2301cddd4e61d9dd1466bbdb78bcafdad6ae5fda67937eda3bba91d9ce1a0cd8a178c2d85ec19bd7cba5ecd64c5e49d5785759d54d50f2d4950c5cd3c19d67d292fa8ed220727dd170931fd12c9509d0b4fe88d0a58c92cf539ec1cf1ff9efcee4c0d7ce88a557cdfdc547cd75390ecd3d5fe9cb56f0a8cad798a1cacc134fc93813c2c83e8c00c8056c20
  | 8, 7 => 0xff4ee851ff42f187fef3f0d1fea82cddfd6b0a0dfc4c5223faea3f8cfa15893bf98822def9305a69f8213c27f7e6f7f4f6ba45b7f65a6128f60d202bf586e753f4ea3e47f4d53b27f412b20ef4062968f3b5d1abf1960915f1585dc2f110d2ecf0cb414af0ca0198f0974715f09436cef08bbb4af023cf4bee43f5cfee40ed3bed85d66ced4cb68ced2e727aec49cb77eba772bfeb937f53eacb8008ea52f08fe9b0e5b2
  | 9, 0 => 0xdec9a6b6904481bd6992b6f73f2081f131caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6e308a098037184504c000001188401d8504c43006e308a098000158310801b8c228260000058c4200
  | 6, 0 => 0xa2080800c43148000062298400000010010200308a09000000040040800000a820200311442000002c62100000005104040064988400003114420000000a20808000015040400c228240000068c42000000080081000c4510800000028820200000541010018801100000c4048800000b18840000001001020001462100000c4008800006201c40000000c410000000800810018c504800000d1884000000100102
  | 6, 1 => 0x188091000014c310800000d18840000068c42000018805100000c400880000c22824000000100102000002a080800c45048000062024400003100e20000308a0900000c4510800006202c40000504c42000018805100000c403880000000a8202000014410100188849000000031040000c2282400006114120000188091000018450480000a0988400003100a20000308a09000000051040400ac1884000031084200
  | 6, 2 => 0x1926210037184504c00006200c4000000000000000002a0808018c50480000000a8202000010010200188a09000000031040000002882020061141200000002a0808000015040400622884000031016200000002a0808018450480000000a8202006114120000308a09000000231080000622884000061141200001880b1000018450480000001882000000144101002b06210000000510404000018820000504c4200
  | 6, 3 => 0xd1884000000054101000346210000184504800006228840000324c42000000000000000003104000062282400006314120000308a09000000a31080000c62824000031002200000006208000000150404006210240000504c420000308a09000018c50480000000a82020000100102
  | 7, 0 => 0xa08800000000000400000000020061141200000000000180000000000000000000200000021000000000000000c42108000000188200000001210000000000010000000000c00000000020000000000000000000100000000004000001c200000000000200000000008000002840000000000000000000001000002a080800000000040000000000000000000400000000018000001840000000000040000000001
  | 7, 1 => 0x308000000008400000000000000000c410000000a2080000005044000000000000000000000100000000008000000000c0062014400000000000300000620800000000000c000000000800001411000000000000000005044000000000002000000000000000000008000000000c00000a8202000000000100000010800000000000c0000000000000000000000000000018000000001000000000000000000001
  | 7, 2 => 0x6208000000018400000000000000000000030000005080000000000100000188200000000000200000000018000000000c00000000080000000001000006208000000000000000000000200000c41000000000002000000000100000000004000000000000000620800000003840000000000020000000001000000000180000000004000000000000000000040000062080000c404880000000000000000100102
  | 7, 3 => 0x308a090000000000010000001c200000000000300000a0880000000000000000000008000000610000000a60800000002840000000000020000000001000000000100000000004000000000400000c41000000000001000000000040000000006000000e100000000000200000310400000002420000000c41000000007080000003104000000288200000000000100000000020001a31080000000000040000016100
  | 7, 4 => 0x1800000000040000000006003101620000000000010000000000800000000020000000001000008008100000000004000000000200000021000000000000000005104000000000004000000000300000000008000053040000000000000000000002000000000080000000008000000000400000541010000000000800000000100000000008000010010200000090800000003840000000000040000000003
  | 7, 5 => 0xb08000000008400000018820000000000000000000002000000000080000000008000000a1000000007080000c43148000000188200000000000400000000010000000000c00002002040000000002000006208000000000010000000000600000000020000000001000000000100000000002000014c1000000000000000005044000000000008000000000400000000000000000840000622884000000000003
  | 7, 6 => 0x8400000000c20000000c4100000000b080000000000100000000002000005410100000000010000000000c000000000400000000000000000002000000000080000000008000000a100000002a0808000000001000001882000000000000000000908000000000008000000000000000000030000062080000000184000000000008000000000200000a208000000310400000000000800000c4100
  | 7, 7 => 0x80000000004000000000200000541010000000002000000184000000000006000000e10000000620800000000000c00000a8202000000000000000a6080000000000040000000004000000000300000620800000001840000001882000000000004000000708000000310400000020020400000121000000000002000000000080000000002000000000100000a20800000031040000000000080000141100
  | 7, 8 => 0x31040000000000020000000002000000000080000000004000000c20000000000010000000000000000000040000000004000000000300000000000000000000c000000000600000000010000000000000000000000000000006000000000000000a08800000031040000000000080000012100000002a080800000000000000000002000000000200000000010000000000400000000020000000003
  | 7, 9 => 0x8000000000800000000040000000002000000000200000000000000000000400000000010000062080000000000040000000006000000000000000000008000000000c0000000006000000000000000a2080000000000040000282200000001610000000000018000005840000000000080000002100000000000200000000000000001c200000000e10000000000000000000001000000000000000100102
  | 7, 10 => 0xb0800000000000800002982000000000002000000000000000000000000000000000000000010000000000800000000000000288200000001210000000000018000000000c000000000800000c41000000000001800003104000000000002000000000000000800810000015040400001882000000100102000002a080800000000000000000004000000a10000000a20800000000000000000000020000016100
  | 7, 11 => 0x180000000004000000000400000000020000000002000000000040000014200000000000300000000008000015040400000000000000000000000000000100000530400000002420000000000020000000001800000000000000000002000000000200188a0900000000000040000000008000000e100000002a08080184504800000000000400001441000000062080000000000080000000000000000a100
  | 7, 12 => 0xa088000000000000000000000400000021000000000001800000000100000000002000000000100000000018000000000c000000000600000000000000000002000000000000000000002000000000400000000020000000000800000000040000000002000006208000000310400000028220000000000010000000000800000000040000000002000000000400000000020000000001000000000040000000001
  | 7, 13 => 0x80081000000284000000188200000000e10000000000018000000000c000000000600000000040000000001800003104000000014200000000000100000000010000000000c000000000200000000020000000000000000000000000000002000000000100000000010000000000c0000000006000014110000000a20800000000000400000000060000016100000000000100000000000000000000000000c4100
  | 7, 14 => 0x400002882000000000003001880110000000310400000002c20000000000010000062080000003104000000014200000014c1000000000000000000484000000000002000000000100000030800000031040000000000080000100102000000000180000000000000000000400000000000000000002000000000100000000004000000000000188031000000000000c00000000000061141200
  | 7, 15 => 0xa088000000008400000000000600000000010000062080000000000080000200204000000000100000000010000000000000000000020000000003000000000200000000010000000000800000000010000009080001845048000000000006000000000100000000018000000000c0000000000000000000200000000000000000000c00c228240000001411000000000002000005104000000024200000000a100
  | 7, 16 => 0x18000000000c0000000006000000000300000a0880000000484000000000006000000000100000000018000000840000000000000000000001000000000100000000000000000c200000000000000000000018000051040400000000080000000001000000000100000028400000000000600000000030000000001000000000100000000006006114120000000000018000000000000000000060000000000
  | 7, 17 => 0xa208080000310400000000000000000c41000000007080000000584000000000000000000e100000000000100000310400000000000200000c4100000000000000000000000000028820200000c410000000030800000000000c000028820000000000000000000000800005104000000000000000001610000000000008000000000400c6282400000000000000000620800000000000000000000060000000003
  | 7, 18 => 0x80000000004000000000000000000010000001080000000000040000024200000000000100000000000000002840000000000020000000000000000708000000000004000018820000000000000000000001000000000100000288200000000a1000000000000000000184000000000004000001610000000620800000000000c00c2282400000000000100000a20800000000000000000000080000000003
  | 7, 19 => 0x40000024200000000000400000000010000000000c00000000020000000001000000108000000000010000000000800000000010000000001000000000040000000002000001610000308a0900000003104000000000002000000000100000a088000000310400000000000400000000030000000001000004004080000000006000000000300000620800000000000000000000060063141200
  | 7, 20 => 0x2000003104000000000004000000000100000000018000000000800002002040000000002000000000080000310400000000c200000000000400000000020000051040400000042000000000001000000000000000000004000000000000000c4100000002a08080000000008000000000800000c41000000062080000005104040000000002000000000000000000000000000000800000000020000000004
  | 7, 21 => 0x10000005840000000000080000100102000000708000000000010000000000000000c410000000050800000000000c00001882000000144101000000308000000000000000000c200000000000000000000018000000000400000000040000000003000000000100000510400000018820000001441000000000000800000000000000000004000000000400000070800000050440000000000040000000003
  | 7, 22 => 0x100000800810000000000000000a820200000000020000000001000005104000000000002000014410000000620800000000000000000000000000000001
  | 8, 0 => 0x40000000002000000000000000000020000000000000002882000000016100000000000200000000010000000000000000c410000000000018000000000c0000000006000000000000000000000000000000800000000080000000000000000000080000000008000000000200000000000000000000000000000100000000006000000000400000000018000000000800000000040000144100
  | 8, 1 => 0x180000000010000000000600000000000000001080000000084000000000000000000000200000000000000000000000000000080000000001000000000200000000000000002420000000000000000000000000000000080000000008000014110000000000018000000000800000000000000000001000000000000000000000000000000600000000000000000002000000000000000000002000000a100
  | 8, 2 => 0x8000000000400000000040000000001000000000000000000004000000c2000000000000000000000100000504400000000000000000000000000000000000000000080000000008000000000200000620800000000001000000000040000000002000000000000000504400000000000000000000000000000001000000000040000000000000000000400000000000000000000c00000000060000000000
  | 8, 3 => 0x242000000000000000000000080000000004000000000200000000000000000002000000000080000000000000000000100000050800000051040000000000020000000002000000000000000000000000002c2000000000001000000000000000000008000000000400000000030000000000800000000000000000000000000000000000070800000000001000000000040000000000
  | 8, 4 => 0xa088000000000010000000000000000000040000001080000000000040000000004000000000100000000000000000000c0000000004000000000000000000018000000000c0000000000000000000200000000010000050440000000000000000000003000000000000000000010000000000800000000030000000002000000000080000000002000000000200000000000000000000400000000080000000000
  | 8, 5 => 0x30800000000000800000000060000000001000000000100000000004000028820000000000000000000000000003104000000000004000001610000000000008000000000c0000000002000000000100000000000000000000400000000040000000004000000108000000000010000000000000000000020000000000800000000100000000008000000000400000000010000000000400000000000000000003
  | 8, 6 => 0x620800000000000c0000000004000000000200000010800000000001000000000060000000000000000708000000000004000000000800000000040000000002000000000080000000000000000610000000050800000000000400000000060000000004000000000000000038400000000000400000161000000000000800000000040000000002000000000100000000010000031040000000000060000000000
  | 8, 7 => 0x620800000000840000000000000000000003000000000200000000008000000000000000000040000000000000000000040000000000000000000100000000000000000000c0000000000000000000400000000000000000000000000000020000000000000000000000000000000000000000200000000020000000001800000000080000000004000000000000000000000000000000000000000080000000004
  | 8, 8 => 0x3080000000000080000000006000000000000000090800000000000800000000060000000002000000000200000000010000000000000000c410000000000000000000000400000142000000000002000000000200000000000000001c2000000000000000000000100000000008000000000400000000010000000000800000000000000000002000000610000000000018000000000c00000000040000141100
  | 8, 9 => 0x200000000008000028220000000000000000000000800000000000000000008000000000000000000018000000000000000000000000012100000000000100000000004000000000000000000000000000000000000000000000000004000000000100000000010000000000400000000020000000002000000708000000000000000001c200000000000200000000018000000000c00000000000000000003
  | 8, 10 => 0x18000000000800000000080000000004000006208000000000004000000000600000000010000000001000000000040000000006000000000200000000000000000000c0000000000000000000200000a20800000000000800002882000000016100000000000080000000000000000000000000000000000000002000000000100000000000000000000300000010800000000000000000000020000000002
  | 8, 11 => 0x180000000010000000000400000000030000000001000000184000000000002000000000400000000000000000000c000000000400000000000000005080000000000000000024200000000000000000000008000000001000000000000000000000000000000100000038400000000000000000000010000005080000000000040000000002000000610000000000008000000000400000000040000000003
  | 8, 12 => 0x3104000000000006000000a10000000000000000000000800000000000000000000000000000000000000004000000000000000000000000000001800000000000000000006000000000400000000020000000000c0000000008000000000200000000000000000000c000000000200000000030000001080000000000000000000008000000000200000000000000000000000000000000000012100
  | 8, 13 => 0x800000000040000000000000014410000000050800000000000c000002c20000000000010000000000000000000080000000000000000e1000000000000800000000040000288200000000000100000000000000005840000000000040000000000000000308000000048400000000000000000000030000000000000000000000000000006000000000200000000000000000000c00000000000000000001
  | 8, 14 => 0x8000000000c00000000060000000001000000000080000310400000000000000000000040000000001000005304000000000004000000000200000a08800000000000c0000000004000000000000000000000000000000000000000080000000002000000000100000000000000000000800000000000000009080000000000000000000006000000000100000000008000000000000000000040000000004
  | 8, 15 => 0x80000000000000002c200000000000000000000000000000001000000000020000000003
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 210 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 210 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_960 : ∀ i, 960 ≤ i → i < 974 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 960 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 974 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960))))))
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
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 2048 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2056 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))) (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520))))) (range_split (range_split (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048))))))))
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
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 984 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 976 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 984 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592))) (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720)))) (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))) (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (25417413673471028595247630602498701311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96297__k11_aux

theorem PEqualNP.Outside.V_meta_96297__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25417413673471028595247630602498701311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25417413673471028595247630602498701311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96297__k11_aux.upper, PEqualNP.Outside.V_meta_96297__k11_aux.lower⟩
