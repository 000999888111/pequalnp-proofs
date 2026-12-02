import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129164__k11_aux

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
def goal_11 : Nat := 0xcc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77cc77
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xd7d77777d7d77777d7d77777d7d77777d7d77777d7d77777d7d77777d7d77777
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xff77cc77ff77cc77ff77cc77ff77cc77ff77cc77ff77cc77ff77cc77ff77cc77
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5f5f00ff5f5f00ff5f5f00ff5f5f00ff5f5f00ff5f5f00ff5f5f00ff5f5f00ff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xc7c7c7c777777777c7c7c7c777777777c7c7c7c777777777c7c7c7c777777777
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5f5f0f0f5f5fffff5f5f0f0f5f5fffff5f5f0f0f5f5fffff5f5f0f0f5f5fffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xdfd7cc77dfd7cc77dfd7cc77dfd7cc77dfd7cc77dfd7cc77dfd7cc77dfd7cc77
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xccc7ccc7cc77cc77ccc7ccc7cc77cc77ccc7ccc7cc77cc77ccc7ccc7cc77cc77
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xd7d7c7c7d7d77777d7d7c7c7d7d77777d7d7c7c7d7d77777d7d7c7c7d7d77777
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5f5f000f5f5f00ff5f5f000f5f5f00ff5f5f000f5f5f00ff5f5f000f5f5f00ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xdfd7ccc7dfd7cc77dfd7ccc7dfd7cc77dfd7ccc7dfd7cc77dfd7ccc7dfd7cc77
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (9, 1), (3, 2), (3, 11), (8, 10), (9, 11)]
def r1sG : List Nat := [8, 3, 9, 3, 3, 8, 9]
def r2sG : List Nat := [0, 1, 1, 2, 11, 10, 11]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x537ad30f
  | 3, 0 => 0xca3f1d53767389af65926f6c21e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0a505c0ca0a303f00c08
  | 0, 1 => 0x808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148343736143145314331323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x35fd09abd9729a
  | 0, 1 => 0x1a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fd94f8ac1f870
  | 0, 1 => 0x50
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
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

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (7, 23), (19, 17), (21, 17), (19, 18), (19, 23), (21, 20), (21, 23)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 7, 19, 21, 19, 19, 21, 21]
def r2sG : List Nat := [1, 2, 5, 5, 6, 23, 17, 17, 18, 23, 20, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x20854b82
  | 3, 0 => 0xc864f419a10ecfcd5c495f735332ada15053c3713e9597811ec32cd8
  | 4, 0 => 0xd3bc31ecc57cd5f7b98739f5a7c90e0587f6a35c5f451fac5053c371435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa0000aa00aa330033f00000cc00cc550055a00000880088
  | 0, 1 => 0xff00000000ff0f00fff000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x3693361346038703436346534323
  | 4, 0, 0 => 0x83674b8604b8364b8654b83248436404363836a4
  | 5, 0, 0 => 0xb8364
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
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
  | 0, 0 => 0xfc8fffc88c88377000c88377
  | 0, 1 => 0xfc8037377cbc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xae0aed4cde20b32512a20a20
  | 0, 1 => 0xfe001f1dfe3c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_11

namespace S_29
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (12, 4), (13, 5), (21, 5), (8, 24), (9, 25), (12, 28), (21, 17), (21, 20), (29, 25), (29, 28)]
def r1sG : List Nat := [8, 9, 12, 13, 21, 8, 9, 12, 21, 21, 29, 29]
def r2sG : List Nat := [0, 1, 4, 5, 5, 24, 25, 28, 17, 20, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 6
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff070e78c5635798a8c5084c7a0d8d773743f23920aaff32
  | 4, 0 => 0xdc9a0b92a8c5084c865805665dceed5d57a08a914ea4f45b14d6ef530b4ff38e
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00ce02000000000cccf3333300808080833330000cc00cc013131313
  | 0, 1 => 0xc0c0c0f0303030c0c000022222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x237321632133135342332103
  | 4, 0, 0 => 0x2a8740213321a84218341a854218b442a8421984
  | 5, 0, 0 => 0x21a84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x310f100efffff18f10cef0e7
  | 0, 1 => 0x63f9cf10f5a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31f00001ffe0018fe0ce0fe7
  | 0, 1 => 0x563a9ca8055a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (36, 4), (7, 5), (37, 5), (7, 6), (7, 39), (36, 32), (35, 33), (37, 33), (35, 34), (35, 39), (36, 38), (37, 39)]
def r1sG : List Nat := [3, 3, 36, 7, 37, 7, 7, 36, 35, 37, 35, 35, 36, 37]
def r2sG : List Nat := [1, 2, 4, 5, 5, 6, 39, 32, 33, 33, 34, 39, 38, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9cefd3c0
  | 3, 0 => 0xdf005136920bf83373c605116c41c9db0f2be9f40375e5d4
  | 4, 0 => 0xdf005136bac9b47ca71197399b5b931976e5fe7b3e9727f529f1a578
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa000000aa0f000000ffaa000000aa3300000033cc000000cc5500000055f000000000c800000088
  | 0, 1 => 0xffff00000000f0000000f08800000088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x135313837133356315431323
  | 4, 0, 0 => 0x135391354a9544a9324a9354935b4a9384
  | 5, 0, 0 => 0xa9354
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffcd6bbdef29435ad084ca50d6b
  | 0, 1 => 0x1aff94cbf0d6b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xed647bfad6439df1894a6e103840
  | 0, 1 => 0xfffc0e1f2840
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(36, 4), (21, 5), (37, 5), (21, 17), (21, 20), (36, 32), (37, 33), (36, 52), (53, 49), (53, 52)]
def r1sG : List Nat := [36, 21, 37, 21, 21, 36, 37, 36, 53, 53]
def r2sG : List Nat := [4, 5, 5, 17, 20, 32, 33, 52, 49, 52]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [58502638994436]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 3
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe34d58bf7556c2e90076c036
  | 4, 0 => 0xd6ebbf24d24b466ad1a155d8c05d790b9f0353f585e7560777ec0a5763aac002531db19e4b506e33
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c00000000330033c0000000c000030003000000000800080008000833000000330000c000c000c000022002200220022
  | 0, 1 => 0xc000c000c000e20000002200004400440044004730033003300000000cc000000cf3003300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x450324332103
  | 4, 0, 0 => 0x820d4827c48750427404827b4a270487094827348270427064
  | 5, 0, 0 => 0x82704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc1ac6be5d7b1afff5e
  | 0, 1 => 0x31a287ff397e5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa5c1fa428001b98a414e
  | 0, 1 => 0x5a108ac7f819fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (9, 1), (3, 2), (3, 11), (12, 4), (7, 5), (13, 5), (21, 5), (7, 6), (7, 15), (7, 23), (8, 10), (8, 24), (9, 11), (9, 25), (12, 14), (12, 28), (13, 15), (19, 17), (21, 17), (19, 18), (19, 23), (19, 27), (21, 20), (21, 23), (29, 25), (29, 28), (29, 31)]
def r1sG : List Nat := [8, 3, 9, 3, 3, 12, 7, 13, 21, 7, 7, 7, 8, 8, 9, 9, 12, 12, 13, 19, 21, 19, 19, 19, 21, 21, 29, 29, 29]
def r2sG : List Nat := [0, 1, 1, 2, 11, 4, 5, 5, 5, 6, 15, 23, 10, 24, 11, 25, 14, 28, 15, 17, 17, 18, 23, 27, 20, 23, 25, 28, 31]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 73
  | 6 => 100
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe393e0f2e1191c42e0e0ab11dfef7028dd64d0d7db1ff199d4268c8ad3f9f4f4cbc6b609c6e07811c305114ec1e36d3bc1a9de49bd044252bb751c4db637cec5b5c0b1dcb2cf89b0aaae09fca6fd97e9a106df139efbf07598b3bfd58eb853c98e60e0038d1fcca989cf83cd868ff4037ffc9fb27c5b3b6175611ce6749c077d664f053e65282cab640f8e8a60f5265c5d4d58b95af3740958dbdd645775059553f9558e4f2182424b48870443d2bb903c3888bb32fc675632fc07402c50f5112ae9b58329a45b9c24d030c924236c581f6fa2fa1d85073f1c3abc151ae126f519e0f13417371abf1566125813db9d6b13b7fc1e11e7374202440df0022a06d2
  | 5, 1 => 0xfa0a61aaf333b5c6f18a4c6df131c98aed934d27ed119750e87c6c5ee75593cbe63cf5aa
  | 6, 0 => 0xa2ce3168a25fa3a0a096d74e9fd341cf9ee86353989598a58d14c11b89d7050f887f5fa98508766b849006c082dce6948033d1dc7f95d5887e0513487d809bfb7cab4ef27a04c1c1788001d4778f0ba975ff193a712a8d656f92c96d6d5a53076d42cad3678271716782115b656abff262c36fa26011f9b35e2e0e3059563ae455e50f0855a50e7653b9c9234f6731104c68984547dfadaf44686d624188c1e534b1055a30b117c62d2c60c42c0bd98a2b6dc8682b00d0ed27b9bfe1251e67732515df972200a8ef1fe940211e69702e1b578f6c1ac2ffc514e17f6b133b7c64113bf8670fc43c170a03e2b50752e6ef042f0bce0325436800dfd255004cc024
  | 6, 1 => 0xffae031bfed8b612fe96cb13fd9f3052fb66822cf7af5776f72b4324f414f67ff1e8a254f18a4c6df071ae4cee3af611ec4ef7f4ec2e6aa7e75593cbe6a1530fe5c07ab4e4063d6fe05b7550dd7da8b0dc6c9a6ddb83a204d96ae784d8d3f1efd3fc1ea3d36f260fd084de56cd39c9f0c079b776bd447109ba91efa4b762f0afb132508baf59c7e4af19960ba9e72701
  | 7, 0 => 0xea902df2e5b85aa6e39fa026b98e8086b762f0afb41bdfa3aacb8ff0974979bd92b4184b599be9b22c356191258c480e24f7b8671f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00fff1f1f1f1aaaaaaaaffff0000ff00ff00f0a0f0a0cccccccc55555555
  | 0, 1 => 0xffff000ff0f0f0f0ababababf0f0000000003333f0f0f3f3cc88cc88e0e0e0e0
  | 0, 2 => 0xa0a0a0aa0a0a0a00000ffaa54545454f5f55555333333330000ffff0f0f0f0f
  | 0, 3 => 0xffaaffaaffaa0000f5f5f5f5aaaabbbbaa88aa880e0e0e0effffccccaaaa8888
  | 0, 4 => 0xaaa8aaa85555444433223322ccddccdd0f0a0f0af0f5f0f5f0f0f5f5ffff0055
  | 0, 5 => 0xfff0fff0ff55ff55575757575555777700550055aaaaaa88f0f0f0ffa8a8a8a8
  | 0, 6 => 0xfafafafa03030303ffffff00ffccffcc00005555ffffffaaeeeeeeee00330033
  | 0, 7 => 0xaaaaaa00fcfcfcfcffeeffeeffffeeeefffafffaffffffccffffaaaa11111111
  | 0, 8 => 0xf000f05050505aaa0aaa0dddddddd000000fffffcfffcfefefefeffff5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x6380852aa101930215420c0a483a8406380945080c98100a0c700244542031c240284020080751e0c7010aa1018e0235418c02145a8406280855080c1090aa104010a1d42030c042a8406080805
  | 5, 0, 1 => 0x3c0c70524a1019d0a4942052c483a8406242905080c0802ea1019d004942031c04e2840604d96508380120ea1018c004942030214d29906300985080c40100a10701301d42010a5c3a8406242965
  | 5, 0, 2 => 0x80c7240aa10e81001d420302151a8418040075080d1010aa101a10215420524403a843e0c4015080cb0024a8018e021540040624b2033a042915080c10524a0ce8100454701001c8a843e0c4965
  | 5, 0, 3 => 0x8b81812ca1018e02b5421f0658928406380ac5080c09656a10185245d42031c05528406a4085508380a80ea646010a1d42030048828406380a75080c7014ca10e810a1d418e12148a8406382a55
  | 5, 0, 4 => 0x1e063848551c1490722a1019d02154c83180402845e0c0a85080c6090aa7818e020142033a04028402580075
  | 6, 0, 0 => 0x10085201d42036e380806080c7010ad99a840638292608d018e020180040604b005001018e0201420362042966087c18e1215821f06042966080c7010a6182031c042b36641018e021582031cc40806080c7010ac1800406380a85
  | 6, 0, 1 => 0x8f418e0215821f06398816781018e021580040604010506380850045820362042906087c1810a41823b06380856080d88802159d0406380856721018e0a498c840638098608d01810a5982031c140126000c705244542031c042b86
  | 6, 0, 2 => 0x8bc18e0a4982031c042ab6080df0e02a1a0040638085608b818e0201824206380856080e08e0215a004063808060010f83025940040638098500101810a5d42031c042bf608f87010a1d8234060429060010705241d400406302925
  | 6, 0, 3 => 0x80c7010aa1818e620429166a1018e020182036e3829263e0c7010a4580040614b125080df0e020182033a042806001018e00495c841c04287608bc1be0215820e0214007608b818e0215800e02143915080c6010a01821f06382926
  | 6, 0, 4 => 0x80c7440201800406300805321018e0201820e62042876080c631021582031c042c36087c18c02158004061491056a6418e021582030214b006680c7010a4582031c04280600106010a1d5c840638080632107010a1d80031c040115
  | 6, 0, 5 => 0x6418c021542371c042876087c182021582031c0429b6080c085004180040674085500100852c1d42033a380856080c7010b19823406300856001019d020142031d100856080c7010b1582033a3808060010701001d4f9e06380856
  | 6, 0, 6 => 0x87c18e0201822f06380806080c7010b1d82031c0428b6
  | 7, 0, 0 => 0x321018e02159c8406380856080c7010a0180031c0429156a1018e021582037c380856001018e0a49400406042905080db8e021582340638085600101810a59400406380855001018e020142031cc40856087c18e0215822f06380856
  | 7, 0, 1 => 0x107010a1d400406300855
  | 8, 0, 0 => 0x406380855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc07ad7c5cff87ff99fbdff80100e03f852fc5c3f801d01cb40033021
  | 0, 1 => 0xffc008d7c5c3f83ff9ffbff100100003f852fc5fff941d01cb5f140fc0
  | 0, 2 => 0x74600f7c503f0000ffdfe0030020f899890fc5fc69400ffdfe0e8f01f
  | 0, 3 => 0xfffffffffe00403e2e7fc3fffffffe76676f03a3007bff01eb5ff80f5a
  | 0, 4 => 0xffe67ef00000003e2fe34a0e80e5a074780ffc5c3f83e2e7fc3ff80100
  | 0, 5 => 0xf8bfff2f01fc294007e04a007f0a500000007ff33f7be2e1ff5ffc0fda
  | 0, 6 => 0xfffe7ff0003c017fffe34bceffeff0019810ffffffffff99fbc3100100
  | 0, 7 => 0xffe60c27ffc3febfffffffffccfdefffffffffffffffff99fbc0033021
  | 0, 8 => 0x74000d0000c007e299f880eb3e7b000072d7ffffffffff9ffdffb3121
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bc05f7ed1cbf86db99badffaa800e43fa08691c37025cabc309233229
  | 0, 1 => 0xffd5407ed1c3f82db9dbafb42080000000f3ed1c3f9e58ab8212450fc0
  | 0, 2 => 0x24c600b4910370000aabac9231228db19d14b46a879c00aaffe4b8f01f
  | 0, 3 => 0xf6ffeeb7b6aa0036ce7fd36dccdf7b62660812e3407bffffc316dccc10
  | 0, 4 => 0xb6266e8248cc821835438d3e55e3924c780b6d9c3fa768e3fd3ffaaa29
  | 0, 5 => 0xfe3fff8769fd8e5a77645e92333ef0900114db73304368e1fdf2c44dd0
  | 0, 6 => 0xfefe7fb1062801fffff821ee7fe180008914fffff75adfbbfbc11801e7
  | 0, 7 => 0xb6e66086f9d7fe3dffffbdfffffdefeffffb7ffff863ffddbac9022021
  | 0, 8 => 0x1c00078080c026d899ba1be77e3900001f7ff9fffe3fffbffdffbba29
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 72 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 72 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 72 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 72 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 171
  | 6 => 271
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xab450cc39c3eea08980abe5e89cf83cd74f4dbd75d6a70c0554979b24f4072de1ed52b6312ea12e0
  | 5, 0 => 0x6782115b623f7186613c6512612db6235f3f0b705da21d455d6c1d5f5b0f668c599be9b2554f6acd550d7fce5268777d519b05275051f0284faf070a4f6731104f09c4514c8ec1674ac2208648fdad4348e11a7e488542c24637f82145ea4d3a443d534e41f7f19441f0a5384182401c40ddb7c63cf96d553c2492833ad271c938bcc0b833f0837b2e24940a2da2906d2d9b403b2d36d6a5290f041828fe3a5626b5479224f7b86721b027b81f16380d1e33f1491e14c3041ac2ffc514e17f6b144dd23714392a9912a81bdc0fd622070dc07dda0c3ac9150bf195700b8a6fd709b3068008beeedb062e407e05b30838040cdda2033350e50248726902224197
  | 5, 1 => 0xbaecf2ccba1b872db9d4f5e9b9cddc46b9534799b7bb6d6bb64971e1b5483306b41bdfa3b0b83a2aafc8a75bae8e567cae12477aa9e72701a8672939a6d0d336a69f33f1a4e8d0fba46ad70ea3dd8ed8a2082316a1a9b3a9a164670a9ff625819e7e69319d8ea40f99efd8c299dceece9785e30f970c960a966691b9955267ba9400a82a9359eb6d92b4184b8f9a5f5b8ea5022f887f5fa988153079875083c7863a44c285e5703e857755e28529aafb7fd3d7517cb9c8f67b7e05647afa3a72798c3d5f76f70c6476a966e376796b3b73eaa0627368a1d67231c7707089499a6f9e87496f04626a6d63f1cb6d42cad36d155f576c37d5ca684073cb6804c3ed
  | 5, 2 => 0xff7c64a7ff279f43feace8ddfc881907fc87b8f1fbd119eafa8c61d6f9d599caf9b4d14ff892a55af763577ef6f65b19f65d59e6ef42c677ee5be27aec90cac8ea902df2e63d2c77e5b85aa6e46cd8a6e40838dce369cc32e05b7550dff9ac67df99847fdb83a204db72e8f3db59c1c8db2051afda6f5d55d91c4c8fd4ad0737d3229a7cd32203adceb30da4cdf71ee9cc0a433dc9061393c6eee2bdc4f174fec42558b4c41e0c58be51f9a3
  | 6, 0 => 0x43e3189343932059431deb01428d03543fd137863f63e2d23f4a3df73e49a4933b1e5a1b3a924be935c51cf634b0cb8f3414ebf133d80d653332f2f832d3405c3216e1eb2e71161b2cde55712c7b25ff2c50a23e2c4f21532c3561912a7c12ed29bbdef9299942cf266f74b726113fb025bdec56258c480e24f7b867240b663921c99be521c6893b21a8620b205f4d0c202fbf561f16380d1e50a10f1e3bac671e29e5df1e2551cb1b2ce8521773a969162a946a15fb06b4151f25271463a74f13f52d3d13195c25105d54730eeeef0e0d59fc0a0c5ebf740ae759fb09e2bbbd0974d4bb090f6918090d6eb40728aace055409fa03732ac5019d2ee6001d64ce
  | 6, 1 => 0x80f7dc4880abcf998030a31f7f5dffb97f482aa17f2d989a7d2e058d7cfbddfb7b72526d7abe023c7a66340b78a547bc770f4e3f764585d575294717736c0bfb7308fdf9716db2896f89a1c16f367d346ec079dc6bf2120f6be43cfb6ad94e7569f3747768d8a09068adf97d66bb1336648bc13a646fbb5f63f4caac62f7203662446dd55f84236f5deb9c565c64abe65c34cd135b4f406c5afa2d705ab570fb599be9b258e6f25c58c2679458af978457647bd9573d806456c7e66c569c8b9056776d20564c93565606e48852b9fb64522a38b64f6aa5084e94281c4c67d2ee4c17dab44ad7f59e4975830c47bdfd5c472e25f7466d415d460022524523fb85
  | 6, 2 => 0xb41bdfa3b331484eb2b9067ab2b1ba1eb24e83eab1ed5575b0ad104ab0a47178b066581eb063d173ae12477aade2fa2fad21095eaacb8ff0aa41c2bfa99b710ca8c42078a84eabcda78f0814a583720da4249164a3af1920a252f922a18c6593a1454acba0d53b08a09b4a5b9ff48b659f0c54bb9eb86ca49e13164a9dcd98c69d7cd1db9d5a4f729d4bf3ff9d2afa179c79c567992a284c989ce8d7974979bd969537a595b6cae1959145af9546424993efc7929398e02492b4184b906efd649069c14a8fd54a878f9570a78f5b40ab8ce78f538c461a4b8bf7695e87cc21bc86ee819886981ddb863508a885a091e5853f8013840e858a839f2b3c838fce6c
  | 6, 3 => 0xf1063df3eea19148ee22fab7ed9e84d4ed2257f0ecfb3426eba9b53beba23326eb523aecea902df2e9ce3d21e9a3dbc4e9812080e6d1e1efe5b85aa6e5514195e4cc0878e39fa026e269044ae20eb7c4de17f42adc072e4edbb92328d8f0e129d8534a6bd8344ba8d8205cf3d6950074d5d7a2ced55cb1a2d4d0a370d4876499d4718ab8d33acc35d1cf2b62cfaf914dceef2316ce5a1156ce52c4facba2ea2ccb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9b67325c886b245c522e6d0c4ba6a74c3e14ac6c21218e8c13b0927bfe4b3a3bf7000e0bce62531baa62ab4b9fd5ffdb9e3b15eb9ac9224b98e8086b965c632b799c159b6ae09a1b53566ec
  | 6, 4 => 0xffbd0d8efb52ee28fa9d9133f9818a2df9777f19f93d6d4cf8172bd0f80f4001f685bf35f62828bdf609668af51082ecf414322bf2d7842af2b12500
  | 7, 0 => 0xe269044ad5d7a2ceceef2316c3e14ac6a78f08149dcd98c68fd54a877f5dffb962f72036569c8b90564c935634b0cb8f21a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1902064002880000628810000a101000042000010040800400818000e10300000006000000000001081000021010001c200000284000062080000061000000c206000284080000001000021030008020000018404000308100081101000000024020480102201000004010102100406851008018840900c1081202
  | 1 => 0x1c2040032440190011018000a103200044000001040c0060080314c820300010206002044080060081b2006203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1850001010c2040
  | 5, 0 => 0x64b1182875d550d2564965544ca49140f1ce34c2cb289207
  | 5, 1 => 0x34a8137cd24e35539c55555578a48c75b7111093c721b29a
  | 5, 2 => 0x7145a559b5e452370b59489638d6c52c75947111222a14d7
  | 5, 3 => 0x35c5901d11ce6145123542c92e27151271e664751151b504
  | 5, 4 => 0x62250a11758d51da4c1d554742564b7e824d34d6da715314
  | 5, 5 => 0x1d34e10734a1d61c7
  | 6, 0 => 0x58e34d5961d658729555b5d36d6a0d58d597a0d3475ca5c7
  | 6, 1 => 0x34d34f1d61d65d93576d635335c1d11c734c34758b1d634b
  | 6, 2 => 0x34d34d35c3503535105965cd1cd2565d61d55523d658d46a
  | 6, 3 => 0x58d1d65975d71c71c75d76eb7075e85d63578871cd311607
  | 6, 4 => 0x1d434d7d65d62c77c91db5871c735258d3471d75142d61cb
  | 6, 5 => 0x1c73573561cd1c734e3571d81cf34734b58758d35634d1d6
  | 6, 6 => 0x35634d5cd5cc58d1c92581d73163475875c71d06c7356ad3
  | 6, 7 => 0x5c71df3934abad73521d134745634749764741520a5d7657
  | 6, 8 => 0xd7d638d41d58d356587347
  | 7, 0 => 0xd5d758758758734d5cd596
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 73 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 100 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 100 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 32, 36), (0xffff00000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_11

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (36, 4), (7, 5), (21, 5), (37, 5), (7, 6), (7, 23), (7, 39), (19, 17), (21, 17), (19, 18), (19, 23), (21, 20), (21, 23), (36, 32), (35, 33), (37, 33), (35, 34), (35, 39), (36, 38), (36, 52), (37, 39), (51, 49), (53, 49), (51, 50), (51, 55), (53, 52), (53, 55)]
def r1sG : List Nat := [3, 3, 36, 7, 21, 37, 7, 7, 7, 19, 21, 19, 19, 21, 21, 36, 35, 37, 35, 35, 36, 36, 37, 51, 53, 51, 51, 53, 53]
def r2sG : List Nat := [1, 2, 4, 5, 5, 5, 6, 23, 39, 17, 17, 18, 23, 20, 23, 32, 33, 33, 34, 39, 38, 52, 39, 49, 49, 50, 55, 52, 55]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 44
  | 5 => 288
  | 6 => 209
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcfe412899e0cc99
  | 4, 0 => 0xf02518daf01fb3e1da8e14efd9a34255d46e478bcf97a91bcc4a76ffc7e3c21ec4b484ccbfb50effab58d7caa9af4c41a88b063ba59852d0a1b9bb9f9a3ff7f193cfe93592c7526c8ae3a7dd879cff7086c554587de0ce587d5a09a87b8eb68a78465cdb7637edb072151cb36f27783c6d4ff10764c64d8f5a770a805466425445f96b623115b10630c877b630bea78b218cdd6d1b967ce916f8f4d7155edfb71511a6670509dfaf00748310002dec0b
  | 5, 0 => 0x345eddf333fa7a0433dede7b336f186532587dfb2f18bbbe2d9731742d6475142c912aec2b29f6f3292d1e9c280e3ec227f40b1d26cc8870255c8b762400a81123bd7c7023406bc82306d6c222f0795f22b99d7222b2576921f298491fb5d19e1e3e24b91dd46db01ca40f991b149f371b0ce9d918fc710517b9423b16338da815bdd65d148a962213ac767a1109f32210f1d9f410deec5810d7a64f103fbfaf0efcb8350ee284900ddb20840dd5e3160d751e1b0c9b3c680c8ccfdc0bee6b3e0bd4379908f96f7a089ae142084da7f20721bfeb06aaba0f052c9e2c045ab7b00440840b02d6e9780246cc45021e513501a4d09401956e55015eb38400dc438b
  | 5, 1 => 0x6c9f3c956b9d34186b6c3f126a6aa2ab6a30989d69fca2f3693ad1dd67c4660167ba10b06798c319643694c8626d0b0861039b116068daa85fb3a89e5f6685ae5f3af7ac5eb56a2b5e41cb7f5b9460e75a8a3fc759a7fbdf5888469257e7a625570148f456f70031563f6954562535af56086d0955c928d3547019da540c4f1f52e05192528e8d7f52223c80512c1e6d504e008b4effafe34ebda82e4d8bd4944d3e9b444d2f17ee4c6f4f4b4b0381e64af737b148655a584549c97f453857c8451e3b7d432bddd1429568c042482f7041c21e984109865540d7ee9c406106653d3f326e3d24fec93badfd4b3a6a11633a0cf932385ae0e836e76c8e35ac0a13
  | 5, 2 => 0xaa6e0a29a9e08f78a9c24977a9af4c41a99c815aa90d2d49a6845635a57395e5a52d3158a4d2eba1a488c34ba1fe8944a16207d59f7cdcd99f7c22c79cce6fd19c84f9139c37bfc39ad1cdcc9a065f1099a679109893590f97e7985d979a5f0d96190a0395bb889d956c00ba953d25a294c3d8c0940885de91bdccfb8f9a05c28f0f97828ea467df8e9437b28e860bee8e6426ae8a9a8ff58a3b357b895e7c2988079831879d8a7b8754056786d798418434fe9f8362656382b6a4b180b5119d7fa895c57f92e5147ef221817eef005c7ce5968a7cc9b6c579ed0b5279ebcb457885932777f4e050779dfeb4743abcb47420890f6eafe3d76cfd0dc16cf22bba
  | 5, 3 => 0xe4e2c678e30ca29ee2be87ace2163e96e0ac5641ddab490fdd4f12eadc75d3b2dc5ba00ddc1db74fdbcb44b2da97113cda5d6195da49d7ecd9664537d956bc3ad8a1bf30d7b31c47d6128b22d497f7f0d2a5b9a9d1b99cd4d14c2529d139ec44cfef60a5cfe84ad8cc9bca8ccc7ec2d7cc38d61ecc274cf7cc1ea279cb5a0406c9dd57eac7aa4916c653b78ac6076e4dc5661d90c437da08c3b93d89c268bc15c1df1102c07a550dc05ba242c02275dbbfd304d0be93cae5bdbfbcf3bdb787e5bd24aec9bc1b317dbb0a99d0bad3905dbad36468ba5e2504b6eb2c00b56a2eecb0d41b38b0956fc7b0261a32af06e65caef701aaabf4c02cab49fdafab496161
  | 5, 4 => 0xff541501fe650e95fbfb31fcfbc0e648fbadf8acfba6b2a3fba42881fb2212fbfa8a9da7fa74912cfa13ba24f986a984f8aa2cd8f75bdc30f4e43a9bf369ed96f2f91e47f2800696f1f0cc3feec746bdedfa660beda5f5ccec725e63eb1f5d16ea623ca5e9e6352ee9341ae9e7f666f0e7f1136fe6290e31e59b5ebbe5812b16
  | 6, 0 => 0x4f3d47dc4dd5ab314cb41cf049a9e39049074e7a479e5ac5477f15a44587617844846250446534ef4458d44e441b9413416dcc4a40c6c3393f020b743d22f5d73c7becc639f23b4437e28eb7355327d830d5659d2f7892332c3804e72afc17e62aa13bac2a4c06a42a28e49a2a2078a22914454a284bd6bb2666bb4725cd91e92485f879236d2b7b21ce839f2182bb76216887d11e286fb2183709d6180b7bd417b2a16d1760dd5a1617511115704800153da8bc14a6b23413d1ffbe13c0a56113a671bc1085cab80fe011240cb0f0eb0bee6b3e0b0410e40a5e13fe0a1c195a09f08b58066ea6de049f74ca024a52df0211824901e5f44700d1709f00804d26
  | 6, 1 => 0x87e8588e87ac813386d07320856379f1854ca4e88544b8f78289d7c082112b2681d0acf6811e803b8118f01380acfaac8092c7077fefaa6e7ee32e967e36a1b87dc654b37c89c1b179ebcb4579d197a0783eeb3e7824b79976dce0a374e14ff774c71c5273a32292701bb13c6fbbb0286ee77dc66ed249926ebff4bb6e6ed1356ddf7d246dbb24c46d141bb36cf22bba6ce40a3a6beba3996b70d9b56b56a6106b454bb36b1135ee68111a2b66643a2465b74ec2659c91b3648bfa0663069edd61a0bfac602887c15ed935a35a3bd4ed59a155e65996289b5888469256baafed568436f9566a035454cfd6d554cac19753a251f452830b71521aea634f577b81
  | 6, 2 => 0xe2e69821e1dc411ee0ba0062dfe6ef12d8b524c4d891550bd70844bdd6e5d54ad6128b22d3806238d33328e8d18f9ef8d1756b53ca21c25cca141635c7bf84efc53e9485c5095a34c1bbf05bbfb4eddebe98f3a0be4f6e8cbc67f6b4b9c2216cb757434cb710b62faff00714ae5e83a0aa83fa32a8d71a2ba890ca05a6dc21d3a57c9232a542467ea52f58e2a52812d9a3ca28f5a2103d09a0dd3c669e3895129ceb4dcc9c0908a29b722c75990c615597275602970ccded9661eed3963660d19519b073940093189367956492b57b1f928fca0c927f06f4910e8eb5904b9e868f1cbef18f028b4c8e9ebe7f8e6426ae8b4123388ad5df288a3b60988a2394ca
  | 6, 3 => 0xff3c613efea998f5fc6186b5fab4a6aefa7716b0fa5cabccf8c743faf4129f92ee25ecbeede69525ece08e9decb5009beaa6bd03e8b9eea6e703f20ae5da9ff9e55b1352
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d167d0cec254055a6839ccfebc27b801ee236d2b7b2352f7d6199d117211927a610322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa008800aa0088ff000000ff0000550055005500550f000f000f00ffaa00bb00aa00bbf000f000f00000cc00cc00cc00cc55004400550044
  | 0, 1 => 0xf5000000f50000f000f000000000f0000000f0000033003300330033ff00aa00ff00aaff00ee00ff00eeaa00aa00aa00aaff00cc00ff00cc
  | 0, 2 => 0xff00f000ff0000f000c000f000c0ff00ff00ff0000f000f000f000f0cc00cc00880088f000f000a00000aa00aa00aa0088ff000f00ff000f
  | 0, 3 => 0xff00ff000000005a005a005a005af000c000f00000a800a800a80088fa00fa00000000c800c800c800c8a000a000a000a000003300000033
  | 0, 4 => 0xff00a000ff00a0c800c800c80088ff00aa00ff0000ff00a000ff000000005500000055a500a500a500a5aa00aa00aa0000a800a800a800a8
  | 0, 5 => 0x5f005f005f005fff000000ff000ffa00fa00fa00fafa00fa00fa00aaa000a000a00000cc00cc00cc0088f000a000f000a0f000a000f00000
  | 0, 6 => 0xff000000ff0055ff00ff0000000f00000000ff00ff0000ff000000ff00000000f000f00f000f000f000faa00aa00a800a8ff00ff000f000f
  | 0, 7 => 0xffff00ff00ff000ff000f000f000ffaf00af00af00af0a000a000a000aff00ff000a000a0000f0000000f0fa000000fa0000
  | 0, 8 => 0xf000f000f500f5fc00fc00000000ff00ff00050005ff000000ff00f0cd00cd00cd00cdff000000aa0000ff00ff00ff00aa00000000fa00fa
  | 0, 9 => 0xee00ee00ee00eef500f500f500f5f000f000a000a0f000f000f000a0fc000000fc0000ff00ff00030003e000e000e000e000000f000000ff
  | 0, 10 => 0xff00f000000000f000f000e000e0f000f000f000c0000000000000f0ff000a00ff000af500f500000000fa00fa00fa00000f000f000f0000
  | 0, 11 => 0xff000000f00000fc00fc00fc00fc3300330022002200000000fc00fcff00ff00aa00aaff000300ff00030000ff000000aa57005700570057
  | 0, 12 => 0xf000f005f005fff00ff00cc00cccc00cc00dd00dd0000f000000000aa00a800aa00a800000000ff00f00f000f000a000aff00ff00ff00f0
  | 0, 13 => 0x55007700550077ff00ff00f000f0ab00ab00ab00ab3200320032003254005400540054ff000500ff00050000ff000000f050005000500050
  | 0, 14 => 0xf000f000c000c00000fc000000fc05000500050005fc00fc00fc00ccf0000000a00000ff00ff00ff00ccfc00fc00fc00000000fa000000fa
  | 0, 15 => 0xcf00cf00cf00cf11001100110011ff00ff00ee00eeff00f000ff00f0aa00aa00a000a0ff00ff00fc00fcff00ff00a000a000000000550055
  | 1, 0 => 0x330033000000000f000f03000300030003fe00fe00fe00feec00ec00ec00ecdd00dd00dd00ddff005500ff0055ff00fc00ff00fc
  | 1, 1 => 0xaa00aa00880088ff00fa00ff00faaa00a000aa00a000000f0000000fff00ff00fa00faff00ff00550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2010330201003
  | 4, 0, 0 => 0x1716010941514010040602130940612010940b02090c40602050c40b02010540602011141002010940f0e010940e0d050c406090c0440b01090440a0201094080201074060105044
  | 4, 0, 1 => 0x2502010940e0d1a0940602012042402010940201092341f06012240b02012140e0d012041f06011e4021d010940602011c4060e1a194021601094061b1a1940f0e01054020109184
  | 4, 0, 2 => 0x80201054062c012b402290109406022a09408010904417290109402280109415140103427020109406021a094060226094060109044
  | 5, 0, 0 => 0x30140109345360614010951f0602090c51f0b0201095140d090c35510140e010951f140d1309506010932335140109343351f0d090c3251f06140131530140d01095170814010951f062d012f51f2e140109515062d01195
  | 5, 0, 1 => 0x62d1b0119514010939355060201090453a06140109506090c32355150b14090c514090c343551f0109323951f0613093251f1413093451f3814090c5150601053251f371401095081402010951f090c3234530060109325
  | 5, 0, 2 => 0x61b0109195060201093f51506090c3251f061401035150b0109325010932343553e0614010951f380109325140e0d010550602010921506140109045062d0e011951f063d010950d0109323551f06013c3b506140e050c5
  | 5, 0, 3 => 0x1f0647010950646010919545061401095140e0d090c5440614010951f0614430951f100109195170614010551f1001053251f42141309541060201095060e0105325140e0105345061401094051506141309538140109355
  | 5, 0, 4 => 0x2d0e0d0109515141601095170614090c5170b14010951f10090c32530101401095140e01093951f06141a195060e090c325140e090c345060e2901095060e490109515140109185061402010551f0f140105506140109485
  | 5, 0, 5 => 0xe0d4f01095064e0e010953e1001093251f064d1309538140e010950e01093234515064c01095061402090c50b1402010951f06141a0551f140d012051f4b14012051b381401095060201092b50e0d01093254a061401095
  | 5, 0, 6 => 0x62d0201095151401092350614010954515080201095061401203551f5301093251f1014010951001093235506521401055081401093f51f0601203251f14012034506511401095150b1401215170601093251f060109505
  | 5, 0, 7 => 0x15061401205150601090451f1401095951f140d1a0951f061401585151001093251f2d38011951f0109193951f061401115570614010551f1001093b5300601053251f06560109515065501095060e01093b506020109325
  | 5, 0, 8 => 0x300d0109325060e0119055062c02010951f0614095d5061401095c5570614090c55b0614012151f06010532506141a093551f5a14010953006090c3251f061a093251f141a093451f4b140105506024f010951f062d01195
  | 5, 0, 9 => 0x6140109625570601093253a06010932506140107355300614010951506141a0951f060107325300109323451f060109615600602010951506020105506140e01205100e01093251f5f1401055061401053f55e0e0d01095
  | 5, 0, 10 => 0x150602090c5150b0201095065e02010954b140109355000802010941f5f14090c50614090c3f50b1401093f51f4214010551f4b01093251f06146509514010939645060e09190c51f0614016350646140120515271401095
  | 5, 0, 11 => 0x1f5f01093251f060109675060109323f5000601090440e0d0109055064e0e010550e01091934515142901095061b140105506140e1a0951506142a09566060201095063d01093f53e060109325061b141a0950e0d0109195
  | 5, 0, 12 => 0x1f4201093251f064d01055150814010551f064c0109506140e01075061b14090c506020109195064614010551f6a14010951f1401096951f064e016851f10140105515063d01095170601091951f4214090c5000e0d01054
  | 5, 0, 13 => 0x1f0614016d51f0802010954b140e010951f0614096c5000602010541f1014090c5060201090551b140d010951f0b1401215000e0d090c45b0602010951f0614016b51f061401005301001093251f062d1a195060e01092f5
  | 5, 0, 14 => 0x1f062d190c51f0601090451f1001093253e10140109546140d01095067114010951f064d090c5464b1401095150a14010951f1401097051f0614016f51f065501095061b01093256e0602010951b14010934515081401075
  | 5, 0, 15 => 0x300614010551f4d010934541061401215150801093251f2d0d01195720602010950614010533506460109325461401093451f5314010951f140d050c5000602090c410140109355000b0201094060e16010951f4d0d01095
  | 5, 1, 0 => 0x1f38141a0950614090c335140d0105355062d0119355067402010951f0d0105325151014010951f4d73010951f2d01193450614050c3551f140105395150601095051f061413055570601091951f06050c3251f14050c345
  | 5, 1, 1 => 0x1f424d010951f14090c395150614050c506010532355150b140105514010534355150614011151f770d01095140d01093351f140109765300614090c515064d010951f3814010551f0105323451f0601197551f060201055
  | 6, 0, 0 => 0x1f2d1401093467a1f0614010961f06140201096001f06140107500300601093251f061401090761f0614013c0961f140d01093261f2d140d010961f061401056861f065e1401206791f0614010961f0614090c3261f062d14090c61f061401097861f06142901096
  | 6, 0, 1 => 0x1f061401093b6001f0601093257d1f0614010961f064f01093261f144f01093461f061401097560614010932356062d1401093561f140d4f010961f064e14010961f080614010561f7c0614010561f061401097b6721f0614010961f140109323461f062d0109326
  | 6, 0, 2 => 0x1f7c060109326301f0601093261506144f010961f061401097e60015060201095661f06140105600061401093f51f0a0614010961f7c0614090c615061401093267c5706140109615062d140109600060e01091951f065e14010561f0806140107606144f0109356
  | 6, 0, 3 => 0x1f5e1401093465b1f061401056661f140d010961f800614010961f101401093261f067f01093261f100614010961f5e140d0109606140e01093261f06140119056062d140e010961f5e4b140109608061401093567c06140109356062d1b14010961f08060109326
  | 6, 0, 4 => 0x1f140d0109196411f061401096151f0602010961f061401093f66e1f0614010561f061409190c6001f1014010951f0b061401056661f060109326661f1401093461f0614010921600000e0d01094065e140109356601506140109606140e4f010961f065e0109326
  | 6, 0, 5 => 0x1f064e14010560806140e010967c06140e01096001f062d0119515660614010961f0b0614090c61f060109193261f140109193461f062d01091965b1f140d01096001f0614050c51f061409050c615065e1401096001f064d0109500150814010955b1f0614090c6
  | 6, 0, 6 => 0x1f0b0601093260614010905356001f060105325001f1401053451f060109053261f140109053466e1f140d010965b1f0601093265b1f1401093461f06148201096001f140d01055061401091935600000602010946e1f0614090c61f810614010961f140d0109056
  | 6, 0, 7 => 0x1f06013c093261f0614010987600061401093351f06140109866001f140d090c51f061401098561f061401092f60b0614010935615061401091961f068414010961f061483010966e1f0601093266e1f140109346065e140e0109630061401093260006140105355
  | 6, 0, 8 => 0x1f061401091861f7c060109196000614090c355001f140109395151f0814010961f2d3814010965b1f4214010960015061401055001f06090c325001f14090c34515061401090560030061401095155b061401096065e461401096881f0614010966e1f5f1401096
  | 6, 0, 9 => 0x150614090c5000601093235500150b1401095001401093435515061402010961f060109323b6001f0109323451f06141601096001f06020109506140e010919600140d0109355891f061401096001f0d0109325156e0614010961f061401093261f062d1401096
  | 6, 0, 10 => 0x1f810614010561f100601093261f061401098a60006140e090c5601f061401096151f061401056301f0614010961f0614010923600150601093255b1f064d010961f061401096860b06140e010960006140e0105506140e010905672150614010961f065e0109196
  | 6, 0, 11 => 0x5b1f0614130960006140201095881f0614010561f062d1401196001f0614012051f06144d010961f061401092060017061401095001f100109325151f0614090c6151f0b140109600060e010932500140e01093451f061482010561f06147f0109600140e0d01095
  | 6, 0, 12 => 0x1f061401098d6001f0614010551f061401090561f06144f010561f061477010961f8c061401096411506140109615061401093f61f061401091961f061401053261f062d14010561f2706140109615061401092161f062d141a0961f061401098b6151f060109326
  | 6, 0, 13 => 0x1f06144901096
  | 7, 0, 0 => 0x1f080614010961f7c061401096001f0614010951f06144f010961f061401093261f062d1401096151f0614010960006140e0109500150614010950006140109355001f060109325001f140109345001f140d01095001f0614090c56e1f0614010961f0b061401096
  | 7, 0, 1 => 0x1f0614010551f061401090565b1f0614010961f06140109196661f0614010961f065e1401096
  | 8, 0, 0 => 0x1f061401095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc6bfedfe01f840061000868d1bcbfffffffe5cb90d0d1a37960000000
  | 0, 1 => 0xc80320865ca0093200c821972e434fe7bffdff3dffeff9efff7f8d7fdb
  | 0, 2 => 0xff97f1a64019763ffffc69972e5fc3468de5e5cb90d3f9efff7f8d7e13
  | 0, 3 => 0xfffc0121af6681f200c821fcf7ffbfffc0121a346f2f284cbf00728024
  | 0, 4 => 0xfe13ffc1a346f2ff9efc61fc27e300184002650997e3f9efc61fcf7ffb
  | 0, 5 => 0x35ecd03fe01f84fffffffffffffffca132181a346f2f284cbf19426430
  | 0, 6 => 0xfc03f087ffe009c000ffb607f81ef00032ec1a34680ff9efff7fff9a27
  | 0, 7 => 0xe5fffff8df2e5cbfffcf7ffb3468d01fffe689c0e503d9f807e10
  | 0, 8 => 0xcb972fe7ffe0093fff0049f807fd83468de5fe01f843ffffffe0007fdb
  | 0, 9 => 0xfe7bffde5cb97f32e5cbf9972e5fcfc03f087ffe0093284cbf000d01cb
  | 0, 10 => 0xff9401265cb97f32e5cbf800001c8fc6bf09e5ca0093ffffc6868d1a00
  | 0, 11 => 0xfc032087fffffff2e5c8680007fdbffffffffe01f8400ff03de0308004
  | 0, 12 => 0x3468d01fffe6fbcd1a37960728024fe7bffd8001ff60d1a3407ffffffc
  | 0, 13 => 0x3940127fff97f3f9efff7972e43401840027e01f8400ff03d80308004
  | 0, 14 => 0xcb940f601fe07bc0000001fffffffc8032087fffffffffffc6807f81ef
  | 0, 15 => 0x3468de580c20013fffffffff2fffcfe7b2fc7ffffffffffcbf80000000
  | 1, 0 => 0x32080000680c0000001ffffffffe7bffd9af66f3ff61fc29fffffff
  | 1, 1 => 0x3f9e37d7ffffffffe13ffc0034000fffffffffff8024
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xae42bc07e81fa01469508c3878e7fae5ebdef1e1c602cb8b384a342842
  | 0, 1 => 0xf103c4071e00403840e1009a3a63dff5bfdcfffdffeeb96af73ffc7fc2
  | 0, 2 => 0xffc3fc071e1c703fffff01c7871fcb2e28c071e14602b96af01fa7fe83
  | 0, 3 => 0xfffc08026cc99178f0e3014485180efd808051614702890a370003803d
  | 0, 4 => 0xff43fdc51614603fd6ff01fe87f8000a4023593366eab96af0144851b8
  | 0, 5 => 0x5dbd723fe81fa0fbf6effbdfb77b9a2428c0597166038d0e371c687180
  | 0, 6 => 0xfd03f637ffe040c000fdfe05f817f000387e0e1e380eb96a371fff8f03
  | 0, 7 => 0x3ffffffe0f8f0e3ff7cfdfbb0c18300fffe1c040b002f9da07680
  | 0, 8 => 0xe3c3cff79f00403fff1205fa07efcb2e6ce17e815a03fffff7200076fd
  | 0, 9 => 0xbefaffdf9f3e7fb8f0a371c7871b8f103c407ffe1c068b0a3f0007807f
  | 0, 10 => 0xffc008071e147e38f0e380000007cfd1bf40f9f20403bf6ef003878e00
  | 0, 11 => 0xfd0384079f1e7f93470c7200078fefffebdcfe8ffa040bf0272bb7ae47
  | 0, 12 => 0x1c3d723ffff670acb8f38c0580100ae42bdc0001fbf070f0c03ffffffc
  | 0, 13 => 0x51bd43fffffc7f2b97af729a3263d51a14237e93fa080bf02f88302044
  | 0, 14 => 0xe3c28e0017005f84091005e7c79c2e1028407fffff0bcf8f30005b017d
  | 0, 15 => 0xbefefe1a0828013fffbff7ff87ffcae5a8dc7fffe7fbfffa3700002846
  | 1, 0 => 0x131e8000380c3070c03fff7fffb2e2cfd79f3e71bf69fd8dffc7ffe
  | 1, 1 => 0x2b96a301ffb7ffdae42bdc001e000ffffeffbfffa946
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 142 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 142 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 142 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 142 then wireAt i else 0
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
  | 4 => 55
  | 5 => 251
  | 6 => 239
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffeb5f93f5e85c74f361f73becb52872eaba6be7e135dae8da97113cda49d7ecd6476128d3c10934cf039a98c5661d90be901588bdc76f13bb98cb97b89a28c0b608b2f9b1edb5349fa1063c9cbcc18899a6791094230d4f8969340b879f995e7d8f1df47cb964a47438405f6ee77dc66b3023e9685e2a48669362735c4e56115807222754cac1974e513bc34a44b01849226672463e21be435acfef42d62e7b405a4e513dd9eb4839204817377692dd367171422e29dc43271f5d2c20b52a031f4824d01db9a0951d6976c8161ee44f089f011405560c86052b68a1
  | 5, 0 => 0x3b692ddb39fd607639ccfebc390a903a38758c22379782a3372619503615a4df356a32e534c754373364072232d7b03e30d5659d30d2d2b92b66a2db2b65b24e2b116dd32aee4bc92a06951929e0171f2914454a27b801ee2733d7072697b06525daa259241c1f5523ac06d5236d2b7b2352f7d6233fd07922eca31d226465411f83c3fa1ec068cf1e2da31e1db9a0951d095d211cdd36261a87a5711a5b5eb7199d11721936bcb91635af2f152a310e1524fd421407e76813bf053012416e3b11927a6110a57853109eab7a0e0d4c800dbbaf710d6526bd08bf6c3e07d9be6b07308f750695a14c060a5887046601720405c90d033abe29025c13d30082a92a
  | 5, 1 => 0x83329b2f81f9508680ee33ef80b7ab8b806b1b72806a9a2e7e36a1b87b26855a7b0cbde979d197a079bcdff67860846175d176d173881f1b7370873170b27d53701bb13c6ee77dc66e808bf36e71fc026dd982e26d9dff646d6cc1456b3d15f66a86873268111a2b659c91b3648bec4a64610b73601635005fc4b3415f8130e85f4c52095f088e455b991b255aedabc05878d24c5629b3f455966ba55455e63554055a68518c533e506b58e14f81e8c74eae918e4e3b83e64df19e604da67fce4b0dc1494aa7bd6e4a9fffd149841e57492fbf4948447cd3463e21be45f01e7f4578ba8f451f143f4464b83a418c2a68418bb47f40cbe5463e6c27083d780304
  | 5, 2 => 0xc940a6fec92a959fc6e491ffc6a20b8bc55144efc346c10dc302ff1fc2e8cb7ac281578ac23f9c23c0cddd6ac0912a16bec7ebd0bbc0772cba550c09b932e516b757434cb59fecddb2d9f40fb2917f73b20a90c8b187784db1284e05af71241faf5dab68af4377c3af23eacfae457688ad872943ac1b5bdeaa83fa32aa0d13c0a9fff9b7a9a815d2a94abf2fa63ee613a5e2e6eba58d915fa542467ea48f9024a22b8d0ea12ce21ea0dd3c66a09b08bc9ff22f6e9bf75a599a4030739727560294cf060b943bcc1d9349bf3692b57b1f90ae63ed904b9e868f1cbef18b9791108a2101d689993957889d4822885206a287f63f1187e1cd1586d07320864426f9
  | 5, 3 => 0xfdb93c9ffda9df5bfd107a8ffc6186b5fa81412df96e662cf795a6d9f6b07824f2ffc0dbf23775beef5e7203ee7e2513ec578eb1ea2da5c6e91e897be79e3ee7e793b512e771acb6e6db17eae49b9d51e3b1bd10e2a1a84de28bf070e1dc411ee17ca09de1626cf8e1046545e085f5a2e068ccc4df866f60dcab91a3dc8c0506dbf5d773db9230abdb4e5dc3d9f00b22d94d3167d8b524c4d81ab98fd818a8f8d7d97e4ad7ac8694d7ab3c79d6e5d54ad541b5d4d3cdd285d3b39ee0d384820ad36f6b70d235f3f8d198775fd18f9ef8d08b0252d03b8d7ccfa1ef83cdee3c2bcad0e089ca40b0a6c9fdb87c
  | 6, 0 => 0x4973cb5a47cf14f84578ba8f453cea0944a985df44608fe243e8630843c190a93f9a6a393f1df3553ed527903e5066413d7cca673d08c2323c61b9213aa3c6ac39ccfebc3993e2b937b848e436a95e293352dbce32abd2bd31d366d82e91394b2ce3c5992b4844bd2b02e9f02932dee327b801ee26f831bc2659db2825dd97ca2352f7d6219efe121c43f5f21c0f70781bda94ab1b3fc826199d11721831440d15f3423f145f96131415403f12c3ee3b12bc9db91249c6e811927a61111a234f10aca41e10710c500ffabc5e0fa80a5c0ed4e76f0e50dca60e0d4c800ac26e5a0893e0840728131f05d03a1d0544f158046f0bf60322b61c020b9a46003c1023
  | 6, 1 => 0x8d251d198cef5f288c5f2bff8bf2a1508bb6e1da8a68fb87871c65e6869f6fdc863cd907861e2514853a8cff84f7d11f84d010b882ce919d82092a6e802b286e7fb17ead7df95a5e7dac210e7cd87af27cb261947be4219c7a847ae57a374195792c266a78d1490b75a9ceb2744373fa73f63aaa7325903172c2b7ec7036e84f6f149ea96edab9be6e2182756e01e2966de3f2776d263ee76c5436476adaf0ae68c866b267d0cec2663d22966553873963f25c0d63cc237f62457c0660769a715fd736de5f214d135f12804e5eeb8f225acf0d6c5718155056438df555bbd1f4551d18f75496adee54055a685382c91852dbc0075246f9234eae918e4e181c25
  | 6, 2 => 0xc1d0a0cdc1975700c16b656ac06c3a65bfb70f65bf98b147bef1a836bde63789bd1cf6b4bcf75aecbc5f6c20bc45387bba43f2f9ba2e0454ba154586b81aba69b7d210b6b73d0fa7b6b65401b437223bb30c18cdb28f5217b2148ce0b14e5d99b1452999afbb20acaeadde77ad872943ac3a71beabad67c5ab525bfcab07f9e6aa84bb06a96ded2ca912d827a82ef62ba6bd2373a6a2efcea691dac5a633deb9a5e2e6eba5797ee4a3f876e6a3e41fb8a3c9ec13a2beff40a22b8d0e9f72e8ab9ced096a9c7df8559adf2fac9a1405af970843d39553c75a942627f4941ee1eb91f62c13917273a591225c2090aa02728ffb421a8fd40b788f1300818dfb50e0
  | 6, 3 => 0xff936efeff793b59ff1c5b1cfc39995ffb295814f7570b67f6b07824f5c354f5f365db08f150752eeff69d78edb8bde4ec090fb3ebabc705eb919360e9a5e9c5e540dfade2ec55e1e28bf070e25e28a0e1f6ec58e1dbacfce114841cdf4f67d6de1e2226dd1e0fa6dbfaeb30db8af949db307044d8f9f269d887ca38d84aa7b3d7555260d495aacbd47c4ea5d3461684d32be2dfd2bf3f61d1cd36f1cf4fe8d5cadca862c975fc7bc8be71d0c7af0354c5933e73c4a0223fc1ead472
  | 7, 0 => 0xf150752eba2e045482092a6e6e21827555bbd1f444608fe23ed527902932dee32659db281249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c2000032040400620810000210000192204000000059264100414c8200629904028c01880518011008200420164080400123208059003100b200220100190200c53208018820101404c820068010402c80288059003100010c820160990402c80088019005100048c82006401c402c1320802086490131084202
  | 1 => 0x6080b208020000118202000384040020080000061020000c2020020040800020808000e102000142040021040800200810000210100014200000204040005080800021020000000000200404000308000000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x34934610c18b0490090462891881c60441840411440c2040
  | 4, 1 => 0x96523466093d758419551348144640f389
  | 5, 0 => 0x8de90f02388f8e171b7a38a180f81f70169e3de3dd71a6da
  | 5, 1 => 0xaaa8dc71f063727a633e88639cf3cf89f6e33e79a58c185e
  | 5, 2 => 0x3e36e494f3cf3df8ad6a13e13dc3ec06778f6aba5fa60922
  | 5, 3 => 0x3f06ddc4fa3081cbee75e6a370f3e03e0a2e7248a87e78e7
  | 5, 4 => 0xbdf6de82a94f8da9f17e81a7a0f8233dcc25c633e43de6ac
  | 5, 5 => 0x3da3cfcda9729cf8e53f205e9dc01d7a9bc9c2b3cf8e3a30
  | 5, 6 => 0xb236a789e80fad0a40b0f78f3c0c2b8f2d0f9666ef3e13ea
  | 5, 7 => 0x1fd5ca299e580d04144f6e792198014a3e33e5c9a
  | 6, 0 => 0x8da7608ec8e369a6e38e381a7208e08e06a38e368f81a6e3
  | 6, 1 => 0x8246a382068f8da69a8238e08e39da8e38238e08206a7821
  | 6, 2 => 0x8f08208206a372369c69a6a582371a6a281a8206a38df6a3
  | 6, 3 => 0x8da9e08df6a08276da69e6a09218e46a386369a8218ec6a0
  | 6, 4 => 0xbe382cc2b8e381a830ae38ddaa392a8e88df6a08df8e78f0
  | 6, 5 => 0xae0bcf8e08da6cf9726e38eaa633da69e76069a8e3a2a82c
  | 6, 6 => 0x6a36a3ae3aa381a9208da8286dd8dd9726a0a237a381c930
  | 6, 7 => 0x25ca36a06a07a082cbe3c2b
  | 7, 0 => 0x8236a06a06a08238e3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 44 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 288 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 209 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 209 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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

namespace S_61
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (12, 4), (36, 4), (13, 5), (21, 5), (37, 5), (8, 24), (9, 25), (12, 28), (21, 17), (21, 20), (29, 25), (29, 28), (36, 32), (40, 32), (37, 33), (41, 33), (36, 52), (40, 56), (41, 57), (44, 60), (53, 49), (53, 52), (61, 57), (61, 60)]
def r1sG : List Nat := [8, 9, 12, 36, 13, 21, 37, 8, 9, 12, 21, 21, 29, 29, 36, 40, 37, 41, 36, 40, 41, 44, 53, 53, 61, 61]
def r2sG : List Nat := [0, 1, 4, 4, 5, 5, 5, 24, 25, 28, 17, 20, 25, 28, 32, 32, 33, 33, 52, 56, 57, 60, 49, 52, 57, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 2
  | 4 => 15
  | 5 => 48
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe7249bc0dd16b84a
  | 4, 0 => 0xdcdfba17db393befd12b5879c7e15366923547c08972e6d085c8e4e9829157ca80e98bc6761c4c2348148ec4415e3756376b7a3215402805142f20a7
  | 5, 0 => 0xfff1d534fea8e6fdf71871dff68c5e80f66f8266f4e5e058eaf833c0ea6c2061db720a32d81e6830c9891f6ac4440b20c29d8cf8bdb61824b823cd01ad526f68a91586b6a8fc939ca4dc20049cd1aaf79c3dfc3399fbd4bb9126a0908a3d1f0a87dcd13a7fc35f137e1ce0eb79dd8518776139f469f5a8d361c1332d45a0ae9d41b065993fb6bc293518ecbc31953ae52f78dfcd2eeccc6e2ed2432c26fbef97265cea8325a9ce352574fcc61e0f59af1b53de3b117827ee0182928b006bdb7e
  | 6, 0 => 0xe3c1d732e335c3d3e054aec2dda09adcc50133acb0ed7073a323d1d6938a2981788d028576e6845d6c6cc4666921a5eb66c80b75390efd9136487f011e3ea038
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0000330033003300330088888888888888883030303030333338080808080808083333000033330000ccc0ccc0ccc0cc02020202020200000
  | 0, 1 => 0xc0c0c0c0c0c0c0c303030302020000088880000888800033333333000000008080c0c08080c0c1111111111111111c0c0c0c0c0c0c003333330033333300
  | 0, 2 => 0xc0c00000c0c000033333333333300004c4c4c4c4c4c4c4d111333311113333cccc8888cccc888b3303300333033008888888888880000000333300003333
  | 0, 3 => 0x8888880088888803322330033223300c8c8c8c8c8c8c8ca32323232323232388888080888880833333333030303030c0c0c0c0c0c0c0f333303033333030
  | 0, 4 => 0xcccd0101010101010104444000044440003333333330300000000000cc000000ce222333322223333cccccccc88880002020000020200000
  | 0, 5 => 0x3333333333333300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x810cc20403
  | 4, 0, 0 => 0x18715040861c340861c0408638540861d143062d040813c540861cd408638d430218b40861ca420224540811c542021c540861444
  | 5, 0, 0 => 0x30219d0d4c0863dc558218f454c18f350530808f294c202159530218f6d5a08615953180860d4c6065c5558218f35560861c5530218f554c0863d4531318f354c0923c55
  | 5, 0, 1 => 0x30218f955a0863c5590218f154c08f163530218d654c0863e2584218f354c18f0d0530218f815618f150558218f0d4218f1c5530808f7d4c2023cd530218a654c09e3c55
  | 5, 0, 2 => 0xa0808f154c09e3cd53063ca414c18565050863c59d4c0860d9558218f2956086159530218f99610863c55002187150c20f150530808f0d4c086719558808f154c18f8905
  | 6, 0, 0 => 0xc0863ca500c086159530219d3c5630218f14d63180863c5600c2023c5530218f14a630218f159600c18f150500c0863c350160863c5530218f150630218f5c563130863c5630218f143600c0863cd5
  | 7, 0, 0 => 0xc0863c55
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf95f1a33ab397f4cf5c81a8397f04f1c3c03c20fffffffc13c60
  | 0, 1 => 0xf95f9f3e57c68f00f083ffc048f95f9f02cc28df95f9f3fabfb7
  | 0, 2 => 0xf00f083fffc680fb0e3c3fc3dff4cf5cbfabfb7f4cf1803fc3df
  | 0, 3 => 0xf48f4cbfabfb7fddfdfbdbbdf3f04f1c3ffc1cb06a060fe57e7c
  | 0, 4 => 0xe5c24420c0000003fffc680150123ffffffffff1a3c03c20
  | 0, 5 => 0x3ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa90a80338338054c55c95bd5ff00001c3fc3f80ef0ee00000000
  | 0, 1 => 0xa90a9f2a400005405403ffc00000001f2acea8da90a803fc3f80
  | 0, 2 => 0xa90a803ffff80ffffe3eafeaffffcffcbbc3b8054c540003c07f
  | 0, 3 => 0x5405403783780fdcfdf95bd5f354055c3ffd58356f560ffc3ffc
  | 0, 4 => 0x1fea42a0cab0aa03ffea0000f01fd53d57ffff5400000000
  | 0, 5 => 0x3ffff80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 8
  | 5 => 36
  | 6 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd34510c5c9891f6aa5fb704895821f13953d90f97a8ebf82422e51943fce03c4
  | 5, 0 => 0xf8e7cff0f85bbc91f6b9c127f62dadc8ee39b18be9f311c7e0d29abddf2c1c95c3e55a68c047a1b7b43acc99af7648c1aeea3562acf1070a8db2fb438c0c7d1b8b84ec7a89de6e52868438707c27949e653667d84c076f6a4b7b5c0b449fb97144417414429af5ec382135f53426683c336498f631368a2d2ed7b6e7241a03481eb93dff1aa932a1193308ab075297f4
  | 6, 0 => 0xe8865fd0d3b21256cd7c0010cc9e836fc7ac3e4dc57e2f84c2be4c71c2a4578bb9bca21db479dde18cff9f0a7a5c6096782e51cd6888f6dc653667d8433ec29130ead9672f8f293226460bbe1acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x108080006101000000020000840000030800000a10100192202002004040060080000401000008020200038400006488000000000090804000031040082201003144020082192402c9100800800710034040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x398a418820
  | 5, 0 => 0x6394c4c1f5a4e0b531ac9ca2882de87358b32928
  | 5, 1 => 0xad251
  | 6, 0 => 0x139a11344d089ce689cd139cd08
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (9, 1), (3, 2), (3, 11), (12, 4), (36, 4), (7, 5), (13, 5), (21, 5), (37, 5), (7, 6), (7, 15), (7, 23), (7, 39), (8, 10), (8, 24), (9, 11), (9, 25), (12, 14), (12, 28), (13, 15), (19, 17), (21, 17), (19, 18), (19, 23), (19, 27), (21, 20), (21, 23), (29, 25), (29, 28), (29, 31), (36, 32), (40, 32), (35, 33), (37, 33), (41, 33), (35, 34), (35, 39), (35, 43), (36, 38), (36, 52), (37, 39), (40, 42), (40, 56), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (51, 49), (53, 49), (51, 50), (51, 55), (51, 59), (53, 52), (53, 55), (61, 57), (61, 60), (61, 63)]
def r1sG : List Nat := [8, 3, 9, 3, 3, 12, 36, 7, 13, 21, 37, 7, 7, 7, 7, 8, 8, 9, 9, 12, 12, 13, 19, 21, 19, 19, 19, 21, 21, 29, 29, 29, 36, 40, 35, 37, 41, 35, 35, 35, 36, 36, 37, 40, 40, 41, 41, 44, 44, 45, 51, 53, 51, 51, 51, 53, 53, 61, 61, 61]
def r2sG : List Nat := [0, 1, 1, 2, 11, 4, 4, 5, 5, 5, 5, 6, 15, 23, 39, 10, 24, 11, 25, 14, 28, 15, 17, 17, 18, 23, 27, 20, 23, 25, 28, 31, 32, 32, 33, 33, 33, 34, 39, 43, 38, 52, 39, 42, 56, 43, 57, 46, 60, 47, 49, 49, 50, 55, 59, 52, 55, 57, 60, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 82
  | 6 => 246
  | 7 => 393
  | 8 => 147
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb17afec272b5fa85715b31b470d660be32d050f317ffbff5
  | 5, 0 => 0xc8ac694ac7b5d3d3c1b838eeba844db3b7bad9f3b6345609b3f7471ab34a17c7ade48b7aa798be06a5975510a57297e3a02e3afda02103d098f5dae9985853bf93904e9c8e484e8c8bacc855889896b97f554c3b75f0e61f6ed0b9216e8c98eb6d5f1af46a514108696b2cd46933f796675e0acd66ad631863ce6b495f63490c5c6d41cf56286ca850c9a4b44d78e8dc4d6b64b94ad99f1f4ab2959148135c8f4805d86c473da8f446337f4b434e485d431a36383cb0db873b07ed6739a67d4d35b0b6552f843d2b2b8c3ccb2a3173fa218206d1211c0eb31b12540a1acab47017c8040b1491728c0f88a8a80f6ce35c0a231c5b0a07570f09f602e000aa0c3e
  | 5, 1 => 0xfeaacbbcfdec90f8fb447ff1ef8c63e2ee078ef4eab1c19be8a202a7e278b13ddbe9a21bd9c1f440d5cc3dc1d4738dead0d6023bcfe84e1ccf0e019dce11f597cd1b6020ca87a2a4
  | 6, 0 => 0x383a77d137d8fab53545a79d3526fb9134f6604934c9f2e632530d613213d698319bc5fa2f6466992ec728652ea3dcef2e5295f42d8616582bcc54262b6a58a12988b53628bdba0d276b2a072762db312726765b2609e42d24b8a0c5249b79c922f376db1e82f54a1dfd3b551d0f87361ca4ad8f1c43abb01c19d1641bdc19961a1a870519534f621945df8218b4e54817c86c7c17aedbbe16de1f63144df6bc13e0533513c1a729126cdb1812507a5911e143fd1161e45f115cb7dc10ec0f490cb2ee7e0a532bb4099fe6fa076aee61073c0d490727f2a9071bcfcd0663acae04d5169904a48fc50388d7d7031445660282528b01d8a0b400b936850035a91f
  | 6, 1 => 0x7fd0f8677ef885067eed42a27cab76457c9df7527b6531377a8e7b3478b375e5786e4b917725da8175ffa4ea75a32dd0730b190e71eabe56719bc8537171cfd9705151f56fcb38166ea93feb6ccac7726ba858376b41aaaf6aebc5a86a0153b269440a236925ecc267f1ed8a66463df5661467a16553bf6c64937611637dd59061b8aba65f07bf1b5a0fd30d59df37c557c70ba957304124570aa4b455c0b7f8541cb2f053fc0a9b513272934d23ac9e4b6882954b13ca124a98b27f47e1eff6471e90d245187c3644830a9b3fe849b23ed60da53e9e695b3e52d2573e12c7723df082593d6089e83cb39cfc3c9b086a3ba84ad33aab33ea39fb5db838aa7ea5
  | 6, 2 => 0xc5981038c3a85e1ec38c1e76c2dd9955c2cc4526c2c419b7c0be8a06c05372cbbf666da2bac90f2dba86540eba0e68efb7cde474b7810e02b3d6e747b3d49c32b3653950b16f998eadf599a2ad9168f7ac9c9874ac8a8226aba9322fab493a80aa939cc9a9960a9fa8132754a7eff0cea7dc47e0a79bb3bea58b1e7ba43c2b85a34fa5c2a2ce805aa17844eda04e08b39d290ee49cda18e19c1a15d69ae87c66988b2ee9986a0d90979b07c99562efe795521fb29464e20e9298368690416f528ee932258b37440c89e3e618893961ae8892e05188553b5f87ab925d87935b09871a9ad586cdb66786b913d484bd950884ad3323829921568182ab907fda4eaa
  | 6, 3 => 0xffebc7fdffb1de78ff7b3cefff6f8a4cff09c191fee322fffe6bf7d4fc248aa3fbe825cdfb2920d5fa76c52efa4c522bf99d3ff0f8d39dbaf854d9caf5871dcdf4b84137f3cc0dccf299d0fdf2524323f23d92dff201ab04f0f3621cf07bef95ef66e981ee14fed4ed557417ed4e6726ed3b6f98ecf6897cec9c1eb7ec5be89debb3de89e9977a78e8c06a6fe5c29e41e4296e1fe229f3b7dfee7aa9da812bd1d5bfcfd3d42bd5cfd09e4651d0865638d0654d0acf825768cec1f621ce5eef62cd16893ccc7c8555cb59686dc9010826c8658faac5e4488f
  | 7, 0 => 0x2fe2e0532f512cd12ee471112ed5e7302da1094b2d16f1422ca409f32b32ee6b2a48121f297cc0d4296c544028b2e1ea288c5320262615ab25b515bc2485e17f2431381523efb98523aa133922f2275b22c0922a22afc1f521ea34962195a69b20dc7ec91ebc9cbe1eb906901eb80c511de8a87b1bf318101bba40231a76b50e1929eff61907eea1190458731894e64f188cb7b4185ae160179a392b16ed244d1515e261149a4ea1139e8f961227f09d10b357900f67bead0ed4fd100e8ac5720de5c3200d7aabe50d16ec7b0cb2e1170a668a0809fb99950993718c081c4a80074a9e19052c79380529ce7f04a8471c04837cc400fe206100e24e89009978f5
  | 7, 1 => 0x5b791fcb5aca5d735a742b7f5a5f46385a046b2659e22d7d59da279859d2e09259bd10fd56f54e6356590b9554b21510542a9fec53bebeac5385f47e518ce16f514834bb50a37433505da39b503e3f225021bbfa4fc4320d4fa98ba54f85907a4effd9ce4cc3be474b9330ee4a55ee20494bc3bd47ef23c547a969a647989971475821f2471a6a2446a5aa9345b5059c43a5743a43a1de0c42b870d0423d3c4e41df7a51417604ab40f346e63f96f1e83ecd3bd13e12c7723d7dbdcb3d4fed473d1f948b3d03c2b33cfa499c3c2a5fd73b3c37ee3a1ee79f398321b73935d58238f9f1d038db17a33899b8e137f131a533f8b6f932e0ac81311656bb30dd2abe
  | 7, 2 => 0x8478c23d83b377ea828b485b824e34ab81975c238167be347f5d02fb7eed42a27ec9c7b37ec2ff147e5eb0787dd991d87d40fb817ac3e10878f38d40771ec3d276a6eed276554d0275e4f327758c4baf750a937674926321748a144b71c5b78b7147cec7710533a27098f8c16cb455396ca5bfe46c66891b6baa2e646ba70ca76b9ca6a46ac5e7666a145e3369b46fdc689eda76688e3dd568377a746814c4b16810f89867fcab5667a1484c6741c01f66e69b61667a887c664bccff65dc1e626539ae4664a6aa8e644d152063e8cf3363b6134d63965c28635ccb6461e35eba60e8e0435f8feac15f83829a5f07bf1b5e1348635d97f1e35d915def5cda1688
  | 7, 3 => 0xb274a0a9b2069b61b094df54af8ad50eaf470c66adcd7a96accfe86cacbd3eedac203c81aaf7e2b6aa0b2f28a97773a7a9310977a84a90f6a7370c27a5cccbc2a561f73da4f8a110a4b7b929a431ddcea42ac53aa3f09cc3a2c26954a2642b0fa1e53f60a1939d90a143ec0aa12343b59f1dec7a9d3f16bb9cd5fbe69bea9eb89bd7494f9b2dce579a8d7d6a9a56ee56984429e798091800967c8c2e96305e1095dd264195cc8b04954d6df6952591739445c9ec927f074c9202320891aa43b58fc881968f70e3568f533e868f2f8aec8e3270a98d0f82cc8be51f988b7a0b718b34a47b8a7aa7d08928487388cf83ed8820d24187d4677185d1b7bf854e239b
  | 7, 4 => 0xd3d9f511d3cbe778d388e184d342f70ad2f50777d2b65212d2a6e32cd1d46c3dd1cce4d6d0c96f09d036f19ecfb461a9cef74cf6ce604b23ce361821cdc18071cdb04a42ccbf29a0ccb6957bcc1fbe20cb8c5941cabe2c2bc93615f1c928a34fc87d6749c8144c74c7b5b44ec758fffbc7049024c626ccf4c60820e8c5d82793c57c39f0c406c3f6c3c97f77c3a85e1ec2742114c16eae9ec10adb92c0c020cbc09fd083c08bbe84c0325228bf52f044be302c54bd63b217bad3f0c3babaebcfba6ddb7aba2fc850ba1aaad3ba0e68efb97360c8b88ec8b7b791368db6eb0984b6e2d1dcb6b24b4fb675949ab57154edb4bbb986b4ae3bd5b35f22cfb27af886
  | 7, 5 => 0xf8ffd0fff8ec2452f8d39dbaf8d06b49f870739af7bad5e3f782419cf7717167f6bd43b9f6b5bc52f635a2a4f51729e8f3eb797df37209e4f34b22e2f2b25795f1ce1097f1167821f1003673efa703a7ef3e65bdee60f2f9ee28865dee1be9e3ee026a45ed53f630ed2ee0bfec4b168dec41d777ebaed3bfeb91c359eaf0f864e9d791d3e9a37503e928e2c0e8e13f4fe6b6f618e61c5f1fe56e18dee2cbffe1e2a3a791e221226ae12a643fdfbf6fa0dfabb64adf0fbfd0de8ede08dcadea1cdc8e32f7dbd32fe2db73afb5d8c624d8d825c4b2d7dae902d75e8d0fd70b1f32d6609ac8d5fe0fffd5f89068d5b41e40d5340983d46f5a05d3eac63ed3e04cee
  | 7, 6 => 0xff6a265dff486099ff0a3806fdaefc54fcbedbcdfbec75b6fb563036fab8a211f9b38880
  | 8, 0 => 0x68f8c50e68bc0e5967360e8c6722ad0064ede01564d6e24c64c1724564bb1a68644d15206438425e63d8096f6013f4555f938c875a910ab55a44828156713ef954aaa4ce516466394f85907a4f1c75a54d2885244cd3f7294a258bc5440fed924307780a42de0743417604ab3fd89f2f3fd242ec3f643da43d7b1e3a3ce83b323a1aa6c238b8fc733818317e35a8333934d1c21a335a9b0e2a9cb8fe2a339e292781934224f1d90e21f40ce01f28e87e1df0a8231d0c61251c8d2d2f1ae55435189246be178028051723715416ed244d162f48f214f312d41439cce4141f8fdd13b478a2132f5a0211f546a611c9fc5910dfc44d0de1f81f0ae213d900f26ece
  | 8, 1 => 0xe042b81dddb2f137dd44ebefd80e38fad7fb8f7bd7a6873cd6363344d4034cd6d2755cb5d2598addcff609b7ce00b9e2cdef810bc66c1ee5c6579413c11b76cfbb06d224b9a45e1db40dd47bb3c7f7b0b110084dad70b361aa6baa8baa014fa2a99d0106a906a98fa8fc3611a77db8c7a57263d1a558841ea3bd12ada048e4049bce994c9a7f96a998fd6fd797e4107294ea21509353153f8f0950aa8ef463db8ed4acb68dbf9f568c0b847c8ac1d328895198f1859d96c684fccbd184135e95810644fc7f2d59fd7efd0f3a7b7c8fb07ac3e1087a3e2a5c764d3db57596bf2d74e1c74f7414985b71e3fb21700149d46d7b8cdc6cb455396ad542766a20792e
  | 8, 2 => 0xff18459fff0a3806fdf4a2a0fcf71076fa359d84f99e9bb1f98cef47f8ec2452f8350b36f2f404dceecba126ece124ddeb406b8fe8a202a5e5f93c5de4ee680be2295a12e1f09bdde0b0bd65
  | 9, 0 => 0xf92dd199d43a869fc43bc065c02871deba47a138b749d50ab03b1c5f9437159c8ff96af68f8b65ae6356820c3ef2c9303e51fe3b3d084ce7242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffa8a8ffff8888a8a8a8a8a8a88888ffff0000ffff0000000f000f000f00ffffffa8a8ffffa8a8fff0fff0fff0ff00cccccccccccccccca8a8a8a8a8a8a8a8
  | 0, 1 => 0xf0f0f0f0f0f0f0f055555555555555550303030303033333f0f0f0f0f0f00000ccc8ccc8ccc8cc88aaaaaaaaaaaaaaaa57575757575777775757575757575757
  | 0, 2 => 0xaaaa8888aaaa88880f0f0f0f0f0fffffddddddddddddddddff00ff00ff00ff00aaaabbbbaaaabbbbfffafffafffaffaaaaa0aaa0aaa0aa00ffffccccffffcccc
  | 0, 3 => 0xfcfcfcfcfcfcccccf5f5f5f5f5f5f5f533333333333333335555444455554444f0f0f0f0a0a0000000003333000033335555555555557777fcfcfcfcfcfcfcfc
  | 0, 4 => 0xffff0000ffff545454545454545454545454545444445555777755557777aaaaa8a8aaaaa8a8aaaaaaaaaaaabbbbf5f5f5f5f5f55555aaa8aaa8aaa8aa88
  | 0, 5 => 0xfff0ccc0fff0cc00ffffffff00000000a5a5a5a5a5a5a5a5ffffeeeeffffeeeeababababababbbbbf0f0f0f0e0e00000ffff000fffff00ff0303030303030303
  | 0, 6 => 0x505050505055555ffffaaaaffffaaaaababababababababff55ff44ff55ff44ddddccccddddcccc5555555555554444aaaa5555aaaa5555ffffffff05050505
  | 0, 7 => 0x5050505050505055555575755555757ffffffffffff0000fffcfffcfffcffccffffffffaaaa00000f0f0f0f0f0f0f0faaaaaaaaaaaa8888ffffffffffffcccc
  | 0, 8 => 0xfffffffff0f00000ffff5555ffff5555fefefefefefeeeeeeeeeeeeeeeeeeeeeababbbbbababbbbbaaaa0000aaaa0000ffffffff55554444fafafafafafafafa
  | 0, 9 => 0xf0f00000f0f00000ffffffff00000303ffffffff03030303fafafafafafaaaaaa0a0b0b0a0a0b0b0ffffffffffff0505ffffffffffff5555ffffffff0f0f0f0f
  | 0, 10 => 0xffffffffffffffff03031111111111111111a0a0a0a0a0a0a0a000000000f5f5f5f5ffffffff0a0a0a0afff0ff00fff0ff00fffff0f0fffff0f0
  | 0, 11 => 0xffffffff0e0e0e0e2222333322223333f5f5f0f0f5f5f0f0dddd0000dddd0000ff55ff00ff55ff0057577777575777770000555500005555ffffffffffffaaaa
  | 0, 12 => 0xf0f0f0f0f0f0f5f5ffffffffffffeeeeffffffff01010101ffffffffdddd000050505050505050505555000055550000aaaaababaaaaababffff0000ffff5555
  | 0, 13 => 0xfffffcfcfffffcfc5555545455555454ffffffff555500005454444454544444ffffffff02020202fefefefefefefefeffffffff00000505f5f5f4f4f5f5f4f4
  | 0, 14 => 0xaaaa0000aaaacccceeeecccceeeefafaf8f8fafaf8f801010101010101010000000000005555ffffffffeeee00000000000000003333f0f0f0f0f0f0f3f3
  | 0, 15 => 0xfffffefefffffefececececececececeffff0505ffff0505e0e0e0e0e0e0e0e0fcfcccccfcfcccccfafaaaaafafaaaaafcfca8a8fcfca8a80a0a0a0a0a0a0a0a
  | 1, 0 => 0xfdfdfdfdfdfdfdfd0000222200002222fffffafafffffafaecececececececec0e0e0e0e0e0e0e0ea8a88888a8a88888f1f1f1f1f1f1f1f1dcdcdcdcdcdcdcdc
  | 1, 1 => 0xeeee0000eeeecdcdcdcdcdcdcdcdf5f55555f5f55555eeee0000eeee0000fffff5f5fffff5f50202020202020202ccccddddccccdddd0000111100001111
  | 1, 2 => 0xffff0303ffff0303f0f0f3f3f0f0f3f31111333311113333ffff1111ffff1111f0f0f5f5f0f0f5f5eeeecccceeeeccccffffddddffffdddd0303333303033333
  | 1, 3 => 0x505555505055555fefeeeeefefeeeeed0d0d0d0d0d0d0d0fafac8c8fafac8c8000003030000030300000505000005051313131313131313
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50201094050201084070201064050106044050100044030201004
  | 5, 0, 0 => 0x141b010a1a503140c010a505140c0108507140c0106505140c011950518010a0451014011716510140c150a50502010a06510140c0113505120c0111510020c010e505120f0111510020f010e50502010a0d505020c0b0a5
  | 5, 0, 1 => 0x1014010e16505140c0122505021f0106505020c01205050c0a1d04507140c010a5050221010e505020f01205050f0a1d045140c01171a505021f010e505021e010e5140c01131a50005020106405140e1d16510140c011c5
  | 5, 0, 2 => 0x29020f010a5050218010050502010a285140c010e1a5140c0e1d275050221010a5100c010a04505021e010a505140c0126505140c01095100f010a045020c010a1a505140c0125505140c01245020f010a1a510140c01235
  | 5, 0, 3 => 0x10020f01175290f010a045050218010e505141b0e1d52e140f311d514010a161a5300514012d5022f0c010a5022f0f010a52e05142d1d5051f010a04505140c011352c140c0117505140c012b529020c010a505142a010e5
  | 5, 0, 4 => 0x5020f0b0a510140c150e505020c0e1d505140c0135505020f0e1d52e05340f33510141b010e50502010a00510140c01245050c010e04503140c0100505140c01325050f010e04510020c01175290c010a04505140c011c5
  | 5, 0, 5 => 0x5020100436140c01175
  | 6, 0, 0 => 0x140c010a0e27630140f010a27605141f0c010662e140f01262762e0514012d3f60010141b010a52e05140f013e63d140c010a1a6053c020c010a63b05140f0e1d60514210c010e6300514010e3a605140c010a3963805140c010e62e140f012427605140c010a376
  | 6, 0, 1 => 0x5140c010a1a64605140c010a60005020c0a1d50010140c011750514450c010a63d05140f011c605020f44010a605142a44010a60005020f0a1d505140c0a0e1d62e05140f014362e140f01421c63d1014010e3a63005140f0a1d64105140f010e60514400c010e6
  | 6, 0, 2 => 0x4a05140f010a64905140c010e60005140c0139505141e0c010a62e46140f330a63b10140f010e62e051401243a62e36140f013163d10140f012463605140c0a1d63d03140f010063d05140f01326140f0c010a1a605020c44010a64805140e1d3a64710140f010e6
  | 6, 0, 3 => 0x4e05140f010a63d05140f013560010020f010a510140c010a0e62e0514010a2d605020c010a1164d05140f010e64d05140f0135600140c010e27505020f010a1160514210c010a605144c0c010e6300514010a3a62e051401134b605140c15010e62e051401263a6
  | 6, 0, 4 => 0x514180c010062e140f010a31605140c010a2861036140c010a6520514010e3a62e05140f331c63805140c013962e05140f013562e510f010a1a62e140e1d3a2763d10140f150e64105140f010a605140c44010e60010020c010a52e50144f0e1d60005140c0e1d5
  | 6, 0, 5 => 0x3d10140f011362e05140f330e60010140c010e5002e0514012d530051401543f610140f011757605140c15010a65605140f010a605140c010a5564905140c010a62e05340f011c65205140f0a1d62e0514541d3f63d36140f011760514010a3a53605141b010a0e6
  | 6, 0, 6 => 0x5020c010a0462e05140f015a63d05140f011960005141b010e53d14010a3a1a63d10140c0117605020f010a046002e140f01315051444010a1662e05141e012663d10140f150a60005140a1d1652e140f421d5965805140c0a1d62e140f011c2762e051401133a6
  | 6, 0, 7 => 0x3b140f010a1a61005140c011762e05140f010863d03140f010a62e05145d0e1d605020c010a0e60514180c010e63d05140f010862e10140f5c0e605140f0e1d57605020f010a0e647140f010a1a62c05140c010a62e055b0f0e1d62e05340f010e60005021f010a5
  | 6, 0, 8 => 0x2e05140f016163d05140c0e1d60514400c0a1d610140c010a1a62e0514011c3a63d60140f010a6001014010a1655f05140f010a62e05140f0e5e63d10140f011c65810140c010a62e140f013527605140c010a1762e0514015426610140f0c011762e051440012d6
  | 6, 0, 9 => 0x3d05140f012262e10510f0117605140f0c0e1d60005020c010e52e055b0f0a1d62e05340f010a66505140f010a60005020f010e510140f010e5763005140f010e66405140f010e62e05141e631d62e46140f621d63d140f01171a605140c010a0063d140f01131a6
  | 6, 0, 10 => 0x2e05140f151c64805140f0e1d62e051468011c6140c44010a2763d10140c010e63d10140f0123605140c010a5961014400c010a600140c0a1d2750005140c011753d051467010a66605140c010a62e05145d0a1d605144c0c0a1d63605140c010e64d140f010a276
  | 6, 0, 11 => 0x2e140f01082763005140f010a605140c010a3f610140f0c010e605140c010a0d62e05510f0e1d605146a0c010a61005140c010e66905140f010a62e46140f011c63d05140f012662e05140f012465205140a1d3a60005140c0100500140c010a1a53d05140f01246
  | 6, 0, 12 => 0x5140f010a5364710140f011763d140f010e1a65205140f010e605140c010a0663d101401173a6300514400154605144c0c440162e05140f016e62e051468010e66d05140f0e1d63d140f0e1d2762e05140f016c610144c0c010a60514010a0e1666b05140f010a6
  | 6, 0, 13 => 0x4105140f011c63d05140e1d3a63d051470010a64605140c010e63d2c140f01176000514010e1652e140f011342600050218010a50512020f010a65805140c010e66f10140c010a62e051401083a605141b44010a60005141b0a1d52e10510f010e62c10140c010a6
  | 6, 0, 14 => 0x5140c010a73605141e0c010e62e46140f330e67205140f010e64705140f0e1d600050f010a0452e051468010a62e05140f011366d05140f0a1d60005140c0106505140c010a71610140c010a1763d05140f01136140f010a1a5765f0514010a3a60512020c010a6
  | 6, 0, 15 => 0x2e0514013554600050c010a0452e140f0131596053c020f010a605141f0c010e64d05140f01006
  | 7, 0, 0 => 0x3d05146a0f010a73d1005140f010e72e2c140f010a2772e0514401e010e72e05140f33010e72e05145d010a0e72e05140f010e7772e10140f01420e72e140f76010a2772e0514750f011772e05141801003a7003d05140f0100605140f010a0e577003d140f010a1a62e05140f01171a72e05140f010a747
  | 7, 0, 1 => 0x2e05140f01350a72e1005140f012372e10140f01172773d05140c010a0e700000514010a165002e140f0142596005805140c010a62e05140f010a3f72e051415010a3a72e14180f010e2772e051440010a7872e0514010a553a73d05140f010a3f7002e10510f010a62e05140a1d3a7872e0514180f01087
  | 7, 0, 2 => 0x2e055b0f010e62e14400f0a1d2772e05144001543f72e0514400f011772e05141e010a6372e46140f010a6272e05147b0f010e72e05147a0f010e72e05146a40015472e05140f010a2372e140f010a172773d051444010a3a7002e05140f011c62e0514790f010a7003d05140a1d3a62e140f010e27597
  | 7, 0, 3 => 0x3b05140f0a1d63d2c10140f010a7002e05145d010e605140f0c010a0e72e140f4f010a1a7003805140c010a62e140f010a002772e05140f010e7870005141f0c010a62e05140f7c010e70005140f010e5764705140f44010a72e05140f01172472e05144001540e7004705140f0a1d62e05140f44150e7
  | 7, 0, 4 => 0x3d1014010a3a62e10051401173a72e05140f150a557000514400c010a63d4605140f010e72e05140f330a0e7583d05140f010e72e05140f01002872e05140f0e1d2773d6f10140f010a72e051418010e3a72e0514401e010a72e7d05140f010a73b05140f44010a72e2c0514010a3a72e0514400f01007
  | 7, 0, 5 => 0x4805140a1d3a6004710140f010a62e3605140f0e1d72e140f010a27597002e05140f01236002e140f01172762e0514010a173a72e05140f010e1a73d05140f010a7172e4605140f010e73d10140f010a1772e36140f010e2774805140f010a0e7002e05140f01356003d05140c010e62e5005141e010e7
  | 7, 0, 6 => 0x3b10140f010a62e0514010a003a72e0514180f012672e140f010e277772e05510f010a0e72e05140f44150a73d05140f010a3972e05141e0f010e7383d05140f010e72e05140f0a1d5973d05140f010a73748051444010a3a73d05141e0f010e72e0514400a1d3a7002e05141e01636002e46140f01626
  | 7, 0, 7 => 0x2e0514810f010a72e146a0f010a2776d05140f010a0e72e10140f010e2772e05140f010a0870005144c0c010a63d140f010a0e2772e2c05140f011772e0514010a54287520514010a3a7872e0514010e3a3f72e05140f80010e72e7f05140f010a70005140f0c010e62e05140f7e010a7002e140f0100276
  | 7, 0, 8 => 0x2e50144f0a1d62e05140f0a1d3f72e0514400f010e7000005140c0a1d5004805140f010e62e360514010e3a72e6f05140f011772e140f010a421a73d05140f0a0e1d72e05140f010a8272e05140f0e1d3a7002e05140f330e63d0514400f010e72e140f010a3f277004d05140f010a60000140c010a275
  | 7, 0, 9 => 0x2e1444010a3a2772e8505140f0a1d700520514010a3a62e0514010a3a597002e140a1d3a2762e5005141e010a72e50144f44010a72e05140f84010e72e05147b0f018272e05140f010a837002e051401173a63d05140f010a1a70005140c44010a63d4605140f010a72e36140f0a421d7003d10140f01176
  | 7, 0, 10 => 0x2e0514870f010e72e0514181e010e7493d05140f010e7002e051401003a6002e05510f010e6003d05140f013963d05141e0f010a72e0514750f010a72e6f05140f010073005140f010a3f72e05140f010e2672e4605140f010a72e05140f010e2872e05140f01352873d3605140f0a1d72e05140f010a867
  | 7, 0, 11 => 0x2e05140f018262e05140f89010a72e05140f0a1d7773d10140f010a0e72e0514010a3a3f72e05140f010a887006d05140f010e6002e05140f010862e05146a010a3a7003d140f010e2762e100514010e3a73d0514010a0e3a72e051418010a7872e05141e0f010a73d05140f15010e77205140f44010a7
  | 7, 0, 12 => 0x2e05141801540e72e1005140f012472e05140f010a8a72e4605140f0e1d72e36140f44014273d1036140f010a74d05140f010a287383d05140f01397002e36140f421d62e0305140f010072e36140f010a7773d05140f44010e72e46140f010e2774705140f010a0e7003d05140f0e1d6000010140c010a5
  | 7, 0, 13 => 0x2e05140f010a2672e2c05140f010e72e05147a0f0a1d72e2c36140f014272e05140f8c010e7000005141b010a52e05146a7c010a72e141e0f010e2772e0514010e3a7872e3646140f010e72e8b05140f010e72e05140f010a2473d0514180f010072e10140f4f011773b05140f010a0e73d05140f010a287
  | 7, 0, 14 => 0x5140f44010a5772e05148d0f010e72e6f05140f010e73d05140f15010a72e05140f0a1d7872e10140f010a777003d0514010e3a60005140f0a1d5762e0514870f010a72e0514181e010a73d05140f010a557493d05140f010a72e0514400a541d72e05141e0f0e1d72e05140f0e631d72e46140f010a597
  | 7, 0, 15 => 0x2e05140f4f0e1d72e0514400f0e1d72e1046140f010e72e05140f010a8f72e05140f8e010a72e140f0a0e1d2772e05140f01170e7004705140f010e62e460514010e3a72e14400f010e2772e6f05140f01237480514010a0e3a72e1005140f150e72e05140f0e621d7003d10140f010e6000514180c010a6
  | 7, 1, 0 => 0x2e4605140f0a1d72e05141e010e3a72e2c140f8c010a7002e05140f012463d05140c44010a72e36140f0a1d2772e3605140f01177003b05140f010e62e9105140f010e72e05140f540e1d7003d05140c0a1d62e05146a0f010072e05140f010a9072e05140f5c010e72e46140f010a277583d05140f0a1d7
  | 7, 1, 1 => 0x2e3605140f01007002e051440541d60010140f010a576003005140f010a62e05147a0f440172e141e0f010a2772e3646140f010a7002e05140f012662e05140f76010a72e8b05140f010a73d2c05140f010a72e05141e010a3f72e05147e010a3a72e05140f92010e72e2c140f010a4272e05140f01000e7
  | 7, 1, 2 => 0x2e0514180f013572e9405140f010a70005140f0c0a1d63d1005140f01177000005020c010a52e14010a0e3a2772e140f0a1d277772e0514930f010a72e05141e0f0a1d72e05140f0a631d73d0514180f010e72e50144f010a0e72e0514404401547000005020f010a50005140c010a0e62e140f15010e277
  | 7, 1, 3 => 0x2e10140f4f010e72e05140f010e5972e05140f0a621d72e0514180f012372e36140f0142597002e140f0e1d2762e0514010a3a8373d05140f010a1772e05140a0e1d3a7003605140c010a62e05148d0f010a705140f0c44010a72e051440010e3a700480514010e3a62e1005140f011372e05140f010e1c7
  | 7, 1, 4 => 0x2e3605140a1d3a72e1046140f010a72e9705140f010a72e0514010a543f72e0514010a3a1a7003d10140c010a62e460514010a3a73d0514400f0a1d73d10140f010a1a72e0514960f010a72e05146a010a5472e140f44010e2772e05140f010a9572e1005140f150a72e05140f01130a7583d10140f010a7
  | 7, 1, 5 => 0x2e051415010e3a7300514400f010a72e0305140f010a72e05146a0f010e72e05140f420e1d72e05140f010a9a72e05141e010a3a72e05140f010a9972e5005140f0e1d72e9105140f010a72e14180f01002773d05140f010a0074805140f44010a72e05140f010a9872e140f010a28277004805140f0a1d6
  | 7, 1, 6 => 0x2e8505140f010e72e140f15010a2772e05510f44010a7002e14010e3a2762e05140f9c010e72e05149b0f010a72e140f010a552770010140f0c010a6002e05510f0a1d62e36140f01420e74d0514180f010a75205140f010a787002e50144f010e62e05140f010e3f7001005140c010a6000005140c010e5
  | 7, 1, 7 => 0x2e05140f010a1c72e3605140f010e7002e05140f011363d05140f010a5973d1014400f010a7003d140f0a1d2762e05141e010e6372e46140f010e627003d05140f01176002e05140e1d3a62e140f010a278f7663d05140f010a72e05149d0f010a72e140f010a425972e1005140f011c73d3605140f010e7
  | 7, 1, 8 => 0x5205140f010a62e055b0f010a0e72e05140f010a597002e051401543f62e05140f01131a72e05140f010a9e72e05140f01000873d140f44010a2772e051444010e3a7
  | 8, 0, 0 => 0x2e36140f010a42700002e50144f010a62e2c05140f44010a8002e05140f010a3f700000005140c010a52e05140f44010a4282e05140f448c010a8002e05146a0f010a7002e1005140f010e7003d05140f010a0e7002e05140f0a421d7002e05140f010e3a72e5005140f44010a8002e5005140f0a1d700002e05140f01006002e140f44010a277
  | 8, 0, 1 => 0x2e05146a400f010a8003d1005140f010a700003d05140f010e62e05140f010a0e628002e05140f010a777002e10140f010a4272e05141e0f010a0e82e05140f010a0e6382e0514180f010a288002e051444010a3a700002e05140a1d3a62e051418400f010a8003d3605140f010a7002e8505140f010a72e4605140f010a0e800002e14010a3a276
  | 8, 0, 2 => 0x5140f010a576002e051440010a547002e05141e0f010e7002e05140f010e637002e05147b0f010a7002e05147a0f010a72e360514400f010a82e05140f010a540e82e850514400f010a82e1005140f010a1a8002e4605140f010e7002e14180f010a2772e05140f4f010a0e82e0514400f010a0e800002e36140f014262e0514400f010a3f8
  | 8, 0, 3 => 0x2e05140f01540e700003d05140c010a62e05140f44010a278002e05140f0a0e1d72e100514400f010a82e05146a0f44010a800583d05140f010a7002e05140f4f010e7002e0514400f010e7002e05140f0a1d277002e051418010a3a7002e140f010a0e2772e6f0514180f010a8002e05140f010e6272e05140f15010a0e8002e05140f010a787
  | 8, 0, 4 => 0x2e2c3605140f010a8002e05140f15010e7000005140f0c010a6002e140f010a27777002e05141e0f010a700383d05140f010a700002e051440015462e0514180f010a0082e3605140f44010a82e05140f010a420e8002e3605140f0a1d72e5005140f010a0e8002e05140f010a1a7002e4605140f010a7002e36140f010a2772e05140f44010a0e8
  | 8, 0, 5 => 0x2e2c1005140f010a8002e0514180f01007002e05140f01420e7002e05140f010a287002e5005140f010e7002e05140f84010a7002e05140f44010e700004805140f010a6002e360514010a3a72e05140f44010a3a800002e05140f0e1d6002e05140f0a1d3a7003d0514400f010a7002e10140f010a27700002e140f010e276002e0514010a0e3a7
  | 8, 0, 6 => 0x2e051418010a5472e3605140f010a598003d05140f44010a72e360514180f010a800003d05140f0a1d62e1005140f010a178002e05140f15010a700003d140f010a276002e100514010a3a72e0514180f010a0e800002e0514010e3a6002e05140f010a5572e05140f447c010a82e6f1005140f010a82e05146a180f010a800002e05510f010a6
  | 8, 0, 7 => 0x2e0514400f44010a8002e05140f4f0a1d7002e0514400f0a1d7002e05140f010a17700004705140f010a62e853605140f010a8002e14400f010a2772e3605140f010a0e800003d10140f010a6002e1005140f01177002e6f05140f010a700003d0514010a3a6002e0514180f010e7002e2c05140f010a72e05140f010a0e278002e0514010a3a787
  | 8, 0, 8 => 0x2e05140f01176002e051440010a3a70000480514010a3a62e103605140f010a8002e3605140f010e72e05140f44010a558003d0514180f010a72e1005140f010a0e82e05140f010a0e3a8002e05140f010e277002e05140f92010a7002e05140f010a0072e05140f44010a54800003b05140f010a6002e05140f0a541d72e05140f4f44010a8
  | 8, 0, 9 => 0x2e10140f4f010a7002e05140f010a59700002e140f0a1d276
  | 9, 0, 0 => 0x2e0514010a3a62e05140f010a4272e5005140f010a72e05140f44010a7002e05140f0a1d6002e140f010a2762e05140f010a5472e05140f4f010a72e0514400f010a7003d05140f010a62e1005140f010a7002e05140f010e62e05140f010a3a72e3605140f010a72e05140f010a0e72e05140f010a277
  | 9, 0, 1 => 0x2e0514180f010a7
  | 10, 0, 0 => 0x2e05140f010a6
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
  | 0, 0 => 0xffe04ecffc07e9affe04ecffc07e9affc0000ffc0020007400e40740789affe04ecffe07f9af8bff1bf8bf876507400e40740789affe04ecffe07f9a
  | 0, 1 => 0xf8b8709f8b87fe00019b03001980610007812003f8125f8b8709f880064007400e40740789affe64fcffe67f9e001fb13003f8165001fb13001f8065
  | 0, 2 => 0xffc00e4ffc07a9a07478f6077ff9bf0759be70759f8fbe03f812e03f8125fffffffffffffffffffffffffffffff8a6418f8a60704ffc00e4ffc07a9a
  | 0, 3 => 0xfff87edffc07edaf8b9f0bf8b9ffe1f8bff1bf8bf8765000000000000000f8b8709f8800640003ff1b003f85650019b03003f8165fff87edfff87ffa
  | 0, 4 => 0x3ffff003ffdff001830100180060001830100000040003ff1b003f8565ffe04ecffe07f9affe64fcffffffbff8b9f0bf8998661ffe64fcffe67f9e
  | 0, 5 => 0xf880000f8800200fffffff00000440f8a1c0af8a1ff81ffe64fcffe67f9effe7cfeffffffbff8b8709f8800640ffc00e4ffc07a9a000781200078005
  | 0, 6 => 0x180200198021ffe64fcffe67f9effe7cfeffe7ff9fe03f812e03f812507400e40740789a0019b0300000040ffd9b03ffd98261fffffff00018441
  | 0, 7 => 0x180200018001001fb13001f8065fffffffffc00640ffffffffffffffffffffffffc0064007478f60747801fffe64fcffc07e9afffffffffc07eda
  | 0, 8 => 0xffffffff8800640ffd9b03ffd98261fffe7fdffe67fdeffe64fcffe67f9efffffffffffffffffc0000ffc00200fffffff00000440fffe7fdfffe7ffe
  | 0, 9 => 0xf880000f8800200fffffff00078445fffffff00078445fffe7fdffe67fdef8b8709f8b87fe0fffffffffc18641fffffffffd98661fffffff0747845f
  | 0, 10 => 0x3ff9bffffffffffc786450019b0300198061f8a0408f8a07f800000000f8b9fba1fffffff0746045ef8bf812f8bf8325fff8709fff87fe0
  | 0, 11 => 0xfffffff0746045ef8bff1bf8bf8765f8b8709f8b87fe0074000007400000e03f812e03f8125003ff1b003f85650019b0300198061fffffffffe67fde
  | 0, 12 => 0xf8b8709f8b9ffe1fffffffffe67fdefffffff00018441fffffff07400440001830100180060000000000000000ffe7cfeffe7ff9fffc0000ffd98221
  | 0, 13 => 0xfff87edfff87ffa001830100180060fffffff00000440000000000000000fffffff00060444fffe7fdfffe7ffefffffff00018441f8b8709f8b87fe0
  | 0, 14 => 0x264fc00267d9e07664fc07667d9efff87edfff87ffa000180200018001000000000198021fffffffffc006400000000003f8125f8b8709f8bfffe5
  | 0, 15 => 0xfffe7fdfffe7ffe07460f40746789effc1802ffc18201f8a0408f8a07f80ffc00e4ffc07a9affe64fcffe67f9effe04ecffe07f9a07460f40746001e
  | 1, 0 => 0xfff9feffff9fffb002641800260504fffe7fdfffe7ffeffe04ecffe07f9a07460f40746001effc00e4ffc07a9af8b9f0bf8b9ffe107583e5075878fa
  | 1, 1 => 0x264fc00267d9e07418e60741f89bf899b03f8998261ffc0000ffc00200fff9f0bfff9ffe10006010000600040759be70759f8fb0019b0300198061
  | 1, 2 => 0xffc7812ffc78205f8bff1bf8bfffe5003ff1b003f8565ffd9b03ffd98261f8b9f0bf8b9ffe1ffc00e4ffc07a9affd9be7ffd9fafb003ff1b003f8565
  | 1, 3 => 0x19b0300198061ffe64fcffe67f9e0018301001878e0ffc00e4ffc07a9a000781200078005000180200018001001fb13001f8065
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff76c0fff7701096224c096227010ffd5200ffd5200001c003f01c00feffff76c0fff77790fe3ffc0fe3ff010972ade0972af81896224c096227790
  | 0, 1 => 0xda38740da387fe04919b234919886920c501f20c507e7da38740da106000962adc0962af010b6e64dcb6e6779669ddb3f69dd8fef69ddb3f69dd886f
  | 0, 2 => 0xb6e64c0b6e6701025c78bf25ef9fffdf3bfe3df3bf879e43f880e43f9010b6e64dfb6e677f7fefffdcfefff796b6264c0b6267010fffffe0fffff818
  | 0, 3 => 0xdf3afe0df3af818db39f63db39ffe968d521f68d507e74919b2049198808da3874092006000000001f000007e74919b2349198fefdf3afe0df3afff8
  | 0, 4 => 0x2adff002adfff4918b20491888684918b20491888084919b3f49198fefb6e64c0b6e67790b6e64dcb6e677f7db39f63db19e869b6264c0b6267010
  | 0, 5 => 0xfe3ffc0fe3ff010fffffff000040009321c639321f789ffffffcffffff9eb6e74dfb6e777f7da3874092006000ffd523fffd52fef20c501f20c50007
  | 0, 6 => 0x10182301098869fff76dcfff77796b6e74dfb6e77797ed3fba0ed3f9818df3bfe0df3bf8184919b2349198808b6cc923b6cca869fffffff0101c009
  | 0, 7 => 0x101823010180094919b3f4919886ffffffffffd56000ff3ffe0ff3ff818fffffffb6c4600025c78bf25c7801fb6e64dcb6e67010ffffffffffff818
  | 0, 8 => 0xfffffffda106000ffddb23ffdda869fffeffcfffeff9eb7eedfcb7eeff9eb6e74dfb6e777f7b6c4000b6c42000fffffff4919c808fefe7dcfefe7ff6
  | 0, 9 => 0xda10200da102000fffffff00004007fffffff20c54007fefe7dcfef677969220440922077e0fffffffffd5e009fffffffffdde869fffffff25c7c01f
  | 0, 10 => 0x2a9ffffffffffffd560074811203481100619220440922077800000000db39bfe9fffffff24c64016fe3fa80fe3fb010fffd740fffd7fe0
  | 0, 11 => 0xfffffff25c6c01e20c401f20c407e7db39740db397fe0df11200df112000ed3fa80ed3f901069ddb3f69dd8fef000892300088869ffffffffff77796
  | 0, 12 => 0xda38740da38ffe9fffffffffffff9efffffff00014001fffffffdf116000481830048180860491120049110000b6e64dfb6e67797ffd5200ffdda869
  | 0, 13 => 0xfffffe0fffffff84919b2049198868fffffff491140004918b2049188808fffffff20c44006fffeffcfffefffefffffff0000c009db39f60db39ffe8
  | 0, 14 => 0x224dc00225796972adfc972aff9efefe7c0fefe7ff0000100300010001000000000088869fffffffb7c460000000000000007e7da38740da387fe7
  | 0, 15 => 0xffffffcfffffffeb7eedfcb7eef81effd5a23ffd5a009922854092287f80df3afe0df3af818fef66dcfef67796df326c0df32779024c609c24c60016
  | 1, 0 => 0xdf3bfe3df3bfff9000001c00000786ffff7dcffff7ff6972ade0972aff9825c68bc25c6801e96224c096227010da39743da397fe1df3afe0df3af878
  | 1, 1 => 0x2adfc002adf9e972bde3972bf819db19b23db19a869b7c4000b7c42000fffdf63fffdffe920c401c20c40006972ade3972af879000000300000061
  | 1, 2 => 0xffd521fffd52007da3875fda387fe7481121f481107e7ffd5203ffd52061da38f63da38ffe9b7eede0b7eef818fffffe3fffff87920c501f20c507e7
  | 1, 3 => 0x10992301098869fffeffcfffeff9eda38740da387860fefe7c0fefe7810000001f0000000700008230000800968d521f68d50067
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 159 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 159 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 159 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 159 then wireAt i else 0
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
  | 4 => 11
  | 5 => 207
  | 6 => 1050
  | 7 => 2265
  | 8 => 772
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdf8b861e20657f8bff2a896abcfb63098cc40cf8a6a61c8835ba91d6dc9a6654c6451fd4555995239eabf6d
  | 5, 0 => 0x5b66f29b5a8b20cb5a0fd30d5883d24b5760d9e154e178ea53a56b084d87036f4b8f9fc64b29528449cd31154883c945485123d447736ac8465cac0e44d568c44407091a4340a40e40f71fc1405ce25f3fbde84f3ec5b6563e9daaee3e7600c83d4580773d08a2ac3cf8bc6e3c91ae043c31eb633ab00fbd38aa7ea537d39ea4371997e136c43135361c05b733f934bc33a1571232b9acb32d761a572c6d6bd729c898c92941803128108e0a269fe8ab1d6fbb4e1ba34e441a077bf218ff5b0b18b4e548188cb7b4182c26a1162f48f214318d75138765c80d0987e40b9ceb9609d74e8409b228b40898ff620592b43c053a944302167eff020f4d3a01906d88
  | 5, 1 => 0xa53ae060a396e32aa2ab7775a08a055b9fefdf739eb6f2869e3156dd9a8eb4569857ddb0983d150298091800968a04b093adedc1916f87028ee1f1348c7f3c978c09fab58a23df9589ac1199891b22938864ba2b854e239b8511fcb982ff2dde820d18e57eb96e1c7e8a8b0b7c9fb9207a338c9979d4623e78d6bc3c766a9b54764b670775fc2e747524b0487334a07372eb3b8d7248995970c8c1b87013a1e96ee5240b6eabb3bf6e3a9de16e15f79d6cde1e516b63356b6a477276697f97be68d30cc467b94e9f666e6b8964f68a0164e1e62964a5f87663e8cf336195e58d61233cb75ff0ad185ef31aee5cda16885cc17cf15c3059405c1564255bb1bbb3
  | 5, 2 => 0xee83ca36ecbadfc6eaf0f864e8a9056ee6f8d649e695ce25e66532dde58a945ae5867dbbe4ee4428e42a5c4ce37325d3e19349fce090aa82de61ae49dcc83a56db8ea49cdaf46ef1da8dbc5cd8fad625d6330521d5b953c0d565189ed528300fd4ab8b88d35df6bed17ba91ad058b0b0cb8c5941c626ccf4c53079bdc4f9db89c4212953c2fb824dc2c507e4c0f9bb52bf2b561abedb974ebe21c112bdc9202bbc2552b6bb942f05b9ed2eeab9de7cc4b8955a8fb81c9d6fb7e7a810b79581bdb747d0e9b6c4afa6b4ea6227b48f8e38b3f1251fb3d6e747b3759508ae3e6656ade490ffacfc4173acf10b8babf37961aae42e1ca8a1c8f8a7c9594ea6418d77
  | 5, 3 => 0xfe2bdb98fd1b1303fa210620f950c28af7f33eb5f7e48c8ff74f90e0f71ea828f6874ecaf437939af2cc390df2316ac0f1be0518f097419df040d835
  | 6, 0 => 0x11d41eb311a508e2118305b8115a149110febd5510de114410d73c8710bbc7a41045723c1022bb670fb71aff0fb606520f99107c0f5906cb0f479a200f3f3dcc0ef68bd70eccb7400eb5571d0e9fc0db0e79a70c0e4fc8b60df876d00d9371530d0e62e50cd19a8a0ccc84380cad07290be2fe130b9200890b733dba0b48fa2c0ae213d90ab1918c0a0dd3690a0b496109ca3d66091bcefb08fb38c108e6efbd0808b93207c7ef3007b65a490777278e073004de06e5a0c7067215060632bf7f05f05a58057edd5404635d71045180a9042152f903cdafc4036fb92602798c1a021246c702119b4101b6c752015a0b8b01185e3901137cc800eef8640068a47a
  | 6, 1 => 0x2356c797234ac9d722fa6cb222f803f722ced8f7228932ab21f40ce021d146cd2195415a2142323e20d23e902094d912204ed44a203e25621fb2690c1f453b9a1df76b581de8e6291de8a87b1dd36f3e1db8286f1d6fbb4e1cbef0091c87a0f11bc132451b84559c1b2e01e51b0ea80d1ae5543519f7a7ed19b9c86819b17dd4194920cd192d096b18f8e9e918b432f2189a0622185ae16017ba9f93179072931780280517743c9f176776c316ab8c8d164e746c162f48f2160be5361597bf371548baa315131c43150b18b914eba66b14dc6d0b1490f1a4143d34e113f2ead713616311132d2148127daf081263d0e71257b2d7123726d7122114a311fd060a
  | 6, 2 => 0x325aa42d3252c6da323ceade323c90ef321e31a031ff1cc131ad60fd31aa06403145328e30d104ca309a5eed2fc32f732fbc4a302f7460042f48646c2eee1b1f2eeb93482eea26272ee471112ee44d162ed1e08d2e73b74d2dc6c6a42d77d34b2d08b8132cb52eb72cb433072ca580e12ba32bfe2b4fd7bb2b1aa2092a42a40a29e67eae29e3b27629c6a07a29b91f8b2966d4c728f8397428aaa454286fdc46281b89d927ce10a827a74a7326f9c05c269b021f2637cadd25ebf19e25b6d51125946f432586a7612583efcb2559d4ab251e5eaa250f8e612505351d248f1318245aff13243977b12435e1a12424d3112401487a2396599c2374b2842358b7b2
  | 6, 3 => 0x4126cadd40c6984240870b31405658a5404fc5794027ee413fdb2c8d3f7e6b503f58a3da3f38c3a63f03fd393ef2a3ef3ee170603ec5b6563e9ed7303e90df733e87ce993e51fe3b3e46c6323e2a64df3de83eff3d7b1e3a3d6ba77d3d68114f3d45543c3d2b01b03ca49ab53ca31aa13c394efb3c1d1a983bd570243babd8623b6f1ed33acc60b43aaaf6cd3a5e3e5139d636603959d1a7394b499a3949017239433a05387a9dbf382b0c473818317e37d520013760cd5136d051173652705035fcd3ca35d03e883555dc3b3552460d3513d77f34f55d8434ad37db3430cc5233d88edc33bd073f339958133394d5d833625a7232f5f61732b956aa326e556c
  | 6, 4 => 0x50b8271c508cbf0e505db821504f7a8f502e59364fdadd2d4f78064a4f6f88a34f3ef09f4f3db8194eed922d4eb7a6a24e9064894e3654854de986504d97b7d34d84e7074d461be34ce64d914cc162354c7ff6714c58a61e4ba7f8724b5314b24b2bf4e24af0b99a4ae366524a424c1d498767cb496384e8490c9edb48893a7a48354be147eb796b47a969a64798997147741cc4475821f24751460646ce433746946407468d23fb4674e2c9461d4ed74614f3f34613098b459c6a0045854c7b45557edd4542974f44f7855444d8efa6447eb3464476c9fa4459c9ea43a5743a4371049c433d497042fb8fb242ad9c654209eb0d41891b79416f9ce9415eccb4
  | 6, 5 => 0x5de377745ddff1a05d5c822e5d4f6a215d2144ee5cd0614c5c3f9c3f5ba91e775b906be15b81b9bb5b7ae9195b7898e45b5151e95b39ef025b33ec8a5b29dc115b1509075ae6463b5aad18295aa257295a4f42775a4ed84f5a28e2405a22c19f599658e75951b04d593c909358fe629758dd12ad58cdf25e58c621b958aca21b58878f92581022c957a5cc03576228325738c8965707992356ea164756d961ce565ab1ec564852af562adf94561c2d6e55f267b655ebc59c55c44fc455c0387c5556d0b955278c5454aaa4ce549b1b25547d729953bebeac536f90f9531faf1b5317ee9052a33e17528e1c005261cd5d5256e16a519642d450ec8f1250e44819
  | 6, 6 => 0x6fa5aa5d6f527ef26ed0c6b96ebf7bc76dbf64316d6b92676cbbd3176c5fe3526c2d90996c14e9cf6bd2a4e96ba22ebc6b94a9336aecbc336adc05ab6a96f4686a1d1c976a145e3369dbfb7c69b4515669a2d18d69904ec96933e53468bc0e59684e5a516799163f67734ea9673cb3b066e69b6166ca7c5666c1d42b66bad34566ad06a566427f576616d77e660ab14265f312c765f17ac965e685e365dc1e62657f0caf6518a3466460e41a64148b7c63e8cf3363b6134d63a46fb2632c34926307a40662650db96196194f61677b8f60ad83c8607171da6057f857605515fa60492d146037b4a35fb4649c5f3c4d2a5f37854a5f26e13f5e4de1e55e4506c1
  | 6, 7 => 0x7c07ab917ba536437b3832d67ae169ca7ad077837acaee7d7ab5f10c7aa1e4fb7a9238007a6536127a5301377a2c697b7a11f68379f7ef6e7982f3ed7975c7aa78eb4ea278e9180f78d19e4878c7d28f787ac695786b148d78536ded7817be7178019860779d38b777973ade7776f37c7767fb7876b6a8b0768dade97667a312764d3db5764c7b95763a9ecd76292a3e758f3ea7753d0ca3750b81a374a1d57674661214743a0c1e74297a2b7425081473c721c573c1bed87397d8a3733d22597338295073153a4873085e63730421797284e0c9722451ec71f1b2b2716db0df70f2dfb570c44dfb70b18a38709daaa37072a7497021749e701721d66ff5b8f1
  | 6, 8 => 0x8b297c2a8b1db8af8ad91acc8a6b6df18a51eb608a5041d08a460fa98a34f76c8a24becc89b8e71e8970e40188fe6aa788fcfe5588a39e3188272893881b5b2e87ffcd7f876ea9ce8765c28986c00a4986b939a786a5779186267f5885e71426855998d2854e239b850d657484fccbd184fad7be84d4a9758485fe988440d0fb84288b6183d8d33683c222d9838237c883433ed1833bb76a832810068305193682d52d6d829f2a6f823172d88213a5ca80e4734780c0f30b7fe5adff7fe217d17f7de94b7f04dc867efd0f3a7e76b4237e6674c97e3ef5807e1ba9fe7de364757d5b34407d56143e7d37f7f27ce50c7c7cc099d27ca423e57c9503e07c2cfebf
  | 6, 9 => 0x9cdd57e49c9b16cc9c35cbeb9bf243819befdac69b89475b9b69231b9b47f8e09af060c19aae3c899a8d18299a75c6029a698c429a3a090d99b0a91f999ecb129966ecc899052f3b98e9de89983d126997df65b8979f4fb6972a7c9e96fc00419682d9ed95785cee9518d32f94e3193a94e1221b94d3f065949aa3e294168c1693ea35319389a654936920fd9240f79c915efa7b915b644d912e42349121692e90f3eca990d76032909df506905f4d929038f04f8fef18ee8f92be688ef463db8ee883468edb6feb8e8f96068e6a85208e54373c8e02ef888dcd1b348d841b798d37f9518d055d5e8ceac1a68cd4361b8c0b847c8bf021758bcc4db38b9d39e2
  | 6, 10 => 0xabb12d79ab862baeab4ae430aa9e82cdaa9b5389aa6ea393aa60e0e3aa4ba25eaa16038daa014fa2a9d70228a970837ca8fc3611a8f4ccc5a8bcff48a8b3ae99a85d3337a851b05ca84cf462a8403b3ba838ecaaa82a3a84a7c9b75ca74c688ea747bb54a68762baa60b43cba5d0888ea5c1ad00a5b28cb1a5a386a0a5857a0aa512b2cca4e0dc78a4db986fa4a274cea4203443a3f93ee3a3f17190a3ac9c1fa3a9651ba378fa32a26b1effa1862d21a121d66da0eed3a8a08cfb13a048e404a001131a9fdc088b9f785cac9f4667b09f01bafc9edb04289ec088a89eb833d59ea2e5799e88f8699e7bc69a9e677ac39e51ab7a9e42c7679dfd0bec9d816f34
  | 6, 11 => 0xbc371945bbfd86b5bbf26c91bbe03cdebbb5610cbb9f5d75bb6bb169bb6a6c29bb3d30b7bb2d7c67bb2650b0ba80f248ba33e3fbba2041c2b9a266d1b99cec5ab960ca64b8d3035cb86f0978b7223baeb6f07bc2b6d07038b6ce0d37b66874c2b5f24f58b5b72bf7b59af170b55ace8db530592db4ea6227b4a3af31b4a021a2b481e69cb461afb7b3f5ee38b3f30931b395a4a3b366e795b27088ccb242d147b23b10d4b222cb3ab1e3c81fb1c4a1fab1918a6cb18b9460b17b7d0db14acd3bb110084db0e5bad3b0cec9abb0bf2bc9b0061964aff4ea6eaf4a471faec08856aeaf73a4ae4fac10ae4c15e2acf908ebacf41acfac221560abbed0f0abb73fc8
  | 6, 12 => 0xcba3d9dacb238fd3cb21e178ca98c28aca5e28a2ca03b8e3c9e465e1c9c6f23ac9b1f6f1c9ab5b4ec9a58fa3c92f0bc4c8b05aefc83b95c5c827eabec8245490c7e568fcc774de40c75ac5b3c6a0ee8bc6505891c60820e8c607d091c5facd20c5ec01ddc5dfca2ac5de2460c57b2508c55b12d7c53140e7c4acc54ec4a4aa6fc474c6c1c4732ddcc466ba13c45ac750c44d7d6dc372a021c345d1f0c323678ec31db646c2953df6c24be962c23a50cfc11281f1c1092423c0e3503ac0c020cbc0b8fc02c05fca4bc05bd98dc04c78e3c021bcacbff09b06bfe11b02bfb6ffe2bf3f1e22be9440cfbe68f682be27c6c9bdccf739bd04fcfbbcbc907cbc68db6b
  | 6, 13 => 0xda8a8650da3857c4da33fc5cda11612cd9767695d9079b76d8db2d0ad8ac3b6bd8879016d7fb8f7bd7f56e8fd76065eed6d7c86fd6d34ab3d67e8103d6425badd60f57f3d605760ad5dcd35bd5bd946ad5988dbad48842b0d479908ad4624fadd42f64bed41e9489d3de1d0ad3a4eef8d3a0653cd346af1ed326ddcbd307a9dcd2d3fef8d29c0f67d2755cb5d232487ed1f8e2cbd1214657d091c35dd08f90fcd02b6f52d027d924d000bef7cff7f114cf22b663cf14043dcec96456cebec352ce604b23ce4ea788ce00b9e2cde9c803cdda7cc2cdd66c68cd798a05cd6ad7dfcd1b8a92cd1681e1ccf7497accb6957bcca6c8e3cc5da80ecc2be02acc1b0ff5
  | 6, 14 => 0xeb8dba33eb6cf0b7eb49ba49eb01a236eaf0f864eaac98e3eaa0bc4bea8405bbea1a1863ea175907ea073ad1e9bc24cae986d3dae96d36eae96011a0e952a116e90ef8a5e8e0fa4de8662453e811667be7c89d88e7772d12e73ce56ae6682895e5644e1ce4e4cce9e4aef668e49f1af2e45be74ce4094992e409467fe3b13dcae38a359fe2740191e248a4a2e23c15bbe2295a12e217c277e203c731e1aa805ae1576ba8e0c61494e06dc346e044b9c4dff99537dfd17646dfcddec6dfb4cb4cdfa5226edf493b83df3c9af7df3a5626df324ba1deb3e596de12dc87ddfe07f3ddf23f78ddce2fd3dcadea1cdc671644dc092a4edbcd1d99dba75039dab07c76
  | 6, 15 => 0xf8dff3a0f858090ef805289ff7752f97f6fa9de0f69a594bf64ea2b4f5fc69def5ed9718f5dee4f2f5dedc51f5c90212f524d58ef4f09268f4998b8ef4274364f38a0ecff387c12df3865203f36c9679f3680c83f365be03f335b9caf317d5d9f3122c0bf2dace1af2b4899cf262197af223e7ddf204620ef1f5756ef1bfa95ef1877026f1495063f0cd93c7f08f11adf0880acbf082e1b7f07958a5f06eca4bf03c0e65efb7e551efb3fbf0ef9917deef5f6455ef22fa13ef220aa9eec39c0feeb73f32eea13f70ee39d2dbee1be9e3edf8566dedef321bedc9fd5cedb2498ceda5f78bed2150faec99780eec8fe921ec7ef021ec779958ec23bed0ec21e3d9
  | 6, 16 => 0xffc30b05ff6a265dff512f3dfeae66dcfea561e8fdf4a2a0fdaefc54fdabab0afd95d71afd42c7fefd3e86ccfd206230fd005a90fcf71076fcef3451fc813e75fc22d006fc02cecffbbb6fcefa29bf5ffa118fd3fa0ec233f9e70d45f99e9bb1f98d09faf92c7b1d
  | 7, 0 => 0x8028ac807e24e0907d161db07c6446507a82b6207a1618d0749dc200748e96407477adc0743b832070b6e2706fbd0a906c99feb06c42574069abf9f0694c2350674bcee0630021d0620bd3c0612365d05f6b71805f350ed05eac08505dba0bf05cff7de05b2eac5059642920583d1110564e0a305640497053be41f0445ec040441dcb703fa650703afd08103a7a7ad03a5aea7037a645a036514f102e42d5302d338cd02c4fbd302bedba502ac58aa02a2564e028e4848025792470254fd1802210919021f224602119b4101f5c96901dfe0b301c75abc01b60d1501b19fba01991222015f4010011a424b0118105d00d6de4800d64fc3002100a5001528ba
  | 7, 1 => 0xe9a920a0e99c4a20e68f5ce0e66817f0e5684bd0e452b7a0e4468b30e39bb0b0e29a17e0e0a89540d7a66490d1a20270d11308e0d08541c0d0209980ce8d0e80cd020e50c95bc360c9328990c36437c0c3025590c1f09b30bbb79e90bb355150bac13d40b902f9c0b830a520b32932f0af31bda0af1588d0ae213d90acc9fe20a75aa570a42aebf0a3a77c00a2fbad00a2d480b0a2c36150a28d6d90a200d4a0a0eeb5709ebf6d8098a34cd097f4255097b206e097a53e009691cef09646595093090060924bfcf090775f8090422d808f4921f08f222b908c0586508a584ed089d8c4e0895d5190893b1490892ea830892763f086df8bb082470f70812e9d2
  | 7, 2 => 0x15bf0bfb15aaf6f515aa7bad159b56a61586e4e014c1c47914ab8778146b8672144e72bf1425a526141f8fdd13fda56313fad12613deb8c613a474e1138bc72e137791ab1357233a1344b669133bd6551332ca01132f5a0213285d6313133af7131100be12dd98a1128e86e21288b04612824bf112819f6112766d0912587a01122391de11e861ff11e1a20b11c9fc59119a205711967b201194d57e1182c6e911077ad910fafe6d10f5763010f31c58109959ad10987933108dfb00106e2b611056c74b1044ef60101855460fb19ba80f99453c0f8f22d10f6189e90f479a200f44efe30f44cae50f4449ac0ef66ecb0eeac9300edabba70ec207e20ebcc926
  | 7, 3 => 0x1bb8628c1bb5a1481bb028501ba9074c1b8f4bc21b8240731b7a5ef31b67bfdb1b5aa7ce1b23c71b1b01b5dc1adb9ef91ac426e21a939d131a7cb64b1a3dbafb1a28899f1a0397ba19f58fc019f32afc19f1274919e6935f19df8ffe19dee4d419b9c86819b45c24198525b4196c97d4196926bf194d07b4191d969219084dea18da7e6718917f94187627b318491a92183e41311834a23717ec8ed517d900ce17d58bc3178561bc1782610f1769b970176707ad1747ce401714a0de170706f516f1fadc16d2946816d0453016a7a1ad16a2410f16a0d74d167ebc1d16697583165644de162f48f2161b607615ef008615eae97115dd810b15d7940915c91828
  | 7, 4 => 0x2519ac8b250b030f25044d2724e23c6a24d5ba0324cb5a88246acbab246a0b8a2461748c245dbecd245478e6242a74e023fb2fc423e95a46237b121b23602ca323563470233bab0923324a3e232caf2422f803f722f49a1c2239762222272e9b222383cc221bd38f21701c682112506520b14afe20319d79202ee2f62016bee32013111e1ff874121fd910571fce16b31fc3edc11f99b2961f435ae21f0fd3db1f020d2d1eb95c831ea65d111e91e6ab1e740a581e6839451e30d5a21e191ea81e0807f01daf8ff81d7fe65b1d1f2a2e1d134ea11d0c61251cf35bee1cf060ab1cbc51791cab58431c9476741c8242da1c6ef0421c6686f61c1284641beeb521
  | 7, 5 => 0x2d81375d2d7eac952d20ce512d1146112cf517e02cd48a3e2ca651be2c35d6762c002f4b2beb7c8e2b93415e2b862f342b514b402b32a9b92b25410d2ae3339f2ada82fe2abf74ef2aafe6892a8854e22a7096fe2a5777212a20277c2a0d1f3529f1b85829ebfa5729e3b27629e2cd8729c95011298e4f5e29773b43290d7fca28f2496d28e13c0c28d427a828ac2b7e289b69732898a3ce2881188c2822a2ec27d7b59027c003a927bf8f03279dd7492780a5542773e4862726dd47270591c126c958ff26c65b7f26bea965269d048526822a1b2613f6fd25fb5ca025c7bf3b25c5d19325b7586925acd12e2583885025836aef2579079a25613c15255eaa50
  | 7, 6 => 0x34319318340e40b1340d29f03403b3df33c8045833b2c29e338929b9335a9b0e333e7c0333266cac331102a832f5b1f632dfb21b32b0148932a70117328d9d6532681bf4318eb2df31890730314b3006313082ac3107d3ae30fab30230f28d1230ec4ec230e763cc30bd2de230b123c5308ead5a304cf6a4302f8f99300ddcac300a04fb2ff00c9c2fe666d42fd90f922fb4080e2fa5ae472fa1adff2fa0d4092f8fd1372f775b232f6fddbc2f4cd03b2f3efb912f33f4072f2b863b2f2b004b2f2664432f1482242eee210f2eb4842b2ea3657f2ea15e5e2ea07b222e97f55d2e93b2902e80ed852e73ac012e675e002e2cb24b2e1f778a2e176a562ddbe4da
  | 7, 7 => 0x3a34dc653a1fbb5339c89caa399ed2723997355139737e1339424cbb39374a3b3928b26a38f9c63438f267cf38c17d2738c12eb938c0d1b038879a07383c8289382d8de5380acf4537c08b40378a07dd376a4f693741517d372e116b3722316636fc90e836f1a5a336ce802a36936f6836874aba368109a136727dff365b88e63651a62f3622fc1e35e7bfcb35d0dada35ac22d8359ae37e359077123588daac358231293578c84e3574f68835747c40354fafed354c0f9d3535d36d352c5e17351fe3e435017f8434f6108234ea9d8534d1c21a34c7ce2534c3851934b61f7934aeaf2434ae4d7b34a4da4f34641e84345ec74b345a1f893457b94234484942
  | 7, 8 => 0x424c735b42334ca541e6977c41d9382741cae4854166f9f74135f87b40e06b1a40d60fc540ccdda640ad8b1d40a8af4a4093cf9340811af04070448f40496947403aa2ec3fed531a3fbcee743f9820e43f8948a83f4ff09c3f313b653f23db193f0364cf3ef2c9303ee60e733ed8ed253e845f2a3e51fe3b3e4848ff3e435d163e1e88c03e0301fa3da22b0c3d9603653d927cff3d51cce33d35d18c3d32a8933d2718ad3d089ab23d084ce73ce794db3cd4cbae3cc98e253cc6e37d3c98651f3c6e3d413c6b388b3c5fea2a3c33c6be3c1234763be2d12f3bd23dc43bc75aa43b6671ed3b610bf53b587f643b4a71cb3b22fa393af81cdc3ad012f03aa0418d
  | 7, 9 => 0x4ab096b74a838c284a65bfe64a39d3684a2a36374a28be034a2231e449da573b49b6faac498e89f24988577f490997204904ab3748ecf76d48e2a8e8486b9cc54861424c4860daab485d290d4852601f4821a6fa47c2ddf3478ccd3c477294e6476e0a9b47224d9e46f3f1d646eeb86746da15bd46d4170346ba4825469a2a6c466cb1ec466217a94653b4374646e00c462ee210462698db45bd00e6459ded534591ff1b45750b404517335244bf6ebc44b0b53e448b58424488eff64487715b446609b6443b9bc643e12dec43b717d243a70ae54350b72e43327a6c43174d544314ce3a42fc4e1d42bfc82842a5c7fd42a5c751429bb67042856e2f4258c7cf
  | 7, 10 => 0x50c2405950b78e5a50982539508bf31550816807507c18da505fc9a25047ce89504385ab5037723c5013ea855011dd49500f9d4c500d7a314ff4b2674fc3f8c04f83d5dd4f24ab4d4f1c75a54ef8dc934ee29ddf4ee201a54ed160d14ec5bd954ebdb7684eabf50f4e8144a54e38bd404e3654854e35806b4e0a361e4dee85c84deb64974dc2f5fc4dae62e54da171e74d7c1ea04d3751584cd3f7294cd391e84cd1cbe04cba213e4ca53e9f4ca0b7c64c9ad3b34c8082cc4c7868574c4172b64c1e31e94bf1bf454bef9b8c4bc432324bb6a0f34bafb81c4b9c124d4b9779ef4b6d7f204b4ea58c4b4480574b2a997c4b237d8b4af0b99a4aee95694ad2e424
  | 7, 11 => 0x57106ce856f51c3656ed834756dc016156d8e1aa56c33a9c56c321db56713ef9566b8269563e867f5615950755fd7d2155eaa36555e8aa5f5588717055825803557784d65573349455590dfe5539a68b552ff24c550f9dbf55073dee54dd936354d46c4554d2808354bb1162548e179a548cc5b5547d82545478803b545f89a1545e03ba54573df8544a0d4d5410031f53994e205396465d538f338b534c3a7b532d5e12530dd69552fe543752f219fd52dfc42352aa721f5285773552750d585271f78f52368d0151e1ba9751db4f1a51cea8ce51c4dc1351c45c5651bb968e518a968b51488c135148472e51451f35511113d150fc017750f5259f50f4e59f
  | 7, 12 => 0x5edf85f55eb20b5c5e814dab5e64bd3a5e38d93b5e3446a55e1f89135dfe75a15df7a7385dc5b28a5d9e3cb25d6ed9405d0c7e285cff8ca15c90af7e5c8704475c85aa775c83831c5c7c04cf5c6ed33a5c5897345c46243c5bef74535b9966485b7701d05b6d297d5b10def85aef23a75aedf30a5ae30a1b5ab8a9c85aa92d0f5a910ab55a86b4fa5a757c235a6f97535a5c6f675a55be6c5a10311b5a06e3f659f818b359f1917d59c4b28559b332f5599470e7597460c8594c9aea591f80e6590e083a58fc5c9c58d3150158cb110658c2ef5958a0143c589b9a1a5880dd975874c9ef5861e5505830b881580aba2258039e4a57a282125718f8f75710d068
  | 7, 13 => 0x658d857565859ec16564da55655c4e5a655258d6652af4f5650c780064c17245649b75b96494341264818a936456de426438425e63ccff8763ccaf2163b72ebb639463226376351f6356820c634d4b7d632c349262f6d99a62e6278762bef85162bc2e5c62adb27b626c61f96245d479623a555d623567bb623465e0622d0e096212df8561fb068261f7222a61d9161e61d45f8761c7627361bad42a61b265a161b0ce8d6190c0de617a36ee616dfee361646dfb613212d361086872609ba7106069bee4605c2bfe6047e47b602bde886013f4556006ceba5ff7d54a5fa2262d5f66e6445f4c913f5f48864b5f3adfb35f2bf4dd5f243f245f16df6a5efb57cd
  | 7, 14 => 0x6c24c4ee6be1a7606ba8875c6b9513516b924d1e6b58ac7e6b3602b36b197d1b6b0901346aefe1a56ad97ffd6ac0491a6abf7fc56a96f4686a8d10a46a7bb2e16a6192b66a55e1356a53c4086a38ec4f6a26fe9269ef6d5469cae70769c27d7569c1909169be6e3d69bc6b26699d81266991695b69904ec96986998d697828dc6968b56d69548d2468ff83c268f8c50e68e6746468bee2ec68ab8eb6685a9ab668553aff6821e50d680c1f106803f4df67fda5b667e20fe067e16b2f67dc94e067d44f0c67c088236799124b67729a9d6722ad00670425a966ea28f066c18c79667cc29c6678e4496673126166653db96658320f65e93dc065c13f3c659a5792
  | 7, 15 => 0x73c0e222739f2b3973722950735d3d7c73596b977329c9f972bc21e472ade07b72ab5f4f72ab28e57280a271727f37757206812871fe46de71ee52ba71c6dce27173cdc671541dde7111fbdf70ddc1fe70daba8e70ac39d1708db2d5707dcbb8707202f170397887701370f86fef05cc6fd9346f6fc2e2136f9ad4d36f93c2616f6d0f5f6f658ee36f43ea976eaf552a6e9fdaee6e991aae6e8f07bc6e7696f56e6dbd796e393da86e1d09db6e0c2cba6dcdbbae6dbdca856d8b1a9a6d8386516d6cbf2a6d655e7c6d483b9b6d2cf7b16d2896db6d2479296cfba4ef6cee2f236cd1684b6cc76c076cb4bf456c7449096c6c74b46c6b07056c6767be6c4819aa
  | 7, 16 => 0x7c14e1757c08c4527bf919a77bbe961b7bac4d1a7ba844317b8055d47b7c8fb07b5f89e47b46cb957b43ed7d7b13c0fb7b103aa87b0dddf37afac6a87aef27367ae4f7e17ac28d1c7aa5bbb37a5ac6337a5716df7a3e2a5c7a372d217a2be2bb79f15f8f79bb57ff7976ef16795984b57955f1c478e4d74e78ba6f2e789de8b6788c2ff5786dfc597862d689785ddb1278249e1f7815606877c708b577c666a777af7d44774dfec777300fd376ad33d2763e9c9075c3c69675ab5e6b755497e57542c2f3753c1a057527fdbd74fb6bb774f8aee274f44fdf74e4177e74cc570674c6a80d7480d2477479da1c74653a047438a3987420f9767419a07b73c23b39
  | 7, 17 => 0x828ac9e3827719248261ddd8822e7366821c969e819c32b2817986fa81693022815a7dfc8128f3f38114214f810ac0a180b9b8ab809521478089938c808514b7806943d18067ff7380458e7c8032d8127fe08fc47fd996ed7fb1a60d7fa3b6a97f958e867f79fff47f6c93bd7f63ca097f516ba17f456aba7f34c9357f2d59fd7f295a5c7f1dbf9e7efd0f3a7eee8de77eb814087e9e811e7e98f4b87e7ba7e07e4c27237e1b01e17e151cff7dec58af7de5e2f37dbbec7d7db63e707d91ecac7d794dc07d6e9ad67d4a419d7d291a647cd4d7867cc4c3b07ca027e27c9f7e7c7c723b297c3f68397c2e85b57c2adfa07c1ebfe47c18d8f47c1554397c14f0b9
  | 7, 18 => 0x893c1e8189274b77891e422e891430ee8912711b88a97277889adff98869664f885bec33880cb50987f2185f87e29fff87dfb11687b698fb875e584e875926028744881886cebc6f86c00a4986bb989c869a8951867282b4865fd91e865a602686453eb9862496c9860fc65285eb68b785cf5b4385b5ab5185940efa858d28dd8574e55285721f6a8562cae28560afcf855114c485437c8085037d4084fc591b84f3169584e9fccf84e9995984d9170e84aa34ef84a52c198488066b845b963e84135e9583f73f8a83cbd3c083bf71ac83b31a7d839abc23838cae8a836650848349f349833c7e9483240ce48320ada883114e2f83079e2782e41c9182aa449a
  | 7, 19 => 0x901b86268ff96af68fbfa2c28fb464b68f8b65ae8f648a5d8f3d9c358f3124278f252a868f17c7668ef463db8eb931e08eb7253e8eb6e2ca8eb054938e032ec18dafd2568da5d4788d9ceb668d9225708d89f9518d7869e68d3891f38d1948828cd4b6298cbc9eed8cbc091e8cbb13f68c9493468c6c2dc88c6c29718c3afb688c2ffeaa8c08a97a8c0605448bc6104a8bc5ca3f8bc200e88ba50d7f8b9e40b78b90331e8b6a2f168b66f8ce8b5caf6a8b4e15358b3b80918b226ac38af2b52a8ac1d3288aadd7d88aa2abe88a8e51ef8a7a9db88a4ff1528a3238b68a1656d289dd480289c21aea89947873897d0b8e8968bee9896394598952d794894e9e1a
  | 7, 20 => 0x9861c14d9836ef26980f33cf97b237599773f4429770af1097680ef19754ba5197533a5d974a5a399709d55196fce5c696d1447a969c8921967edfc89677bd2a964c72dd95e626af95e4b78a95dce18f95d6492b95c7433b957a19a99553881e954c91e49531caaf952f9fbe952250039512b285949410e39475b1e394669d529437159c941590a7940a32c993d352ba93ba148c938b73e2937ec4bf9353153f9338b79e93384e8a9336f6349315d86792fb6e8992c3a31a92b178be9296efa99295b59292646ea3920028c091fddc5f91d7069f91cf0a4291af22ec9180cfe5915a2b24912b520790f46bf390f420099061903f90570904903d90e9901bee02
  | 7, 21 => 0x9e7b41be9e7a94da9e6f30de9e59eb029e56811f9e4ff7719e3bb3879e04d2e49dfc23f69dd23f489daa7bcd9d84f13b9d2fe6949d1c0c8f9d17cb689d14bd429d10518f9d0216479cf729b79cc380299c9eb18e9c926e6c9c7303149c70710d9c6d66999c6395789c542e1a9c464a4e9c1c128c9c13384c9c0945a09c029e899b9c0f759b751e6d9b73afa39b6f9ad19b65def89b5572649b4d69079b27740c9af3a5179aeb76b19ae20b659aac9e129aa70c819a7f96a99a759f419a67f3379a4707359a43ff869a31aaa69a0f174799e89b4f9996391b998af42a99613532995d02aa992e20c8990ffb6b990e95b298fd6fd798a4197098a20661986f7447
  | 7, 22 => 0xa5f4419aa5ed5ad3a5d0888ea57de989a5662b67a538fed3a5375be3a51841d6a4f8261fa4c1447ba489614ca4860210a4255465a406231da3b74bbea3a12717a39c9fa5a381eb06a3731f65a3633449a362e6c5a34f05c0a32d150fa319a0d0a307e057a2d58b6ca2b5440aa29f09e9a28a69a4a26ac316a24ec56ea214873fa1c22db6a1a4abb3a18ed7a9a168869ea13bd84ba10e7670a0fdb8f1a0fb542da0a58af5a098813da08f5b06a08d4ee5a07a6a93a0787c23a06bbb55a06a0ba9a05bb1f0a03a73baa0230024a01eb416a014be79a010042b9fe8dfc29fe0fc489fb5551a9f8a2bb69f7bf9f09f67cab99f643e339f2debc79f0d48339ed62931
  | 7, 23 => 0xac8bb181ac6ef2e4ac08d977abf3a657abd61055abc39777ab7b52adab738d99ab6c3fdbab65e7feab645cefab42c7e3ab17e77bab0b474dab0ab08eaacb1119aa9e82cdaa83bb48aa82d705aa76a33baa6baa8baa4f8b80aa4ba25eaa36d687aa25f412aa0f9412aa0ec6dfa9f79a66a9e57dcaa9bbc6a1a9a3d60da9925c3da9907e58a9744f92a95eb75da9536d8da944cd73a90a17cfa8fbc35ba8f48efea8d0e661a8d05791a8a22233a86f31f2a866c8e8a84315e6a82e2574a8255610a7b2d288a76b4f4da76199bca75d1072a7376a35a7352dc1a7157c3ba7070867a6fce6a9a6e386d1a6a8e286a697cd48a68d0905a6768364a64b8413a600dd48
  | 7, 24 => 0xb4265a72b42330e2b4122ae2b3f1b570b3842a74b35aefa8b345a3a5b33dffa7b3129c5ab2f698f4b2cbded0b2a645c9b26d30a4b26a3914b203ae37b1f1e989b1ea3e9eb1b80fbab1a60c98b1a525d5b1918fb0b177d426b1345958b12564b4b0e12fb9b0e0351cb08e6291b0846c9fb0772feeb04fd04ab03e1077b03b1c5fb025e83aafe9653dafa72fb9afa392a4af6a54ceaf66dbefaf56166aaf104883aee9412bae8466bdae7a07f8ae49084eae45eeb5ae31a2f6ae288fb8ae2434e6adf95653adf473f8addc392fadd4bce2adbb5be8ada685f3ad9e7681ad70662ead6cb7a6ad5e09e2ad100b4fad09eef0acbf819aacbdc9beacb73a25ac9cf682
  | 7, 25 => 0xbae1aa12baa8cd21ba47a138ba26d3d4b9dd9279b9c6ad7bb99b2aaeb99006a1b95bf854b954389eb93c22e9b9008a16b8fa157bb8f64ab0b8db78a7b8b4c543b8a23c8fb860db88b83cd25bb81c86e6b802dc33b7fafb32b7dd1192b7d2bcfab7d15970b7d0812db7bcc975b7bc432ab78bd479b77e2effb749d50ab7401fceb738c55db737b8cab73008afb72bfc32b7041acdb6fad8c9b6db8a70b6bfb898b6af85aab697fa68b667ccb8b65c093db657f013b63e8ff7b6142983b60754e6b5e0fc76b5ca4c10b5c668b8b5a15830b5902909b5630f5ab55d8008b554a760b539d552b4f0c84ab4ef7ac0b4cd0567b47bed3ab4660b32b43d5ea9b438c1c8
  | 7, 26 => 0xc29ab5b4c26e9b1ec23da4f7c22b236ac1fd94bec1ddd08bc1a671b8c157bd32c13dbec6c13d0596c11b76cfc11a504dc11499b9c10c93d2c10593c9c1009540c0e8f7f2c0c437dac0a7fd53c091d8acc053985ac02871dec00bc7c9bfe09626bfd50102bf9fe90cbf8fc338bf654938bf653cc4bf54dca4bf4b8b06bf1361a9bedf663abea58f36bea2b086be9f0fa5be159bfbbe14a030be04ba19bdfcbc5bbd88ba3fbd5c6ceabd569d44bd48adb8bd2dda18bd24638bbcf80b4bbca06b93bc8cd216bc7ca571bc6f13e9bc4e049dbbf2c6b6bbe6e79bbbd2150cbbc7133abbbb2494bb6d93c2bb49c479bb35131dbb2d697cbb06d224bb067030baeab319
  | 7, 27 => 0xc9f8ee7ac9f3d846c9e8e892c9d4865ac9bea0fbc9bc3cfac9875b42c966dd57c8f6461cc8da031cc8a12376c878a6aac84bbe41c8357a45c7f7b09dc7e9e8bbc7e69b45c7e4a5b2c7dd2a26c7d4609cc7c6f986c7b58e37c75da8f3c722c4afc7190b10c7020cedc6d9a3e1c6c56d80c6c15cbbc6b20031c69e7be3c686c8f2c673f56fc66c1ee5c643fae9c5f8d762c5f87b2fc5c197f6c5a7dcd0c53ef78bc53eb494c53b428bc5108671c4f17c22c4e571b1c4bc0901c49e2c96c46975e9c45b15b3c4437fc9c43bc065c409f2dec38bd864c3827a75c373b4afc368bb42c3677ff5c356ce49c353aa7fc3248b03c31db646c2ef53cbc2daf057c2aff3c5
  | 7, 28 => 0xd1aafba8d16ca0bed1566dadd12a5b15d113e0a9d0f8af51d0cfa936d06fa9abd06f0e94d062548ed01ff44ad019e8fdd008a737d00843b7d000bef7cffc6687cfbaf8aacfb6afd6cf934f04cf73c5f6cf6baa1bcf65523ecf635938cf5eaabbcf45dfa8cf0b150dcf011618cef553f0cee27a34ce87419dce846d20ce6b659dce6b0b63ce07748ecdfbffc3cd66305ecd52d7cdcd18a10acd083060cce6e03eccc52a17ccaa53e1cc7a28d9cc684041cc5e9a47cc5b0663cc2a050dcbe8bc9bcbb2a048cb8dade3cb7d8f0bcb7d4e04cb498a6fcb3f63a8cb349801cb071bbecafc3a61caefaad7caaa21dbca826d5aca802be9ca537f57ca04774eca011952
  | 7, 29 => 0xd823951fd80e38fad7f219efd7f17e9ad7a9a45ed79a1cd0d7899138d779247ad7560820d719f753d71460e3d7023ebed6e2b88bd6e1497fd6ca8d5ed6bfd06ed6bcc221d6827ea1d61a4d78d61601e3d5e6dcbdd5dcd35bd5ce9639d5a576d8d59f3171d595324fd57f7a4cd5429448d53da99cd51552b6d4f26931d4f0f799d4a81675d499a52ad466f399d43a869fd4244a37d40806fed3e072c1d3d3e2c2d3ccb0abd3c5c492d3a8e0f7d3a2fce4d3a103ded39eec29d3571d07d338bdb8d3265b1ad321e6aed31e59f0d2f274dfd2d200f6d299adc0d28c47b6d28ab91cd281ea23d2598addd248728ed24558f5d2367bb5d207a687d1f8e2cbd1bac628
  | 7, 30 => 0xdf85cadedf739b43df21d78fdf138139df0bc77bdee561b0dee4c313deb1fadbde9849e3de83f433de5a11f7de5592d8de49630fde486e55ddfe994cddea6151dd8b140bdd7f7a91dd611bc8dcf61870dcf0d390dcc9e4eedcc2d6ebdc891dc9dc240b61dc15be7adc0d1a39dc0b8b92dbf79041dbb6cf20dbb4097bdbaaaeb5dba270bddb94eee6db451188db41ab40db3dab48db24685edaf3b57ddaf1b18fdadbdb6bda526aa6da40191ed9fde2d5d9edc432d9c9b650d9ae803cd9a880d6d98f9349d95b81d6d95b6233d959f241d94ccfb0d9393f92d8ed77f0d8ed43cdd8e13740d8c3bfbfd8b7b395d8ac13ecd877f384d85670a3d850b544d8326b5d
  | 7, 31 => 0xe7253829e71705cde710659ae6f3b19ae6e489dbe6d3c175e6cd35a2e6c8900fe6abe450e67f8be1e65bb776e6417406e6371234e62c6855e626c786e61117a3e60d5684e5f93c5de5dd1d52e59d96b3e58c86f0e5644b83e5465ba0e53c6fd6e5069ed2e504fe09e4e86232e4a63fcce4966ad9e46f9d76e448279ee437c9cfe423395be41b85bfe414a759e3f2b4c2e3bdf28ce3aa1307e38f2d78e37f5dabe3413b2fe3120365e3106e12e2f73a11e29557f5e27552aee26835e8e244b55ee1f74cd8e1edd638e197c5cbe1560784e1309fe6e11c54f4e11162d4e10c9b80e107e125e0b0df6ee04d6edde0448e40dfec8c63dfb96348dfa83d6ddf9edeb8
  | 7, 32 => 0xef335fc1ef0536cdeeea3911eeb4623aeea77877eea09446ee894606ee33f0d4edf34286edf00c4cede237cbed7dc820ed7b3b92ed25ffc0ecfead04ecf958ccec99ef6dec6e369fec489e51ec1226f1ec0546f3ebeee4e2ebe7c1c2ebe60585ebdf6cefeba52384eba2ffb4eb9e1ad9eb944ea9eb7e1f2aeb406b8feb222eefea9c8c53ea5d0618ea51b237e9dfffc4e9a74710e99fd577e9942c9ce984f115e9840b59e95d0505e93d90ece93b0ce9e935373ae9060583e8cf8ba4e8c459f6e8bab8e2e8a202a5e8905c35e885e39ae85a7ff3e8434d89e8391ceae82b1c81e818f2fae803d04be7d82b47e7731eefe75621b1e74840b9e73bd743e72fa73b
  | 7, 33 => 0xf6085d71f5f16f3af5e05daef5b4f1e4f57ec026f5742d7cf5420971f5373f08f4f34cebf4f0f076f4d0f0ecf4c930adf4a423e9f4782ca3f43f0545f4081177f3fbd0c7f3ee0630f3c07b72f3a8a818f3733036f36d449cf308e7daf2d5a96bf2b6ecdff2a2d6cff2964195f280ddebf27b317ef25261f5f21bf636f1fe0360f1c9ade8f195bf85f18ea91ff1784439f16df488f15f3f41f1476d5df1411580f1391daef136cbbdf12a526bf0f73096f0d31038f0c8ada0f0c49457f0be3d76f0baa007f0799319f06840fef064dccbf05e0487f047ce9cf0296f4defb3174fefa50aa1efa2a6e3ef9c82b7ef95be8def8dd091ef8bcdfbef82c92eef57b8fa
  | 7, 34 => 0xfd373359fd1c2388fcfad091fcf71076fcecae0dfcc3aa8ffc927bdafc8bca0cfc20dd5afc0462fafc02cecffbdefb6afbdae3c7fbcde18afbb45d77fbb3721efb9bbf1ffb88fb78fb50f6a5fb26bad0fb185e60fb10699bfaf455a0facfb439fac3d065fa0187f4f9f779d9f9c5922bf9c44b15f99e9bb1f9611aa0f9552142f93a5051f92dd199f9158fc7f914bcf6f8de78e2f8d86693f8bdf346f8ad64c8f8810701f8599129f848f742f82e5cddf82ca004f82530ccf81aa65df7ef4ae1f7c43d1bf79cbb55f79bf89cf795dc06f7712f20f768559bf75b3d8ef7568747f74e09e2f6e10719f6d37512f6a9cb55f66671a5f6603206f64f4555f60f61a4
  | 7, 35 => 0xffff0634fffd9e4bffaa18f5ff945926ff926020ff86098aff48690dff46578cff3d1588ff0b0139febfc87dfe770e46fe69f639fe64aba8fe534461fe3cc758fe24198cfe124f86fe0f2c7bfdfd4d15fdf6a660fdf0164bfdeaed64fdb3f8dffd9d02e8
  | 8, 0 => 0x147387c814445611140ddc32134220d912b5374512a036a6128177ed126ac74e116ab8e3116093e1111d5c611106cdc710af5719109989db107ac064106602d21044ef600f970d4b0f52f7e70f1c517e0ecd7e060eccb7400eb2ba8a0e9187990db3a33c0d4c5b2b0d359d660d2e3d660d2c2e290cda57470cd4669f0c5bdf350c041eab0bedd9ed0b8bbf6b0b198ec00af1fed60ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a710907828d08cb2a35082f241e0801277907f0d0240769545207540f0806d33f7405c078cc0544cdf604e56c6204be9b5d0499b2c10402104d038f05d202c7e1c6020fff7e01c0cf2f01737d88007bfa2a002f4827
  | 8, 1 => 0x268e2ccc2595651925029ba3250036df24ba3ed6249d63ef2492319723fc0e4423d4986c23937e852358f6eb22f2b39022d42c942209c14921b4474221a9023c2136416c20bd10b41fbe639e1f96edc61f505e561eb180c41eaec2be1dbf2e791da0f8bb1d42c60e1d22f2e51cc1ea541c7f660e1c3bd1d81c1a73291c1160c61c02e4e51b9b06e31b54b30e1b36540e1ad3e37a1a6beff41a52295d1a51558f1a28899f19edd2a919b15e68196926bf194d07b418bc18ae18b98c201867ad141803566017c02815179ba5681773f9151742223f1741648716ff67ae16c885cc167ebc1d167506e115dadce1159b56a6155b070714c25be7147be17a14755aa7
  | 8, 2 => 0x3e0da1cd3d9f9c853d9cd9ed3d084ce73ce7d84a3cd4cbae3cc117773c8ae61d3c79d3023c5cd0913c394efb3bcc4b8e3b9517d93b6b92a33aefec363a2919be39a4d20d382614fb380b1a5e37a8b67b37a1d1e4376a4f6936ce802a36aa157736209e153578c84e356e0b5e356a86a33567276734bd92e33463105d33c0c90033ac49493354954533513a6032db8bcc3265f7993263f9b831c32ec331b30d7c315f0dca313507a630c2219f30a33131307f0a6530797d6f30452eee3002663c2ff1212a2f21b87a2ee5f83b2eb8b4e82cf45da32c9d909e2c33b3742b5379482b3beed92ad2a9b42aa9504829e93d17293de185292e66d927a4a97826c74c06
  | 8, 3 => 0x552f3dc754bb11625400b90d53fc1e2653d9433553ad13b652d41b9452bef5e252b2351452652dd55111b38450c1bb7d50ba5f8b509f8ca3509cfade5046c44250429db54fed6a864fc5f4ae4f4e6d214ed13bb34dcff4e94d476b1d4d2e4be94cae6cf64c8d80f44c50a0f34bba97004b550f714b43cfa04b36c4a04a93910d4a0c99e049e5240848be36e947c093684716cec646f3f1d646e757da46cd9c5045d1eda1455fb1d04541e84844aae86243fdcee443ee7c4343cfd02243a4cbbe43876b20434d744142a809fe424b4c73414c6349412582f040fd5c8940f62fdf409e34a4400015073fc0243e3f521ef63eca17bc3eb72f933eb5e2393e518b85
  | 8, 4 => 0x6a0e5a806999900369904ec96986998d69415288690b81846874221a685bd80f67af13ba67a98919679e3ab8679b211f67108e52664b1a33655e0be1655be55d6430b85d63ff7f4763e020e4637ad31763716914636bde73630363cc62a89ff7626c61f9620d6f8d61fe340661b0ce8d619f6a456131850560f5b64260c081b760965ffb608a602b606aaea5603fd01260364b426001d5a75fecffb25ebd6c475e4f53365e471a635c6ed33a5bf8a09c5b8b47325b8a9b545b7badac5b1760205ab5abb15a9a336259bf3e1359428c4e58bcfd2358652e3d57c46348572b3dcc56a65876567ab1f4562852a055fdc57d55e7a0d655da718055a96084555e780a
  | 8, 5 => 0x7db0481d7cc8e7197c3a52057b9abeb87b4367897b3302f57ae964887ac297f57ab727867a9238007a5ac6337a51c30479fc07f67985c097794886ac78e4f5a278d7caf178ba6f2e779b444e770282c076e1ad9c76b73a4776abcfae7663a7c6764401fc75a33707759045d87584e273749a204b745985b3742c1b03740279ad73f742fa73a4843a739f2b397391a15173793d24733d135672675a3b724ff73c719204c571801e44712a2db9708219686fef2b266f9675c96f321f156f1f7e7a6ee55b736ea16f056e8f07bc6e3ca8b56d97aec66d42739e6d16df326cd46e566bf5ec266bf2d3266bbf6b7e6b58cb236afb3f026af4746f6aeac5db6a866f27
  | 8, 6 => 0x92e1305c92427637923c767591ffdd07917f8e9790dec3a290c13cd3903af60b8faa1b9f8f95124e8e6a85208e349d828dfd48df8d8425078d4f66ca8cac4f718c5ba5cf8c27a7848b9a7c8c8b3625d88b33f1af89bf9e398969c355895dd9a18911bc2488f2ca4188c8f86088a3b6dc87abe57287a84624877f470c86bb27768646d6de861a5c8185e77d9d85cf5b4385b3ccb1857f3777855c728484d2c17584d0ab2d8402ce3784013fe783b31a7d836a9b7e83490ab082fc9636824f20f6824ebd768201726981f4635f81a9d2f781a2fbbd813bcdaf8128f3f38124f5e7811ec7de8112770580b185228077f719804dee4d7ed5e67c7e67abc27dc3c7c3
  | 8, 7 => 0xa7420870a7376a35a6ea9da8a6bea662a64e8b36a643b4c5a61c3eeda5ef21d7a54e664ba4c92733a3dc3944a3bebdf8a3ac4ce7a304b735a2729855a1eb8460a1a94993a184c90da156df12a08ce91fa07a6a93a039bc45a022680c9f9b20929f36c9de9ee8568d9e9b8e0a9e34edaf9deb9d439de979739ddb52d89dc6e8679d717a869c6b500d9bed4a379bea8a5f9bca85189b87d20b9b4c7f429b237b579b0132a19a8d182a9a80d3c49a02cdee999e3acc9839f57d97b3be8397aac54297a2ad889790a9e0964fc4fc960bbbd995cb9afe95a70165959b5dd2958aec45956af0e49542aab194ffe11f94dbd1b49492ddb294213f90941af69193a06ffc
  | 8, 8 => 0xbc41653bbc327097bb553d6fbb389c78bb32f41dbab4727abaa031c9ba6f74b5ba322c81ba2b822db9eea521b981579cb96ac126b940c30cb93140c9b8db3bf4b7f96484b7acf0edb7aa7e56b7794bf6b750509fb68c65c3b5f481dbb5ec2866b5e0fc76b5611d4db51da5ecb4659c05b3ef6d88b399a266b35ff266b1d8d9dfb19e29acb1838f47b1447d4bb141b29ab0bd8805b0b06ff8b0316723afe37ca7af99e6ccaf359018af0a244eae9fb3e9ae6ff2a8adb8d1c0ada97aa9abf80939aba7945fab858806ab75d046ab7128a0ab1ee052aa7319c3a96bd003a9536d8da92e1f67a8fdcabba8fa3d0ba8f48ae1a8dc75baa8aceb64a888922ba7de7870
  | 8, 9 => 0xd189d4a1d118e234d0bc3a17d0774f61cedaf033ceca0d03ceb7c1d8ce904c00ce63f497ce16f6e3cdc8ba32cd52d7cdcccd458fcca5cfb7cc3c097fcc39a4bbcbd6d1cbcbcb9f73cb884e68cb78c448cb41d630cad7f953ca8c625dca1e5d15c9ad816cc98e47ffc92fe007c8bac5fac88323f1c8357a45c7abb727c77d5d96c74aa3c2c6dc9e7ac6b20031c6457565c629c73fc5eaeea0c58557c3c5825014c5742e9cc52d073fc5164b1ec492f2f4c41fa15ac3827a75c3753fb4c2d474bfc1ad5ec7c18ac36bc08ae272c0701b3dc060a091c0510313c016ba9bbfd6d0e9bf75efa6bf488357be769f18be2c3e52be01f3a8bdf9dc12bd541193bd15572d
  | 8, 10 => 0xeace13c6eaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9430aa7e892c0b4e7baf5ffe78c552be7311744e7125d9fe6c3db03e6a45857e6918e0be62388c3e5685c65e47a7377e4386609e3412cc1e286305de27df1c3e2760958e2182b15e1edd638e1d64af6e1c02f6ee03fa7b4df1b03fddeae0fc1de7c5035de139a83ddce86eeddae2572dcf66048dbff73e2db7c6105db27b5cbdae1e332da8a437ada70651bda067d68da025fd3d9e2caf7d99ad6ebd7fdd228d7ca020fd7c1c93cd753c3f4d749a837d71460e3d6a4388cd676da41d519e096d5053b33d48d31c6d428db12d3f99519d3f12e28d3ba0645d358ca24d277431ed23eabb7d20f18d0
  | 8, 11 => 0xfee14d72feceb7ccfe87aae0fe64aba8fe09dc14fd373359fc68aba3fbadfa39fba0a51cfb8cf931fb25dc2ffb1f7172fabb6945fab21684faa3a2ccf8437cc5f8037aa5f7a272fef779aaaaf6b22f67f687dafdf63e7977f542c7dcf4da989ff4c886ecf4643038f3c7c4c5f38a0ecff31b7ab4f2dc4118f29bf981f24622c7f1de1c4af1dccc71f1af9c79f198da04f179c596f13196a3f029aa86efdc7d24eee28738eeca28f2eeb98278ee18b783edacebaceda087bded71f1d3ed6973f8ed070007ed03ec8becf3ebfdeccf062fec9f0221ec85e6b5ec7b5624ec663512ec58a0dbec4ae460ebe13684eb7d2b56eb500845eb1c83beeade399aeacf38b1
  | 8, 12 => 0xff89d50dff257e59ff123350fee73185
  | 9, 0 => 0xfe971ab2f9554771f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa5d0888ea4234630a0e187958302b3d677cbd18269904ec962a89ff75d017f515b40b6ca4e31041e46d9577144efaef6448b58423ba45360358f846f1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x14203c84341631501400c0290869828018443402300000000018a2040060544434c0000a0a88869800010800806304e421a0301c80a0061115300c000000000010808000042006203001aaa2a106060000000000004000000003081000855210d305e421aa018a80a06069484350158a0d29086a02800995110d30000000000000040061548434c1400c221a60180000c15110d3000000000004204006110d100c00000d29086982801844340e30000000821024049d6110d101000000000020080a65805110d400
  | 1 => 0x84080406c56210d009014006ca10031820018843406305e421a0100c80bc843402039014000d1aa84182521805150d405002100b20a608000010800880fb28002c80a020001a5110d30062b108a98080a00000002044080020a8886980000d541508304e030aa421a80bd92001620501000a2280869800010850105304e42326000c80a0000000100408000000005081764c0058c1405000000000c2020041508008c10006ca10011820018843402305ec9000b10280a02069484350179086a8042a02801805110d300
  | 2 => 0x868044000040500018c1000ca18a01182800020181230400000000000000000105048810000018260100000005050820300000a420040800464d4008c14004092a011820001a500853050021a0101c60a0060085038c14006002c609828018051508304000000301440800000163008000040a9086982800005110d200000002a0044000043402018c140000000030818001a50085304003004281460a000010d300800000020a01102001805150d305000002000c400000000000000f908c98001202800c55210d305
  | 3 => 0x132208246080065480008c10004080c09182000800588130400102a020a6080043402028c1400001aa841018009935002305000000b10240800000d4008800004c80409182000000500a2040000c0501c60a000000204881000c422a6018280019058c530500182a421a60a00304c0018c140064990031828000000108103000000101c4000060115214c1000c421a07182800990080a3040000000000008000001642080c004c828051820000000002103000000b21a400000010800881000c028a641828001905885304
  | 4 => 0x328208146080025494008c14006a9a801182801193200230500000628804000000816434c14004c82c409820000032002205003006a90a60a00600c5038c14000c82c829820000045406200000000100c4000000015018800000002c20100000020180a3040000082a104080052540414c10000021a07100000190588530500102a010a6080026416104c10000302c869828008005881305000008400c40800000150388000000000030830010d31402305000000000420c0020480008c1000c010a091820009900806304
  | 5 => 0x1024000c60a0031416434c14008c82c40982801455210d305000006a00440a0042508008c10000021009102001942140230500000010144080000006048810002c9a8011828010925402304000000000000c0020480018c1000c010a05182000991040a3040022a0301460a0020406028c10000d280629828019421402304002326000460a0006814028c1000001aa841020011550085304000004a9884000006940414c1000609aa01182800000000e10200000000802060046481018c1000c0a90869828000202812304
  | 6 => 0x1926400460a0065508008c1000030280518200000454c42000021a0301c60a0025509008c10008c90a01182001190588530500000840824060000140434800000000000002801193200630500000840824080043540314c14008c828051828001925002304001b28a0046080000806038c14004a9282098200188434413050022a0101460a00464c0018c1400ca20a011820000035402200003006281460a000010d018800004280409182000000180e20000000869824000040016404c10000021a201000000000002100
  | 7 => 0x2a8044000020402048c10004c82c82982001415210d305000006400c40a0000040038800004c882401820000000000007001320b2026080016514008c10008680c05182800004140a20400000a018a40000000c0008800000029282902000800080630400000a0a1a40000454c5320c14000002c429020011545002304000040301460a0043540214c1400002908690280180414123040021a0b18a60a00000c003880000a0a804298200000454c02000000020880400000080a038c14008a98a60182800850080a304
  | 8 => 0x1c20000000020288140001028051820009810402304002324a8046080042402018c10000018a64102801804140a3040030a409006080026455008c10004a90a011820000051508203000000b2104080000101420810000021a20900000852000230400000a01884000026540414c1000408040518200109420063040030284804608000014041481000428280518200000314c42000021a6281460a0021495008c1000030140918200000300062000012a4a0046080026514008c1000c090a011820008100806304
  | 9 => 0xb10240a00000020188100000028071028000043481205000004a80440a000011502881400000820910200000434c520500000a2a1a40a0000002038814000002c429028000025441205000006480c40a00000c5008814000022a429020000000040100000006000c40a0000095008810000018203100000002048020500000a29024080000016434814000022a209020000000006100000000020a208000010d02881400000aa01102000002040620400000001802000000000434400000000009082000004340e205
  | 10 => 0x1822000000000104400000000c05102800001040220400000808144080000109018810000010a0510280000454c820500000428244080000081048810000018a071028000040002204000006a90240a000000002840c0000100011028000002812204000008000c4080000080018810000021a0310280000454c0205000000501c40a000000603881400000aa0110280000500c52050000084a1040800000c502881400001826010280000214022040000080a0040800000c9320814000021a01102800000500a205
  | 11 => 0xb0824080000094008810000020209102000003040220500000a2a1040800000c0008814000018a601028000015500204000000b18240a0000000028410000008207102800002140a204000006480440a0000055200814000010205102000005008520400000429024080000109104810000008201102800003040a20500000a0a1a40a00000810288140000212011020000050085205000000100c40a000005520081000001000110200000000c5100000004090040800000410288140000000840820000045481204
  | 12 => 0x829024080000081038814000000064082800001040a204000002081c40000000d5214814000010a011028000005905204000006a88240a00000c1018814000021a609028000040481204000004290040a00000c1038814000010a4010200000514c820500000a099040a0000081008810000002c809020000025002205000000b18a40a00001010088100000000800820000045402204000000b08240a00000d5008814000021a20902800002140e205000008080c40800000810088140000000620800000025441204
  | 13 => 0x10a20a00000000384140000000010820000000002105000000008220a0000000018414000000003082000004048520400000208044000000081104810000018207100000003100220000000209004080000149404810000018a01100000000500e20000000a0a10408000004101880000000280310000000450022040000000024206000009410481000000aa601028000043485205000000a0244080000105400810000010003102800003040220000000a090a40800000810188140000080011000000000101104
  | 14 => 0x85104000000010020a000000042441000000008688280000000c5105000000010220a000000020041000000000508280000000c11050000000082208000000030041400000004088200000000c9105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x406010000c0001010080200
  | 5, 0 => 0xb8581e150904824140084c240602044161007838160b0681c180b050241007030100a04
  | 5, 1 => 0x609c4c25120582a09118882a0b048503e1b108803e1e088742a1c0b06c3419008303014
  | 5, 2 => 0x48505a2c148ac18160903034011503018120b0681229060802e150d89c0217038541828
  | 5, 3 => 0x78300e150d8d0181603810562c198303811060c8383106078600c178b8221c0c8880a05
  | 5, 4 => 0x70704e1f0602c74341487c422a0284872271a01412261c0dc6c120d8144e01150703835
  | 5, 5 => 0x1a81474040a8f846200687424040a8305c01058704e120384468270a8c87a3c028147636
  | 5, 6 => 0x41242208bc54090d8a06c0e1b100683f
  | 6, 0 => 0x2909c02510901ca04f201389a4c1b02c804c25890484a139249001239188a0b220dc0243
  | 6, 1 => 0x200d0c6623084428600097cbc422e964780b2e16cb45925960984e13848ae4c2b154a853
  | 6, 2 => 0x391c44e7037990dc4b369b00e6b351a4ce07341302a4c0099c986413998ca0125048c83c
  | 6, 3 => 0x5930c87e3e9f0e67b0a9e8f27815010b824321dcec27261b01675338f09874398488467
  | 6, 4 => 0x309d04e4e0902cc886360590a0b349e422842604848833889d04712a131026309200fe27
  | 6, 5 => 0x478411c6c120140e052f82d1a8c45848f469452242a150a8488e644418c140b3a1910e3d
  | 6, 6 => 0x4f85526122ba78989d4e26cc89a0204532981e2352e964a8f0929449a112491202404836
  | 6, 7 => 0x24931541554aa02a86320494e272602cd8a605a9548154794402a35119d42a03382c9872
  | 6, 8 => 0x588900e64582bc36ae56a182471090046ca708ab0d8080a9182a0155948786b120542a64
  | 6, 9 => 0x5aafcd8be5eaf014bb05a35748d13a6572153b2e16e4047a186001092d96a4613ad166b2
  | 6, 10 => 0x8f18a402e130da462031048070203016c30384112c226188c8054a1b048c10212134c0
  | 6, 11 => 0x6632c486f539b0164d1201c2ac1061d89e0b2bb2cc8ca3998992786431c780b631903611
  | 6, 12 => 0x4985414420b0b002d22602c80d143b2c22d02c89cb6012633c24052602cc4ce093342a12
  | 6, 13 => 0x2804c80c6b1b18c49578904e7605848c88d38b44164c3ab555e3c323509247699304e1b
  | 6, 14 => 0x441a5b6613234816da261d9400c60849b2c6331e424161e8f18c76092e900546c35ce412
  | 6, 15 => 0x70b8120862613038405b854c0670d8042a573523c32df3cb794e4026374e42434b709205
  | 6, 16 => 0xabb1524b693add415093a4f81172048d4e873b98783c2628dca4c1e255b86e7238c24e2
  | 6, 17 => 0xabc98cf1438048488783bdaaee7699024cc05849c8050909024183823ccee22496c0edb
  | 6, 18 => 0x1810158b679b99d41632131d01100add7eaf2f85422670a89d02e709004921267345245f
  | 6, 19 => 0x613dd1e494004820f6151184ef30abd40a0b26090803c1b3d1e61c2611824923ab708415
  | 6, 20 => 0x29442a697e068ec426f06d920c0604824fb0a900b6fa7225080127ca0478f84282d640b
  | 6, 21 => 0x1e1bd287e2b1742a0b7536dfcfd7125524cf7d0d098f50802c4e262d8318c6762190244b
  | 6, 22 => 0x5a5206692340970156a188481b26404e22544c002a126e06df65b41804020b03bfd5a8f
  | 6, 23 => 0x89024403241c98780092208277213080bc8309c9827811c414e64d2fe0b04479316c4c
  | 6, 24 => 0xa82d9c7685918864934981ac1c34830784b281ae15096220c80b3060500e151389210ca
  | 6, 25 => 0x7228c388c36091125f0a84a0e1226a50d4e886179de050e188c8150e1309e66189b0c80c
  | 6, 26 => 0x881c57d0f3904a1c154ba59804c1e0451ed165845ea0b7e434d2a40590024874881e06ec
  | 6, 27 => 0x8984a24562c1700a8709350b25b5797d7b1140930ce910a8f022e94f2755e497721c244c
  | 6, 28 => 0x7b04880b76545178ab7119c3824361c51e0705c480227091b0a4696fb855e402f9ac0e4c
  | 6, 29 => 0x5aba57ce33101c0a70363602b0c8b854d3165b2c9d6012481df8a146b99c915690702b0a
  | 6, 30 => 0x59d416b62046c363c65a0c365b440a8e2128d270988f8c8482a7950c1416a93384a300b
  | 6, 31 => 0x92002215293454c012006c4e5f3997cc8c7278d098cc3218d967922054e2d20582d526d
  | 6, 32 => 0x24d137b8e3a730386cc8536609d58968e24c02c0038d11eb131abc4a24
  | 7, 0 => 0x6e4c24a1597c7a5d2d964ae552905ca24f2692c9245238fc88d612909ca404205c7dd31e
  | 7, 1 => 0x9ec8a78121381e773a914e63f209c4dc244f8f3566ce38f04817359a4ce44629912662b6
  | 7, 2 => 0x945142b4421505305a9421c1672a150c165ba15067140094be60429fade4d22214f82536
  | 7, 3 => 0x5c2aa551a804a9f20a7534ce12984e04f4c0952dab31a516c934926055d34805d1e6146
  | 7, 4 => 0xaa82c251e05992a13691d100e128f4227cd531482755421514be4c2d8489e670ad0c9953
  | 7, 5 => 0x5b96cd85bb01ac24498557ebcc40942abb5c2fd6cc55aacd04b65f9d10ab12888d5eac42
  | 7, 6 => 0x2cd9cb25f9184abc42b310acb1ea5576c9632d849d267b104a954809586ba110584a7926
  | 7, 7 => 0x2101e80c0b6d2a751eb601ed752a181c1738059cab487af82eb149215aa49699b302d012
  | 7, 8 => 0x91a4ee442ac02c4f71b8250840b9d2529c12b7d92a9222d84add2ca62a44e153bbb6b362
  | 7, 9 => 0x935e6cb78942a5d33596126d177bb192c8a30904aad229748ae175ba50ee73e9b4ee4464
  | 7, 10 => 0x2d84485521384a40129159e5001395f16f682159255459ed8ef7235257416fbbd38edab7
  | 7, 11 => 0xc02dc84e93384416fbbf9b2474c4782e411fbf1c84f61a45e63c12a65f4e812094e26012
  | 7, 12 => 0x3196c17829198dd249a681e70422119e8b373b5624b81338488442211166212093d15356
  | 7, 13 => 0x9d6201787984c2912391e1a6d5505cf48585af607082a2f9af0742a1849d2ff8fa62baa7
  | 7, 14 => 0xb8518164221048cf308f607084f54d73038a091cab1249ed78e5898f5ca616b0902e970a
  | 7, 15 => 0x5b59dd212094c2990a6acac2a4249dca94723161c8548b39080f8b97d264c59905d02b23
  | 7, 16 => 0x92dccf4d2dcd5813991ceabb55a64c2d16193595800b2104a7c77aec891f8d13e31d212
  | 7, 17 => 0xb1dc2c12cc5cea761205e324412c2b00c812095a3140bc8d98854c0962e8790c7cd8c98e
  | 7, 18 => 0x5d90a833fb0d8a9474c95a025488f16cb721c604ab84cb3b00ce5b96574b6120582c171f
  | 7, 19 => 0x91ba70a129502eb568af84a4a42ca1302b4a961ac2267a010b265ba45c250425b04afc42
  | 7, 20 => 0xad98e47400a9088412c0b00259608c9b2abb248566d51a284a3e5b6012d6c12322da5212
  | 7, 21 => 0x74ce9660b5b48f0128b1848241254b548b21854980e64941d28e0b9b47c16429753d6f39
  | 7, 22 => 0xb099025489c58c02123bb02cf970ada0c80ba25423f716a84a6d33a089dc612749ca7156
  | 7, 23 => 0x8f51a8b0ac89d82b404c02c25820ad2ab25b8f856d0459c01d273ca8d0e61281382e6212
  | 7, 24 => 0x3249b334826054241226523312603d66c158b819ecf705b926600b0ade4e93e9248e7b36
  | 7, 25 => 0xa419cc9862613ece4974b1825705b58e155dc948b354d981acb73021528974ab190aad51
  | 7, 26 => 0x915a2855e26490b7302167402c0916727528059ae33869b354d748cd99e840bc5d365138
  | 7, 27 => 0xc8ac94b2168417a021522b012a567e4612cb04a554cc748e5415cf52e74729121edf4a
  | 7, 28 => 0x94faa4076ac8e9b689104a758196046a16896370160bb3b00ce640390a9c729450b2a42
  | 7, 29 => 0x2cc2abe120916c1612a4d789e0b2d909db70c9e3d28fb09253441ba258eba72b63548523
  | 7, 30 => 0x2138c9f4c09508b7a50904a54670596e4442c8235d33db85e348c021048253ba0d7746a9
  | 7, 31 => 0x5c7e8f9900ba6b4129450417682dd2dc812d41cb4f49364fab4d591300251e8f9cb4c5b
  | 7, 32 => 0x139ca7d4bbb1328b36afd542536b1c7884012119352b7a15c665433393c98427882e1120
  | 7, 33 => 0xb4c8c2b2e3929c2b3d601914fab8f482bf52b6ce8258c5b49c8547bfd0e510aa06a8177a
  | 7, 34 => 0x2dd2ec35db899016872dd20d7460959f10a90962b3381096058027aeb03592ac455e4126
  | 7, 35 => 0x2dadb12e9a6eb614e905d2e474ab682e716c5b8492767a0b029012216a2ba4209506a349
  | 7, 36 => 0x9cdf0168d9d516e48d32109537a53d944e938f24f052ca5a3f1bae7484a9afb339caae74
  | 7, 37 => 0x5e3a75af4a53c2552982528a279184b4b80b83a4176ab9c880f405bceab0425dcb81667
  | 7, 38 => 0xb448ad0429704aed19bbe1ad17e3916ebf61aede92649a55c91b3ed3ec26b48bda529687
  | 7, 39 => 0xdbee5842cf5c25541b090a74120913c2b28c8ea56f1f31dd5d212abe764773919928544
  | 7, 40 => 0xd282c2a4254844853033cda600b5b190e81221569870a6004a82129d10ae062ae82e9968
  | 7, 41 => 0xd411424156a84ad05b74dd5ab1fd602cb74f5bbd0240b640544eb7aa595e4c0a0d16860b
  | 7, 42 => 0x325a0c877094868d63a2ec7031e985a28b33b3da4b6429c631d2a7c961ea0493250b00e9
  | 7, 43 => 0x97e1e6cd527c781612a764ec0429d04a3f4374cdc0e429d1ca55955b82ce523a496e9747
  | 7, 44 => 0xcf48ac149322ced2629a510b78e212db2c5a214c8244f9302ee08fa082c25500582e4c67
  | 7, 45 => 0x26048cf67b0d969b450584a711959d096d3e0ace27e129f3a6768db019dd3319b04b5093
  | 7, 46 => 0x84671534a7dd8d8d88d14f02a119d10ab0129d52d8188954e6fab7975d2914b0913c2a0b
  | 7, 47 => 0x4c04a9442324ab5e0b091901612605230b2197504259560300160bd95634c4251e601753
  | 7, 48 => 0x881d8c151384b572209676bb1f3931b13835b16cc9225b576c72209108e59a8f42b2612
  | 7, 49 => 0x8fb4eef226ab702a985db7281220947f274213856fb2a945896c87214b016e903da2db4b
  | 7, 50 => 0x9c47a59439713e45230ad04245b76c7c8442944e4b612a5538173e8f86c1612d390a9812
  | 7, 51 => 0x95c2eb22a181c16e9af69e82e4605a30383b86ce4197c519f4c0bbe8074e672102e9449
  | 7, 52 => 0x930215459616ef586725b23e42a2b902563212dc2472c71925d2c8fc96c51fbb4c0cf30
  | 7, 53 => 0x85478b615a196b353d059ca81a12dcc8251f094b2a0b75bcce557974e666c0b0904a9b2e
  | 7, 54 => 0x13d7c16efc45a8253805854e95333e9682f4abba65f48ccc8e40123648e600b364c0e80b
  | 7, 55 => 0x602d82242a404a755f8558ea5a79f02e4412cf4a0bf9db0d29e45a6313e68e991e76ce59
  | 7, 56 => 0x138470d2cae84a46c09b0488442c204a6cb39d4894849ae04b380b0902e334d9801e3d45
  | 7, 57 => 0xbd89f5f696e04884c000ed1660ba557580121382ecd360901df65a0952025a213cec853b
  | 7, 58 => 0x9253314b76cb82567a0cb2f807d2dfa3f673202e5147a2968228fa1d2250b709108e44f
  | 7, 59 => 0xd648e460bb42a4e449093023e0b92dc003709d59c84e9b199e555b0902c2585aa558173e
  | 7, 60 => 0xc605528e45b354e949ceea6141259e73206caeba67d8f05ca34b1f05dcdab7805c8c2a0b
  | 7, 61 => 0x92ef6dacc704b6b479f108552062532452cb8586c3689b19d80a9924d8253b7489c1757
  | 7, 62 => 0x2f82ce401bfc8a3d47b584abd405b4d885289b60615289504ab1306ace16f3021124c9a9
  | 7, 63 => 0x212ee5c42a8602aba39282ebd30ac50425389d4c2612805d3708b73202c254b3918c2467
  | 7, 64 => 0xbe3025ce90584a8547b3c9cc4d59b59f1d305b48f5123ba3a66170094ca612698b55d242
  | 7, 65 => 0xc202c0f28a45263e492799e43b7b2c28174b9b01cc9449ecea716a094fa9b1f0584a6cf4
  | 7, 66 => 0x904bc9849ac5a2d698096209812c14663d4abb84a154cac84a3c12a55c1d3970599ee17d
  | 7, 67 => 0xaf96d899ea8c89d2c09d89c85475b09c175d0958ec3678f10a90a94a5d72064845429598
  | 7, 68 => 0xc3611c771215366f95260494950d2b018175c699c1769964db25280910b7042c1932ed23
  | 7, 69 => 0x90848b7239468ad0c4a3ce981409184884d5a62de53a72155885632162e60d5b4ce89ec0
  | 7, 70 => 0x1a722dd02b33a842a5c4fa082ecf96ac5c31357c8cb8160b60125814e
  | 8, 0 => 0xe1706edbc9390b81bde0c877376d06f8b7c0dfef825bdde67777b96a84a43bbdd68313b9
  | 8, 1 => 0xdf6eb83c8e56fd8012e4eef3bc8e3f1aedbc2147ccfc5e296f85c0df7137d21e0ef78761
  | 8, 2 => 0xe2ef785892102cb7760596d81bc6016f8d28946ef41bdddf026189df10b885be5eeac376
  | 8, 3 => 0x9680cf61df733833005c9cb7bde56078576e172f020baf7165042e057f8164cec9f95c7
  | 8, 4 => 0xdc849abbce249f7bc5df716c3c8e65db83bcdf49c25c52dc8777c59384b7a0be316f7976
  | 8, 5 => 0xcef1f89c52110b7dca096f4cfb933eef1212e5efcb60b2130025c39410b99c9cec8793bf
  | 8, 6 => 0x2d96f1212e602cb7bb05f0a43cae370b75bf9110b8bcbe0048cfbfc4c7ec3c1e1d7a4522
  | 8, 7 => 0xe502e47bc0910abf21e25db7dc2deeeeedbfe359025c30948647c8e06f373cc21714b642
  | 8, 8 => 0xde70f4121e34878bc4df6fa4561cef0741c721700cf89bb7237961dff177f2133c9f7bc5
  | 8, 9 => 0xe1849aa42bb484b7bb05f18b7bddcf2f7442214a3792105d8417ba05e76c242e3ef37dc5
  | 8, 10 => 0xdf04a3e42df10817c2e4f1885bce54c26067dd710b7c0df58485c1def10b781d0606bd5e
  | 8, 11 => 0xe672643cae249f8c12df6f417bfdf722edbce302f8bcbde680b7bc93ef799c8b0ddb8389
  | 8, 12 => 0xe1ef39642dfef0160be290aec12b0ee783bee284b3b9de271c25c42171c25270590b7e42
  | 8, 13 => 0x9096f804293ef425892ddd8cfcc09486605bddf2a3f1fe590b91bac096f795e0971b8bc8
  | 8, 14 => 0xe572391b9de593796490ef38bc52116c25c9df70f85c8de96f1212de16ccf21dcf16600b
  | 8, 15 => 0xdf84a420be2c7c25bce2729aa4290efb97bee5e2777a0215d9ab2391f0f7f9ddef2741c7
  | 8, 16 => 0x5ddb77c36af108467944a1aa0bdef0f97bbbb4878bbae4b573b1f6071f75ccc4e837e5b
  | 8, 17 => 0x90d864fc2bb6f417c90596c25c4bb5934176e062485cc0919c17c29410b79c1aff28b7c0
  | 8, 18 => 0xb0f0485212df1775ca6073025be9190a4fbde45d8cfc62df2791c3de04b7dc52102e465b
  | 8, 19 => 0x910b75c60972cb65be03037d289402ccf61e67078dc8dfef33bc7df7177bc5dd82eedbc
  | 8, 20 => 0xe670825cb6a82c25c6ceef38f1fe03573b9de38488442e672f8e5b2dc9f41bbdef0b8976
  | 8, 21 => 0xdf10980120916f85bebb484cf9de371c8412def24b667b0c878bc105f2485be05f2daa42
  | 8, 22 => 0x8feeb97c38ff2f41c9093564fbde282f3a12e471f3b76e671e43bc2df2085bce5f177e0b
  | 8, 23 => 0x5f0b8442dec87945b2de248521e06f81642df04b95bde1f138bbb6030243b99102cb65b
  | 8, 24 => 0xafd7f74d5
  | 9, 0 => 0x672db54ced533b55aad533b55aa676a99daad56a96cced53399cb65b6a99cced5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 6 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 7 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 82 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 82 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 246 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 246 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 393 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 393 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 147 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 147 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (16129585749276740727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129164__k11_aux

theorem PEqualNP.Outside.V_meta_129164__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16129585749276740727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16129585749276740727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129164__k11_aux.upper, PEqualNP.Outside.V_meta_129164__k11_aux.lower⟩
