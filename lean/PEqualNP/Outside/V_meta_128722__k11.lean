import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128722__k11_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff000000ff0000ffff000000ff0000ffff000000ff0000ffff000000ff00
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fcf5fc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc55cc00cc55cc00cc55cc00cc55cc00cc55cc00cc55cc00cc55cc00cc55cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff55000000550000ff55000000550000ff55000000550000ff550000005500
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffcc00ccffcc00ffffcc00ccffcc00ffffcc00ccffcc00ffffcc00ccffcc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff0f0f0fff000fffff0f0f0fff000fffff0f0f0fff000fffff0f0f0fff0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0fcfffcf0fcfffcf0fcfffcf0fcfffcf0fcfffcf0fcfffcf0fcfffcf0fcfffc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf0fcf5fcf0fcf5fcf0fcf5fcf0fcf5fcf0fcf5fcf0fcf5fcf0fcf5fcf0fcf5fc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x75fc75fcf5fcf5fc75fc75fcf5fcf5fc75fc75fcf5fcf5fc75fc75fcf5fcf5fc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff55cc00cc55cc00ff55cc00cc55cc00ff55cc00cc55cc00ff55cc00cc55cc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfff5f0f0f0f5f000fff5f0f0f0f5f000fff5f0f0f0f5f000fff5f0f0f0f5f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffcf0fcfffc00fffffcf0fcfffc00fffffcf0fcfffc00fffffcf0fcfffc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff75fcf0fcf5fc00ff75fcf0fcf5fc00ff75fcf0fcf5fc00ff75fcf0fcf5fc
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

namespace S_56
def pairsG : List (Nat × Nat) := [(0, 8), (24, 8), (16, 48), (32, 40), (32, 48), (56, 40), (56, 48)]
def r1sG : List Nat := [0, 24, 16, 32, 32, 56, 56]
def r2sG : List Nat := [8, 8, 48, 40, 48, 40, 48]
def mpG : Nat := 0x7f
def pool6G : List Nat := [61814109374472]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc3198bcb
  | 3, 0 => 0xf1167d0e90edfe5c77f5786f6b68f5ef57235c530e3ecd9b
  | 4, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x800080008000c040000000000020202020000000000010100000101808080808000804040000040400020200000200000100010001000100
  | 0, 1 => 0x1010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x208352732603520350433203
  | 4, 0, 0 => 0x5203
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3b83c19f59b162
  | 0, 1 => 0x7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa953e2bff52a2b
  | 0, 1 => 0x3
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_11

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_26

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 8, 9)] (by decide +kernel) (by decide +kernel) low_56

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 0, 2)] (by decide +kernel) (by decide +kernel) low_56

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (24, 8), (16, 20), (16, 48), (24, 28), (60, 28), (32, 36), (32, 40), (32, 48), (56, 40), (60, 44), (56, 48), (60, 52)]
def r1sG : List Nat := [0, 0, 24, 16, 16, 24, 60, 32, 32, 32, 56, 60, 56, 60]
def r2sG : List Nat := [4, 8, 8, 20, 48, 28, 28, 36, 40, 48, 40, 44, 48, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [66229402600452]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 18
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf79b86d7f037622cce5726d3bf5a49ccbd80ab06a8fb89a78edf2951712964655dcd54e4597519914c7bcffa4a652f613bbb95d4340ca7d32e5b6ebd2b1f12b82ae51a070c31dcc0
  | 5, 0 => 0xf07aa1cdefd9b35ed0aeebb5ce11fda88a6aa157872987d5789b615267c4e58527253feb1edfd11c19c518d4164ec41e020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002220222020202021111000000000000888888880000888c400440044004402020202020202020000111100001111
  | 0, 1 => 0x88888888888c444000044000002222202020202021111110000000000000000008888888c444444444004402200220000000000011001100110011
  | 0, 2 => 0x88880004444440044444402200000022000001111111111110000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3050b420a2143102843083343ca2148104143082f43b84143b4c246184141040b4519214385004398a24208204188204
  | 4, 0, 1 => 0x198414698824
  | 5, 0, 0 => 0xa398415398490ac0e61054f23082a730820501c41021cc20ad4e62082a03082b4398510a80e60a1006208287308285
  | 6, 0, 0 => 0x398414
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff03c7cf103c40ff0fc64a100383
  | 0, 1 => 0xeffc64f103c4000fffe4f10039b
  | 0, 2 => 0xf3c7cf193ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe43278b7a7210fe5cd66a3a4d87
  | 0, 1 => 0x37bf270ebe7f1001bfff63403299
  | 0, 2 => 0x1a3f7e0183ff8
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
  | 4, 0 => 0xe8951503bb9ae0908890cd197b30a60277ba514c729331ec
  | 5, 0 => 0xd3febf1a90cbf55b729331ec69d022d74a69f4f64211f51b1b2067e0099c5c18037515a8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000a100021008410000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x21688
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

def isoMv_30 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (1, 3), (1, 5), (11, 3), (9, 8), (9, 13), (11, 10), (11, 15), (47, 15), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (43, 35), (47, 39), (41, 40), (41, 45), (43, 42), (47, 45), (47, 46)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 11, 9, 9, 11, 11, 47, 32, 32, 32, 33, 33, 43, 47, 41, 41, 43, 47, 47]
def r2sG : List Nat := [2, 4, 8, 3, 5, 3, 8, 13, 10, 15, 15, 34, 36, 40, 35, 37, 35, 39, 40, 45, 42, 45, 46]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [51879698629122]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 3
  | 5 => 56
  | 6 => 26
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x98baac387ce10cd73b60a09e
  | 5, 0 => 0xffc986c7f7f0b243ec10465bddfd62dfd9e1654ed8b4f5cdd05e30bdce860804ce7419decc33711ecb17515ec7510272c72b645cb999cc26b51216cbafbe2037aa5e4b1ca9834fbfa835d8cba3ae23709fbe80ec98fa57c18e29ddb78b1456c4823f9d0e7c1ba1ea7bde9db278fd1a207167d63b6e3f6b906b058f276517264962409e6a577b06f950dcab0f4de44dd34da2ae7e4c2944254ad35a45496a51f54617139e3d9fbbbf396f66ea37bfde283029c4c7294a29891e84921819fcdcbd16f3d7c01318d4f811dce5640fa8ef620f49110e0b71dc290954a59e058fe465
  | 6, 0 => 0xfd188c86e9475e4de2354b11ddfd62dfd975ad84d0d157b6cec1e1d5cb56f506bcaa8a54a7be4e769836724186a435238151f4be7bde9db26f36f0fe6bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e792db83c5716f3d7c014de6d04058fe465
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00ffcc0000ffcccccc00000000aa000000aa00f0f00000f0f0cccc000000ccaaaa0000aaaa00ff000000ff
  | 0, 1 => 0xaaaa00000000ffff000055553333000033330f0f00000f0f55ff000055ffffff00000000cccc0000cccc555500005555
  | 0, 2 => 0xffff000000ffaaff0000aaffff0000000000aaa00000aaa0aa880000aa88f0f00000000000000000ffff550000005500
  | 0, 3 => 0xeeee0000eeee888800008888cc000000cc0000000000ff00aaaa0000aa00ffaa0000ffaaaa0000000000ffff00003333
  | 0, 4 => 0xffff0000ff00fcfc0000fcfcfafa0000fafaffff0000aaaaffff0000cccc00000000aaaafff00000fff000000000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c3081418314440c20404
  | 5, 0, 0 => 0x2870c8354754304d51c324f214a1c325452870c94d43489040528304d01470c135152870c9114a1c325050c904f014e1c3241528704d314a1c324b51c3245114a1c32485
  | 5, 0, 1 => 0x2870c96d4324101152870c1354a683244528904c01470c504d51870c505470c911951c3489114a1c310d51c3489214a18324456070c905570c904051c324f114a1c32565
  | 5, 0, 2 => 0x1c3241814a1c37de52860dd054754324851c3481354a0c910051c324445470c13cd528724431571c3241528324801470c92115543241014a1c920c56070c135470c905c5
  | 5, 0, 3 => 0x1c324189470c91485283256014a0c904053870c9214754324450c9141014a8432445
  | 6, 0, 0 => 0x28794324160070d224152870df241600a1c304d50070c904f590a1c3241629a1c324162870c974162870c904d68ca1c324162861c3241600a1c324150070c9141500a1c324452870c905e600a1c32485
  | 6, 0, 1 => 0x754324159ca1c324162870c9044600a0c904050070c905152870c9048600a1c904c528798324162a11c324162870c90406
  | 7, 0, 0 => 0xa1c32415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0fc1fc1f83982007f07e0c40801cc1003fe3fc00f81f
  | 0, 1 => 0xff8801fff01c67c6f9dfbff01f03ffff00398390003807
  | 0, 2 => 0xfff83ffffffff82007f07e0fe0fc1881000001ff800000
  | 0, 3 => 0xff8ff1cc1c83983900003e0ff8fc1ff1fe3f82007ffcdf
  | 0, 4 => 0xffffc1cc1c83fe3fc7ffff8fffe40000fe3f83f0000320
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf84f89fdbfb69a400280680d52d254d20a55e35c03d83b
  | 0, 1 => 0x578001ffe51d6586b15696daff2ffffe0029a794d43947
  | 0, 2 => 0xfff076af7aefe10002a8690568d51aa4000003ffd42144
  | 0, 3 => 0xf79f720d18a2803800007c4578d01ff9ff1400007ff8d6
  | 0, 4 => 0xffff89ef7eef5eb5d7ffeb8fffe52001ae3f5beb000729
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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
  | 5 => 40
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe6451bcfd188c86fa53b40af6033be7e634120ce4ed1340e14790c3d975ad84d4683e24cec1e1d5c20ac5b3c122afb3b4aabccab3673bac9082ffe2897abd0286a435237fec20777b86ccb66f36f0fe6ce020e06b891bb46b6a5fa757be753e54e4f1b345bd2047448d110c3d9a27c93b576e79362a5f562f9f757d2deb890a2db83c57214b93ca1a0ea87f0af1ee9b0a53b1a805a96de702a1645a00d48175
  | 6, 0 => 0xec19ac9cdb303c9fd37ae575a2db35a47f3856a22c66de4114f99a1c0bf0396e058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5a689223
  | 5, 1 => 0x20
  | 6, 0 => 0x307
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 56 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 56 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_58

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 5), (9, 8), (24, 8), (9, 13), (16, 20), (16, 48), (17, 21), (17, 49), (24, 28), (25, 29), (60, 28), (61, 29), (32, 36), (32, 40), (32, 48), (33, 37), (33, 49), (41, 40), (56, 40), (41, 45), (60, 44), (61, 45), (56, 48), (57, 49), (60, 52), (61, 53)]
def r1sG : List Nat := [0, 0, 1, 9, 24, 9, 16, 16, 17, 17, 24, 25, 60, 61, 32, 32, 32, 33, 33, 41, 56, 41, 60, 61, 56, 57, 60, 61]
def r2sG : List Nat := [4, 8, 5, 8, 8, 13, 20, 48, 21, 49, 28, 29, 28, 29, 36, 40, 48, 37, 49, 40, 40, 45, 44, 45, 48, 49, 52, 53]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [67333225972740]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 2
  | 4 => 68
  | 5 => 313
  | 6 => 207
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9d4e1363598389d6
  | 4, 0 => 0xf19b8fd7ebf4b4ebeb5edd41e7a1ec04e5f13955e2aaf568dbcf1236d36b199fcf85d82ec338eee3b4e05477b1b7a4ddae5f66f7aa3c61c1a7a91e8ea4f5e674a28389c198e52c04980b6d369705cdb690224a338c6bf7768094c6067a86f4d77956993377257936766f792b753469456f20ac4669dca5b2695b1ea6694c779766a3e4176384aa135bc6fdd55b4e1aeb50383aff4ae1c16748ec55ef48e94d284702a8ed45ca7f8a4361fcda3eb6e1e23af5cbf83476604032dfb07230be20322cab7e512a469b40298427ca28ba6397238415dc21a989ea1d6785851ca1ce671c99ae8c0f1d413d0c6e8e820c1a70d107ddb6200574cf0104ed7c3d045bef85
  | 4, 1 => 0xfd2a39c7fc0684b0f8df2e29f1e137d5
  | 5, 0 => 0x2de7f8362cfcbd882ba3071229c908ba2716d25126ffc9b8267aeb4b2594ed48255aeae3253f8b292526fd3b24bdd2b623dea2c7231515472159589e1f867dcb1f5846151dfb0b3b1dedc8ad1dbc1a9c1d8f17f51d3a5bfb1d2b08661d236b8d1c38c33117e80c2b17affd6916cb27d515fd771015b64ad2159cc7ff147c5e311469b3481435a1ab129ab48e1193cb41115e5824114b727010e6b8d20efdb8c30e5720bc0e3b8d5b0e07639e0e02e5f20d4236b20ccd5cc40b02f9950aa448dd0a18882509e3c14e098448750955c10109457f8708c986a2064ac4e1061dee0b04b0670f049f3ceb03e38c32025fb0250230322e01b9a23c00bab9b900348536
  | 5, 1 => 0x6621603a65fc8581659d345960f70cc2606fe8135ef21cee5dfca2905dcfb63b5cb2ce575ac17eda5ab337c158b80f2958595e7157cad00057395e09570b6e6156a4fd2855a4e70f543f68da53d20c3c52a5ead4524699ac518bb0285185ea6c50e53cfd506bafc04e6459a14cbaa90e4b16b6464a2b3b32489d0351479b2c6d477e1268477d02e9474138c046a5b61545a9e69544dacc6b43039db142871bcc4226b648419a13bb4179e0634118eb353fab61433fa2b2643e2f4fbf3d06ba2c3bab389a39bb3cd7399d9850387d97e835fc7a9c35adad7333ea46f833bba708338b96403347400332d52bcf323519db31ed082a31a84bf430d97ed72defd7be
  | 5, 2 => 0x9ad1f25c992c8d1697d03884960ffdfd94901ba092e8af309248310191d1578491b27c409158140990fe5cc89003ac318efec6328d82ca678c88cb6a897b2d7889604e2e8919335e889689fb8864dbea8801feaa8744db82872f8f2986c06102854f9b1083c726df83603c40825fcff881e651ca8138f82080c9de8380a6385e8087040e7fb163c57d9ea3ba7d5fa2af7d3ff3027c75d4f07c46b2fe7b4c98757a18a435799ba85d78ffe20a78da814178846d5a781109a07758c122756d5234751607f77449a8df733d2e95732b0f307323d6076ff2a8526fa6aef16e5716ce6c4ab4e66c4052846bf697356b5afc086a36ae7d691452926818e45766bd34c1
  | 5, 3 => 0xd2862414d2843eced1bc72e2d0a3c694d045f5a7cf854667ce5b4df2cdc09c7ccba47410c9b8cc16c937450ac9289dfbc832f094c71252fec6b4f79ec6800a7bc501cbcdc417fe0ec3b94d56c360d077c240d00fc20f41a6c1e21f57c0d33326c0b785e7bfb332bebf548206bd5bc485bc60b320bc2eabbabb2a414fb5e8bb0cb56a2410b4e05477b16e3946b14c294db0b008d1b0146163aeb24daaae503063ae46ea79adaa2c7cad639f3cac5c9811ac4b3d81ab22d4a1ab1f93f2aabb079ca98d85c1a574f7dda454f775a3de5085a33e233ea3265936a2249b76a1c5eabea106abf29ffb878f9e9308469e753b549e351ab49d375abc9d20d4819b4fab02
  | 5, 4 => 0xfffdc05affdad9cbff9f0fa2fd0faebcfc989f54fc13ba4cfb19ee34f9eb9c05f8d7ea35f8d16159f8b9091ef856c90ff80ae553f514e684f4eff3a7f39aeb48f30ea9ddf20b3972f1a752f6f0db6ecaf09bc323efbccd56eec1b847eeaf32b9ed641f0cec481ddaeb3a1e25ea34497de8ef6545e8dfc4ece8476508e7fb4921e5854e18e520163be45d8af5e3e339b9e3912bdde284b193e0e34981e09cb756dc2087f0db87d582db58980cd932bf97d8248d01d7dfd7b4d7b95473d7019f9ad67029e7d64b9f8fd619f17ed611792fd5e679a0d5323613d4f9f116d4063ec3d30fd6d6
  | 6, 0 => 0x55b9b0ae559928b054a275ab546d3160545cd50b541d296b5376c973524699ac5185ea6c4ff6ba1a4ecd458b4a751f1f48cb8ba948bbeb50485063c64779459b470002204669873245ab9a484561747c45325ae3449839e44441741443e2c35c43bf601d437d8b7f421a8dd23e2f4fbf3d15151337bbfe1834d6177a34494ecb343d686b3426683c33ea9e13332976b232ebfd3a327939dc32624a78326065322f9ed8a72d2378a62526fd3b24ddf23124454322241d2fd82093ac4b1db81c0c1a81b71a19d0dc89145db8a312045036108c2f350ef334200afefb050a972e000a657fef0a06008709457f8703b5e5e902a6dc63018aaa500165ceae0030e67c
  | 6, 1 => 0x9fbd8aa89f9677639ed5c8239852f4fe9816f00693f134109360afdc928b0726918472589132a11390fe5cc890b5a53b8ece00c98e72be008d039d9a8cd8e3ec8ca4ece28b84ec7a8b7f2d768a64f2ca857113ac856ec4e78499f91a83688a93817645f3813a7bca81357f02802e4f707f346c797d9841007cff91f17c198fe07c14e9957bdf91897b80e0d17a73565d794d8385793edcd277e3282076ade4857578ee637445d9ac73ee40d57276daf270362a276f06b7816a48090d67f910586720ba406685bbcb66096fec65250d48648c8d735f542ded5d5700715cb0fdbf5a663c1159e07bb958b410995864bb4f5832ef7357b55da656955d3e5636ac86
  | 6, 2 => 0xf62dadc8f46c4204f1a752f6f18ea2a4f0bdfbf4ee1b43fded697ac1ed04c123eca725adeca0c8ddebdda1e5e822043fe72101e6e68852d7e23bf65ce1c2782ee1151e84e0a604e7e0632a72dff51e1cdf966d64de4e3a7fdc22d962db02d8fadaa42842d9f4ca99d977cec1d8d4ca31d8b6a7a5d857ce59d831c29dd7f91da1d734e786d614e71ed5b63666d1191397ce921bc1ce333d32cd133ccaccb48c12c99fd69fc8f078f6c7d0788ec7a5af52c771c7d6c3198f3ac1a35669c13e1e8cc04c0e77be2129a2bdabdc9fb5810d73b2b79cd3b274eaffb1ab3120b0c16361aeea3562ac5c9811aaf972f6a7305970a442ac16a1763a1fa05639b79ff788ff
  | 6, 3 => 0xfffcab18ff343c92fefb0ed7fcfcfae5fc35c778fbf13dc3fbdcfa7dfb7e49c5fb534a36fb00860ff9da22edf94173def908b37af7ac5ee8f68c5e80
  | 7, 0 => 0xf5eee4dae8865fd0e335c3d3cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21db479dde18cff9f0a79ad02ed788d0285782e51cd6921a5eb6888f6dc433ec29130ead96720f2b41e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc4444000044462222222333322220000cccccccccccf300330033003300c0c0c4c0c0c0c4c3333000000000000cc00440000004403030303030303030
  | 0, 1 => 0xccccc8c8ccccc8c8033003300330033cccccc00cccccc03332323233323232ccccc0c0c0c0c0c3300220033002200cccc8800cc008803333222233332222
  | 0, 2 => 0xcc888888cc888888303030303030303ccc08880ccc08883333222200002222cccc0000cccc00033333333000000008888888888888888033330000333300
  | 0, 3 => 0xcc44cc00cc44cc000303030303030cc00cc0000cc00cf322322233223222c0c0c4c4c0c0c4c400033330000333300008888cccc8888000111100001111
  | 0, 4 => 0xccc88888ccc8888800011000000110000cc00cccc00cc033000033330000330000040400000407333222233002200ccc0ccc0ccc0ccc3333222233222222
  | 0, 5 => 0xcccc88cccccc88cf30032003300320000000c0c0c0c0c0f300330000003300cccc00000000cccf330303030303030cccccc00cc00cc03300000000000000
  | 0, 6 => 0xcccccccc0000cc033333030333330300000cccccccc0003333332233333322cc000000cc0000022332233223322330044444400444447330323033303230
  | 0, 7 => 0xcccccccc0000cccf33300003330000000000000ccccc0c0000330000003300cccc0000cc000003300220022002200cc00cc00cccccc00000000033333333
  | 0, 8 => 0xcc00c000cc00c00222322232223222300000000cccc0002233222222332222cccc0000cccccccf333222222222222cccccc0000000003232323232323232
  | 0, 9 => 0xccccc8c800000003333333330303030cc8888888888888b333333033333330cccc00cc00000003333222200000000cccccccccccc0000000003333333333
  | 0, 10 => 0xcccccc00cccccf333323222222222cccc0000cccc00cf333333333003300cc00cc0000000000000000033332222cccc00cccccc00cf030333330303333
  | 0, 11 => 0xcccccc8800000003300333333003333888888cc888888cc00033330000000000000c0ccccccccf33333330000111100000000cccccc03333323232323232
  | 0, 12 => 0x444444444444000333300003300cccccccccccc888b033303300000000c8ccc8ccc8ccc8cf33300003030000000cc00cccccccccf333303000000000
  | 0, 13 => 0x8888888888cc88cf30033003333333300000000cc00cc0000033330033333300004444cccccccc000030300000303cccccccccc000003333330033330000
  | 0, 14 => 0xccc00000ccc00003333333300000033cccccccc00000c0e233223322222222cccc8888c8c8888b333333333333030ccc0c0c0ccc0c0c0000000000330033
  | 0, 15 => 0xccccccccccc0ccc3333333000000000cc00cc00cc000000000000000003333cccccccc00cc00cc03300330000000000cc000000cc0000000003300000033
  | 1, 0 => 0xcc00cc00c000c003030303033333333c0ccc0ccc0ccc0cc000000003030303ccc0ccc0c0c0c0c0003000300030003ccc0ccc000000003333333333333300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2040330201003
  | 4, 0, 0 => 0xb08020e408040019402000e1840217041640215040040713040041413040041200111040f02000e40702040040d020a004020c040040b02040a4090204004080704004040006054
  | 4, 0, 1 => 0x2210a0040802160e4040a000542002040040204001f40802041e4070400184131d00114130400194170400054021c0400402040a16402041b0040204001940804160541404001a4
  | 4, 0, 2 => 0x22c001142b04001140f0b020440b080428408022a044020a000e408000e0542908280040227040040204002640217000e4130011254122400114020400234220204004020400064
  | 4, 0, 3 => 0x400113540f040005429020a00434020a0040804051e42f02040040204161840233003240400051940204003140804000540230040042f02000e402042e0040802042d40b0204184
  | 4, 0, 4 => 0x1213040340b08040540400051840b0217044
  | 5, 0, 0 => 0x1213042e0053f1300110e50411161a385123e0400115020400111a50b1302110e5130400113d512083b04005020400113c53b0400113851302043a00512132c001151208040005513390011385370400111a536040011055
  | 5, 0, 1 => 0x2044700115121304004650204001145512133004005121300440e50b0802040051208430400513041116055420204001a5122f13000e51202040a005411304400053f0440001a5121332160e5120804161a508130416385
  | 5, 0, 2 => 0x2045000115411300110e5121704001a5080204001a5131704003853f00110e1a54f0813040050d0802040054e36020411513024d04005124c33001154b1300110e5084a04001a5122c00111a54902044000513040011485
  | 5, 0, 3 => 0x8020428005020400115753f0204001151256130400512550400115130204111e554081353005490200110e5545300111a508130400525130400114550f0802040050843040038512130400315510200110e5130200320e5
  | 5, 0, 4 => 0x121304161850f4a1304005081304004550400111a455124213000e5130400115b512040a001a55a13040018513040a0038512133300325120802000e5420204330051304001159508020400185360200110e558130204005
  | 5, 0, 5 => 0x1234130a005600400111a50440001a3854a130400185121304004455f081304005125e00113c5122f13040050b421302045080204330050f13020400512130432165121304005d5130211160e53f1304001153f0400115c5
  | 5, 0, 6 => 0x29132800115510204001150f4f1304005130204003253f081304005411304001150b0813020453f0400111a5000f02040040b0204111a513020400185130440000554b130400115541300116156008130400512203b04005
  | 5, 0, 7 => 0x120d33111653f0804001a5410400111a5000b08020446508020400549420204005136400110e5000204001841300110e05512135300325121363000e51208000e1a50813000e3852902330011500110e1a38512086204005
  | 5, 0, 8 => 0x580b13020450b020433115130204006751213043a0050b13042811512040011665123b041116549080204005120d130a00513022a0411512130c04005600433001153642020400508020453005120b130440541081304005
  | 5, 0, 9 => 0x680204001150f601304005124204001a5130240000e542130400385120f13000e5540802040050b6013041150802040038536080204005421302041650d023300115120804005c5120b13110e508022104005654a1304005
  | 5, 0, 10 => 0x1213000e185130400064551213170416508130204165136e00116d5020411161a512134d04005120400116c5081304006b5130204112d5121315040053b020400115020400116a54e08020400569020400115084a1304165
  | 5, 0, 11 => 0x1213041b0057202040011500080204164421304000550802040a0050802040005513046400115291353001150271040011513530011705130400110555413531116512130463005120d1733005121304006f541043300115
  | 5, 0, 12 => 0x4a13040a00508130400055040011051a5120d334000512131c04005130411164551200320e1a51300320e385490b02041150804001a3851213040a165543b5300115120f020400512581304005080204000e513021704005
  | 5, 0, 13 => 0x1273130400500080400054120b42130451302040a0050f360204005121304001f5133900114550b130453115120b080204504001105455123b0440005120b1304115360b0204115020433111651202040018500021704004
  | 5, 0, 14 => 0x20440001a5120f04001a50f130400385120813160e51211160e1a5130411051e51311160e385120b08130450002040a004120b04111a50b130411385123b00110e5430400114553f13041116512201304005121300740e5
  | 5, 0, 15 => 0x2770400115021704330057613040011513040018385411304111653f0411161a5084a13000e554135340005751304001151213040023512221304005121304000650433001105512293300115421302000e51213210a005
  | 5, 1, 0 => 0x12132a041153f132c00115121327040050b130411055490204111651251001179512130400265120400321a5121317000e5081302000e513040032385121300327950d4133001150200110e1a51233001178502213300115
  | 5, 1, 1 => 0x12130a000e54e6013041151213040074502047d001150204334000512421304165120d0011575000802000e41208020416512580b13045020400117c5120b043311512130400675130440004557b1300117a513040006385
  | 5, 1, 2 => 0xb130204405566013040053408020400512021704005121300327a5490400110553b045300115121304112d512366204115123b04001151300110e4557e1304001155a081304005121339001153f2c00111a537130400115
  | 5, 1, 3 => 0x1240000e1a5601300110e51340000e3857f135300115120d0833005290802040050d3300113853f130440005023300110e5
  | 6, 0, 0 => 0x121300110e7a60000080204004136e0400113860054135300115120f36130400612130200110e6121304331116600121317040050008130204005130204280011600020400111a513040011386d600084a1304005801213040011612136e0400116120d135300116
  | 6, 0, 1 => 0x120d1300110e6006013040011500130440003851213620400116121321330011612130453111661213770400116121317043300612130400117960002043300115001304001145512130440001a6120d1304400061213810400116001213040a0051302043300116
  | 6, 0, 2 => 0x121304001170612130400320e6541213041116600120813000e513020453001161213040011826001200110e1a5001300110e38512130400117c612130411163863f130400111a6003f130400115000b1302041154912130411166121300110e1a600120440001a5
  | 6, 0, 3 => 0x36130204001160d4113040011612130400115c61213040011786121383040011654123b040011613022104001160041130400115003f0400111a512084a130400612130400117a649130204001161213047d00116121304334000612421302040061229130400116
  | 6, 0, 4 => 0x1208020400512130411160e61213040011846003602040011512130400113c654121353001164e13020400116120b1304001161213215300116004902040011512133300110e654130204001161234081304006120813020400612020400111a61302040011386
  | 6, 0, 5 => 0x4e12361304116120d0400111a60d130400113861202043300116121304280011613020400110e6120400111a3c612138500110e64912130440006121304470011600130204111651213040011456121304534000613020400110560012421304005120400111a5c6
  | 6, 0, 6 => 0x8130400385000400111a3853f12130400116120b13020411649121300110e61304001138456120f08130400654121304400061260130400116121304400038612511300110e612135300110e6121304500011612081304001a6120d081304006130400111a386
  | 6, 0, 7 => 0x120d04330011612411304001163f120400111a64e121300110e6124c130400116366013040011654121300110e612045000111a61208130400186121300110e386001304001105512361300110e600121300320e512132100110e600120804001a51213040011576
  | 6, 0, 8 => 0x65120813040061213048600116001213040018512511304001167f121304001161236020400116001302044000500120f130400500121311160e500120b13041151213048500116491202040011612130440000e6120813043300612043300111a61304330011386
  | 6, 0, 9 => 0x120813210400612210400111a6132104001138613048600113864e13045300116491208130400649120400111a649130400113865413045300116120813045300612045300111a67b121300110e61304530011386001213040032500130200110e51213020411166
  | 6, 0, 10 => 0x4e12081304006691213040011612681304001164e120400111a64e130400113861213040011056541208130400654120400111a6541304001138612081304003861236081304006120400111a386120d13330011612360400111a629130204001163613040011386
  | 6, 0, 11 => 0x13041116385120813040a00600123b0400115121371040011612130400116d612130487001160b13020400116124313040011600121340000e5121304001161612135e040011600120d330011512130411161a6120d13041116612133b040011612130400116a6
  | 6, 0, 12 => 0x4313040011386125e0400111a6121302044000612081304000e612360433001167b12130400116120400110e1a6130400110e386121300110e796004213020400513020400111a60d130204001167212130400116001208130416500120411161a5
  | 7, 0, 0 => 0x4e121304001165412130400116121304001138612361304001161213210400116491213040011612130453001161213043300116001208130400500120400111a5001304001138512130400111a6120d130400116121302040011600121300110e50012130440005
  | 7, 0, 1 => 0x1302040011512130400110e60012130411165
  | 8, 0, 0 => 0x12130400115
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd1f003aae2ffc02fcfffff83c38cc03000fd03000fd03000cc03000
  | 0, 1 => 0xffe3ffc007c3c7ff83ff8ffe3f3cfd03000ff83c38ff83c38ffe3ffc
  | 0, 2 => 0xffe3f3c33fcfffff83c38ffe302cfd03fd0ffff000aae2b2c02803e8
  | 0, 3 => 0x7c3c70000000ff833c7ffe3f3ccc1f00302fc02f02e0ffc001c003
  | 0, 4 => 0xffe3f3c0000000007cc38fd7fc17001c003ffe3c38ff83c38ffe3f3c
  | 0, 5 => 0xfffffffff83c3802fcfffff83028fd0302ffd03000ff83c38fd03000
  | 0, 6 => 0xffff028fd03fd002fcfd0ffe3ffcfd03c10aafebef001c0c3ff83c38
  | 0, 7 => 0xffff02ffd03c100000fd00280028fd03c10ff83828ff83ff80000fff
  | 0, 8 => 0xfd03c10aafebef0000fd0aae2becfd03fffffe3b2cff83000eee3b2c
  | 0, 9 => 0xffe3000ffff000ffe3b2cff83ff8fd7f000ffe3000fffffd0007cfff
  | 0, 10 => 0x2fc3efffe3b2cfd03fd7ffffc38ff830000000ffcfd7ffd7ceff02f
  | 0, 11 => 0xffe3000ffffc3faafeb2f02fc00002fcfffffff0030000ff8ffe3b2c
  | 0, 12 => 0x1c4d302fc028ffffffccc7f000eeffbeffd03000007cffffd03000
  | 0, 13 => 0xaae2befff83fff0000c3802fc3ef001cfff02fc02fffffc10ff83fd0
  | 0, 14 => 0xfd03c10ffff007ffff02faafeb2cffe3b2cfffffd0fd03c1000003c7
  | 0, 15 => 0xffffc38ff83000ff83c10000002fffff3c7007c00000003c0007c007
  | 1, 0 => 0xff83000cc03fffcc7f3c70000fffff83000007c3c7ff83000ffffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf5dc29baa63f640fafd7f0f8bc3acfafd7ff050280058801ace27d65
  | 0, 1 => 0xfe77fe5f0743c5ffdbffaee67f65fe77fe50a03c20fa53ea0fa73fe4
  | 0, 2 => 0xaa63f2431d829aca23d64fa702a4f053fc0fffc280aa62b24ffd83fa
  | 0, 3 => 0xf5fc3df0e27d650f88145ae63f24cfafd7f0fac03f0a23d64058c01b
  | 0, 4 => 0xea63f64058801af077eba0027c05018801afa73ea0cfafd7ffa73fa4
  | 0, 5 => 0xfa77fe50e03c20018801a0f8803af0502bfce27d65ffdbeba0000000
  | 0, 6 => 0xfffc2bafe77fe50fafd40fffbffe0003c00fa76be5559c0dbce27d65
  | 0, 7 => 0xfffc2bff053fc00003d650f8803af053e800a028200f8bd7a0003d7f
  | 0, 8 => 0xe03c20ba72ba40003d40fa72be4f053ffffa72ba4ffd8280ee67f65
  | 0, 9 => 0xfe74280fffffe5aa62b24ffffffff074280fa70280fffffc00027d7f
  | 0, 10 => 0xfffc3fffe76ba4f053fc5ffffeba0f880000003d64f077fc5cfafd7f
  | 0, 11 => 0xfff82800fafc3faa66b250fac000018bd7ffffc29b0003d7afe77fe5
  | 0, 12 => 0x58d45b0fac03afffffe4fe74280fe77fe5f053fc0f077ffffe74280
  | 0, 13 => 0xaa62b650f8bd7f0003c3a0fac17f058fd7f018801affffe80ffdbfc0
  | 0, 14 => 0xc003d40fffc285fffc29afa76ba4fa73fe4fffffe5ce27d650000145
  | 0, 15 => 0xffffffffffc2800f8bc00000003ffffc3c5f074280f0503c00024005
  | 1, 0 => 0xf8bc20ce27d7ffe77fe5000001acfafd653050280cfac000ffffffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 136 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 136 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 136 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 136 then wireAt i else 0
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
  | 4 => 14
  | 5 => 200
  | 6 => 200
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe5854e18d8bb0891d07878f1cee498f8c0b785e7b2dc3a9697d0388460f70cc25dcfb63b50e53cfd2daa7df71eae4a9e19d0dc890bf794bf
  | 5, 0 => 0x518247e7504427885034320d4fd581554bfa42c14bf94cfe48249e32426b12b7402ec5c340180ca23fe0b3973f00cc063ea21b4e3e8a5df23d1515133b1ae6b83a9e9c543a20694a394121ba38e83da238a3a81438a1b82a38972ef53426683c3423b47333c503bb30ead96730549f55300a6cc22faa8d1b2f349eed2ed5ee352ec0bf5c2d75a4bc2cfd76592ae8076b25ea870d2307f0af20f2b41e20e1598e2093ac4b205907661dfaa2761b62802619d0dc8918ba632d1572172e154b2a7b14a23049145017b2143ebd2212b860fa1123e391107319fb104737a10f89cc220a657fef0a105bd408fa2b93089208ef0609000901604986009f9a46001ef22b
  | 5, 1 => 0xa9a98d54a7eb2b12a6ea8331a62a9430a5a60e5aa5475da2a4e748bca3b26c95a39c0815a347918da2d9bf3fa1ce60f2a0c102d0a055bd5a9e9d4b659db7f1b39c44f957997e7add9906510e97e650a6973bb41996474cb6943aada6908fbf908feb8aa98ece00c98e12c7398d86a45b8b2f1d6587d0eee186f6374e82bd0fd6825e5f1e80e412f97e4549697c94effc79f9b34f79ad02ed788d0285782e51cd77ac95e0774de5287517cdda74b91d2274424f1b739f9ca17134c9be70fddbb070bd06437032c2506aa681a86a1d02406a13d5ed6720ba4066ad7399653667d865250d485e03e53c5ced53995c8ea2e15b7647eb59eceb2e59c738c857323328
  | 5, 2 => 0xf499ce99f35b23eef341e283f2fc7336f2b2655cf279b02ff15e3fc4f0c6e651f01a93b6efe2b482ed48ff99ec818b55ec2ec4ede8159d10e7466b3fe3d67993e3b07ca2e3401816e335c3d3e3246943e255572ee22205b5e0048941de447862dc3d2880dae0806fda81e37ada4f35eed86beb13d440ad15d102774cd0d20906d01159c6cf665278ce39afb4cd961462cc0383e7c80cee47c72b48cdc3198f3ac2cce36ec26e32b6c11e0010c0039f3abcbabf19bc62ae5bbba0846dbb41c5bfbae31507b85f2f61b6f2a2c2b6624b37b524fb9fb2b1d796b248aac6b225c437b1e9fa0eb18596c8b0c16361b05f40aab04fd935ae95cdc0ac968142abaee800
  | 5, 3 => 0xfb00860ffacc52eff981a8fbf902ff5cf75ea2e8f72d1440f5eee4daf50e7835
  | 6, 0 => 0x4c06e7864b29f2c94a9ddf6a499f19ae4996b8ec494068f647dcd74c4637ada744099ede43bc545e438ca30643008fa742e5c3df428713274149bbcb40bda86c40a3b3863cdd97603c194ee43abca6d3399ca66b393df5b338481177358d480d34e41ba733dc4ed833054d3b327c7d0431a0703c2ff1d6852f4278dc2efcc05d2ec86fcd2e2278742dc3c7bc2d3836de2d299f7e2c9b71eb2c3cc1332bdfaa4b2baa315929aa03b127a6b25f274801a72682b4e425a9ce352442a68323b7f5d7228457bb21232dd120cd19c61bde04401a404ce91886e889183b55c517a2a6b6163e719b124c7d470b8b0e6408f8b39006c6a99505304ddc04c36f2001fcf090
  | 6, 1 => 0xa50894b4a304fa49a0ffbe869fbcd9fb9f6683e59ef210199dbc80f79beb60b097a00faa97443339938a2981924f73ad8e58c91a8c7e9ded8b14505d885acfb5848fb5f9827b89de80bd7ff27ef7c7907e7a98b77dffc10e7d1812c87bb833497b3ea68a7aa3c0637a1ea62279bff56a76c5ee277497df5e747a5434747577fd744bcd4e741ae38671d7fc4b710d2bc470a2ec07704f405f70235e056f6675296ed843656e66862c6e5917de6cb46a0c6921a5eb68d651f7674d25b66711cf2a653667d8646a8f586455fb3363938dbb61c1332d619ea7dd5f3e9b105b9ff6d7595dcf5f535cd48d51b16e514f4675c74e47719d4e2ffb6d4dabe36e4c65983e
  | 6, 2 => 0xf1fa7d4df0f73589f0bb3d21f09884d1ee3f4a8eee343dd0ed448ad2eb0c2bfde8865fd0e7ad1545e7146636e708ad03e6a9fc4be6804f56e4f948cde2065f60e2025804e0048941da226944d932d72dd6882a0dd5fe33e3d5faf238d59c4180d3798aa9d1df93b0cf0e756bccee59c2cc3269eecb41f3f9c9f928a4c9c77a93c73718d2c72d62cfc700fc03c6cbd1a8c57e2f84c1ca31ebc0ca2c5ec047a634bb41c5bfba6280b3b7fbde4ab70e598cb6fe88c0b67a6c83b61bbbcbb4e69fc1b0b46aecaf7648c1ad8e852dac092051abd66925abd57362ab845ac9ab5134f3a9fd5440a9550c6ba8c1066ea800c496a7eb2b12a6e0c42ea6821376a5e25b97
  | 6, 3 => 0xfb439ac1fad67edcf7808877f71871dff6b9c127f3ab496ff34c98b7f258726b
  | 7, 0 => 0xe3c1d732e054aec2dda09adcd3b21256c2a4578ba323d1d6938a298166c80b75653667d8390efd9136487f012f8f293226460bbe1acbddc71944d73e145017b2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4281c4024101880400050810180e2016280c4020002840000408800080a201001082020003840004031008000000162988402003204010264100848c8201001902020a0388059264100800021020000c204d0214805a205100b20412016400c402c82108060864100b200220180990402002104099005100a04c8200
  | 1 => 0x18a200000384040042880800021014280c402110288058a64100b1402201280144028532080400050809440a20168102402002044050a01100c14c82014801c4020000000882051009040e20162814402c50388040c05100c20c520100000000852108040407100c20c52000000c2025103880400030802140a201
  | 2 => 0xc11010018a202001044040064880800c4101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3800000305080c0820000080
  | 5, 0 => 0x32548033010a122e0cb001e28a15245089426488901e3868c1628488
  | 5, 1 => 0x448459d023401a0e403203e5019e1c64c140258c921674e193648d16
  | 5, 2 => 0x5824d09465070e56a8c2520a4c940ea10864e3d3142454c250691184
  | 5, 3 => 0x625003030943af285001450510a128b8c9a4c9c493128ca1928054ad
  | 5, 4 => 0x12007020440a23527099412d81b51c0449268ccd122c099142898906
  | 5, 5 => 0x24a479c5c110a81e4848c0649a9422cd29270b918f0c01b841abda8a
  | 5, 6 => 0x1e4809676e80b9
  | 6, 0 => 0x2868b3e4ed5f2e283dabe1e9c9144ef17272869abd4e50bbc329d1a3
  | 6, 1 => 0x7d113b578fa0437cf59276afa12778b8b99345a0a74e3e0214efccbd
  | 6, 2 => 0x4eca10f5c9d914469c7b56b04a23283ca4078b90bc6a3de27288d735
  | 6, 3 => 0x1e3d397469d3ae46f1e3c46853a74e8d3924e9de4432d4d1686f87a3
  | 6, 4 => 0x809c7c37c3d38f6a3d73c24d5f422c8de236b049431e8ca192868b44
  | 6, 5 => 0x42d4a3e4e50a1446d5eb57c851be4e8d38f4e9dabe4e9df424eb8b8f
  | 6, 6 => 0x46509357cd5f0f
  | 7, 0 => 0x2850a1428513a72850a144e9ca14
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 68 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 68 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 313 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 313 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 207 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 207 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (24, 8), (26, 10), (16, 18), (16, 20), (16, 48), (26, 18), (24, 28), (26, 30), (60, 28), (62, 30), (32, 34), (32, 36), (32, 40), (32, 48), (56, 40), (58, 42), (60, 44), (62, 46), (56, 48), (58, 50), (60, 52), (62, 54)]
def r1sG : List Nat := [0, 0, 0, 24, 26, 16, 16, 16, 26, 24, 26, 60, 62, 32, 32, 32, 32, 56, 58, 60, 62, 56, 58, 60, 62]
def r2sG : List Nat := [2, 4, 8, 8, 10, 18, 20, 48, 18, 28, 30, 28, 30, 34, 36, 40, 48, 40, 42, 44, 46, 48, 50, 52, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 21
  | 5 => 195
  | 6 => 164
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe490904edf59a585c37bfad4c22d1f76c074e0dabef7c1c1bcd825f19d153a749c16e75b8ac4a4db83a98de77d1fbb1e6b52f08452d7ddf04d5253444a91b1ee30f6bb162dd8b08a1bd3d9fb0fc43a420bc8cd81
  | 5, 0 => 0x59fe981b57d447a153fe7fb053323c36507392a74e0a7f954c6ef6cf49cb6858482203a647c0968d45b18fe145ac8bd244174fd4433c336341983163418385873f6de0e93ea368e93cdbd0c53b5c077e393d598538643a2337e0ff3435dc274b3597acdc34adc7cd33fc281d3235ff1d323528e831cca9f4300ad86e2e27ac542d74fd442a1beedf223c2a7a1dfbe88b1d91b4fd1d742be71beef2891a6863c619b46cfd17d140e317ce648c170f6f1a16b807c015114b1914efd34a120a53810e9823a30ce714fe0b48f8350ad02afd0a97b53a0a7f81920899bfc7087d1dac085531180770aea4066f6f4d05217ed503f62d6602794a4301cbdcec004ab143
  | 5, 1 => 0xa2548ec4a164253ba12baf78a01cbcfa9f39d4c19e6c6c8d9d3e538c9ce6c7709bf3b6af9bd66e569b80885b9b509dc597126d1a955d46e091954e3a90b9b47f90531da48e6c59458e35d1e18ce6f6838c90ae348b4530448b2eb7e78ac28ef28a791d1188ff49d6887305c0863e8df1853d4e6e81d49c8a7faa4c107f417be17f0950ca7f06db6f7c36adf17b91a9ff7a63490e78eb17d2786c19b3767d7a3075aec86174eb6ee673eb87547255357e7205c58970f6cdce702ae5046cf818276bcb62b56b98cdee6a84b37669a1123b69392cdd6909113868b2e55967cf11816616f5f164efb2ba63c4ed4c62c5624060f1ae695f4dd8085d951be35d23878e
  | 5, 2 => 0xfa747518f8cae8c6f841b832f7d34315f65623fcf5f0b983f436882cf4275665f245c9b1f1fec5a7f0d3a4aaeef30e80eec388f9ea31aa91e728003be68db108e4fdafc1e4e219cde252bef7de5490cbddceb740dda2c7dedc2a4051dbc13b40da1b39a5d96a3587d88e6e63d759293ad601db27d5376877d4739cafd14b7666d05819b9ce5bb87ccd3a730dc9d9f348c6fdfd54c69ed2acc66eb51dc44464a3c36a9dddc3362fb1c23807b3c20c4534c0f38f3cc00db739bc356cc1bc09e8e3bb1af115bb07f022b8054d0bb4a2ecf4b47e1d59b0e5ace5b0d8c70db0449018ada36958ab83cd88ab7918deaa137c92a9597d0ea7a8ebf4a3475155a2b152bf
  | 5, 3 => 0xfeee5d3afd2661ecfbb09223
  | 6, 0 => 0x5e5d17965cb7dc245c4358d95bfc8bb45a72549f5a447585581a250b575e8cf05520dbb9546878094f7f01074efda9b34e0866dc4d54d3a94a5d770a4a2fc11a49fb52ee4968b5bc46c3f1824563143143f6759242cf0c2042aa27474137513d3eca70483ea55e6136fe683831c95a623086dc3c2e5c8bc22d4f1bbe2a0c74922a07af1529fd525229e206dc29a42bec29186e5428d6cd9d284ef2f027dd5e9b270fe1ba22dd9ca422a7cfb4226651e72078518b1e20ac6f1dec13431b2d707e19b565d918c456a21539161d11f623a9106662df0fcbd32f0df60a700d603d620c0fe6760b281df30838bf6e0795a7d2035efa680247aafc0095fe58005183e9
  | 6, 1 => 0xc62e3ea9c3b07b47c2a3927fc28d1a22c0914c90be66fc16b8fa4c25b6cffbabb69fde1cb4b4a6adb2f00c3ab28a5633b26930b2b1ed31f4b1e1d748b0b7eccbafb786ceaf9bf0daad39bea2ad0c9604abd82ef8ab745361a85c9eeba7d17460a2f73029a079903a9f91547c9f2d73bc9dd492579bb4f68799f2e1fe9850b4ea95a2cace93787a549373b4d791ff336591954e3a915cd87791288c2a8f4240e98f166cc68efe3bb08e44d2038cf1dec08cc61c418ac78e4685d4c82284de9fd17deca0477d1800dc7b62296b7798c7e772ba69b97205c5897139adce6f018e5f6ded23786db4f8616cd73de56bc2d2fe6bbe0d816787a0be62865e7d5f5391a0
  | 6, 2 => 0xff679edafefc9648feb5ff2afdfd34e7fab0aa91fa9491ecf8cae8c6f65de482f4d5c5ecf4275665f3cd266cf39835b4f149d6b3f124f1daeffe501aed2bffb1e7a6c976e5223ad3e45a3f20e36f554fe276f2b0e171decde12916b5e0f17148dec720cedaa5b390d88a11b3d86d9421d759293ad5cacec8d2deea96cea83d2cce85b9cacc76b31ec85d54a0c6330426
  | 7, 0 => 0xd1229a47b88e7d9fb0c2758fa92b7524a4e5cfaca213004792d509b385d3f3cd8159b5297d2307bf616ad6cd5f32b75e5e1e4c774a759e8420b8053b1c67ee0b1a3d9d911a38d81402274ca8
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0b5554000000015556a802a802a802a804444444444444444aaaaaa88000000015511551155115512a8000002a8000005050505050505050
  | 0, 1 => 0x220022002200235554000155540002a802a80002a802ad555554455445544a0a0aaa0a0a0aaa1555555540000000002aaa80002aaa805555000000000000
  | 0, 2 => 0xaaa8aaa8aaa8aaa95401540154000002aaaa828000000000055555500555555aa0000aaaa0000ab55555400000000000002aaaaaaaaaaad555505050505050
  | 0, 3 => 0xaaaaaa00aa00aa000154015401540156aaaaa802aaaaa805555000055000000aa00aa00000000015401400154014002a2a2a2a2a2a2a2a5050555550505555
  | 0, 4 => 0x88888888aa88aa88000000015555555400000002aaa80005555555555005500aa88aa88888888880001555400015556aaaaaaa80002aaad555554455555544
  | 0, 5 => 0xa0a000a0a0a000a0000000000001555400000002aaaa828554444445544444400220022222222235551515155515152aaaaaaa80002a805500555555005555
  | 0, 6 => 0xaaaaa0a0aaaaa0a00001555400000002aaaaaaaaa8000005555005555550055aaa00000aaa000015555555555115512aa22aa2000000000000005500000055
  | 0, 7 => 0x8888aa888888aa880154000001540002aaaa2222aa2222255554444444444440000000000aa00ab5541554141414142aaaaaaaa82828285544544455445444
  | 0, 8 => 0x222222222223551155115511111000080008000800080005555000055000000aa000000aa015554000155100002aaa80002aa800000000000055555500
  | 0, 9 => 0xaaaaaaaaaaaa00014155415541554154000028280000282d55555550055005500aa00aa000000015555554155555542aaa22222aaa22225544000055440000
  | 0, 10 => 0x222222002222235555555400001416aaa80002aaa802a8000555500555555a0a2a0a2a0a2a0a35551555141414142aa82aa82aa82aa85555005500000000
  | 0, 11 => 0xaaaaaaaaaaa0aaa00014001400140016aaaaa802aaa8000555555555555550000000000aa00aa01555555540000015682aa82a800000005550505055505050
  | 0, 12 => 0x5555555555555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2a080804202010141008014418200804144c0044240808040404011414401014100400f41c340044143008041014584414002094100808740c14004406080804
  | 4, 0, 1 => 0x3808d8041008d0041014c984105c08041008b004
  | 5, 0, 0 => 0x421420744a382804e9947170a01328500111255486c00444a384020a1d508e0414028a461402251c202073ca282993089508e0010f28a40080805147010500a28f810011451c0010f28a3a002145
  | 5, 0, 1 => 0x14397843ca2028008b9470500116a8e10b0280514380801ea2870500ad4e05360022a110140045146401e44a382990095450e541402950a0022251014d0008aa4280088948080a11128a1c094005
  | 5, 0, 2 => 0x10f224ca287380a0144050264028a6e080805143070500a74901001150850011b2b510140045682028008a2198500114e88020022b21cc42805140828744a2808008c145040e79128e0a103a55
  | 5, 0, 3 => 0x14407020aa2880e08794f88020022880a04207578384003ca20298001147190079328a781408051c6c00476a29d050889452c0a01129c1014004572287170aad0400087941050089328e101400f5
  | 5, 0, 4 => 0x1c0828022a284020201453c0a01128e0010f115141400f44a2872c0a1d451d0264028a1c08014514d00047ca381050e99453d3814028e081cf26514382804eadc4020a014405320112b7100021e5
  | 5, 0, 5 => 0x14740840ea847053201453d1c14028e100801e5147029900a90e1b0011472c0a013288581408051c1400480a2828b08894405081d12921c082805421400444a2870500fd490e0010f28a1c5c01e5
  | 5, 0, 6 => 0x14382808aa740800899450e0a64c28a1c5c080514382871ea281280089450e0458028c1c202805141400488a29400090d45420414028a8214004572287193ca84105008950800879128010080804
  | 5, 0, 7 => 0x147560100a381050095520e046c029c0a0022651c0021e4aa2870200f9450e0a023a8a1c8c01e51c1400f4caa470500114708040402bc10140805143a30500a84705081d470500112a8a38142075
  | 5, 0, 8 => 0x10140049aa4828100114299008932cc1c0024b50a0400422a2a501001147082e14028a1d2428052a3810500a4070804154a8e0010f28a1c08d00520384043ca290480a0145020079128a20140845
  | 5, 0, 9 => 0x1414004a8a142074499450e0b4c028a1c6671e5143a9020aa287020e7944020a040288020021e5144028444a281010089678804140288a2040045a0380043cb3c4000879450e0a6672bc10140225
  | 5, 0, 10 => 0x100021e44a20280090d44580a00228a1ce810551438280aea201480a01450e7410f2920a00222514396003cb58705001145170a0112880a0022251c0801e4ca14004228944050010a28aaa140045
  | 5, 0, 11 => 0x63810500a8470500115085320112880a5800452a1408008a38101009948080a04228a38140045147410100a3841900795c8a0a65128eb20021e51c202808ea282807e8944020a01128a1c080875
  | 5, 0, 12 => 0x29e0e00796d0e0a00228a1c145845
  | 6, 0, 0 => 0x9e28705081d850e0a600046982870500119c8a1c0828061438e0500119c8a1c0021e614d0700087987050010f2660028299008947510a0022661c140044d6d850e0a04c8069e287053201920e101400466a28705001185341c140046
  | 6, 0, 1 => 0x14dc7020a01920a0a0022261c140044c95851d0a0400469e3828008998505001114361438299008985371c0021e63a487050011a60a1c0021e63a384050011800a0a103a25143828008c18505001112661438281081d850e2e082806
  | 6, 0, 2 => 0x287020201450e5014004614382ce0011ae0a1c14004672287510a11803c1c2028053e384050011850e5814080600382990099450e0a103a264828705320180050011126514381053601850e360021e61c140800899800a1c0801e5
  | 6, 0, 3 => 0x42282800889920e0a0022661438280096d800e0a00211515747050011850e1008280614384000879851d1c14c80600382840e99450e9c0021e600dc4050011590a1c0828061c140044499920a1c14207614742800889800a20382845
  | 6, 0, 4 => 0x143828008958e8e0a0022667228280088980391438299514dc281001180210a00222514381050079850ea208280600384020a01451d1c142076143a8800879800e100021e56e384050011850e0a0023b600487050011400a1c5c2805
  | 6, 0, 5 => 0x281050089400a0010f22514dc28008898505300022260038280089540241c6c004514381050201800a1c8c2805be287050011850e020021e642382800889a78a1c082806143a8810011a78a1c0021e614382800935850e0a0025e6
  | 6, 0, 6 => 0x14380043c89850e0a002436c0287050011850eb01400461438105003d9b951c14004614381480a01850e04c4280614202810011800a1c6401e515287050011850e0a0021460054705001140101c2028451414d800889920a38140046
  | 6, 0, 7 => 0x6e38280089985080a00222614a02800889850e0a58004648287020a01920a1c0021e600287020a1d400a1c1039e500202810011450e041402661c202800879850e0010f266013c4050011450e2f442806143810500898708a2140046
  | 6, 0, 8 => 0x28e810011450e0a680046141400444d9851d1c0828061474700087985050010f226483829b001185510a00222600202800889450e0a0023e61c202810011a78e10140046002873a0a11400a1cb0280500381050099400e0010f265
  | 6, 0, 9 => 0x38405081d45050200222600847050011678a0a002226143828008b9800a3814004514807020a0187080a0022260029e0e0a01451f1c1400460028705003d450e0010f4b614382990079908a1c14004600384053201450e0010f3e6
  | 6, 0, 10 => 0x143998500119c8a6e38284614747010011850e0a1039e6
  | 7, 0, 0 => 0x28705081d450e0a00226614382800889800a1c14c80500282800889450e0a0400469e287050011850e0a0021e6143a8850011800e1014004514384050011850e0a6c004600287020a01400a1c0021e514dc70500119c8a1c140046
  | 7, 0, 1 => 0x51d1c14004600382800899520a1c140046
  | 8, 0, 0 => 0xa1c140045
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
  | 0, 0 => 0x33f3ffff8601ffc3e31541510ff0c007f87c63fc3e31981800
  | 0, 1 => 0xf073ff87fe3fc31cffe1f18cc0c007ffe0000001c1fe1800
  | 0, 2 => 0xff0f8c7f87c63fc300001e0e7ffff8fff8600003cffffe1800
  | 0, 3 => 0xff0f8c007839ffc3ff1fe1f18ff0c007f87c63b83a2199f807
  | 0, 4 => 0xaa0b8c0001ffc000ff1ffff18ff0e88007801ffff00ffe1ff8
  | 0, 5 => 0xcc0c00000001c000ff1fe1f1800f177ff87c63fff001ffff1f
  | 0, 6 => 0xff0ffc0078003fffe31ffffffff0f8c7fffc63fc300001e007
  | 0, 7 => 0xaa0a880000383fc3e31fe1d10000073ff86003fff001fe1f18
  | 0, 8 => 0xf177ff87c6003c1ce01e0000000007f87c63fc3e300007f8
  | 0, 9 => 0xfffffc667e39c03c00ffff8e700f0007f87fe3fc3e31fe1f18
  | 0, 10 => 0xf073fffe01ffc3ffe01e0e7ccfc73ff86003fc3e31fff800
  | 0, 11 => 0xffff8c007839ffc3ff1fffff800038c7ffe01f33f001fe1f18
  | 0, 12 => 0x1fffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x33d0def84027c3d3c39543531ffd04057afcf4003c01985e42
  | 0, 1 => 0x50a0617847f803d02c7ffbfbdcf6f2f7ff8203ff03f9e10080
  | 0, 2 => 0xef7fbf87a7803f28101ffe1ff003f01ffe02003dfefff95ec2
  | 0, 3 => 0xffcf4e785878fff3ff9e11e800f40000607803b8fee79efe5f
  | 0, 4 => 0xaa1f9e8007dfc003ec1fffe9caf5a9887b807fffc13fffbffd
  | 0, 5 => 0xc02f21000007c003ec5543f3150a567771fdcfffc1381efe1f
  | 0, 6 => 0xfcaff107b8003fffd01e17fe3c00f207fffef6bd4000006003
  | 0, 7 => 0xaf5a9ef840783ea7f63f535b10000b1e7b790bfffd855c3f31
  | 0, 8 => 0x5652757afcc44201001ee01c0f400e7847e83c23d80001f7c
  | 0, 9 => 0xfffff07e5ff8c0d403bffe1e3f0b0407ff7ffba87ee3401f20
  | 0, 10 => 0x55e0677ff8277c23fc61ee17fdcaf6177bf90b3dbcbde16080
  | 0, 11 => 0xffff6f1848687ff3fc1fffffc000f0e7ff820ff2c101985e42
  | 0, 12 => 0x1ffffe2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 4
  | 5 => 205
  | 6 => 221
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xabde4a319e39c3aa7f417be15b53e7e8
  | 5, 0 => 0x4d5d40444ae77ee14a2fc11a49fb52ee491c6ec648b25dcc488c52984882403d444b92d342cf0c20414a981e40ad4b5d3d0bee543b788ad83b37a77e3afb868c3a66f07138a5235b37484a43359d0d1e3442bf3b342fc0b03414045932fafaa630accdda2fb6f4782f490ddd2def36912dd404512d9758a82cf08da32beb92b12bd49f032b5ae3162b4c83be29d1acde27f01c43255adc752490d87a24108500238e2e7c2377b05b233f3a9821f0e930200aef371fd076bd1d2465341d1de9341c67ee0b1b86527d1a3d9d91191172d71854a2581798cb2014060256140190e611bf7f950c99170a0ad1c1be053bbfe003e827aa039560cc015cdef501597a87
  | 5, 1 => 0x9f60640b9d3f3d489bb4f687999335c49719f05b95c3244b92d509b392cfcd8b8fb87d928ddc34cd8d15ab178c930cb28b1cff028aad4ae786c5449d8689eef68609b88685d3f3cd8298508b80ec9d3a8065b6307c2708247a7b205f7a60a66f7920be1675f683a5745954d172c0ea1e723474fc7214008e71f75d3e71eaed21717f499470d2161c6fc7f4fa6fb0cfae6defb2ef6c80e1b06ac8e4b7693b8b5b6586c65364e6ecd462865e7d62236e7360681beb60098cc95f854a5a5f5391a05ed447a05e1e4c775bfc8bb45b3c985d58627530581566475742664d5660007e563b4acf560bd9b9549d25b153497b374f7f01074f4352304efb8ecc4eef1ea5
  | 5, 2 => 0xf468c09ef458891bf17b0969efffdac2eed0c772ee2b10d1eddeedd5ed71ee50ed3ffeb3eccc1ef4ec115f21eb817cbfe8c25126e7033ddae27fe795e2387e5de18ea52de1616328e14e87f9e0c77656dff135c0df616a3adddcf638dd6790b1dc5af78ddc12233bdb6b3c67db5cce62d9cff411d9a3d331d81737ecd7a5a397d66ae6d6d60b7d9ed5baf3b0d530cd1bd3ac2255d1bf54c2ce85b9cac91dfd54c8339ab7c829fb68c3abbc83c15c95c5c122d701bcd6d0bbba8574e1b94478c8b88e7d9fb5f73dc0b448b408b34f08b5b332c93ab2d798c9b1110877b0619096b0476fefaed0d5b3a92b7524a8a24490a7910f26a3cd6948a38c9feea0745412
  | 5, 3 => 0xff328e7bff18bc97fda5351ffda2d6a1fbe5efbafae4853af8d96105f88ee9cef6f693b5f6afbe03f62527aff552a7d4f4e7cfe2
  | 6, 0 => 0x445e367d42a4d7b041c788de41add2ab41782dc6414a981e41198cc14082b7d04031df373f2ed2b23f087e6b3bd653143b4d48c63b0dd7453af01557391cfd91389af75a36fc7e4e36c831cd364db4603484217c3430462c33f562683330c9512f6767cd2f265e2d2d8b32a72c246c532bcc83902b3a08d42b21c25529eee8cc29de33df29c2915f244abdba23a3cfc4227bf9862051a90c1fe836311e19899d19f82b551943b97d17b655ee16a63733154376031355d8d1133c174a10c692c60f9f7bc20f0569e00de22c090d4f12330c99170a0b7b21fb0b5e997d0b12039908f072ce06c6225405ae739b05271e1804ef2b3002587f5e01dd3755018fa1c0
  | 6, 1 => 0x9560467f9409aec9919a8c2690cb0ee8906546fd8c26b56e8c218fa68bea66448be7ff488b32a04a8a2be4648a016f8988633f51881e9dc4880c489487271ee1867f2c138634cdb684dfda79818518767f5d8e767db42a847b35d1fe7add2d347881bafb7800731176a859d574685c7d725c7890723d3aa86fa6d2936d738d916d4e52e868cf341767f6157267ee39f266a0421165eb53236505540265007d2a643257f26304fc6862a5bcad616ad6cd5edc5b295dce554d5afa3884582b078f547c4b6f53ac821553802aa8528e11454ef2b27f4eef1ea54eddb08a4ce1e6e64cdf4d914c8498174aa6d13a4a70dfc048e9f6c24853ddc147fdffd545bde63b
  | 6, 2 => 0xe02c2911df87792adf503134df27986ddde55a01dc5800a5dacb947ada3f6721d9d1d6f1d7c1ea25d70f1a9dd6177c6fd54d5e5cd31dd98fd0b1912dcfaf19ffccad6bd0ca011d10c9c4c38fc79a7315c710b592c5cda1a8c3c15dcbbea2891abd4a6355b9f5ec8eb9d7929eb90b1695b81aee53b6cb362eb6ae9b28b29a675cb0f3a845af538abaae1cb33dadf05bd0ac7f6df1ac1fffb2ac1b3a35a9ad1fc7a962e3a7a90a14a1a6f3f7e4a5170262a4e5cfaca41346b2a403bdbda3612f1aa292d48aa2130047a16944b8a074cabda02e17639ec082bf9eb9aac29e8d53559d54de909cef1a329c0bb6759b89bde999ffdb2c99d9132e98e9152e961c57e1
  | 6, 3 => 0xfd4f6edffd38dddbfc0dce55fbc51578fafa2682f939b6ebf7973959f70f6671f67be79df66b0519f6065acbf48a2ae5f34d38eef18e07f4f115197ff000ae98eeda13fded8dceaded559ffbead57825e7de3c41e797c824e718df22e707fc9ee640298ae56eaa07e3fe4f6be2a4a7fbe106bd8a
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeac872f5e8b9f5ec8e9e7b792b9c0899404a8681083ee011902957f7c712ad22850c99170a01faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x91904000010440190051000080a20000108200002104040403100324c82006880c40000018409900110034081200809904000032040000030800180a2004801c400c53108000000001000c81020301c4000000000400000020000e102688144000000000c00208810000a1020880c40000000001904210000002101
  | 1 => 0x3144080042880000811000018a200000384000001080000c410000014200003244000060880340852008418a4048132080202641010000a1016400c4000203880210629000280e20042908400000184052203100404c4200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc2040
  | 5, 0 => 0x24505125024c24f38918d30508c2c62891892422001c6144
  | 5, 1 => 0x24619b699241612086597185309144249216554209093192
  | 5, 2 => 0x2620c919611d2611828057de31d18c70b082089146309251
  | 5, 3 => 0x2464c61960a718925598700496418c18d18d2888cd186182
  | 5, 4 => 0x24630624618925090618c40890270618618c184984246a27
  | 5, 5 => 0xb2ba461827cd2d93192662490aa186a4964929318814c116
  | 5, 6 => 0x162674452d624d2468c6
  | 6, 0 => 0x2b05ad15628d486bcdbc26c246e34d08c791156b4534d446
  | 6, 1 => 0xb30af24248d373bc9c3130cc51c821b1bc434634908d249
  | 6, 2 => 0x1af246348c463351113422513494864911b4091332106c92
  | 6, 3 => 0x22d2b14b118a1311af34d1822b234d346bd26cdbf210636f
  | 6, 4 => 0xd92272251d11c91248c86346befb8dc863714824b2c46351
  | 6, 5 => 0x186271352372272351c8a24d18d1562afbc8271206bcd470
  | 6, 6 => 0xd44935114a5b219b6d135e492482c8d37124d375182
  | 7, 0 => 0x234208d08d08208208d082
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 4 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 195 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 195 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 164 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 164 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (1, 3), (1, 5), (11, 3), (9, 8), (24, 8), (9, 13), (11, 10), (26, 10), (11, 15), (47, 15), (16, 18), (16, 20), (16, 48), (17, 19), (17, 21), (17, 49), (26, 18), (27, 19), (24, 28), (25, 29), (26, 30), (27, 31), (60, 28), (61, 29), (62, 30), (63, 31), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 49), (43, 35), (47, 39), (41, 40), (56, 40), (41, 45), (43, 42), (58, 42), (60, 44), (47, 45), (61, 45), (47, 46), (62, 46), (56, 48), (57, 49), (58, 50), (59, 51), (60, 52), (61, 53), (62, 54), (63, 55)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 11, 9, 24, 9, 11, 26, 11, 47, 16, 16, 16, 17, 17, 17, 26, 27, 24, 25, 26, 27, 60, 61, 62, 63, 32, 32, 32, 32, 33, 33, 33, 43, 47, 41, 56, 41, 43, 58, 60, 47, 61, 47, 62, 56, 57, 58, 59, 60, 61, 62, 63]
def r2sG : List Nat := [2, 4, 8, 3, 5, 3, 8, 8, 13, 10, 10, 15, 15, 18, 20, 48, 19, 21, 49, 18, 19, 28, 29, 30, 31, 28, 29, 30, 31, 34, 36, 40, 48, 35, 37, 49, 35, 39, 40, 40, 45, 42, 42, 44, 45, 45, 46, 46, 48, 49, 50, 51, 52, 53, 54, 55]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 31
  | 6 => 409
  | 7 => 604
  | 8 => 187
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf781ed28f6fa0d0ff1ce14c3e4bdc16bd2007e2bcc5b6be1c1ac19dfbd8d4d01ba346190b3efc12daeaf2bd9ad092bd399b75f238f8dabd58d15b9568aa644c082b06cad7964fcab75a487375701e20952edd8c2494589573f56f06b328f30652fa5bdb1283784d724de99660f945c8002cc9c7a00df2f26007b4b3c
  | 6, 0 => 0x25c887c4259d9ae0256e2f3024684a6f2433327222e8d00c21ecf83321ade46620f78bae20ea8b73209fa9bc1fdc96f41f3ba55b1e4260531e4259a31d98d8401d2582a91c32f3f21be6d6b51b663ed11b2342701b0920a71b003bef189c252817ace86d177c24c6177170ee176c421a174e6e95174afdc916175fc516020d4614f7c0ea14d2e7dc13cfdc0f13acd58e1351aa821343eedc131fbddc1314d6ee12fcb75b12faf3b41244d8e41100321e1043983e0fc7e1e40f4aea010efbc69f0d9b2a640b907fa30b06a3a20a08234d09a2836f0959906b08454aad07294c5e06f37bbd06ec36c204ab5bb503f48efa02f8cf58025ab544018e002300bf18a7
  | 6, 1 => 0x496afadf495571e84859b778478b4d7547313959470694a1468ab08b45917ac1457a831345232a8f4520c45a451d7e4644e9f5b344dd5b5644b28a234389a7a8435ca4fb43481c7c425bc8f0421f820641a56108410f28464109ccf33ebf5c103e15d65c3dc299f73d97606b3d545d6a3c5d338d3c46a0fb3ba534f13b6f9b753a8c25c43a3c85f8398a7c9238dd624f3787889236c74378367f26b43629b15835bf156334fb811e34d87a9d3390e857331c053932f8feb832dbf560317c0015305a772d2f89a8812cbeca182bedc5d12b9ae7212b80b0652b7540f52ad870cc29cb2fe029050fa028edf87228e5272b28b1636b289f2331289838c628003a54
  | 6, 2 => 0x73a4f0bd739cac3773657c1773590f5072f8ec8d7299d7f2727cabd571c4fcfc71bc953970e4e66f705da67870000daf6f991e126edfba6e6ed892096e9ec6d06dfb5b3b6c56b28e6b18e9cc6af5e34b6a0d4c9969dc25f668fef5ca673fbee066e95c4366d7c8d06665aa5b65a4c5d76581bf566336133662d8cb5d6186cf60612dcb1e61175b2d60d881d560736c375efc0a5b5ec234615eb7acec5df956675bc2c77c5b94c6a65a5c0a245a03844059cf3f5f59606bb0593d652f590cadbb576834c3561edfa955c0147354ec59c752664be95233120c51c0517551a71f784fa872994f34bded4e4088334d78e67a4c17e98e4ba9d3944b9ec6ef49f88a85
  | 6, 3 => 0x9f8e79029ee96b359ecad3fc9eaf58959c2b68539c2637eb9ba24f159a8483ca985252939833b312982f4c1297e24f5797b3746097b07d6e97a020fb9715a3aa9686aa2396451ef796287e879620cdb9949ce396947567b69419aea493d611bd92c2b7249280735a92522c279112dd288ee0b05c8edd6a488e8a99d18d622b388c95ff338bdcacdf8ac8737d8ac502b189e1cbeb884cecc48739b72a86cbaf6a856a29a684c6e26a8230f0aa81f8a66b8093702e80710e917e80a88a7d8764d97c6ce0547bdf47827aa1cf3e7a1e49e978f632b7789d6d52788feb9a775864ce76c9288c7674a179759539e87576c4be74d78dd67452eaad73dbc2ee73c7f73e
  | 6, 4 => 0xc77120e8c7132a10c64d9d8bc59aaf6bc5761401c521266ac4c5f5cec40aa386c3eed32cc3c9f9b6c36c3c6dc0dfaa11c0bb7900c07bab65bf8eb4d8be01fb2dbc59c3f4ba346190ba295d2eb95ec9e6b89ac942b819be22b7d99b32b7b694b1b7747781b75e6be4b5fe7699b4b7f768b431d2f6b171046ab13c9edfb0e189dfb0b92d8ab0560419afc0a5e3af87932caf648cabae11317aacd3d68dab23472dab0731fda9ee8eb4a9cb8833a98398f3a96993e6a95f0a6ba91fb509a8d99a93a8b8ef0aa8b5a8f6a88c8e3ca8319cf6a779f702a7076b63a655fa48a6305aeaa5f83be0a5365d9aa5222040a4853ec4a231c068a1a664319fc9e9f49f9e76dc
  | 6, 5 => 0xef594c6aeeb932cdedf49a14ed9d5645ed984ed1ed00c7deec9ce3f4ec70379feb820573eb7d972bea561b85e9bb8ae6e92ae060e74c990fe61ea7a8e5e666c8e5369a21e4c23d2be48a8617e45eeb57e3311f07e255524ce1736062e10bcca8e0bf0984defd2283de464c8ddc870183dc78fab2dbcdebb8dac6834bda80df53d9a47bd8d989f244d96ed04bd8c40b1ad89de4a6d881c8a2d8802005d7999e19d6fb2932d66af45cd63202a2d5937f38d57078b7d5658df9d5084eb5d449a32ad39aadbed23d35acd1f6193ad1ee4dc7d1734113d163566ed1404fedd138853bd0df5a23cded7163cd830333ca49563fc9de777dc998e491c934fa39c80c1e2c
  | 6, 6 => 0xff91ae90fec3e67afe804993fdae7a26fd6ceefafce3a190fc1f192afbe3fa4cfbbd14fefb7d8aa7fb4b9f10fb074831faf717fdfabc5a1afa373097f840e752f6cbf456f662210ef59e310bf572ab53f56f3a87f40d7516f3343a21f162538cef657f8d
  | 7, 0 => 0x1ff867781fe518381ea89fbe1e1b2e8b1de93ccb1dc2a24c1d79aa8c1cfe81b51cc9328e1bf4b44a1b3609e11aa51f3a1a81704b1a20e8d41a0a201f19d6e254196939d2191c8807180cbd05176a6ff916b303a41674e95d1656f99b156f2722155e2126140467c513fa91c713b13c8e11428062103915950f9f8c4e0f88b3880f7412130f66eb650f45142b0f250b2c0e310e5f0d4c96070d14f5cd0cf1ef4c0ca723300c5be1980c49b2350bb25d320b77704208438de307a2f7a007540fce075016a505e0f0500560aa7204ad5e0d0451cc9a04477eef03dc30aa039d177a034aa84a01722c80013c182a012d94cb011911a900be802c001c45a10010041b
  | 7, 1 => 0x39b8bc0239925444393fefff38fe97de38f018e93889bf72383ffab6382d8f773809d1e0378e0f843729f27336f2504936e64155368e6c5f35ccf2f835389f9734c730bd3459aef9333fecef331d2fe73311ce5132fa29663293c87b322e923b320b8bba317c001531634ea3314ffb3e313dc846311c463430d59b57309c69a1306461c72ff270ac2f76da822da362162d7241802d4ca52a2c6f707d2ae6ef722a71ab6e2a6a8d1729fa1971293af7802920d6ee28cc0ea0289037b82710571425791f77255dffbb253af93a252fa4c324c4815c24367886243332722363757d22a39c5a2272c853222b07912228c59021da66e821a79f79214525f520104199
  | 7, 2 => 0x53561912531f7e7b524aa38552084b2c51fbbbb351af8c1e5170136451529dc4513f899f50f865de4f5f234f4f4a256c4f1874eb4e3c11704e10be834db9c2c54d7df7ce4d0e53624c7de44c4c36b62c4c17e98e4bfbcd8a4b7b89d44afc9a304acf5bef4abb17904abaed75496afadf494f193049376d6f491466ee4910e1cf48e29a9c488e0acc48606377463f6b224625ce2245eb319d45701e22453f38bf45166e0d44dd5b5644ba54d5447f5f9c4421a80f43f299ad43bdc42542f9159c415e285e40e6327b40a1669c408d440640437f4a3f9fabee3f73c4e33ebf5c103e098a5f3d1bf2473c7bdb083c5d338d3bc01a9d3b9f59253b86231439f7320a
  | 7, 3 => 0x6b9867476b6f4ef26b6888696b1330b16af02a306ad9b6196ac4e77d6aa0135d6a6772746a3a5f1d6a36bc496915d84d683aa4376821124f680e0b596739968e6702c65b66f87fdc655c4e5a64f86a7064dc58746493563e6483cd4064499c76630fac1d62eca59c62df847562d8cb5d62adb27b628c6a886186cf60605a53ac60431aed601407685fb0237e5f0fe0325f00935f5ef7b5895e6999ad5dfc82eb5cf286dd5ceb5e295c8048ac5be427545b799ad45b66217e5a79a54a5a2e99a55a2cc3f45a1bbdf85a0f56b159a7f45a59606bb058fd276758c20497583c421358048aff57f1606e562ee55155a973975503c38c53aba0db538ed0be53878570
  | 7, 4 => 0x89e4b0f489d0fe83896457d2895abefd8952d794891559d088d4431e874f8de98738119c86d42db28687ba5685695839843161b5841371a8838b640882ee16fb828addea820ee789816b965f81488fde8111d53c80ed908980de33ee80ca8a08803b4860800315897f48326a7f348d087ed0a91e7e80a88a7e7658d47d6b8e997d2d79607cf70da37ce0aeae7ccd7dcb7c85f1297bd8a2127bd6da417b477b657ace14b67a4dd2b479c81d3078391ae977496a09772ab2d976c9288c74ec316874d769637452eaad74391d8f73964a89718b2608716063cf70827fab700eb7ac6f6ddda66efc04706eaa2c976e74eb9b6e6a09a76e4703266db1357f6bbb6dc8
  | 7, 5 => 0xa3de66afa36c7594a333f748a303ad69a2fae475a2ebb8d5a13530fba12b6100a0ba2447a0855b69a05583c1a0327d409f6f4fdb9f67cab99eb1c3c19debb0569da3ed7a9d80e6f99cdf6a7d9cc2af719c7f14889b62a1b49b53791e9af1f8a09ab709779a399e549a06608999bb987e99428cac992d1e4899179fc89903f63698e83418983c3b3a97fd6b5a97b07d6e9785ee3496e3c84d9582210b95546bd0949a1183944cb5389428f2b89419aea493d933dd93d611bd9395287593726c60934ff48a92f9ae42917d6985913ca73490f2ef9690cd7a0790880b65903926a68f8cf8c18f6eb9328ec451bd8e9d47588e7a40d78cdecc538ac8737d8ac502b1
  | 7, 6 => 0xba4d6184b99fd30ab949f23eb9238bb6b8f9db6bb8f56b95b8d6d4eab8997bc3b80431b8b780cfbbb77e8dbab758a4ccb703ac90b6c22164b6b7a92bb52bb7ccb528746bb4892d2eb4749255b4603763b34d471eb2e2501cb2a359d7b226fdd4b1f4b804b1c5f676b18896bbb14a7c74b13c9edfb0e9a2f8b0de3693b0ce6252b08bd20bb0790a9ab0560419b044ba39afb5dacfafae9a9daf5a27acaf3a1f85af0603d3aee5e214aea79b2dae7c8ff5ad5c62cbad4fc582ab377bdcaacefcc8a9f37281a946f7e0a9114592a8aba0e2a89c906ba8758606a8527f85a8442ce6a76b4f4da70aed3fa655fa48a5ef34eaa54714f0a4de7bb2a47479b5a44fa03f
  | 7, 7 => 0xd793416cd76f21ded74c1b5dd7473aaed74112a8d7120befd70437add5d51448d56895b4d4e65e8fd4a7d006d4138bfad1e39e95d1c7e360d19c6925d18f4277d176bfb4d130e37ad0b92cb0d0656311cfca8046cf2e0516cf0ecb8ecf00b319cef39fbcce95b829ce8368cacdb8e0f1cd8357a1cd2585cccd197cd1cab67541ca1ff028c88bdcdec79e44c6c76aca4fc72a8082c722d832c6faa50bc6f5e952c6af14d6c6720e5ec66ea45bc6166d25c58492f6c50fba8ac4cca2acc4b98e87c3583e79c2aec2d5c24efd74c1f906ebc1438dfbbfc70d9dbf1f539ebebb2dbfbe390894be34f25dbe12bb2ebd728f6dbbfcd59abb9f5d81baa765f1ba856ced
  | 7, 8 => 0xf6fb34a4f6c05a35f6839348f59bd365f545a6acf40d7516f3f82decf2c6f385f1195156f0ccf46df07b02c5ef594c6aef1265a0edc7d79ced8d83bdecff8014ecb91f5fec9ca3e1ec17723aec16262ceb8c4128eb49207aea01d0d0e86a226ce8538ae5e85192bee7ec1c96e7091277e69551c9e6341ff9e62def72e583227fe542f83be529538ce4c367d9e3d4ca2de38b94d5e37a1297e28a04cae25296f1e20b1b97e189bea4e0b9caaadffb111edfd0b776df78dbb4ded09e9ddecd5889dec3fd5bde91cd35de90a8c9dd7e60f6dd22f5f6dcf9d80cdc7a461adbff3966dbd14599dbb4a91fdb9b557cda778c38da753f05da3fbdddd8114742d809fbf4
  | 7, 9 => 0xfffea3a6ff77816dff640b3dff547aecff1f3eceff002753fe347e57fde65ee7fdab2932fd99ff10fd94cf23fc457a60fbb39904fb85e278fb2d2338fab3bc12fa5d4e62fa01bf3ef8ec3765f87e8759f874971ff7f54a0af79f96bbf786ff07f76ee3dbf76b0da0f760f6a9f748071f
  | 8, 0 => 0x44aae8624433319842a809fe40fd5c89409f8ab4408d44063d99f5103cc117773c05e1c63a9cdd1a3a2919be392a12193889bf7235db239334bd92e3323532a731b30d7c30a941483069bd2d2dbb214e2c9d909e2b384c952ad2a9b428a5bcb427d93e0026c74c06265c550425029ba324c4815c244d7067241a19e723f30f8223d0090123bebf2122d42c942085ba6f1eb180c41c8b4a7a1c02e4e51ae554351a01f531196939d2122bc8a911b6e00f117fcfcb1101c9f5108a262d0ed133ec0ecd7e060e9187990e532e160db3a33c0d359d660c9500f20a9f6c0307f0d02406940e55046cf47e0451cc9a0402104d03e572760306fda9019bcd0d011dc737
  | 8, 1 => 0xad7136f2aba7945fa68bd339a60dcd63a38fee89a0c6aa129e60f45a9de491ff97941ecf9660873495546bd0938a46819150519690dbaaa2909701198ea1b5b78d8425078d29a2818b1d15ca8af19b8f8ae474e1877f470c8513d73f84d0ab2d83b31a7d83199136816c4ed87a98c065795af538779b444e752fd4817278be20711403f86c96dad26c8cdfa26bf88c416bee9c076a75398c69fd9830690b0d39684ad96a63e033f760c081b75bcd8fcd5a0f56b158bcfd23583d6cc1574ecf15563d6c9d5514da2a538ed0be5310cae851529dc4509cfade4def43ed4cae6cf64b8b4c2a4b0d46544a7e3c95490e14d748a30f48465f78f84633febd4541e848
  | 8, 2 => 0xfe96364ffe6ba077fd76da79fcd4c3e5fc8f5eb8fc4e4806fbcfa734fab21684fa4e329af8037aa5f42e45c1f28c5bebf071128bf05ab396f04782b3ee9a4055ebeba476eac36ef1eaa4b7c1e68136c5e2760958e010dfbadfcb65f5df5c7d15de8d3599de6a2f18de53bb01de1a1845d7fdd228d5f72ec6d5994774d544585fd3bd1fd5d35f5289d271ba71ce63f497cd95c2e0cc3c097fca5896e9c98e47ffc634e73dc5825014c575c09bc4cca2acc2c42a54c242cba7c18ac36bc088584abfb0bb14bf942fc8be769f18b9653685b8b93da7b7f96484b3bd8432b25ec8e9b1838f47b14a7c74b0b62913
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc708d5a6c68acfd0c02871debc1d1430b40748eeb158ad0fb03b1c5fa423463077cbd18249134c5c46d957713d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f5f0f0f0f5f000ff55ff00ff55ff0000ffff0000ffffffff0000ff000000ff00ff0000ff00fff0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf00ff00ff00ff00f00000000ffffffffffffaaaa0f000a00ff00ff00ff00ff000f0f0f0f0f0f0f0fffff5500ffff5500ffffffff00000000ffff0000ffff0000
  | 0, 2 => 0xf00ff00f00000000ffffaaaaffffaaaaffffaaaa00000000f0f0a5a5f0f0a5a5cfcccfcccfcccfccccccddccccccddccffff0f00ffff0f00ff00aa00ff00aa00
  | 0, 3 => 0xaaaaaaaaaaffaaffffff0000ffff00fff0f0f0f00f0f0f0f00ff00ff00ff00ffaaafaaafaaafaaafffffaaaa0000555500ff55aa00ff55aaff00ff00000f000f
  | 0, 4 => 0xffffffffff00ff003033303330333033ccfcccfcccfcccfcffffaaffffffaaffaaaaaaffaaaaaafff0f0f0f000000000000000000f0f0f0fff00aa55ff00aa55
  | 0, 5 => 0xffffffff0000555500ff00fff0fff0ffffffaaff00000000000055000000550000000000ffffff00ccccdcdcccccdcdc000055550000555500ff00ffff00ff00
  | 0, 6 => 0xaaffaaffaaffaaffffffff0000000000ffff00ffffff00ffffffffff00ff00fffff0aaa0fff0aaa0ffff0000fff00000f0f0f5f5f0f0f5f5ffffaaaafff0aaa0
  | 0, 7 => 0xfff0faf0fff0faf0f000a000f000a00000000000ffffaaaaffffaaffaaaaaaaaffff0000ffffff00ffffffffaaffaaffaaffaaff00000000ffff0000ffffffff
  | 0, 8 => 0xfff0fff0fff0fff0f0f0a0a0f0f0a0a00000ffff0000ff00ccccccccffccffccff00ff0000000000f000f000f000f000000f000f000f000f00000000fffffff0
  | 0, 9 => 0xffffaaaaff00aa00ffffffaaffffffaaff00fa00ff00fa00aaffaaffaaaaaaaa0000555500000000cccccccccfcccfcc00ff00ff0000000000000000f0fff0ff
  | 0, 10 => 0xfafaaafafafaaafaffff00f0ffff00f0f0fff0ff000000000000050500000505000055550000550000000000fffff0f0ffffffff00000f0ffffffffff0f0f0f0
  | 0, 11 => 0xf0f0a0f0f0f0a0f0f0f0f0f0ffffffff00000000f0f0f0f0ffffffaa00000000aaaaaaaafafafafaffffffffff00aa00ffffffff0f000f000000ff0f0000ff0f
  | 0, 12 => 0xffffffff000055000f000f000f000f00ffffffff00f000f0ffffffffffffaaaa000055500000555000000000ff00ff00cccccfcccccccfcc00ff00aa00ff00aa
  | 0, 13 => 0xff00ff50ff00ff500000555500ff55ffffffaaffffffaaaa00ff00ff000f000f0000505000005050fff0ffa0fff0ffa0fffff0ff000000000000000000ff00ff
  | 0, 14 => 0xf000f0fffffffffffffafa00000000f0fff0fff0fff0ff00f000f000f000f0ff00ff00ffffffffaaffaaffaa00aa00f0f0f0f000f000f03333333300330033
  | 0, 15 => 0xccccccccfcfcfcfcfafffafffafffaffa0f0a0f0a0f0a0f0ffff00000f000000ffff0000fffff0f000ff00ff00f000f0ffccccccffccffccfffff0f000000000
  | 1, 0 => 0xfafffaff00000000aaffaaffaafaaafaccccccccfffcfffcfffffafafffffafaffffffff000000ffccccccccccccffccffffaafaffffaafaaaffaa00aaffaa00
  | 1, 1 => 0xfff0aaa0ff00aa0000000000000f000f00000000fffffafafff0fff0ff00ff0000005555ffffffffff00ff00ff00aa00aaaaaaaaaaafaaaf0000005500000055
  | 1, 2 => 0xffffffff0000005500000000ff0fff0ffffff0f0fffff0f0f0f000f0f0f000f0aaaaaaafaaaaaaafffffffff000005050000000000005555ffff0055ffff0055
  | 1, 3 => 0xff00fffffffffffffff00000000000ffffffff00000f00ffff5555ffff0000aafaaafaaafaaafa0000ffff0000fff0ffffffaaff00ff000f000f00ffffffff
  | 1, 4 => 0xaaffaafaaaffaafaf0fff0ff00ff00ff5500550055555555fcfcccfcfcfcccfcff00ff00aa00aa00fffffffafffffffaff00ff55ff00ff55ff00aa0000000000
  | 1, 5 => 0xf0fffffffff00ff00f000ff00f0ffffaaafffffaaaf00000000ffffffaaffffaaaaffffaaffaaffaaffaaffaaaaffff5050ffff5050fffffff000000000
  | 1, 6 => 0xffffffff00005050000000ffffffffff000f555f000f555faaaaaaaaaaaaaaffffff0000ffff000faaafaaafaaffaafff0fff0fff0f0f0f0f0f0f0f000ff00ff
  | 1, 7 => 0xfffffffff0fff0fffff0fff0f0f0f0f0ff000000ff00ff00000000ff000000ffffffffffffffffaafffff0fffffff0ffffffffff0000000ff0f0f0f0f0fff0ff
  | 1, 8 => 0xf000f000ff00ff00f0f0f0f0f000f000fffffff0ff00ff000f0f0a0a0f0f0a0afffffafaffffaaaa00000000000000fffffffff0fffffff0fffffffffff0fff0
  | 1, 9 => 0xf0f0f000f0f0f000f0f0f0f00000000ffffff00ffffff00000f000f00ff00fffffffffffffffff0ffffffffffff00ffffffff00ffff0000ff00ff00ff000000
  | 1, 10 => 0xffff00ff0000000000000000fff0fff0fffffffffffff0f0ffffffffffff00000f0f0f0f0f000f00ff00ff00fff0fff0f0f0f000f0f0f000000000000000ffff
  | 1, 11 => 0xfff0fff000000000000000000f000f00ffff000fffff000ff0f0f0f0fff0fff0fffff0f0ffff0000f0f0f0f0f0f00000000000000000ff00f0f0f0fff0f0f0ff
  | 1, 12 => 0xfffff000fffff000ff00f000ff00f000ff00ff00f000f00000000f0000000f000000000f0000000fff0fff0fff00ff00ffff00ffffff0000fffffffffffffafa
  | 1, 13 => 0xfffffffff000f000ffffffaaffffaaaaffffffff000f000ffffffff0ffffff0000000f0f00000f0ffffffaaafffffaaa00ff00ff00ff0000ffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x916080f0150908100212515080c0701509080c14015090810021350908021206509111002015090a100201509081007015080f01000e50d080c010b5080301000b5090a0201065090807010650302010005504030201005
  | 5, 0, 1 => 0x9082002015080302011f5090f01000551e030201005081d01001c509080f011b5090810130b50d080c0201508030201005091110010b51a080c02015090802011951608030201508180201005080f1701005
  | 6, 0, 0 => 0x930080c0201609081002012c62f160802011c609080201002e6242d080c02016090c13000b056090a0c02012c6080c01000b2b609080c022a296080c020100286270803020100609080c0200266080225001c0e60924080c010b609080c01230b6082201001c216
  | 6, 0, 1 => 0x15080c02010663a080201391c609380c020129609380c100201609080225371c636350c0201006080c010b290e60916080c07016080c10010b0e6090803020100634040c020100609080c011f0b61508330c0201609320201001c6080c02011b0e615080c3102016
  | 6, 0, 2 => 0x90847104601624080c02010e6090c01000b456080c0201230e60908010b1c29616080c02440e6090810010b1c61e0c0201000e6080343020100608420100410e6080c02010040609083f0c3e016090802011b1c6160802011c3d6093c0802011c609163b0c02016
  | 6, 0, 3 => 0x80201001c52651080201001c650160822011c636080201371c6094f080c02016340802014c496094e08020106609080c44000b615080c4d020160902014c1c056091e0201001c609160a0c020162f080c02014b609080c024a0063416080201496080201001c486
  | 6, 0, 4 => 0x36080c02012360802015b1c0e65a15080c0201601000b1c050e65916080c02016090201001c58609085702011c6080c02011f0e60916110c02016080201001c2b609165602011c64f080c430201608550201371c615080c020154609080c0201536271e430201006
  | 6, 0, 5 => 0x59080c021300627084302011f6090847103e01609080c02610060916080c02136092408020160609084733420160916085f011c60c020100450e60802011c290e6081002011c0e6085e01001c5d65c080c02012965c080c1002016090802011f1c609080c02012c6
  | 6, 0, 6 => 0x69080201001c6590801000b1c6160843020168667080c0201296090810010b66604430201001c665160802011c6340802010049609080c0212296090201001c4562f15080c0201664150802011c609040201001c60901370b1c05609080c0201636040c020100626
  | 6, 0, 7 => 0x9560201001c6080201006c0e609080c31016b62d160802011c6080c13000b0e6090847020106609086a1002016090847420137600080c1d01005274302010045624150802011c64f15080c020160908014c0b1c615080c020129609040c020137609080244001c6
  | 6, 0, 8 => 0x9080201721c60201371c050e650087101001c609080c020070615080c02012c609086f020129609560c020137609080c02016e667080c02012c6090813000b1c650080c2201376096d0802011c659080c0201006000802010028509080c02122c6163802011c0e6
  | 6, 0, 9 => 0x161508010b1c678080c02013764e5c0810020164f080c022201609080c5f013760802014c1c0e609080c010b06609160802251c6080201001c77676160802011c609750100740560908330c010b608730244006262f080c02012962f080c10020160908100201416
  | 6, 0, 10 => 0x34080201007a650780801001c609084742012960908471042016080302010068665080c020137678350201001c66716080c020162f080c02012c608790c02000e609080c0f01006080c0201293d6080c1002013d60916080c02126084302010068665080201001c6
  | 6, 0, 11 => 0x50080c102201609161e0c0201609080c028200616085502011c609810802011c64e150810020160916084201416092408100201609080201801c609087525001c62d080c020137608027f001c0e609080c7e017d6597c0c02010067b0201001c0e609080c00260b6
  | 6, 0, 12 => 0x90810020188609083302011c616380c02013d60801370b1c0e608870201371c604022201001c6080c0201060e609080201861c6090847100201609080c028500615083f0c02016080c03020100609840846011c683080c020100608330c02010e650080c2201296
  | 6, 0, 13 => 0x502201001c05616080c02018d609080c02011b616080c02013d609088c10020163a080c0201396160802011c8b609080c022537634020100490560924085f011c60c024400050e60908011b0b1c609080201061c615080c8a020162f16080c0201609080c0201896
  | 6, 0, 14 => 0x916080c024465916080c010b6242d0802011c6270802010028609088f0c020160916110c010b6091e0c020100608550201001c6590c02010005608430201008e62708430201376080c020100486092408010b1c6094f080c010b6080201002e0e61e43020100686
  | 6, 0, 15 => 0x9080c02019369216080c0201634040201001c6090c021300056080c55020137609080c010b2c609080f0100416163b0c02010e6380c0201290e608750100740e6380c1002010e636080c020137615084710020160924080c0201615080c02019160916900c02016
  | 6, 1, 0 => 0x240802011c0e64f080c02010e60908750137746650201001c0569716080c02016090401000b1c609080c02011f6080c44000b0e6080201001c96659080c13000b61e0201001c0e609959401001c60916080c130b683080c020123636350201001c6084302011f686
  | 6, 1, 1 => 0x94f0802011c609081002011c6090c01370b05615080c010b29615080c10010b609080c4601546090c0201009a60009080f01005090802015b1c676080c020129676080c10020164302010005686340801000b4960999081002016044302010068608020100981c6
  | 6, 1, 2 => 0x94e0810010b600080302010059e080201001c60908470f010062415080c02016274f084302016270843020129627084310020169d080c02010060802011f1c0e6080c02012c0e6099c0c0201296090842011b4160875550100746090c0201004560902019b1c056
  | 6, 1, 3 => 0x9080201a51c60908a402001c609815602011c60908a3020137609163802011c6090225001c0561608010b1c0e62f080c010b29609a20810020160908107502016780801000b1c6040201001c0e60908a102012c65a080ca002016080201009f686090802011c2c6
  | 6, 1, 4 => 0x340802013749609a90c0201296a8080201001c609084742011b6090c02011b056150802011c29615081002011c609040201371c6091e0c02011f6560201001c0e6084301000b686991508100201609080201a71c60c020137050e608a6020100496080244001c0e6
  | 6, 1, 5 => 0x942010041056597c0c01000b6080c0200700e6080c02b00100659080201001c6080201001caf609081002013760935020100ae6090810020166609ad080c020164e081002010e6080c02018b296080c1002018b616080c0201ac609ab080c0201609080201aa1c6
  | 6, 1, 6 => 0x9080c02018065c160802011c609080213001c609080c752500634087302010060908790c0200609084710010b609080c0201b2608b12201001c683080c01000b609560201371c6080c0213000e678350c020100609080201062c650082201371c6550201001c056
  | 6, 1, 7 => 0x908330c020160802019b1c0e609080c070129678080201371c6080c01370b0e6090c02011f05609040c02011f6080c87020137609085f01371c60908027f001c6097b0201001c609080c0201b562f16080c010b609080c0201b4609b30c02010062f0802011c296
  | 6, 1, 8 => 0x9080c07012c608471002010e609083f0c46016080c0285000e6090a0c0201296360801000b1c60924080c5f0160843b8020100665080201371c6b7080c020129609080c011b0b616080c010b3d609080c02010660916087501746080201001cb6684150802011c6
  | 6, 1, 9 => 0x9ab1e0c02016091e0c01000b6085501000b1c6090c024400056590c01000b0562d080201371c609087e017d1c6b9080c0201006080c01000b486
  | 7, 0, 0 => 0x80c5502010060908be0201001c7080cbd0201000e709560c0201001c70908470201001c7340916080c020172750080c220100709160802011c49709080c020123bc70935080201371c709080c0201290e750080c2201001c709080c1002010e7bb0916080c0201709ba080201001c700500c220100056
  | 7, 0, 1 => 0x80201371c0e6088c0c0201000e70916083f0c0201709080201001cae7092435080c020170908b10201001c7094e080c0201297094e080c10020170908470c0201377000873020100626094e16081002017270847430201007090c75020100057090802014c1c4970924080c02013775009080201371c7
  | 7, 0, 2 => 0x9080c0201006870c020100050e6272716080c02010e709088c0201001c72778080c02010072734080c0201007bf09080201001c727080c0201009f716080c02011c0e778080c0201001c72f16080c02012970009087501007463608470c0201007090201000b1c05708022201001c0e75909080c01000b7
  | 7, 0, 3 => 0x908022201371c7080c0244000e627090c02010066057080c4302010068709080c020100c270908020137391c7841615080c020170908029401001c765080c0201001c734090801000b1c70911080c01000b7c178080c02010070009040c01000b60916080c8a02017090201001c050e7c0080c0201000e7
  | 7, 0, 4 => 0x9080c02019b1c76409080c02012976409080c100201759080c01000b6673409080c02010070009240802011c600094f080c0201627080c4301000b709c1080c01000b7c578080c02010070916080c010b6670916080c010bc47c009080201001c709c316080c020173b080c0201000e72709160802011c7
  | 7, 0, 5 => 0xca09080201001c709160802011c60709080c7501000b7009e080c02010060916080c020162709080201001c21709080c02013749709c9080201001c7080201001c0e6870908c80201001c709080c02c701007c0270843020100709470c01000b05708430201001c497090802c601001c70916086a0c02017
  | 7, 0, 6 => 0x80201009f1c0e700040c0201000e6cb09080c020100709080c0246012970916084302011c709080c1002460170916080242011c70908470c02012970908470c10020170009080c02012c60916084710020170916080c020191709080c10a00201709080c13000b6670916087502011c7090873020100687
  | 7, 0, 7 => 0x9080c0225001c70916080c020141709080c01000bcf709cd080c0201377000916380c0201627080c0201000e70016080c010b0e6090801000bce1c727cd0843020100709087502010049709080c020100cc7270c022201000570078080c01000b627040c02220100734080201001c0e70008474201000e6
  | 7, 0, 8 => 0x4e5c16080c0201709cd350201001c709080c01000bbc72709080201001c700091608010b1c627080c02010062708d20c0201000e7003408020100496090801000b1c0e7080c01000b0e627c1080c0201000e70009040201001c60908a60201001c709c1080cd10100700080c0244000e609080201001cd07
  | 7, 0, 9 => 0x2709080c020137709160802011c7475034080c020100709080c020100d373409080201371c70050082201001c600a8080c02010062708430201001c700090c0201370560015080c02012960015080c100201609c1080201001c7002743020100056091e0c020100687002704430201006470c020100050e7
  | 7, 0, 10 => 0x2736080c020100708730201001c0e709080c7501004170938080201001c70059080c020100600080c020100af6091608470c4201709470201001c05736080c0201001c70935080c01000b73a09080201371c70009560201001c6080c750201000e70916080c010b2970916080c10010b709080c0201008e7
  | 7, 0, 11 => 0x9080201001c7a74e1615080c02017092416080c02017d509080201001c75009160802011c700094e081002016c136080c02010070908750201001c7090801000b1c417d409080c020137709080c10023e0170916150802011c7080c550201001c709080c420100417080201000b1c0e70009080c02014c6
  | 7, 0, 12 => 0x27080201009f600160802011c0e609080c02010041709080c750201377002f080c020129609080c0201377d70078080201001c6005c16080c020160009080c021300627080c0201005d709080c02011f687080c022201006870995080c0201377a808470c02010070908430201001c709080c020100d67
  | 7, 0, 13 => 0x5009950801001c7090c0201000568709040c02010068709080c020100d97c009080cc601007080201001c0e62709080201370b1c709080cd802010070916080c02018870995350201001c7080c020100660e709080c43020137709087501001c74709080c024201377080c020100bc0e709d7080201001c7
  | 7, 0, 14 => 0x9084375020100708470c01000b0e727090c01000b0572709040c01000b700080c020100b6635080c0201000e70908020100661c7090802da01001c716080c0201290e716080c1002010e7008415080c02016000843020100686090c01000b1c057080c755502010070065080201001c608022201001c497
  | 7, 0, 15 => 0x9080c1002011c734090c020100057641615080c0201709160802011c2970916081002011c709db080201001c7090201001c490570916080222011c70916088c0c020170908470c750100700090802019b1c60009080c01370b609080201371c0e70027084301000b616080c02010e3d7098416080c010b7
  | 7, 1, 0 => 0xc00916080c020170083080c020100600080c22010021609ba080c020100750080c02010062709080c02013774709dd080c0201007080cdc0201000e736080c020100bc709084701000b1c727094f080c020170908a10c02012972709080c02012972709080c10020170036080c01000b609080c02011c297
  | 7, 1, 1 => 0xe00916080c02017085e0201001c0e70908df0201001c72708022201001c70c0201001c050e709080c020100de734080c02010068709080c02011b4175009080c020137709087e0201371c7080c0201000e2b7161508470c02017080201001c0e5d75008430201001c70009084710020160935080c0201377
  | 7, 1, 2 => 0x847616080c020170908e20c020100709080c43020129709080c4310020178416080c02010e709080c02420129709080cbd020100709080c10024201709e1080201001c7a8cd080c020100709080c0201294b7270c020100050e727040c0201000e7002f16080c020160009080225001c60908470c0100667
  | 7, 1, 3 => 0x99916080c02017bf09080c020100709080c1002010670908e50201001c7090c01000b660570984160802011c708470201001c0e709080c020100e4727090201001c0572709040201001c734080201001c49709080c020100e370008d20201000e609080c01000b68709080c31020129700080c0201370e6
  | 7, 1, 4 => 0xcd080c01000b0e70009084201004160932470c020100709080c02013739709e7080201001c73409160802011c70908e60201001c70009160847420160036080201001c63409080c01000b7090801000b1c4970009080c010b2960009080c10010b6090c0201371c0570009080c02011b60016080c02013d6
  | 7, 1, 5 => 0x5016080c220162716080c430201709750201001c057000924080c020163409080201004970009080c020123609080c02014c1c7c009080c0201007090c0201000562709080c0244000e70924080201371c700091e0c0201006c1a8080c02010070008550201001c6091608a10c0201709080c022201377
  | 7, 1, 6 => 0x915080c02012970915080c1002017094e16080c010b7093b080c020100700080c0201002b609080c02440062709cd0801000b1c70908027101001c70924350802011c709430201001c057c0080c43020100709024201001c05700080c0201005260908470201371c70051080c02010060908470c02011b7
  | 7, 1, 7 => 0xca09080c02010070916080c020160727080c01000b0e700080c02015b0e62734080201001c7098416080c460170908474201004175a09080c1002017090c02010041057080c01000b1c0e75009080c02012975009080c1002017cd080c020100b67000c01000b050e65009082201001c7080c0201000e687
  | 7, 1, 8 => 0x91608330c0201734080c0201000e709160802010b1c70916080c3102017080201001c490e700080c0201290e600080c1002010e6cd36080c01000b7000901000b1c05600080c5e01005d60009080c02011f609080201001c687e809080c01000b75909080c020100709a216080c020170916080c7502017
  | 7, 1, 9 => 0x911080c020100700090802011c2960009081002011c609080201009f1c7090201001c740570956080201001c79578080201001c709080ca60201007c009320c020100783cd080c02010070916080c0201067080c02c701000e709080cb8020100727084302010068727090801000b1c7991615080c02017
  | 7, 1, 10 => 0x640916080c010b700040c430201006271615080c0201709cd350c0201007d4090801000b1c709160802011c0e709470c4201000572f09080c020129716080c02010e6271615080c02011c70978080201001c73409080201001c700090c02010045609080c01000bd3709080c01370b1c7006415080c02016
  | 7, 1, 11 => 0x6509080201001c73409080c020137709080c10020129750090201001c05709080c02220129709080201371c49709080c10022201709080c01000b62709080201001ce970916080c02016670916080c0201c4709950801000b1c70009080c02440060059080c01000b64e16080c02010e7cd080201001c0e7
  | 7, 1, 12 => 0xc008df0c02010070009080c13000b60916080c0201547091608470c010b7000201001c050e609c5080c0201007e8080c0201000e7094e160802011c709084301000b1c73a09080c02013770904470c02010070016380c02010e609087501000b1c70908430201006870916080c4d0201759080c020100667
  | 7, 1, 13 => 0xcd36080201001c70908730201001c708730c02010062709ec080c0201007080c01000b660e7e809080201001c734090843020100709080c0201292c709080201001ceb709080c0213006675a0916080c0201709ea16080c0201709cd080201371c727080201001c0e709080c75020100709080c01000b417
  | 7, 1, 14 => 0x9cd080c020123795080201001c0e738080201001c0e70995350c02010072716080c0222017090801000b661c7007616080c020166416080c02010e709080c75010074709080c020100cf7e827084302010072709320c02010070908020100ce1c7d4080201001c0e78309080c0201007080c0201371c0e7
  | 7, 1, 15 => 0x8024201001c0e70984080c02012970984080c10020172f0916080c0201709350801000b1c7cd080c0201002b76409160802011c708750201001c0e72709080201371c75034080201001c7001615080c010b6e836080c020100709080c0201370b709022201001c05700090201371c056098c0c020100057
  | 7, 2, 0 => 0xc008430201006080c020100410e727091e0c0201007d409080201371c750090801000b1c7002716084302016c00908474201007c0090c0201000571608470c02010e709080c0201370e7c009040c02010077808470c020100709080201001c62700090802014c1c608430201001c0e7080c0201000ed67
  | 7, 2, 1 => 0x801000b1c0e6c050080c22010070916080246011c70916084702011c70916080c02013d700080c027f000e6090802d101001c7007b0c0201000e62708df0c02010070995080201371c783080c020100bc7ed09080c0201007005078080c010060924080c02011c70924160802011c709164f080c02017
  | 7, 2, 2 => 0x908e20c01000b70908550201001c700040c0222010060916080c02012c709080cdc020100709cd0847420100709083f0c10020170908430201371c70936080201001c7000984080c460160908024201371c709080c0201296b709080201001c41709350c020100bc70908750201371c709080201377d1c7
  | 7, 2, 3 => 0x50080201001c0e70908477501001c70016150802011c600090801370b1c609080c0201002b70009080c020106650cd080c220100709080201001c5d735080201001c0e72709080c02011f708470c4201000e7000908330c020160875550201001c709080c7e0201377080201001c740e7c00847430201007
  | 7, 2, 4 => 0x27090c0201004570916080c010b1c72709084742010070016080c02018b6091e080c020100734080c0201004970916080c02016870908474201001c709085e0201001c734090201001c05709040c0201001c7080c5e02010062709ee16080c0201709080c02010b29700094742010005609080c1002010b7
  | 7, 2, 5 => 0xc009080c01000b71615080c0201297270c430201000571615080c100201709c10847420100727040c430201007270916080c010b709080201371c747091608470c46017ef09080201001c7090847330c02017090843020100417
  | 8, 0, 0 => 0x9cd080c01000b709c195080c020100809080c024201001c800090c4302010005700090c0242010005709080c750201001c8270995080c02010080995080c0201001c8d42709080c02010080009e7080c0201007000908470201001c70009080ce60201007d409080c0201001c8000036080c020100609cd080c43020100809cd080c024201008
  | 8, 0, 1 => 0x9080c10020160009080c0201009f7009578080c02010075009cd080c0201008002709080c01000b7000916080c02010b70009080c01000b1c70000090c01000b056000908474302010070009080c020100687005009080c2201007c05009080c02010082709080c4302010082709080c02420100809cd080c020100bc809080c430201001c8
  | 8, 0, 2 => 0x9080c4301000b70009cd080201001c7275009080c02010085009080c0201001c80050090c02010005709080c0201000e628000995080c01000b700cd080c0201000e70935080c0201001c800d409080c01000b7000916080c02010e7000978080c0201007003409080c020100709080c0201001c7480009080201001c497000009080c0201296
  | 8, 0, 3 => 0x95080c0201000e70038080c0201000e70009080c01000b6670009080c020100ce700d4080c0201000e7002709080201001c700cd36080c02010070000090201001c056000908730c020100700e809080c02010070009080c020100eb709cd080c0222010080027080c0201000e700080c0201001c0e700000c020100050e600094e16080c02017
  | 8, 0, 4 => 0x2709084302010070908470c0201000e8000908430201001c7000908024201001c7000908750201001c7005009080c01000b70009080c020100627000995080201001c700080c430201000e700080c024201000e700640916080c020172709080c02220100800d409080201001c709080c022201001c80009080c0201371c700090c02220100057
  | 8, 0, 5 => 0xef09080c0201007000935080201001c73409080c0201001c8000908470c42010070009080c5e02010070050080c0201000e700001615080c020160009080201001c7470908470c0201004182709080c0201006880000090801000b1c6000936080c02010070009080c0201004170000080c01000b0e6000916080c024601700091608470c02017
  | 8, 0, 6 => 0x90c020100050e7e8d409080c0201008000908022201001c7000009080201371c60009088c0c02010072709080c0201000b8e82709080c020100809080c0201000b1c800090c0201000b05700080c022201000e709cd080c0201000e80000080201001c0e6000908be0c020100709cd080c0201000b8e809cd080c0201008005009080201001c7
  | 8, 0, 7 => 0x9080c020100d070009080c01000bce7000916080c4302017000916080c0242017c00908470c02010080009080c0201002170009c9080c02010070009080cc802010070009080c02010049709cd36080c020100800c009080c020100700270916080c020172709080c0201000e8000916080c02011c709cd080c02d10100809080c0201001c0e8
  | 8, 0, 8 => 0x9080c75020100700091615080c02017270908470c020100800080c0201000b0e70008730c0201000e7000938080c02010070908470c0201001c80009470c020100057000050080c22010060027080c4302010070009c1080c020100700000916080c010b609cd08470c02010080009080c01000b0e7003409080201001c700000908474201006
  | 8, 0, 9 => 0x916080c02220170009080c0201006670009080c020100bc7000009160802011c60908470c43020100800500995080c010070009080201001c0e700080c0201000e627099508470c0201008000016080c02010e6000078080c0201006d40908470c02010080009080201000b1c709c108470c020100800d509080c020100700500916080c02017
  | 8, 0, 10 => 0x9c1cd080c020100800080c5e0201000e7000908df0c02010070027080c0222010072709cd080c020100809cd080c0201001c800080c0201000e5d70050080c4302010072709080c02c601008000908470c01000b7000935080c0201007c02709080c020100809080c0201001c498000916080c0201297000916080c10020170009db080c0201007
  | 8, 0, 11 => 0x90847df0c0201008000009080c0201376000027084302010060009080ce5020100700098416080c020170008470c0201000e72709080c0201001c80027090c020100057002709040c020100700090c0201001c057500908470c0201008
  | 9, 0, 0 => 0x9080201001c600080c0201000e65009080c02010070009080c01000b609080c43020100709080c0242010070995080c0201007d409080c02010072709080c020100709080c0201001c700090c02010005609cd080c02010070908470c0201007000916080c0201609080c0201000e709080c0201000b7
  | 9, 0, 1 => 0x9080c022201007
  | 10, 0, 0 => 0x9080c0201006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf0f8201e00100000000fe007e01f00537fe0001b7fffac801ff80480fffff01e07f01ff0f8201e001000ccd63019981e20aa737e15571b78
  | 0, 1 => 0xf0f82ffe07f01f00000001ffeffffffffe1ff81fe0fffff01ff81fe00f07dfe1ffefffffac801fffe480fffffffe001000ffac801fffe480
  | 0, 2 => 0xf0f82ffe001000fffffe1ffffff8fffffe1e001000f0f821fe001007cfd7f019f81fe0ccd63019981e20ffafd01fffefe0fffff01ff81fe0
  | 0, 3 => 0xaa737e1557fb7fffac801fffe49ff0f8201fffffff00000fe007e01faa737ff557fb7ffffffe1e00100700000e0007e018fffff01e07f01f
  | 0, 4 => 0xfffffffff81fe030280fe607e01fccd63019981e20ffffffffffffffaa737ff5571b7ff0f8201e00100000000001ffeffffffff1fff81fe7
  | 0, 5 => 0xfffffffe00100700000fe007e01ffffffffe0010000000000000000000000001ffefe0ccd63019981e20000001e000000700000fe1f80fe0
  | 0, 6 => 0xaa737ff557fb7ffffff01e001000ffac8fffffe49ffffffffe07f01ffffff01ff81fe0ffac801ff80480f0f821fe001007fffffe1ff81fe0
  | 0, 7 => 0xfffff01ff81fe0f0f8201e00100000000001ffeff8ffffffff571b78ffac801fffefe0ffffffff57fb7faa737ff4001000ffac801fffefff
  | 0, 8 => 0xfffff01ff81fe0f0f8201e00100000537fe0001b60ccd63019f81fe0fffff01e001000f0f8201e00100000000fe007e01f00000001ffefe0
  | 0, 9 => 0xfffffe1ff81fe0fffffe1ffffff8fffff01ff81fe0aa737ff5571b78000001e0000000ccd63019f81fe000000fe00000000000000007e01f
  | 0, 10 => 0xfafb7e1f571b78ffac801fffe480f0f82ffe001000000001e0000007000001e000000000000001ffe480fffffffe001b7ffffffffe001000
  | 0, 11 => 0xf0f8201e001000f0f8201fffffff00000000000000fffffe1e001000aa737e15571b78fffffffff81fe0fffffffff81fe000537fe0001b7f
  | 0, 12 => 0xfffffffe0010000f07d001f80fe0fffffffe001000fffffffffffff80000000000000000000001f80fe0ccd77019981f6000000e0007e018
  | 0, 13 => 0xfffff01ff81fe0000001e007e01ffffffffffffff800000fe007e01f00000000000000fffff01ff81fe0fffcaffe0010000000000007e01f
  | 0, 14 => 0x1ffeffffffffe1e001000f0f82ffe07f01f00000000000000fffff01fffffffaa737ff5501b60f0f8201e0010003329cfe607e01f
  | 0, 15 => 0xccd63019981e20fafb7fff57fb7fa0702014001000ffac801ff80480ffac801fffe48000000fe0000000fffeb01ff81fe0fffca01e001000
  | 1, 0 => 0xfafb7ffe001000aa737ff5571b78ccd63019f81fe0fffffe1ffffff8fffffffe00101fccd63019981f60fffffe1ffffff8aa73701557fb60
  | 1, 1 => 0xfffff01ff81fe00000000007e01f00000001ffeff8fffff01ff81fe0000001e1ffeffffffff01ff81fe0aa737e1557fb7f000001e0000007
  | 1, 2 => 0xfffffffe00100700000001ffeffffffca01ffff480f0a8001e000000aa737ff5571b7ffffffffe00100700000000000007ffac81ffffe487
  | 1, 3 => 0xfe1ffeffffffca01e001000fffffffe001b60ffac81ffffe480aa737e15571b7800537fe0001b60fffffe1ff81fe00f07d001ffefff
  | 1, 4 => 0xaa737e1557fb78f0f82ffe07f01f558c800aa8e487fcfe301f981e20fffff01f501b60fffffe1ffffff8fffff1fff81fe7fffff01e001000
  | 1, 5 => 0x35fe1ffefff0000000007e000ffffffffffffff00000001ffeff8fffffe1fffffffaa737ff557fb78ffac801fffe480fffff01e001000
  | 1, 6 => 0xfffffffe00100000000fe1ffefff00000fe007e01faa737e15571b7fffac801fffe49faa737ff557fb7ff0f82ffe001000f0f8201e07f01f
  | 1, 7 => 0xfffffffe07f01ffffff01e001000ffac801ff80fe000000fe000001ffffffffffffff8fffcaffffff49ffffffffe00101ff0f8201e07f01f
  | 1, 8 => 0xf0f8201ff81fe0f0f8201e001000fffff01ff81fe00f07de01ffeff8fffffe1ffffff80000000000001ffffff01fffffe0fffffffff81fe0
  | 1, 9 => 0xf07d001ffefe00f07dfe0000000fffff01fffffe000000fe007e01fffffffffffffe0fffffffffff49ffffff01ffff480fffff01ff81480
  | 1, 10 => 0xffac8ffe00000000000001f80fe0fffffffffff480fffffffffff4800f07dfe1f80fe0fffff01ff81fe0f0f8201e00100000000000000b7f
  | 1, 11 => 0xfffff01e00100000000001f80fe0ffac8fffffe49ff0f8201ff81fe0fffca01ffff480f0f8201e00100000000000000b60f0f82ffe00101f
  | 1, 12 => 0xfffca01ffff480fffca01ff81480fffff01e00100000035000000b6000000fe000001ffffffffff81fe0ffac8fffffe480fffffffffffff8
  | 1, 13 => 0xfffffffe001000fffffe1ffffff8fffffffe07f01ffffff01fffffe000035fe0000b7ffffffe1ffffff800000fe007e000ffffffffffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ffe4dfe25fd6ffceffe01fe6ff00fff6e0001fffff00091fe4800000ffc0801b603bf0f9245fe25912ccc63239993e29aa313e15571938
  | 0, 1 => 0xff91b3ffdb9290000001ffb7fffff313f0004800000ffc09fe01fc40f06dba01da6edffcec99fffe6c4ffffffe0048000ff00091fffe000
  | 0, 2 => 0xff91b20048000ff313f1ffff938ff313f00048000f037e4bfe25fd5ccc6f2b9993eedcccef2b9993eedff06c99fffe6c40031001fe01900
  | 0, 3 => 0xaa313e155f793bff00091fffe03bf0f924401926edff003f601fe03baf313f355fb939ff313f000486c7ffceff801fe6fc00ffc080192029
  | 0, 4 => 0xffffffffe49fc433390d4666c112fcc636799b7e3bff313f7ffff93baa313e7557193bf0f92440000000000000001926ed0031007fe01903
  | 0, 5 => 0xffffffe00486c7ff003f7ffff93bff313f6004800000cec0800006c40000001ffb7fc4ccce3279993e2b00cec0e00006c7ff003f7fe49fc4
  | 0, 6 => 0xff313f755ff93bffffc980048000ff003f7fffe03bffffffe01fe03bf031241fe25910ff00091fe6c000f0ffe4ffe25fd7ff313f1fe6d910
  | 0, 7 => 0xf0f9245fe259120031001fe019000000001ffb7938ff313f75579938ff00091fffffc4fffffff55ff93bff313f60048000ff00091fffffff
  | 0, 8 => 0xf0ffe4dfe25fd6f031241fe2591000fff6e0001fc4ccc6323ff93fed00ffc08000000000f9001fe019000f001b201da0290000001ffb7fd6
  | 0, 9 => 0xff313f1fe49900ffffff9ffffffc00f9001fe01900ff313f7557993800cec0e0000000ccc63239993eedff003f600480000000001ffb793b
  | 0, 10 => 0xfa313e5ff7593aff002d5fffe012fff93f600480000006c0a00006c500cec0e00006c40000001ffb7912ffffffe00486edffffffffe6d912
  | 0, 11 => 0xf031245fe25912f0f9245ffb7fff0000001fe25912ffffff80048000aa313e1ff7593affffffffe49900ffffffe00486c400ffd2a0001fed
  | 0, 12 => 0xffffffe00486c40006c0800006c4ffffffe006c012fffffffffff93800cec0c00006c60000001fe01fc4ccc6f2b9993eedff003f001fe038
  | 0, 13 => 0xffc0dfe01fc600cec0e01b66ffff313f7ffff938ff003f601da02900c80040000002f0ffe49fe25fd4fff93f60048000000000001b603b
  | 0, 14 => 0xf000245ffb7ffffff93f40048000fff93f7ffff93bf000244002401200ffc09ffb7fffff313f75449900f0f924400240123339cdc006c012
  | 0, 15 => 0xccc6323ffb7f3bfff93f7ffff93bf0312455425912ff000900048000ff00091ffff912ff003f6006c012ccc6323ff93fedfff92d40048000
  | 1, 0 => 0xfff93f60048000ff313f7557d93accc6323ffb7ffffff93f5ffff93affffffe004803bccc63239993fedff313f5ffff93aff3109155ff900
  | 1, 1 => 0xf031241fe01900000000001920290000001ffb793af0ffe4dfe01fc400cec0fffb7fff00ffc09fe01900aa313e155f393900000060000003
  | 1, 2 => 0xffffffe00480030000001ff93fedfff92d5ffff912f000245fe24012aa313e35571939ffffffe00486c5000000000006c7ff00097fffe003
  | 1, 3 => 0xff003f7ffffffffff90900048000ffffffe00486c4ffcec9ffffe000fa313e5557593a00fff6e0001fd6ffffff9fe49fc40006c09ffb7fff
  | 1, 4 => 0xff313f555ff93afff93f601fe03b00cec08aa866c7fcc6367ffb7e3b00ffc095401900ffffffdffffffe00ffc0ffe01fc700310000000000
  | 1, 5 => 0x6d2bffb7fffff002d401fe012ff313f3ffff9390000001ffb7ffcff313f1ffff93bff313f755ff938ffc8095fffe002ffffedc0048000
  | 1, 6 => 0xffffffe00480020000367ffb7fff0fcedbe01da6efaa313e1557193bff00091fffe029af313f355ff93bfff93f7fe6d912f0f924401b603b
  | 1, 7 => 0xfffffffffff93bf0ffe4dfe259120000001fe01fc40000366000003bfffffffffffffcfff93f7ffff93bffffffe0048029f0f9245ffb793b
  | 1, 8 => 0xf9001fe01fc4f0f9245fe01900ffffeddfe49fc40f001b001da028fff93f5ffff9380000000000003bffffeddfffffd6ffffffffe6dfd6
  | 1, 9 => 0xf06c9801da6c40f06dba0048000ffffc99fffffc40f001b201fe03bffffffffffffd6ffffffffffe03bffffc99fffe00000ffc09fe00000
  | 1, 10 => 0xff003f600480000000001fe25fd6fffffffffff912ffffffffffe0000f06dba00486c400ffc09fe25fd6f0f9001fe2590000000000001fff
  | 1, 11 => 0xf0ffe4c0000000000000000006c4ff001b3fffe029f0f9245fe25fd6fff92d5fffe000f0f9245fe2400000000000001fc4f0f9367fe2593b
  | 1, 12 => 0xfff9091ffff90000f9001fe0190000ffc09fe019000006c0800006c4000012200000290fffdbbfe49fc4ff003f7fffe000fffffffffff93a
  | 1, 13 => 0xffffffffe49900ffffff9ffff938ffffffe01da029ffffeddfffffc40006d2a00006edfff93f1ffff938ff003f601fe000ffffffffffffc4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 240 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 240 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 240 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 240 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 29
  | 6 => 943
  | 7 => 2374
  | 8 => 701
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf8dccd6ef88f9e19e97e83b6e55f2976c86a5852b6540b6aa210d1cb996359d5933409549254a12a91f0bd408ef611028c2550a98a05101d83d5bf9c7fe4f69f7d4f84c87ab4f1a06537237e4ba9d394331490282b2cd12724fd80a6206b83061a3c32851919b860109b5fc707ede7d102e354b5
  | 6, 0 => 0x12d0d9741295c3281282f32b11f4231b113f16a9111ee2ff110ac3c91047d2860fcc34bc0f9a1f1c0f7412130efd143c0dcad5100dade53f0da501c20d265fa90d14cc400c9149740bdcc3a80ba7f0c70b2c15ae0af02b650aaff9790a9be3120a10ac8f09fa4f090961d0f3093bde9209369f28091b5e6b08398e84081dc83408070ec107c45d5007a39d1607824cb9075016a5071d274a06ddfee206cf581706b7fafc06b1ddd305d843ec05bff090049ee73e047f9442047ba7a5045a503403ecc48203df1df803c1d79e03bea4b0031dfeab0306fda902d5b9ec02c0550b029b3eb6026e15dc026511880242b36f01e42faf0109ff5e00d8e5c5003609f0
  | 6, 1 => 0x232adf0222c3483722a307b6226ffe65226156472227bc8a21fa4fac21d54f202120e92d20d9990020bd7cfc20add37a1fed3cfb1fde28751f97e5431f74dec21f55ef661f3365041f231f581f1c60fe1f0f08451eb46e121e8136e51e2ec8e61e2caa511e2bf3ff1e2ae9901e2327cd1e06cafd1dceb3771d1f39e41cc851cf1c539f7b1c512d171be031201ba376d81b789a281b610f3c1b5deaba1b529d9c1b27147d1ae554351ad45e081aace10f1a31cd9418e357811891e518187f7397182be3b617ff43ac179460af17715a2e1728727c170b83b116693ee8161fa33915d769f615b99924152a424c14bb9d2a13dcac8c13b13c8e13810b821361e3c9
  | 6, 2 => 0x350a2e0934d260d134bd92e334ac9cb63471866a3459aef9344bf2dc33d9c16732fc7e7c32f4284c32a284ca32a1713b3204226431d4ac4830ff91de30b17a1b30a7f79e300c1d322efc60542eee73662eab51c32e145dfb2d8a3db72d83b4092cf5eb502cc63a712c7d839c2c6ef2492c6e01d62c6692e22bffbc0d2bfd83c62b97b7ec2b7ecb1d2b7dae0a2ab3b9702ab35e4d2a72aec32a27fb042a24e02d293de4ce288899a12884ead1281cc74327f9441e27ded55727a313be27a14e8f26e26c0a267b850c26578ee2256ecaf1250ae70724f31bb524688ab52436788623f30f8223d0090123ce55b723a4a5a223a42b1a239e34c42369c3652340c1b8
  | 6, 3 => 0x472b106345ab532e45701e224555ecb8451a7cea45166e0d4479c384445f5607443d198943c6aaaf438f4b5b435559a64280768f427e70714272e4f1425cfd8e423e3e8541c6fb5741b4ed4441848634415e89a840c8f13b40903154405097574006acd23fe5855d3e6b40a43e4f9d8d3e2da6373d908ea03d55c31d3d2e60de3d2989a73d12d2ab3ce2c1c13cc117773c07c4dd3b8623143b79e6d63b7415ff3afe45c03aeb25d03ab842ac39d0f87b39b9036439afc187399e07e63954eeb638f018e938e746f338e174cb38dc65f4388cacc03845022a379a7acf3668eede364c18f936487ed23628b0ea360b18ff36041a0035e95c4c35bc3332352afb92
  | 6, 4 => 0x5acd9b165a2cc3f45a28d6055a1567d959da64bd596dfbe058f8451358f3112758dcacd458c2049758bcfd23583c421358048aff57706d6756e5f14b56d8347a56c1aa105609ad2055099ce6545bcf1454097cd853d5e84053c14ff553bc1b2253aca3d2533808465306af2e5302a98252f66a0752aabc03520c7917509deae44fcc67984ee26cb74e244a6d4dfae43b4ddb7f4f4dd4d1b94dc98a5c4db9c2c54d59714c4d3433124d0d8a934cfccec74c7d48184c6c84ac4c18b2b54b9aec314b7caab04ab71e214a2cd7f34a10db6849dbba9249c58dae496e3531494de755491c269d49149a1f48facd0148e83c7c48766c38486d425347f0c1ec47a40fe2
  | 6, 5 => 0x6db992106db64bfc6d76290c6d6870fb6d53228b6d47fe956d1dcc316cd409426c82fab16bfe9e9f6ae1461c6ade00086a826d586a7a1c1e6a7629926a39f92e6a16f2ad69fd983069eb14c669d296bb69904ec96915d84d6913516c68db5e166897c12f686bab46683af68c681fbe0f67ea1ea167bb5db467714dd46713a8e76705ed8c65a26df1655df3e8650679ec64dc587464830385644ea83363b45f4863a03fda635312ec632c4fbf62df847562c4e45f628562b1616ac2cf60c081b760a1bfe55f907b815f3b47e15f2111c15f152bc75ef79c135ecdbfed5e7827135e04f39f5dd0206d5dbf09985d5458f65d2d98545bfbd55b5b963d7f5b5c9ac3
  | 6, 6 => 0x7ef04ed37eeac84c7eb6d86e7e1c79b87d910eeb7d1a98997cdbd5db7cb0de5c7c2cfebf7c19adc17c02121b7be36d2d7bcc9cb17b5ce8577b1c54007aff199f7ab870167a98c06579e15f9d78c58a3f789a9d5b7826cdab77b3bd13772c97a47706196e76c4582a7573f92f755e349775417dde74867f457480e3f8744e2fac74297a2b7393dc20738bbe1473706ce4735e094f72e7a61672b4eb8272a313937297e6b17279ae2672524bf07244ec8272281dc57213de137205174471fa4e7b71effec771ecb8b3714c526c7140c3fa70e86e8270a83c9670893277706a7d4d6f0ff6546f04afa16ed9c95b6e4d11f06e340dc26e1205af6e043c1e6dd94f3a
  | 6, 7 => 0x8faefcad8fa1a6068f9215868f8cf8c18f5a36088e6074e08e3d6e5f8dfd058b8d83e6598d825e508d40b53b8c95f86c8c93be228c78e2518c581fa98c1aebb88beefe178bc55c028b8828ec8b83d0d68b65226b8b24911a8af19b8f8ac0ad308a807b448a7326178a570a138a19a66b8a16b9ce89c698d4894adca088ef6c2988a312ce889255bc8878eb4d87f7c53687f3db8587d1aef687c6376887a0752f86fdd75186ee4ce086a99f2a868dead2864fe5d0864aef5b85fe4e5185f980f7849fc79684466e26843161b583cb5aab83497ae78341e6cc82f225d882ee16fb827ce498821900ae8213353a818a016d80ebe795808661d77f3586567f21c20d
  | 6, 8 => 0xa073ada0a00b39469fe20be99f6cd22d9f69125f9f1bbe409f11bcd49f03e6cf9ee70fa99e50829f9dd0b44d9d90bee19c7f14889c723a899c6a14a19c114b819b736eb39b7349069b4abee39b32a5a89aa49e809a88a6469a24c25c99e4907099d16fcf99b553cb99428cac99179fc898ec6b6998d7d9ac9888007d9862bec0985a59b4984d99ec97959a1a9770724797248120971d4120965fc78896053d6d95e01ff1949aee159464905b940c2ac193cc64a393a4b7de9355532f93520d1b933b4da99329a463932815ae92f9ae4292cff44e92c431c492a69b209296e197929665e69283ffd89273db1691db2e5091774a66917221c48ff0400d8fd8dc35
  | 6, 9 => 0xb22b98efb174d2fab16dd8c8b145b975b123727ab0ee85cdb0b62913b0b3b2e4b0990ab6b093c22bb092519eb04481dcb02a2632b01a55f8afd73875af6259f3af4055a1af23fb5aaecbdfe5ae784aa8ae67fbfbad81abe0ad7ad9cfad57d34ead3814ceaccef39eacacef8dac629dffac5b79b3ac0c7208ab87260aab4d6398ab1a0320a9e2f3c6a9b662d1a9a3b640a9935c50a98a520ba93db95ba8d7282fa87024eaa7eb8b52a7e64a35a7d54439a785e935a75ed55fa719f1f1a6fc76d8a67d31bfa67c4ed8a67b8ad8a5f5c854a409ce84a39ed782a39a50bfa3466feca33794fda2e3853aa1bf5b9da13407e6a0d7918aa0c68b8ea09adabea0929bb0
  | 6, 10 => 0xc1902921c0f2eb62c0d921acc0ce66c7c0adc653c04c4216bff74d00bf53b509be881086be46faeebd858cf6bd73f622bd728f6dbd3f9296bd2f9174bd1ad9fabce4ffc7bcd1955dbc962b85bbc56107bb6abbc0bb314cdbbb05525dbafdb843bae3eb25bac82eabba5cbe09ba04a7adb9ef0353b9653685b93fc994b8f3fceeb863fa9bb83bc209b7f0428ab7b63551b78ab6cab7277feeb7144663b703ac90b6f6bb8eb6d6a9e3b6cf5e8eb6c22164b6adf61cb6a60560b5da9890b581cc98b49266e8b45c0315b41532b5b40a363cb3fc35ffb3d92f7eb3bd8432b3927452b385accdb2dd89fab2c4aa17b2ae2736b295deb5b2945a18b2877889b24ffbda
  | 6, 11 => 0xd4481c3bd3ca03dbd354427fd316ce88d274eb2dd23c3949d2314e46d1fe5f1ed1eae7f6d19c6925d16fd047d154eacbd0ffbe9cd0ce5dded0a79d3cd07069b6cf86904acf0ecb8ece3ae85ccde8354acdbbce3fcd95c2e0cd89bc4bcd2f9a87ccd6926fcc3c097fcc3a2ecbcc310736cc22a61bcb9a6fcdcb86109bcb7e7914cae239abcadc2f4bca67c116ca5ff633ca535851c93a98a1c93a195bc87f4659c82d8d10c803c214c7dc65bac78381c0c75b1cbcc745da2cc70a88e3c6fa342cc637a140c58ccbc9c52b7620c4d6fbcac482aecdc44eda83c4229849c40ae90ec2fd102ac2e679e9c2aec2d5c2a899dfc28c9e3ec228bf43c20c70eec1f2a3d0
  | 6, 12 => 0xe49d4e8ee37d9f1de329e21ee29ab952e1d334e5e1bdc208e1b4a468e198ea6de18f97fee13396f8e11e18dae11d910ae11381d8e112c699e0f0b45be0b33483dfed5a42dfdeb0e6dfc26d5edf9301aedf30b71bdf0e36c4dec3fd5bde5b4b04ddfe474fddf2ace7dddb0b1eddc30742ddb0c131dd8e95e3dd467f02dc56cd99dc33c718dc11c617dba1da85db6867cfdb5aaafedaecfb10dada5111da91de74da814efcda3fbdddda0c2bb9d9bc4030d9a8e503d9840131d881f9bed87e88f2d849406ad82060e2d7fd5a61d79dc935d772dc51d75d8fdad6e3f43cd637c657d5db785fd5994774d54814eed5250e6dd500d448d4f93086d4e0f41fd4d1b38d
  | 6, 13 => 0xf59bd365f58f3d35f55ee919f524d58ef51d5dedf5040655f4c47380f4a5b927f40f8089f395a857f35c3fdff2e469b7f2960b7ef1f89f90f1f05dbcf1d5990ff0bd33aaf03a4ee8efd90e04ef97db68ef4c7be8ef431fbdef20539ceefd4d1beedb998beed16f34eea2acd5ee9658e8ee931597ee4e0d3dedec1ea2edb5bad5ed9f8333ed2150faebdedf2bebc142f9eba313ebeb5f754aeaa69c8cea80acdbea389ac9e9b828fce9ae7affe99a86a9e92090aae872ec00e84f1841e84c3231e800842de78b4176e707d935e6fc12ede6d31438e6d12609e6aed11de6a1ba59e65dcb42e5e80335e5c68bd6e5bef16ae58de2fbe56a03afe56629c8e535074d
  | 6, 14 => 0xffaeeb31ffac2031ff9eca84ff83fa73ff6902ffff58014fff1de1c9fef62520fec65d79fe87e893fe6ba077fe691996fe507e33fe3290dbfe0f8a5afde5857ffdbc2201fd991b80fd76da79fd0f2d8ffc47648bfc42960afbfc1191fb5fc473fb301086fab503d2fab3bc12fa593483fa517bdcfa511fe8fa046ddef9fc2424f9e3dd5af9d91da3f908f5c9f875955ef874700bf7792fe8f723d830f702577ff700d1aff6fd12bff6d4f3c8f640d262f62f0c47f61649e1f60c05c6
  | 7, 0 => 0x73325e0071ebcc606d1977a06d133fa06cf00e606b4747606a471e506a21a960682030e0674bcee0672c3e8066f5b8a065b88aa064a4999063e36ac05b8ad5a05b329cf05b2eac505ab6a7705a69430056af0ba0533fba60527ddff04fa6d9d04e6fbac04d7a42704d064d10485993604715e16046cf47e0442ee28042978390405c0820402104d03fcd6e203e0152903dd8c9d03ad58cf038d424b036355ec0342ee7a0341bcb40327df35031baaee0306fda902a9212a02828f6e0263fddc02572a2702463e470244bc38023e56a5020a349501be086c01b5fa60019f51af01770a73016d7b82015f401000fe21ef00ed33c200bcc8890025265100242408
  | 7, 1 => 0xdfa82c30daeef0b0d6a41550d4fbf520d4b6ee40d4180e80d37803a0cfdf2310cea80400cd3e9650cd1b97c0c4a0d930c4743de0c3025590c2d1daa0c294f510c2225300c208e310c158cfa0bf1fbec0be15d200b70e1e80b619aaf0b0f9f020ad676db0aa4f3ca0a9cd3050a9746080a61674a0a5db90d0a55a7470a49c2db0a3643350a1c88f40a05c5b709baeccb0994f476097f4255096ef7ea095537f9093db6800931d263090b2c30090422d808e7c17a08c04d1d0895d519088ec9d50883b66b087d4564084aa398083591010828ba47080df7c008028ac807e9848807cf1bbc07c6446507bfab4607983db60781522d076e1a64074e4c28074e33b2
  | 7, 2 => 0x14409076142333021410a821140ca0981407416d13fda56313f695b113df462c13c54b9e138177d51357233a1345c7c5133bd6551332ca01132f46dc13181fe312e6d715128628ed128412671280b1f6125ba4821231c29f1228547912185c5e11ba8f121194d57e11932b791182f0f51182c6e9117474491158bc8d11360b0f10ccf6fa10c7913810b80539109959ad1099544e10873aff107e292e107db095105cb296102c3edb101cf3100fe704c20fd8b3870fb89c5c0fb172a50f5e8c8c0f52f7e70f4449ac0f27162b0f203bde0f07ff480f05699e0ef8da250eeac9300ed51c0e0ed4b88e0e6bfd880e61175a0e5a0b6a0e5684bd0e41de8b0e2eaff0
  | 7, 3 => 0x1b5aa7ce1b4f49211b18156c1adb9ef91accccec1ab694371a8f1e5f1a67ed6b1a1fdaad1a1c165b1a0397ba1a01f53119f58fc019c9f44019c4517819ac175119729319196c97d4195e483819570811190eaf2f18f4e10a18b26e2218889a7a182077a4181b6ec81811cf0717ebe64817de058417d2637517cc53fb17bee38a17bc20f017a485a01783d36c1769b9701764400a1747ce40174139891718dc6a16fc749216ec058416e93f8616e850db16ddbd6216b0e238168f70151682538b16590eb116392191160c04f915e4bcb815c5698315bf0bfb15aaade2159e41e5159d84ef15613a26155737d0154ef378152ca80c14b703441452904014526b4f
  | 7, 4 => 0x222383cc2176a61621701c6821677a512164fee02161cccc214a42e3213b82992130611f2118d8ca210940e420d145e120b6d828208cb324208715aa20805a1c2051b98a204cfb9c202d9691202b40b2202288471fe54a321fcef5c61fc1b3651f90ec081f2b4afe1f1c60fe1ec8cee61e85d81f1e6c1c431e0058df1df5c4f81dca328c1dc7c5df1da5f56b1da1c6791d714dfe1d6fd3dd1d6ebdc71d64beba1d40395f1d3526381d2535041d1d84151d1cf2a31d1a31a91d0b60b01cf35bee1cf1ce071ce85a2f1cd264771cc7db6b1caef78a1ca1fc5c1c8b4a7a1c7962b61c44150a1c1695531c0377111c02e4e51b96e8611b8db6ee1b88df591b77905d
  | 7, 5 => 0x27ed48a227d6d48b27d55db227d27a5a279d31cf2794709c27872db927685faa274390fb271715f22715934c26e77b1b26c8b5c626bbad502676ef69265c55042624521a26144d36260c689226099ed525fd7cc625c7b42e25bbaabe25b7586925a22a7f259c4a16259918d02567284e255eaa502554eb3425492096254384522538032f2514fcae25029ba324fe889724e7ddb024d4bca424c4e5db24bc32c924aeb589242de5f524216c99241a19e723f4b53323dff6a623bebf2123b62f2b23b0b50723a4806d2380f5722379a87f2371f15e2354fc282352cdb5232fdfb72305e8be22eebb1f22e36ade22dc5edb22d42c9422b0f35f22670883224a0743
  | 7, 6 => 0x2dca65fb2dba570b2dadc47c2d7eac952d6e622a2d1a98902d1928f62d189d522d0b08af2ceb62442cbfb75d2cb23a1d2c9c92ba2c87d0ef2c46bbda2c39acb42c316a892c23b5592c0d41422bd39e862bc312f32b7e36a02b6d142c2b3290202b18b8892b112ef82b0e49bd2aff1c0f2ad101ba2ab9c2332aa184d62a9043e72a8f35402a7f6c962a71985b2a7192fc2a5f79ad2a5af2ea2a335b0a29ebd86a29d523c129b4905c2993f944297400f8297019d6296883742959a0af29368a86291eab7a2902148e28fff44a28e07b2128d581f528d0eb4928c3a7c328acf73c289b7f932885da4d28508030282ec36b28260cdb28208b3e281da14c28104f23
  | 7, 7 => 0x356c33153553e225353f36783532e67c351a3f69350e8d43350939373502d30834e1759d34c8134534b3dda734949b443487b4ef3471866a3465f32b3457b942341c5d50340559ee33c0d8fd33b8069c33ad9d7f337098c033513a603326806b32d4864e32a1c46d328aacd0327517903247800a31f3ad7631eb022d31e82b6831e304fd31da1a7e31b52cbf318e383a316e3c87314f855730d3ff15308f3f3f307c5741306caa7b306bc8b9303247ff302f8f99302c87ea302a0ae3301ff8712ff0c8502fc8e2732fbab1d82f7e31ac2f15f2d72ef590472ef501342ed106232ecc4f142eb5f01f2ea2bf3c2e65c3952e28a2bd2e1f778a2df7aa6c2dd5e411
  | 7, 8 => 0x3d99f5103d82fb2c3d75964e3d71fd593d6e98473d5db2783d4d45463d084ce73cb7623b3cb49d893c6977bf3c59c13f3c4b2c0a3c1fe1e43c05e1c63bfbc27a3bed95723bd217023bbb8b303b508d603b33f5c33b30006e3b1437703ab854d73aa9848f3aa0418d3a9cdd1a3a8e31643a8927f03a6372fa3a5836753a57310839956045395f96ae390d530d3905d26638e99df938deb66738a96f233897499a387cf532385e3e02380a1b6e3805db1037e008e337d7a33a378a8f7f37808de0371be0213705812c36fc687836f914db3668da8b365eb72e362670f83622fc1e3620a030361a581035db239335d968a535c06a3035bd33ca35bcd94335823129
  | 7, 9 => 0x458c1b08457ce1024566e491456621344561370c455cf85d4559b20f454de4cd44de045e44b8221d4479c38444462f2144333198442d00d1441595d643ff470e43f9671443c11da543b3b5f043827cda437f917b435b0702433a2c4e42c8310742ad092342a809fe4266f78e425d4cd64224a1e641eec1fc4177f91141623a3241588a444136719d40ff75b740fd5c8940fbfef940e06b1a40ba3bb340b7d67f40b04b79407b21bb3fe1dd833fb809763faa646c3fa021c53f6ffd453f633f803f6012973f5b35893f36e8fe3eecfcd43e6f2ab73e2a98cc3e294fff3e24e9a83e2424c43e19f81b3e1638a33e1439d73e066e433e0108f43dccbcab3d9dd74c
  | 7, 10 => 0x4c2526b84c19d8654c0edfc54bf51ad84b92cec84b90d9ef4b71999a4b5a26174b550f714b3060ba4b17c2144b0721694ad794c24ad286cc4aacdde34aac3dc34a8e4a264a5c2baf4a48e4f94a39252e4a2198354a07ce474a058ddf4a04c69849f8371f49f1948249b1cb3f49a68b81498aeb90492a2f2d49134c5c48fdf2d748c4501b489e7dbe489636af488b4d57486b9cc5483be7674831b49d4807b8db47cd22e3477bc1ae477912bf475adaba475aa13c4746a0d8473a6d9247308869472f49f7472615a146d9577146ae80ea4697f60b4633febd461278424607c98e45e12de845d5b36a45c3f60045bd00e645b6924c45af5142459ded534598d9b3
  | 7, 11 => 0x5301942652bc8da352afc257529cb6365279afb5525b11f852368d0152267abf520b52db52083abf51fb152a51d54e5151bb968e511f5906511914bb50f73d0950f4e59f50c083ea50b530d1509c95255097018b508705325074fee55046459e503ab8ad50039fe04ffb3acc4fcde3704fbcef414fb750c94f961a4d4f6848214f5a6fd74f2fba634f1775264efd8ae84ee201a54ed4afe64eb9b44b4ea882354e2ff7f04e2e2ce84e1ca4aa4df00e084def43ed4dbdc7b54dac10424da171e74d8909c14d8529d74d5ffaea4d40c8184d38f2ee4d28ba8f4d194e6b4cdb51174cc021bd4cacc4fc4ca9aba14c93aeed4c7d48184c3d8b974c3752cc4c2e2dab
  | 7, 12 => 0x5a5e216e5a1ff0525a1effc559d8d2e559b3ce03599f20be594090be58f9f4ac58ec85ee58ddf2cb58d6963f58c7437a58871ddb5874c9ef585d31ba583f965958224c155813abce57db40a857c4765b5789e6f7574a3c0757378c38571af9ba5719997856fb2fd856f51c3656e5f14b56cabbf056bd38df56ae68fc569e151f56810ba1565a3d775638135156337c84560409b255f820925593c9de5593c3105584932055784b9c556da6c7554eef975525eb5a550243ad54fe18e954abc92154920a80548fcd225478803b54617bf95431b23f540efd8e53f8e5f453ddd8b053dc75bd53be501853bbb74d537a4e36536d4d26535d66b7532862f05310cae8
  | 7, 13 => 0x607ce25b6061a65e605415f6603fd012602ebcf16016a8c960017eb05fe54eea5fdec53c5faa2c4f5fa624535f6459b65f4dc09b5f48864b5f3975ba5f13a1b05ee0e9d25eca5fea5eac57ef5e8606e95e7b8a525e6300685e3722815e2b0c335e0dad8d5e053f7f5dbac3515db26f455da496675d995c535d6ec8b85d5abb885d44ea225d37c7f85d3345b05d322de45d2b433d5d1815015d0cbd4d5d068fe35cd503df5c9ba2565c8704475c7c04cf5c4617e25c0102275be23d125bd98c4f5bcd8fcd5bb9c0fe5b8b47325b6d297d5b60eb4b5b44484e5b3254e55b26719a5b2141cd5b1b4a615b04eb6c5af1ba895aef23a75ab8a9c85a889fcd5a715b80
  | 7, 14 => 0x677efbbb67796d5c6767de4a6742a7d3672552056722c0136700f93d66fa36b566e46e6666c0728d66ae513366adcb036684c0856653a3d96650fbbc6640f86d66242608660e640465e93dc065df9c01659ce0e7656b230a655e401c6536ca446522888f652273bc64b7656c63d1e19963843d7a635dd82c6336757d63361810631fbde56315e95e62fec6b962d6318562bc2e5c62b0a607629c8ec9628562b1627d29de627556706262777d62626a1b624a5f756245d479622c5a996219fbaa6205d88361f7222a61d1bb0961546abb6151516d6142d568612f691d610788a560e5b79460dd91ac60d3573560b3b0de60acc2c760abf186608f0109607f8486
  | 7, 15 => 0x6e550da16e1b253f6e0d8dc26e09f0ed6df1abd96df0fec26da035b16d87aff76d76290c6d72199c6d567dbe6d53228b6d1b550a6d07229a6cfd717f6cd730016cd332bc6cca26066c96dad26c6b07056c57461e6c55ce416c4a4ff06c3d6c836c0ecbaf6bee9c076be971366bcc8d236bae39616bad69396b9d21576b9ca6a46b6c89606b504f2a6b024b4d6af8cd276aca05646aa4c3ad6a9ddd186a7ad6976a698cb76a4ef8b06a44d0bb6a161b4269bc6b2669b06abd69904ec9698f8f77697efa2a69658b746954d601693e0e7b692de63d692befcd690b0d3968ff83c268e6a22a68e1164068ddca6368c40f0e689eda7667f8c41b67bb7b7267adb0e3
  | 7, 16 => 0x74dd2a1a74a7de2074a266aa74867f457480d24774730a6574649a0a7455c33e7440f1177436601c743129e87415db457412504373ff5c9c73dd654a73b11193739446207371dd967322a3cc7318cf6c72c7a5f272bc21e472ba3b1172a6417172a340cd727e079d7255cf7c722f6230720d40d571fe46de71faf0d171ebea7c71dd02dc71d3a02871ac95c371898f42717d774a71784562711403f871021c557101265370e541f070d1106770cd5ae470a090c0709edf55709ec8f4708db2d5707653cd7050cc06704a6590700e4a056fe06a1c6fdf6e8e6fd038096fa7339d6f7c68896f508a4a6f2d2a5a6f172c546f047dd16eec8df16eac48236e9f0d0f
  | 7, 17 => 0x7a8b32977a8430347a6bf5b27a682c167a611e4f7a5716df7a5040567a451b037a3c4e2f7a33f5d77a32e6c47a2be2bb79ef6f1079e86aa179e0877079d94eb879c53e6079b5f001796200be795af5387941415e792a76d37927b89578f819a378ebe05e78e0003d78d0df7878c4b6a978b92db8789e7b0c788c2ff5788a7b69788456477881ab047879d8617860e639785ddb1278461b8b78225a4c77dfd53c77dbdffd77cbd182776b577577540ede773a9c7c77171c6276e4fbfb76bbf7e376b7deac768d3e1e768b955476883f0f767fd4e9765f42f5765cce687647eb127630f08176010ff075c5f8b175bec12075885984755e163175187efb74f44fdf
  | 7, 18 => 0x811cb1f78103468780e3c6c680e20b5980d3e75480cedf9e80c69aef80c5100980abd91d806943d18049a7a57feeb8e87fdc4cc17fb81bdb7f8f91e27f8349fe7f6dd9eb7f6c93bd7f6971e87f5899127f2ae24b7f2619507f1dbf9e7f1a8fd67f0d29497efac73d7eed37017ee8808f7eb814087e9acbe47e62cc177e62c7897e1ad5ed7de629e77de3f1ed7ddb6c327dc7732a7dae6fd47d87996f7d678f927d5c7c287d3d964e7d0c8cbb7cb55eb97c7f02d67c7103737c6585ef7c34289a7c14e1757c02c2c77bf531997bde17317bc4a8807bbd92cb7bb84c317bb3936c7ba9f9b77b8d3a337b6d9c4b7b2874407b1c54007b0c022b7ae8fbaa7abee645
  | 7, 19 => 0x87b698fb87a82a1f877e346f8778745f874a584a87299de486fe4bd186d62f9686cbdfd286bb989c8669f43a86453eb9864345b38618a37a860c2be685c1934085a4cbd18577d8858574e552856a8c2985646c2b856000bc85575c3484d9565e84cdc56e84ac2d078469e1848453f5e78444c2a6842aef14841e33b98409ecbd83facee083e19bc583b31a7d83ad7e4b83ac3348839d24d18394a9d48363c3f68352a486834f36938341e6cc833dca22832b60bc8315c732830624eb82ca2daa82b0af5c829f1014828e6e2182880f3f8287b4c8827719248257e1c4823c975a8232e66481f9b0d781c8c2f481704eb8816d22cc81573a698147aab08128f3f3
  | 7, 20 => 0x8e3d634f8e30991f8e2a00f88e26e5f78e0923478dff31bb8dabfb228da850658d9ebf6c8d8425078d7e646a8d7aed198d7869e68d3bd3218d3aeff68d20411d8d145d498cf434858ce0caf98ccad26d8cbb13f68c7b7f7b8c4a80768c095adc8c03c8b18bfbe3e68bd8ba188bd6858c8bc6b8af8bb1328c8baa25238b793b1c8b69ff958b67488a8b55b5f88b537b518b414eb68b2a91f28b09a97f8b0551fa8af19b8f8ae474e18addff2e8aa94f158a7a9db88a75353989e688b389dea0d689dcda8889bf6807896882dd891ffe9989031c7788ef6b0288b334a0888486d18869664f8856635b880b8fbe87ef3f0887e29fff87db306f87c93d7087bac33d
  | 7, 21 => 0x92eee3aa92ddd80692dc81ee92cbf65192acd3a992a48079929665e692890d2d927da66292646ea3923924e7923619c0922628d291ecb7d991ea0d4791e1923691b813ea91b41eab919d2cb59180cfe5916c07719144f61491290a2b9121273f91068cda9103db5190dbaaa290ccfe889078869d9066b45d9063d3a49061903f90116024900e35ef8ff3586c8fdfe3ad8fccc2048fadda4d8facd3798f81b9038f7bf8f38f5a36088f4ddcde8f215ec08f1d7bc08f1ce45f8f088a868eff01518ef837678ef0bda98ed8dd848ed6728c8ecc8e8d8ec7b0ec8ec351418eb6e2ca8ea119658e9106df8e902fad8e68f6f78e5910f58e4e62f08e4b49138e46ca47
  | 7, 22 => 0x998e521e9986c4ba995097ba99487aa89944d26b9937be1a990ffb6b98f5fe4c98c6cc9598a73ee49897bb259889b7f1986a933a983b3f259837c2d69811ba83980dc9929804a48897e3c08097e3684197941ecf9781008d977c6217977147d697485a9f9747c874972d529c9728c2da971839ac96fc498996f4423d96d0132196ae3f2d9667cfd8965c9589964ecda7964c72dd96318680957b2fad9563fa099556de68954a07bc953d8386950f35269498a9269493f2d8947f040f94726a8694603ffe9445b554941f45fe940b25729401561f93ed84fe93da0a2093d56e6b93a98caf93a239f6936f4b1e935f4f1a93593a8c93384e8a9311ea2b92fb6e89
  | 7, 23 => 0xa0ca5129a093d74aa06ff038a03392daa02ab1c0a00b55dda0069f599fb4570d9fb4079d9fa3366c9f9d87719f33b8a79f1bbe409f0c24059f06ad0e9ee83a579eab00239e846bb59e7937709e60f45a9e59eb029e56811f9e500e169e4ff7719e4e53079e36b0469e2dbe589e0d47ce9e08ec0d9e0665df9e05ebda9df99cab9de491ff9daa7bcd9d4e037f9d4055a89d1c0c8f9d185a189d12b9ba9cee05e09ce83a339ce503cd9cd4d4749cc7cc5f9cb54cea9c89e5a99c8456499c6cacbb9c4613889c3461a49c0a3ca09c0945a09c0841379c029e899ba8ca2e9b9703f59b5bb1f19b0132a19ae264929a9d4eb79a67f3379a43ff869a28cc5699b7a33f
  | 7, 24 => 0xa593fad9a5789ecba56961e6a53f8738a51700eda5085556a5054da7a4f3fa6ca4f18a74a4ef6b11a4d4300ea4d35194a4c25faea4b11d46a4908f97a4686f44a464009ca4585e8da451de7ea44bbd55a4414996a43fb11da42a80b8a427599ba4234630a415ac90a406231da403f25ca3f6f2dea3a7b9afa39e26e6a3569a00a33be304a334b6c0a3209d3aa304b735a2f83d47a2a0d34ba293f09fa2931cc8a2920011a2785d63a26fa34ca24ca910a241a4fda23d3a6aa1c22db6a1c0864ba1bcf586a19e83e6a18ed7a9a177ed5aa1540d50a14ed0fca14a8c27a14856ffa116a24ca10dc0fea10bf6fba101dc92a0fdb8f1a0f982e0a0d1e89fa0d0a45e
  | 7, 25 => 0xacd5d560acbf819aacb391a9aca46ad4ac7fd74eac72a514ac614bdbac3db7aeac2a5629abf9e0bdabbf0712abb5a1b2aba7945fab9c9261ab8b1150ab5a0dcbab49c28aaafbc1dbaaf2175baab8de38aa8ef7e2aa82d705aa6e8fe7aa6547cdaa53c8caaa49d890aa452991aa17fc35aa0163e3a9ed684ba9ce7a41a9925c3da987160ea9851227a9744f92a930a090a927f774a8f5230da8d07615a8cd2faea8866956a87ecf47a85e41a0a843d86da84135a5a82ed5cca826a19ea82101fba7eb8b52a7c8dcf2a79b69aca76649c2a73712f8a73369e3a72eb4baa6b0199ca6ae84b7a699bdbfa697cd48a6964205a6768364a612076ea5f6f302a596faba
  | 7, 26 => 0xb341a868b3401d68b320141eb3156a73b2f35618b2e61f3db2dfd59fb2cdb6f1b299699db28f99edb27d87b3b24ac316b23ccd8fb222452eb1e9f931b1e54cafb1c9a275b1838f47b177d426b165918ab15ab7bcb158ad0fb1498684b1200722b11b3480b102d437b0f8a7a1b0e89d2fb0dcbed4b0d3faa9b0c74a2eb0a865c6b086c2b3b0598918b0458977b03b1c5fb02a2632b0053e6baff56afdafec201eafd5efccaf9eea97af81c9c5af6f4081af552038aedd696eaec114e0aeb8f7e5aeacd1bbaea0e9e5ae8e3c58ae7a07f8ae732135ae5dedc6ae3259bfadec844ead81abe0ad543dbdad4fb26fad3d93c1ad13ee5aad09eef0acebc603acd6670d
  | 7, 27 => 0xbc1d1430bc080fb4bbf07120bbde18bbbba61699bb6bf353bb151e4fbafab8a0bae435a9baaab35eba506113ba3faa4eba0bd188b9e170e1b9b21282b9a82248b99d173eb985498cb950c380b94d0b18b8f3fceeb8eef05cb839de42b82ebfcdb8110090b7f96484b7d97460b7c03409b7bed18eb7b71e71b7b631c1b7a8f6efb7a54ad1b737b8cab6cf96beb6c4937ab66db2f5b6622457b6468ad3b6358400b627cf5ab619f45cb5e1844eb5df9bc7b5b77e2ab57a2c59b556e661b533f09fb50d9741b4d28f2cb4ac9395b46b6fb3b464d06fb40a363cb40748eeb3ef1ffcb3b8082ab3aebd22b39501a9b3909252b380b1bab36d8bd1b3686ebfb3562109
  | 7, 28 => 0xc532c1fdc51c6308c5093225c4f17c22c49270edc4901686c45b15b3c405f0aac3e5b604c33155b1c2f94b2ac2e7ba3dc2e7a497c2a56e5cc245b8f5c242d45bc20f561cc20e5706c18ac36bc174cdbfc1558437c1168ad9c106f368c0e7a473c0e46e0dc0d37634c0ae4188c0ad9bb0c0a7fd53c095bb45c088584ac0324461c02871dec0178e5dc005c2cebff60ab6bfd73578bfb0bb14bfad3a07bf93dd4dbf851e63bf6f1fc0bf666733becd8a39beab9042be695d85be65a8ebbe196fedbdff4dc8bde508e2bdd6b894bdbb02bebda2ea98bda123c0bd5c6ceabce5a140bcc3dd08bc8a5d97bc885194bc5fbe37bc55a6dcbc51d87cbc43a405bc2b40af
  | 7, 29 => 0xcd3787ddcd1c0494ccffafb3ccdd89ebccc52a17cc67d89bcc5e9a47cc5dabe0cc3c097fcbdf6190cb7d8f0bcb76685acb5012d4cb3a78bdcabe2c2bcaa8f2f0ca5ff633ca546425ca523962ca466c84ca288e20ca286de4ca2828fbca27b554ca08f644c9c45eccc98e47ffc9785253c976101fc96fe6b4c93fb16ac91fbe5dc90a77fcc8c9026fc88007cbc85246a6c81b12f1c7db80e1c7cf9c77c7c213eec7a0b93ec796669ac7761f0dc76e594cc75c476ac740ca57c73df392c7147b79c708d5a6c6fa342cc6f81937c6d9684cc6d01dfac6ae140ec68acfd0c677c7a3c66da9bec62abf24c62a8d91c5c197f6c5bc2214c5b84604c57fd30dc5545aad
  | 7, 30 => 0xd41e742ed41890d1d415d182d3ff0dd7d3d45894d3ce1aded3c51035d3b9c8cad3b5450fd3afa859d396c249d37f1829d379eceed35f5289d31dc88dd30c0f25d2e2b363d2d954e0d2d79b92d29b16a9d28da698d271ba71d257e8b9d23c8d64d23889ebd21ed4cbd2098388d2074659d1e43fd8d1b1b30ed1b1315ad1a0f434d1967357d194a595d1851a34d16ca0bed10ff778d10ba971d0eed897d0e17cd6d0d31777d0be7655d0b2fbe9d0b1cce0cff4101ecfddb129cfb93b24cf8adf10cf73c5f6cf18bc20cf104267cf0fe20ccf06334fcedaf033ced69fabceb198a2ce45fb1fce43ae61ce4058d3ce32cfb9cdefb0f9cdc8ba32cda89e8dcd3ae17a
  | 7, 31 => 0xdbb5b57bdb3dab48db27b5cbdaf3b57ddad3f438dabfe321dab95c9dda868036da803c01da5ec42cda351417da26a05fd9e0ee8ed9d1302dd9cb00a4d9a4f755d984ba31d96b5e00d95bb36bd92ea3f0d91c72d9d9137c0cd8d69c0bd8d63aa6d8c3bfbfd8ab21d0d89dfb22d88dcbbed871e3f2d86f148ed8697810d841a5abd8316a54d7fdd228d7dd9946d7d7b214d7c8ad1bd7c3a15ed7bcbfb8d7867838d7809995d779ba3cd73f0427d734ab98d6e7a459d698d3ddd67efbc7d669bb3cd64732f5d5ef5b58d5aa7164d5a65f81d5a576d8d58552ccd57fac65d5443201d51f7162d51b0240d4f171c4d4c5c56fd4b0fdb3d47b92b8d43a869fd438ecc3
  | 7, 32 => 0xe36ea3a8e35d3fd8e32ad76de30df211e2f9a903e2f73a11e2d452cfe2c9c47fe2c0314fe2b50a36e289fb3ce283c095e27552aee2672ae6e251264ce21d3ceee21911f7e2178fcee20a8e38e1f74cd8e1e4d452e1e47322e1b9431ae173acfee16bb0c1e1555f30e143ccc2e0e275e3e0a552e0e06f8279e05ce993e0500651e02abc3be010dfbadfeff946dfec86acdfce5343df99d6a4df38302cdf21e69bdf034095deeb28edde9530e3de8d3599de665dd6de53bb01de49630fde3eec65de2e2f83de020722ddde2f58dda6c4c1dd2b7fa1dd0d600bdd09945fdd06e3d7dccedae9dcc0b3c5dcbfe345dcbc30e3dc851221dc57c178dc3fce88dbbe3bce
  | 7, 33 => 0xeadc6151eac36ef1ea8d3e5aea8b3a97ea6a2fdcea5edef2ea50b532ea02d0e8e9b1973ee9a4ea40e9a376e3e985868ae8b32ee1e899e251e881f5cbe85a7ff3e854581de847af82e8336057e82dc572e80761dfe800842de7e40de4e7baf5ffe7a7b2fee79d5b38e77177a8e767ab89e75621b1e6f44342e6ed781be6e4ee01e6e489dbe6936f92e6600c6fe6343ff9e6318b73e62b425de626c786e5f3b30ee5f2c308e5e1b3ece5ae6e8ce5728106e54da510e521b1c7e50d18f3e50bc1f0e4de2dade4a63fcce4966ad9e48f5f95e47b2b3be46f7636e46f4b18e437c9cfe40862a6e4052d0ee3eff211e38f2d78e38d55f2e38ab7aee3850de0e3764d97
  | 7, 34 => 0xf198f40df16b1c2cf11de759f0e80b01f0ddb18af0c49457f0b6b375f0b66f51f0a4ef4bf09b91cef0857a5ff071128bf06a7954f05e0487f05ab396f04f03a7f04782b3f025679cf00fbc35f00eecc3efdecbd0efdaafc1efb3e998efaeb364efae6c75efa703a7efa5b8fdef90e6edef7db586ef7ab892ef335fc1ef11659ceef7c7d6eec3a4a3eebc63c2ee803053ee507b99ee396f22ee2ae944ee12c54dedc3c90ced626f89ed39abf6ed36a0cfecf958ccecb89af9ecb4a5baec99ef6dec72facaec65e546ec457d23ec28e3f4ec1a7a9bebdaeb21ebcc737bebbb6a07eb9e1840eb9c5f34eb7e1f2aeb72283ceb5bbcf8eb222eefeb21899beb0ebcfe
  | 7, 35 => 0xf8da05a4f8806e93f848f742f82e5cddf821a1bdf8037aa5f7ee8ceff7c46fa3f7c0730ef7a500cdf795dc06f783f1a5f7813a1af75095bbf7278333f7147a30f708134df6f4507cf6e2d052f68f2ba7f68e4a3df6782e31f670f085f654a10df644b462f61649e1f60f6f16f5e05daef5c74da0f59dd5c6f5967a7cf58eacb7f5611b7ef54a0a26f542c7dcf4e4b923f4b3391bf4b303e2f4a1f9dcf44f1ff8f445597af41c0488f3fedf0df3c753a4f3b54d48f3893e7af3733036f35651a9f2f55546f2d2bd4ef2d2b8d4f2aa2120f2a525acf28910a0f2713ad7f25261f5f2372064f205c88bf1e868f8f1de31ecf1dcd0fff1d27860f1bbfcddf1aec63c
  | 7, 36 => 0xffa45b0bff945926ff86098aff526fafff5058faff4da10aff3d1588ff2f692eff046419ff0402b5fee394d3fecd8eb0fea4321afe971ab2fe813061fe7e7e7afe6faf54fe6ba077fe554becfe24198cfe0bf79dfde47742fdddee09fddd6bbcfda51dacfd93ab53fd8bfa5dfd676c26fd5fe833fd409dbcfcd4c3e5fcd1dba1fcaa14ddfc8bca0cfc697111fc3f6994fc1f4ed7fc0263a1fbfc5270fbe87b9efbc7748afbc60337fbbcb1d0fb88fb78fb71c623fb56d375fb3e6e67fb2abd33fae284f3fa8a4467fa6851c8fa4e962df9c44b15f9c290d8f99b1b00f98630cef984f2c4f9611aa0f95589e9f9328368f906eceef8fbfd03f8eb63a8f8dbc959
  | 7, 37 => 0xffff0634fffa854bffe5fff4ffda8dd9ffc9fb9dffb86463
  | 8, 0 => 0x167ebc1d161ad83314c25be7147be17a14755aa7147387c814445611140ddc32133606d9131d3b5412d88d1712b537451295c328126ac74e11c9fc5910dfc44d109989db108cbea20f88aeee0f1c517e0eb2ba8a0de1f81f0db6ae630d31a8270cf6d6570cd4669f0cd29d6b0cc27f900c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b5d6d290b203b970a6e47250a4a180909d69a7109c8d28f09ab8b680907828d08719fb807f908f70790ca2a07852a5a076d9aca0769545207540f0806d33f740626d89105a02dba0564122f04e60c5904be9b5d0346c6ec0327c54502fbbdeb02f5fddb02c7e1c6020fff7e01c0cf2f01737d880122554d00f26ece
  | 8, 1 => 0x27ded55727a4a97827928aca26dddbc7268e2ccc25e008592563fe192547379b250036df24f1d90e24ba3ed6249231972472ac89244dff91240356ad23a42b1a2238b79e2232fccd21f40ce021d460ea21b4474221a9023c214b27412136416c20bd10b41feb40ca1eaec2be1e75c6c31e21c84f1e08fcca1dbf2e791da3c2791da0f8bb1d43fbd41d3ebfa81d291e511d22f2e51d0c61251cc1ea541c7f660e1c3bd1d81c1a73291c1160c61b9b06e31ad3e37a1a6beff41a51558f1a28899f19959b0d1983ef5b194eea6e1917953718ed5c0818b98c20186b8f5c1867ad14180f157b18097fbf1803566017c02815178028051742223f1741648716c885cc
  | 8, 2 => 0x449d41de43cfd02243cc419643cb072843a4cbbe438a0115436b49e542ed440f422b9d8a41e4c453414c6349411da5b740f62fdf40b9cff8409e34a43ff1a89f3fd89f2f3eca17bc3e22f7d83d88f5423d41059b3d0bb5b13d084ce73cf2573b3c8ae61d3c847ce43bcc4b8e3b9517d93b76d13c3a4a87f939c95bf039559c2f387f886f37a8b67b36aa1577368f6cac3661bf2536209e1535e8537e35895b04352b3a593471866a33e83ed833dbc03533c0c90033ac494933833edf327c9e7a3265f79931dfadd3315f0dca313507a630b17a1b30797d6f2ee5f83b2d6782ad2cc710002c6e01d62b7a0cc62b5379482a5066c529e93d17293de185280d857f
  | 8, 3 => 0x5ff63ef25fecffb25f6ce3e65eec2d245ebd6c475e471a635c6c86d75c5597f65c0fa18f5b919bb95b1760205a9a3362595bb8d459428c4e58871ddb56cdce4e56a65876567ab1f456713ef9564fc878563a3637562852a0560409b255fdc57d55b00d5b559741d6555e780a552f3dc753fc1e2653e9ff78532b31af52c6dafb52b2351452652dd552377d075123e0195111b38450c1bb7d4fed6a864fc5f4ae4f4e6d214d2f3c8a4d2e4be94cfebf194c8d80f44c50a0f34be20cd84bba97004b43cfa04b36c4a049dfd61949c137dd4937a4af48be36e9482cc71147e5621747aec13b479295b946f3f1d646d9577146cd9c5045d1eda1452bb7f644ea4890
  | 8, 4 => 0x773a3b4c76e1ad9c76cf8eee76b73a477663a7c67651891876374ac775b7bbb0759045d8751d0c7d749f06a7745985b373f742fa73be14ec73a4843a739f2b3973793d24735a86ea71801e4470e422b070227bd6700149d46fef2b266f7c68896f653f376f36b6b86ea16f056e3ca8b56d42739e6d16df326cd46e566bf5ec266bf2d3266be3cd786b3d020a6afb3f026a314b0769904ec96952e2d969415288690b818467e36ec267af13ba6716b4736640f86d6608c4136430b85d63ff7f4763e020e463d8096f63ce023663716914630363cc6271ccbe621b7fc561b3740a6167758561318505611f665760f5b64260bf4dc96091d258604bbc7e6013f455
  | 8, 5 => 0x8f0252678ed4acb68e5c135a8e349d828e3118c78dbf9f568d452c7b8cb80d3c8c53b6888c27a7848b9a7c8c8b3625d88ac1d3288a3f96dd89941c668969c35588c8f86088c3fb858899f1fd881c49d686bb277686ac8c48861b4d85861a5c8185db428985b3ccb1853493fa84fccbd184d2c17584135e9584013fe783a643c3836cb1a6824f20f6824ebd7681a2fbbd813745fe8130b34b8128f3f38124f5e780b185228077f71980648528804dee4d80067e947fbb0c1d7f82a65d7f1e4fa97e2a903d7dd7bdf57dc3c7c37db0481d7d57e2b57c3a52057b9abeb87b7c8fb07b6389707af98ef17ac297f579fc07f67985c0977937382478e4f5a277bcf310
  | 8, 6 => 0x9f574e1a9e34edaf9df24a1a9deb9d439dd97e959dc6e8679d717a869d3b975e9cf9c3bc9cee05e09ce2885c9c6b500d9c4dfd449c26fc249c0a3ca09bed4a379bca85189ba011c39b87d20b9b4c7f429b237b579b0e75849b0132a19a80d3c49a02cdee99661cd89941b916991cda3d98a7fe43989ed46797b3be83979476b89790a9e0977c745d97181da996f519d996ccd29d9629213695f9626495cb9afe95b97c50958aec4594ea215094dbd1b49492ddb294213f909406f9df93a06ffc93080b4c9301e1e192e1305c929665e6928a0576923c767591ffdd07917f8e97913e368f911bcb6190dec3a290c13cd3909436918fbe19f28f95124e8f66a91b
  | 8, 7 => 0xb6270e0bb5e0fc76b535655eb399a266b1f1f8aeb19e29acb158ad0fb0b06ff8b0316723afe37ca7afd73875afabcd08af99e6ccaf8e44b8af359018af1d0a4eae9fb3e9ae6ff2a8ae5dd3faae08364cad1f9a1cacd99b96acab5189aba98afbab858806ab75d046ab2b8525aa7319c3aa70fe3da99d0106a9536d8da8fc3611a8aceb64a888922ba7787976a6ea9da8a64e8b36a5ef21d7a5ef1c78a5dd0329a5c5513da5938a8ba4c9dd97a4c92733a451de4ea42a80b8a3d3d878a3ac4ce7a304b735a2729855a26835d3a203df1fa1ea2ffda185d949a184c90da0bdc985a08ce91fa065672ca0643912a05927dda04f7c21a039bc45a02c3f059fab6f71
  | 8, 8 => 0xd0ab1f49d09be3c2cff609b7cee4c42bcedaf033ceca0d03ce0e84ffcd79adfbcd52d7cdcccd458fcca5cfb7cb78c448cad7f953cacb121cca965058ca94fea2ca93785dca8c625dca373dc7ca1e5d15c9ad816cc972257ac90dcec6c8f91191c8bac5fac88323f1c87c4895c82a4e78c7fd48dcc7abb727c629c73fc58557c3c3753fb4c33bcbb0c3101f35c2d474bfc2157f87c1522335c11b76cfc0edcc81c026c9e4c02126d4bff74d00bfa320febe2c3e52bd95ab3dbd880469bc64b401bbe6ae2bbb5f66ffbb553d6fbb32f41dbab4727aba7a062eba11faf3b9fc0058b96ac126b940c30cb93140c9b8db3bf4b8322705b806c79fb7794bf6b6c414e4
  | 8, 9 => 0xeace13c6e9f6ba3be9877a69e95ac8b5e8a9e5dbe7baf5ffe78c552be72b167be6c3db03e6918e0be62388c3e5856fa9e50d18f3e337d007e286305de27e82b9e2182b15e183f5d5e07b3ab3dffd34dddf0b1436deae0fc1de7c5035dccedae9dc851221dc5b1b28dbff73e2dbe0235adb747efcdb27b5cbdae1e332dabcacbbdab6ff36da70651bda5e734eda025fd3d9f67adfd99ad6ebd992242bd982c8fbd963f390d916e5cfd8d84504d8b0cf2cd7c3a15ed7c1c93cd753c3f4d749a837d6d37c15d69e5019d676da41d6363344d5be2d13d58f793dd4c65289d3f99519d358ca24d304bc80d2c7c583d2b37aa2d277431ed20f18d0d175aa0ed111535a
  | 8, 10 => 0xfffdfc59ff652815ff123350fee14d72feceb7ccfebb539efe83ae67fe5a0e72fdf4a2a0fddc089cfbd97b37fb3c38d9fabb6945faa3a2ccfa7850b9fa359d84f9dd0963f8efc2edf8da05a4f87f3071f7af6be0f7a272fef779aaaaf75ba0adf7278333f6b22f67f6b00b97f6a010b9f601b9b0f5b49804f542c7dcf4ed8e48f4da989ff46969daf3f2f90df3c7c4c5f36e4cfcf2628577f2084b3af1dccc71f1af9c79f13196a3f0715766efb3e998ef2e9b0fee9658e8edacebaceda087bded71f1d3ed6973f8ed5a8c58ed03ec8becf3ebfdece124ddeccf062fec85e6b5ec4ae460ebf3dd49eb5881baeb1c83beeacf38b1
  | 9, 0 => 0xf9554771f92dd199eab44034c43bc065c0a94172ba47a138b749d50aa7eb8b52a0e187959437159c8ff96af68f8b65ae8302b3d669904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2324a00c60400000d404880400c4a0a82180800004540a20700230a299260200354c1048c08000d2286498080000001091000000086a1840e0000000038400000c82c4298100118354843010031884a106040046455028c08000c92803180800004540e20700232648246020000000000017b08482c84201765040590540200000a6212401d921016215004000000000001f311925006401000000000000c0000000000013b08482c84200f650405905401ec9080b10a805d942016425007b28402c84a010000000000000
  | 1 => 0x10a030246020000006028804000029a841038018c4240a301000b20501c6040006494048c040082a12821808018d425083010000005024402000280e048c080000018051038000000012100000008a19040e000000004841c008c18a03180800c1354123020031884a106020045148304c08004290809180800154540a3020031884824602006250d028c04000000005080000c141504302003288481c6020046055028c040042a1242180800004300e2010032a60814604000011432481c0000210071038000000000001
  | 2 => 0x192030146020061509018c0400000a8091008000035012207001b22a0146020041514314c04000021803100800000380a2070023242a106020046145304c08000001407100800004340e207000008a81c402000010002881c00002180710380006038123010010a030146020041504028c04008c1aa42980801094200e301000000501c40e00068c1048c0800c418209181000c901812301000008401440e000000e04880400000000308400000450092070022a8a192602000010d04881c008aa2805180800000010c100
  | 3 => 0x32a82014604000001642081c000000c07100800c1425083020031884a08602000000000001c00c4a0a841808000003812207000000018220a0006514028c08000001809103801190540a302000006a81440200000c8048804000301409180800000540e207000000001c20e0042514314c040000212841038011830406302000008a01840e0006454048c04008c928031808001a450c5301001b22a0246020045514304c080000014091038000a058c13020031060814604000640a038c08000000060880000004300a201
  | 4 => 0x12000001603081c00c621282181000003541220100192050246020046485048c04008402c84980800c11540a30200132820246020046454028c0400a2a886098100000050c92070010a4201c6020061509420c04002a80c05181000004300a2070001407024602002140a048c0400000a8051008000602812302000000b2124020046416324c04006c8a8091810000002408207002120b210602004640a038c0800000002488000105450c530200230628146020062505420c08008c19203180800000590c207
  | 5 => 0x3106080c6040030515028c08000c8a80518080000058c92010022a030146040015454028c04002c81409181001183240a301001322a0246020041504038c080000228051008008405885301001328a0146020025494048c04002c82a051810010405905301000348a1826040021484038c08008c92809180801183040a302001b2429086020005406028c08000021a841038001a520c1302000000b20040e0062505028c040082a0807180800994100a301003188a90a602000010003881c00ca182429810010942006301
  | 6 => 0x2120301c602000010d02881c000000000004000853248430100328628246020046416314c040000218641008001a2501230200000a081c40e000014043481c0000298849008000043402207000008a81840e0063109214c04006c82c8498080189450c5301003188480c60400614c9018c04000000000001000551500a3020002a2a814604000010903881c00a4a2862980800190281230200328648246020025494048c0800000008088180109450c9301003188480c6020065484028c08004a81409180801181540a302
  | 7 => 0x2306a90a604004240a038c04008a02c60981001094200e3020018203014604000010832481c008aa2805181000004000c20700212070246020063109028c0800c498a051808011831485301001820302460400460c5018c080042908091810018c42412302001b2428246020026016304c080003014071808005515012301002306a90860400000d400881c000012809103800002500e2010020a64a086020065508028c08006c82a05181001193540a302000008600440e000010c03081c00c09aa051810015830509302
  | 8 => 0x1328a00c6020006914324c0800001926410380145450c1302002100b212604000014d40081c004c8a805180801191500a3020021203024602000010900881c000021206103800003150c201000aa60814604000010800881c0000018841038000002500207002120b210604003040a048c080042a906098100119058c130200230628146040046149304c08000022a0110380149520c1302000008a01a40e000009403881c0000218649038001a450c5302000000681840e0036454028c0800a2a2864980801054100a302
  | 9 => 0x320b1926040036416424c08000002c429008008405885302000000601c40e00000c943081c006090a42181001183240a3020000c0b1826040063145424c0400ca1820918100000028022070010a0301c6020000000038428004c8a809181000000501220700212050246020000000038420000019003100801153040a302002320b1926040041016414c08008c192429808010932508301002306480c6040006454028c08008490a84180801090180a301000006481840e000009503881c0084a10031810000001812201
  | 10 => 0x4290840200001050388040000000848838000021412201000000501c404000014542080800ca212071810011921484301002324281c602000010d43080400a2a9884980800000380220700232050246040026504038c04000020280103800850280e301002108a014602000180a038c08000c82c84981000000000610a000000102440e0006454048c08006c8aa0518100085038123010000c070246040015454048c0800ca19209181000003200a20100328628246040046416314c08008c99203180800000590c201
  | 11 => 0x4a82440200000852108080000212051008000041504202000000b21240400001090388040000210031008000042508202000008480c402000000a04880800001aa42901000003240a201000006282440200000c9048804000021a091010000030412202000008a192402000000023041c00001820510100000000c8107000008a98a40200000940488040000228629010000025006202000002a814402000000043041c0000182849010000000108107000002a814404000000043441c0000000050838000030406202
  | 12 => 0x609084040000144324804000022a6290100000214062020000060a0a404000010d424804000020a6290080000150122020000082a104040000114304808000022a6490080000018122020000084a104020000109410808000002c62900800000180e202000004a82440400000d5048808000021209100800003140a201000008681440400000c1420808000000086080800002140e202000000a81440400000d5214804000022862900800004500e2070000082a08402000000e0488080000000800838000025006201
  | 13 => 0x4201c4040000105018808000020a629010000021012202000000b2104020000104038808000010a031008000042012201000004a0244040000115028808000010809100800004200e201000008a90a40400000c903881c000021a051008000043012207000008490840200000d5410804000000003080800004100e201000008481c404000014c42480800001aa84100800000000a101000000b182404000000602880800002906090100000424c5201000006090a40400001140188040000192091038000043412201
  | 14 => 0x6490a402000008502880800000aa09101000004101220100000a29824040000145420804000018a031010000052505201000006a90840400000550488040000228429008000042504201000006a814404000008504880800001aa821010000030504202000002a0144040000084028808000022a051008000041508201000008a00c4040000108028804000000001083800002100a201000000002420200001040288080000000648838000041406201000000001c202000000003041c000002c649010000052105202
  | 15 => 0x8402440e0000105038808000029262900800003140a20200000a418a40400000c9018804000018a09101000000590d202000008401c4040000084038804000020a051008000000008107000008a9084020000085038804000020a051010000000009107000006a90840200000850288040000290629008000005908202000008a90a40200001050488040000228051038000045085202000008480c4040000104028804000021282900800003500a2070000082824404000014841480400002286490100000514c9201
  | 16 => 0xa498240400000c5214804000000006883800003240a202000008690a4020000016414804000021a0310100000058c520200000a421a402000010932480400001920910100000000c4101000008a01440400000d54208080000212429008000042006202000006401c40e00000c5018804000010a841010000005905202000000011a20e000010d018804000019009103800002550420100000848144040000104048808000021286103800000590d2010000042a10402000010904880800001920310100000510c1202
  | 17 => 0x21a20400000002144080000000070810000000108101000000021220200000000284080000000420808000000109102000006481440e0000144424804000028a849008000042412207000004aa084040000000320404000029286900800005210d202000008481440e00000c941080400001aa0910380000058852020000082992402000009504881c000020a4290080000454c1202000008a908404000000040441c000029a84900800004200a202000008a99240400001080488080000192841008000032484201
  | 18 => 0x32440400000006488100000000c11020000000024204000000042040800000004208100000000c510100000002082040000000314408000000042880800000010d101000000020a20400000000184080000000820808000000105101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x30080a02c08038050340c01c0700806014040280002c0a0240801c060140400c0200400
  | 6, 0 => 0xa00709c06098250902308821024200800707c1e0181d0701b06819060170581505013048110400f
  | 6, 1 => 0xfc3e0f40e01c3c0ec3a0e4380dc360d434058330c82208c310c02f05c2e0182d0b0060242b0a829
  | 6, 2 => 0x24551505101853000521445013c4e1344c1102f12c001284901c4811c461144410c061082910440
  | 6, 3 => 0x646f1b86d1b0181ac6a040691a0671986519063188061846017c5e1745c16c5a164551600615c56
  | 6, 4 => 0x1fc7e1f4781f07b1e8061e4780d0771d8201d46d0006d1c006018221d0731187214417080711c017
  | 6, 5 => 0x2449023c8e23407130172301722c8a1e0881e87a0808922087218852108308411208290dc0620480
  | 6, 6 => 0xd0a12808f1e03a038101c09f2789d01807064622709b1c094268212649825c96038952502024c92
  | 6, 7 => 0x7826024462b8552b4802b06c2acaa0247b204702a4a81c00729c0e2983e1800b294a41589e28ca2
  | 6, 8 => 0x170b90d0072e0b72d8b5154902d0342cc0b1f0690d0b20380701c23038172c48a2c0200a4af24806
  | 6, 9 => 0x31c090dcc6314c4038b730c211400704495308c102c06300bf2f8100180601cbd01cbc044bb2e87d
  | 6, 10 => 0xa4ac01817024332e006170cd2a0061e86f3307105c0932cca3246a184a11c06701caa3203408421
  | 6, 11 => 0x35cd6090ca364102c8063601435cd62a4d5118d434c24348af0803e1a4d1098d033cc0024b4024ce
  | 6, 12 => 0x1402d05c202781f0ac2939455368e438cb13880e384e037cc730cde37461144dc1e8061249f36cda
  | 6, 13 => 0x6511cd911c410b00e3b400170063b0eb154ea0f08f0e8e9070e839cc8038340cccd0c4e633033
  | 6, 14 => 0x1147a0180701c2916c300384b068073d01609cf33c84e0384d01c7a3c4371302f3c0103bc6d3b829
  | 6, 15 => 0x38211405135424364fb3e8060880e170f91e8223943a090693e0f70dc2b108691a0293d84b0bcf5
  | 6, 16 => 0x40c403b411408830448f4041001c171f900384e0060ff3f8291883c1f8fd1e8540b8fc04c090c870
  | 6, 17 => 0x1c53258214203e3340641d064143b1703401829184760d1030384c0bc1707d04018063785721ce1
  | 6, 18 => 0x2a513448dd445100a4550382043d0e434f343061184a042d0a12c781dc550650941c9901c783b821
  | 6, 19 => 0x4749323c07018740b4004708746d1a4640e0acfb46117018700186f4591537462201141c08120017
  | 6, 20 => 0x386a498b74952419c3a48c092a8184880e48490168900a4203f42e4811f1e4701088a478b009007
  | 6, 21 => 0x244071ed0807d230806d2800604123270233e52916cbd2c52849c8601c100185418c712a0b026437
  | 6, 22 => 0x27c06018cd05d0e0010c475094b52c4283e14c003347014c0e435050d0f801806044202dc174ad2a
  | 6, 23 => 0x4c13201c07344090991c4c4554c0b44bcaa3212e038071c0b828c460184b0f8684302924ca93a809
  | 6, 24 => 0x2fc2635cb93040631c070d0b505d1d4d8de05535135340d4db3685147451018371f435259330a4a5
  | 6, 25 => 0x4fc061701c4f8241c840300700dcb201d3d1a53c3a4090706d2ed3b038704e93901c50234704e137
  | 6, 26 => 0x4314701ccb5187a320d151544018000a4ba09c11334931e14301d420dc285050d3b4cd2c4233b140
  | 6, 27 => 0xf8200e94e1a410518c0534061082f5314b2f475528a5524270b4c3118750d14802c554200e01807
  | 6, 28 => 0x61372fc991147d038511515855c0703956554de551354ed5301952544550193b0195014c4a53c49
  | 6, 29 => 0x1c8f134e54e4e55652e198370800619063
  | 7, 0 => 0x256c038cd5ad6a5a5680180759d64599650807a5903258c0e56d62185615815f5795d5704656d5a
  | 7, 1 => 0x1d7c11865590005ed7a1bd795e07a0c961355775d975194075d1735c9715c16f0c9640c96e5b561
  | 7, 2 => 0x5d9830258201c46605201e8cd0198001855480061957f040060c8cd1543e5f87d5f4650c8090017c
  | 7, 3 => 0xc84b638076340e6318b5b46f0198a62588574dd6015d61c073340e57c7d581860dd85611765846f
  | 7, 4 => 0x5a97f1843e5804b5f1960186f608cd0d0461e9951e994119936495d575911544b0018e0819063c0e
  | 7, 5 => 0xc93d60d6427190038061bc0e480096759c66c0059163668205bc7a58d990dd6166187155970f806
  | 7, 6 => 0x1547a5858069da6694320d18164c610243269032600c561da30c9a2629a1625a00197d67c00678bc
  | 7, 7 => 0xf9701e87d05d8761d5d5896f6b00e5a4dd625616ad731187a6a89c5dc0756c06605a96a18708166
  | 7, 8 => 0x1e86f595b2039936a1b1575665b1b05983769d856bda55755e6b86f6b56f1bc090c83e1e95d01c32
  | 7, 9 => 0x6f9bd631826f0555fd956ed766e9b963c0e024071e9b8155b70c9b66d5b4634071bd641bc73001b3
  | 7, 10 => 0x70dc25916411870591205c0325f0b50001702432705c05f81664d695b4066fd6601d606156a01ccd
  | 7, 11 => 0x7096401dc85917d1e16d081c35c1850246f581c75916757da6039c671568475630d0617116103809
  | 7, 12 => 0x614290dd701e00e5f17f73c091bc78599ce734401756f730005a4b572c7833409729821bda764dc9
  | 7, 13 => 0x74d945bd200180901c00748550f96d000cd69c061bda5745d01e8070c80e0380e01d93481605dc06
  | 7, 14 => 0x6597e769c5018067656f025d85995b6700603806039b66d80075db564d3d759d5750160019403982
  | 7, 15 => 0x6b16424037591de77409581781199b039a87707d651bf3352076c6f1e9200f9696356d01c3203861
  | 7, 16 => 0x6f5e8700807a35409661971e9d61c1660380e01c07781c801855001a6651df0dd5b01d7061c3e
  | 7, 17 => 0x5bc20019e74892058d2015570799e5791a6025e3059930f966769e215470571d95897d5f1947840e
  | 7, 18 => 0x1cd8a591a25a47d57c097597e5d9ec7ac0018420659687a9c5185dd7a4cd6988d69de8579922340e
  | 7, 19 => 0x1f416651f20f9960008d01d6d634102703e061f1019791e960019607c1ef7b980699ed6b9930016f
  | 7, 20 => 0x1840e018006ac00025aa0580700022038077d5830007a119d40dda87c1f457df33755b00009481a8
  | 7, 21 => 0x61c6f6d1b6001f601c321e9785b1cb599865b9f9701c976dc257dd27e006019f7599f60817c08000
  | 7, 22 => 0xddd36c15d6897f5c1b7119937696c5a80669c3e6956e5a5a7741fa1e80965437039685f56c08194
  | 7, 23 => 0x7f4467f1a7694a9641d7779ac1e9947ec615e800579e135418019835896f61c075d80e0244b5d9eb
  | 7, 24 => 0x1c00024555b1760dd6661d610d00e80037751ff025787e55b69806335937f96f334077f8651e829
  | 7, 25 => 0xf9e160da6591661f42059c0601d061e87d80c0664d617708b376026e85102406805630816d74d61
  | 7, 26 => 0x574295c020744cd5dd7c1e9a8805fc039695916959a041e9f712da760c0e6940e038186fc466f80e
  | 7, 27 => 0x4757c61c7a058090397c798348204681c6f0dc3e8191d76dc905dc277d62814377096f475b865970
  | 7, 28 => 0x73596824071556a01c6f1bcb56dc06700466a1bb71162584070d1646140e335bc1f56d0196157d66
  | 7, 29 => 0x386d155760197b5c99871a0c5e0060a46d61c5d61d6182d3d7287a5b56d828091bccd5858569d61
  | 7, 30 => 0x7b95f83d5e57d6470dc201df2581eb6980608078591b90a5838386d0a561335ce0586f6409c83429
  | 7, 31 => 0x84a115a1766da107e80e72561039c21e83264c06591b71cde7590b533434608095900076d641e87d
  | 7, 32 => 0x6f21369da5585ec0013a1cccd80615025db1e9690c806585797843222d7485032800005d00701a13
  | 7, 33 => 0x2409185b68660a01d610a4376397056d831f576861f76a4461cd6974e17585b685920619902f032
  | 7, 34 => 0x644001bda60180958c166f95c01c6f0000763520039cf0180972615709e086c00038cd868cd5ddc4
  | 7, 35 => 0x724325b1c25fdfe5915d8780e0f9641bc707380e0d0000000e71564019950de1d871d058832765f2
  | 7, 36 => 0x175625987a584465f9660c8006215f0a43267db4615645bdea04009874200c8dd70d62155a769480
  | 7, 37 => 0x80d8058834585a7038de695a201a1f1c18561c0969610039a208065585c5801a01bd7d4817861e1c
  | 7, 38 => 0x5fdf51f46f585ac5d9205b8061e95c184655cd5f01c06270001bd8201800811610a47a22c0e5887d
  | 7, 39 => 0x838076d5720c84b6c5857883e025208097e735e10d15f1196660c6f886206ac0e6a809599e100187
  | 7, 40 => 0x1b43e0c9e17b806631e86a0000ca1556ccd6e18e0018f6d56065806240066422368c098602088820
  | 7, 41 => 0x609875998361c0e5b029640460199315578614075e03208032618325a80e0ca081e9826895f58183
  | 7, 42 => 0x18594039dc89167039c85d07a1bc20599602d40e7118d660007a97c025cb5980656c0e5c5b968207
  | 7, 43 => 0x69598271e1871e1625fa025f95d8071bd8e72990019e308161721e38996001a256a0200018177568
  | 7, 44 => 0x242062db14806f5c16057d7f65a0664e131bc9c60cbc1e8378998756c3211a1f5dccd1bdf269dba
  | 7, 45 => 0x59ccd081f18887a058326f1960dc9c4f5858a1a60240689de62d47a71610598065e0064819b5f5f5
  | 7, 46 => 0x5996b01d8d1f46f7183201d820197f5f9b901d6f0258f00190018326dc0e584465b4427f16b5bdf1
  | 7, 47 => 0x738371e979568078a4341006f784320f96359df44800e59166081be6143e5bc090c80761c3460dc5
  | 7, 48 => 0x88db6708555c0540197061d663362a6095f7c9f4335695cd8087d965922400006670786146f71569
  | 7, 49 => 0x240e0803769da3575a51e05c17161025a5604076a187081a58ac7a1bd7e5c8071bc5c5e16959820
  | 7, 50 => 0x784094806d1bd707a9e71e9997dc0002434570370822c5a48d6156a5800e0f809058006500080016
  | 7, 51 => 0x58180155931c0205c8cd01809592286896605c700196d1ccbc145907541757dd656c7a05d965f98c
  | 7, 52 => 0x7740e8b4467b80e59816650000c9f30180e00029081f2155a61e9611c1871bc0064c17575750197c
  | 7, 53 => 0x1bd5d585ae024005bd6601da65f165651635d800081200f8e91c03788806598075b47a615f558d81
  | 7, 54 => 0x25b9081cf1e95c6540e6586f609cd0d06f2d43259873836195d02022c0969c07695a7625a548000
  | 7, 55 => 0x810dd0019f0183e7147a7496174d706e1d05f9dd8a00958a240dc06001e364dc56987a0199676920
  | 7, 56 => 0x5cdff019ed1bc325a46f175b673227019ec7b8cd1e95b590290256f7ea2e01981758293a46100197
  | 7, 57 => 0x759d5751865b06f60a2f7584b01dde186027ad877287d481dc5bd965c00e651c30017858581025f1
  | 7, 58 => 0x5b46f019760855b8c2220020c01c0e800091855a6e00001996039706d40e68c34895b93356402569
  | 7, 59 => 0x785fa0399f1557656e10590461f5940dc091f607334340800657ccd59806734070f9e664d93821d5
  | 7, 60 => 0x788180199057000039c3819c20f80001c07651935ea1f590d55bd615916d695718c6110807a025c1
  | 7, 61 => 0x3357680c2902587081c90a5eb7087a69837820091bd7860c7a0f96a0a42964da85e1c98c9760807a
  | 7, 62 => 0x1e9800387a5bd646986f08178119720d00e039e162cb50182082800018370396f01c6133429481e8
  | 7, 63 => 0x74d82585208a0090000e0c86f589616516261c070dc18001ef659ee719787b5878cc0664c067851d
  | 7, 64 => 0xd06f039ba7ad5c5d21a0d0295b5c378564640075a96f8d07a0a5621e03400187019a92340685c00
  | 7, 65 => 0xd185591b35903e0198a5d8065986f6d1600182184d9361df6001a65e87a6d8d55947a1856472c09
  | 7, 66 => 0x1f5ef019d3599911f420868ca6156784c201bd660396111966080348cc205f80e5b1fa6fdbd5b89c
  | 7, 67 => 0x5e834038371ea1a019a2694091e87a195b76519463ccd080555f8cd598005bdee019666757260db7
  | 7, 68 => 0x5d2030020c5862422c460d0705b5661f56c66c550a43766d6f849a6812358c1635842983a1965960
  | 7, 69 => 0x57c297d9780183e12d7c1740e698091e9a6024340600974166480066a0cd5f87d7356c6800e6215f
  | 7, 70 => 0x5986f001660817a1bcd5628320c99f01da55dc7001c1802587592328d8066140901c0661e178b007
  | 7, 71 => 0x625bb64006608551e96160dfb615876c5628c9931e832615786b1e168986640370807d0a47a03800
  | 7, 72 => 0x58590081707846f6156f0a6375da0a001fa481f8002165856161596659cd019cb69da518409654b5
  | 7, 73 => 0x1a0e1f5a781873651a501db65fd68715dc8d4325f9a81e9fe2700e6d00e7cc00599727d961039f2
  | 7, 74 => 0x1196d4822771583
  | 8, 0 => 0x90a418e23b9023f0807a6b63a1ea3e71e398fa3d1e8cd1ea3c8e63b3363a8e4201e9a88e1c7001c3
  | 8, 1 => 0x70c7a928320007a925c78fc7a71c7a6b6426b648902476a1ad8ee468e8cd9164400243574206a240
  | 8, 2 => 0x1a438e00e002489186f92c066a1c792242039ad01c000240671dc71ea4201a416b63c1ea3991a44
  | 8, 3 => 0x82457164d919c592e4d591ad71641932400382092c00909c78f1ad6a2396a00090a4c929668f649
  | 8, 4 => 0x19619023c3364291e3c8e1a8936439364392e3a916458f4001ea426b63a929c771e4201dad90566
  | 8, 5 => 0x8fa3a8e2458e00e038009300691a3a8ea4d9024b8f5c73364e8fe436b64101a4c92c7a5b24b00249
  | 8, 6 => 0x938001e8071e9a891a469063a8f9c7916478fe3f000cd914cd025c792a3a9264b909c76a00092e41
  | 8, 7 => 0x8e4001bc009386f9164402400914061ea411ea4a929ad08249336490007a91d64908009387a8fa45
  | 8, 8 => 0x6a07a8fa441e820914001e8206b643001a81ea428ee42589616b64e58a4a001a81bd629296271dc3
  | 8, 9 => 0x8ea3c59a448e56c93a4390d665b24259a409223d5b00071e3e93a481e87a91e4b8ec7a0c87a71e44
  | 8, 10 => 0x6a1c35863c024cd586390823f9307a8ee479364e92e4b1ea4b6a1c3019c36b4009207a9340e93a4c
  | 8, 11 => 0x8edad91e47911ad93a3a6a2488f5c390a4a90e388ee4e8e2448ea408eda88ea3a71dc36b5ad5847a
  | 8, 12 => 0x71e3f9107a930006a24057646921c392e42574008f23c5747a8e6481ea3f9147a9100671c7a01a38
  | 8, 13 => 0x715c592dc70ca4501a4d024329264a8fc32002498f07a91a39920200c80e0000791e3c8ee396b64d
  | 8, 14 => 0x71e3e8e07a6b5a89306f71e478ea480246f03a3d1be4592a3c9263971e44901c39064b1bdad9307a
  | 8, 15 => 0x916428fe46902426a1a870c201e9a890a3f6b63e002415923b8e07a5923c590008e4208ea428f5ad
  | 8, 16 => 0x92c0e92dc76a2436b64071e4a0824990a4e910090023a90c009024a71e4900246905ad9324090e3e
  | 8, 17 => 0x9056491a3e5864e0023b90a4290a3a6a1a89047a9007a9324e70e4b71e3a0024571da892e423363e
  | 8, 18 => 0x6a1623363b91e48905a890c209324c0006f6a24803a4b92dc357644002479063f8e1c7914008e9a8
  | 8, 19 => 0x1e9618e9c78e8008f64b9107a9223b1be411ea4e9124b8f23990e3b1e800000cd6a0099340070e4b
  | 8, 20 => 0xc8000ca4e6a0000ca3f8ee479363c8e4076a23a70dad6b5661ea498f16c6b5618e64d1ea3858648
  | 8, 21 => 0x79023a6b64e0824892a3d924079347a586446b6498f87a8ee476b6460807a71c7a0c87a
  | 9, 0 => 0x334cd334203342033420334201e82008020334cd080cd080cd08020080200807a1e87a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 6 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 7 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 8 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 9 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 10 => checkCutEntry dom_57 roots_57 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 409 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 409 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 604 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 604 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_176 : ∀ i, 176 ≤ i → i < 187 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 176 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 187 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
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

def target (x : Fin 6 → Bool) : Bool := (71905848296535548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128722__k11_aux

theorem PEqualNP.Outside.V_meta_128722__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71905848296535548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71905848296535548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128722__k11_aux.upper, PEqualNP.Outside.V_meta_128722__k11_aux.lower⟩
