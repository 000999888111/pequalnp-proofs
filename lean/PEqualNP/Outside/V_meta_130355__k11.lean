import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130355__k11_aux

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

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcf03cf03ffffffffcf03cf03ffffffffcf03cf03ffffffffcf03cf03ffffffff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffff3300ffffff00ffff3300ffffff00ffff3300ffffff00ffff3300ffffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xcfcf0303ffffffffcfcf0303ffffffffcfcf0303ffffffffcfcf0303ffffffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xefabefabffffffffefabefabffffffffefabefabffffffffefabefabffffffff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x88ffffbb00ffffff88ffffbb00ffffff88ffffbb00ffffff88ffffbb00ffffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0afafaf00ffffffa0afafaf00ffffffa0afafaf00ffffffa0afafaf00ffffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcfcf0300ffffff00cfcf0300ffffff00cfcf0300ffffff00cfcf0300ffffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xefefababffffffffefefababffffffffefefababffffffffefefababffffffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa8efefab00ffffffa8efefab00ffffffa8efefab00ffffffa8efefab00ffffff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_46
def pairsG : List (Nat × Nat) := [(34, 2), (36, 4), (38, 6), (44, 12), (34, 32), (36, 32), (34, 42), (38, 46), (44, 40), (44, 46)]
def r1sG : List Nat := [34, 36, 38, 44, 34, 36, 34, 38, 44, 44]
def r2sG : List Nat := [2, 4, 6, 12, 32, 32, 42, 46, 40, 46]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [41945288278530]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff08eb8d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3c8a3ac5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(34, 2), (24, 8), (26, 10), (24, 16), (26, 18), (34, 32), (34, 42), (34, 50), (56, 40), (58, 42), (56, 48), (58, 50)]
def r1sG : List Nat := [34, 24, 26, 24, 26, 34, 34, 34, 56, 58, 56, 58]
def r2sG : List Nat := [2, 8, 10, 16, 18, 32, 42, 50, 40, 42, 48, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [64021755724290]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 2 => 2
  | 3 => 31
  | 4 => 48
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x10de40a8034b2b07
  | 3, 0 => 0xe3eb9286d88c0efbb8797c6cb5ff30e9a962a88ba2eaabea9b3fc2228e2a2bad7742efac719373536e6eec3964d7dc8e57b6005e53c6aa5c53a141b250a21c824a86ff2d47f330aa44e561173fb9f4753a802f5339c16ddc3432d1772fe0fb222d27c0b51fe47a611ae10bfc18704f8f140729fe07e9efff003b50d6
  | 4, 0 => 0xdf7d013dd2fd553fd0d856a9cbe6ca79a962a88ba7da44af906d7da78e669c338e2a2bad7bfa6f2d7441a0d75cec215f59d2fe4f57e82288565f419e53a141b24c56e1c64b2a0fba41e7ca3439c16ddc39a8a7db394087e13796580a35a86cd8352a416c31a7a4d33129feb8301ec3e92ed1435e2dc2660e2d27c0b520da01991eab79111e671e7b1bd657a31bc899021a9bd5af19f5218014da88fb143295d1138fb9fe1289e9300fe12db10f2eebdb0d863f3a048e20570288fc8c021daf2d
  | 5, 0 => 0xfb5682bad2fd553fba082a5b6a067f6b5ed914ca53a141b24b42de0635a86cd82ed1435e2736583c1bd657a31bac6aad10d86e840d863f3a
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x800080000000141410100000000002800280028002d000500050005000020002000a000a01400100014000282800002828000500050105000505
  | 0, 1 => 0xa080a08000000010101010101010028282020282800050405040500050080008000000000000014140000141400020200000000504050405040000
  | 0, 2 => 0xa0008000a00080101010100000000080808080828082d04040400000000a000a000000000101010101000100280028002800282c04040404040404
  | 0, 3 => 0xa000a000a000141414001414140280000002800000505050405050000a000a000a00000141404041414141682020202800000500040005000000
  | 0, 4 => 0xa0a0808080808094141414000000028282828282800050500000000000080800000808000141414141400140282828202828280101010105050505
  | 0, 5 => 0x800080008000941410101414101280028002828282d0500000500000000000000a0a0a0a40404040000000000008080000080d04050405040504
  | 0, 6 => 0xa0a0a0a0808080800010100000101282020202820202404040404040000a0a0a0a0202020240404040404040682828202828282404040405050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x4220402
  | 3, 0, 0 => 0x4454c1504304c4cc1485334114c1450304f10c110e334428c1304304c2cc4289304810c1107318114c11033
  | 3, 0, 1 => 0x480a358528e1044305858c112030507cde756311628dc044305b58da044305910cd05831815cc11163
  | 4, 0, 0 => 0x6d11048ac110404442b404f110499e750498112a4981129404c1164881a04498458a49a7044404c110498440a496411040445a348814054
  | 4, 0, 1 => 0x9411344cc1132498604440013c439ac11049b104449411164044416498113049ae045498116f4b8112b4981a044981120400130430445ab4
  | 4, 0, 2 => 0x4475649811104044cab404458540011203dc111640445a04941a04400458a3781116404458b49811364981d44499014a41102ab40011163
  | 5, 0, 0 => 0x99e044414098111049811105966044432598111d414000111639811101540044416402606811379811105001110ad260444d05981a04414098440a4
  | 6, 0, 0 => 0x9811104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe1fe10e1f1e0000e1f1ef1e
  | 0, 1 => 0xfe1af5ffffffa000e10e1fff
  | 0, 2 => 0xf1eae150afe1f00af5f1eaf5
  | 0, 3 => 0xe1f1ef1effff1ef1effff1e
  | 0, 4 => 0xff5fe1ffff00a14ffffff51e
  | 0, 5 => 0xe1ffff1ef1e01e500000fff
  | 0, 6 => 0xff50e1fffaf5feb50afffaff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x880ec0cb9346439c98c98367
  | 0, 1 => 0xbc0ad4ed8bc6240367240bd0
  | 0, 2 => 0x244ac053bac0340ac4347ad5
  | 0, 3 => 0xcb8fde000fd8340dbfac0240
  | 0, 4 => 0xed5fe0ff8c80890fe6fde53f
  | 0, 5 => 0x891edd35fc8001f520122bd7
  | 0, 6 => 0xff5245ad5ad0fea52afdfadf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 56 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 56 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 56 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 31 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 31 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 34, 35)] (by decide +kernel) (by decide +kernel) low_46

namespace S_59
def pairsG : List (Nat × Nat) := [(34, 2), (24, 8), (25, 9), (26, 10), (27, 11), (24, 16), (25, 17), (26, 18), (27, 19), (27, 59), (34, 32), (34, 35), (34, 42), (34, 50), (56, 40), (57, 41), (58, 42), (56, 48), (57, 49), (58, 50), (57, 59), (58, 59)]
def r1sG : List Nat := [34, 24, 25, 26, 27, 24, 25, 26, 27, 27, 34, 34, 34, 34, 56, 57, 58, 56, 57, 58, 57, 58]
def r2sG : List Nat := [2, 8, 9, 10, 11, 16, 17, 18, 19, 59, 32, 35, 42, 50, 40, 41, 42, 48, 49, 50, 59, 59]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 4
  | 4 => 69
  | 5 => 180
  | 6 => 101
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc39af079807a51a973659b4b4878c442
  | 4, 0 => 0xb0505f5caa77fe479f7588209c0a5bf49a16d99e95a4e73a8bc80d6887d09e4587647fc083a1476f814817777f222cca7c5501bf7b09023874cfa7c07146b6756ce8f0526c730c265d993bbd56ab7dde5619045254ecb1ef54076dfc53531161527f9d825263f5ed5165251f4a3c30d045559cfc4036fd883f50ace73ed222ca3820b4df35c9ef1933bb6f473304774b31a82244313d80922f3474572edf26e22ea289152c0c789029ffcf5d282552ec24ac39f3222d9ad7221c74611cecab721c1878df1b86f99f19336aac16323d16162f5ee914ca842b0cd302550ac9f1ce07360a3704d7884304987d8d03fd0a390284c25e0276c347018fc2e6002cbb38
  | 4, 1 => 0xe504b41ce336cc89c553c02fc3441873be2578ff
  | 5, 0 => 0x26361e6a26149941256e09c624d47ead24ac39f323e42266232ae25f232a04a72216872f21ecebb921c98ad1207898a11f4ca3871f3f20551f01caf31e54f8df1bfb56be1bd5f48d1b86f99f1b6eaea81b0b83d91a30b23417d3ebfa17cd399717a40b481717e8fc16629f57163f308a1627633315c7fb38150623ac14dac1cf1429459f1421002e1222b453119613e8110c83001020bbcf0ec24c770e8c41b80e80201f0dba9dd00c9025680ba9eb110a194c23099b034a09389f29092089b306d162c9069a5dd40658de2f0652afca04ac3d3b042c526103b7a1200325d2c60284c25e0281e431020147a001cb9be10190d498015941370050006a004ba747
  | 5, 1 => 0x6317cc6f623b42e8610fc96b5e435fba5bb322175add4479599dcdbd58f452d0588acd4e575b94f455a5bc8755141d0753421c5051bef8ad50de62f35043adf34fd31e984c7765ce4bfef7de4bfabfc04af7c9794acf28f34aaf9d8a4a8c4f984a4c19124a1981e14681cc06462b7d4e45b1d5aa44dd529643a7a7e94281d5cb4036fd88401b80c43f94a1983f65eb2c3f4a600f3f0e5a8e3ed222ca3e10334d3d8a7e9e3d721ea33d0786323b43a99a37f0234337917ad336ba2bea3216166830d817cc30c6c19f301489113002d4d02f9fd09d2eb3dbda2cd6be502cafcf8f2ca21d002c98ed482b0d63ab2a579f092a3a5d1529de22a2275ebd5027040e9d
  | 5, 2 => 0xf4676d90f0526fdbec793aa8e5ed2ddfdfbbd3ced9eef1f1d8cbbff0cc46632bc65107b7c3441873bfb7ce64be2578ffbadcc2e9b7dd73d4b3b99276af969dbbae030488ab4b065ba21cc9eca1968727a07b4c549ab1263396a22ec296784c30959286bf94c01eac949a283b93eb71d7918eec308ebe43f489454aa48703ab7b826a2f79803df71f7f1d18e57dbdcd1f7d3bef657bc6974c7b6127ac79355b1776f093987625c6217205fe9570ef67906d25e4736cb72b816bbac8d268333c02670125ba64b71dab63be92a9635f846d
  | 6, 0 => 0x527dd6fc519c681a4ee98b7b4d0b67864a002b7b44dd5296444636413f6af7753ea163cb3e30e43e3d45a29b3983e33f38c9eb1638503176380242eb34996d1432e1ee1c31a80ded2eb3dbda2e16c95f2c8982d02c4877812b7939922b60dfd62adb6a2a2ab47629293946c128a459e92683c86d2313ceb722e0944b21c98ad1214ab4031f67255c1f65d2121c69f4651c4a60561bad76361afd6b9b170178b3159df1fe14ecd21f134e83c412ae9a23128d66fb1288a3b21036f8d60fd568ce0f7d67a70e6d31dd0dba9dd00a625f7c09310292082879d507e169e406a72c5f0657c9850620e99a03f690900387678202cded9602ba013b029e0a3401747920
  | 6, 1 => 0xea1ba7e3ea01995be9f5b172e6ea7567d8cbbff0c3c051f7c0b515ecbe2578ffbbe5f767bb78fa15b91b6750b038cdb0ab8fb10ea3f04d9fa35c853da15648f795c26771959286bf92e607d58feb4249895ee1207ebb14a77d3bef657bc6974c7b10c93c7738fc96730a82926daaec266d2f753168b6b4d4670c46a461acb0385d6d0d235af908cd58f1d0035777458f54a8fd25
  | 7, 0 => 0xdf9b2bafaa77fe479d544d899113e54381e50c07771306257407ca1a6cb2dc48638b81de5bafac8c3d56226310478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0000f0f00000f0f00f00000f0f00000fc0c0c0c0000000030c030c0f000f00f0f00000f0f0000c030c03000f000fa0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f00000f0ff0f000000000000f000f000f000000a0a0a0a0a0f0a0ff000c000f000c00f0f00000f0c0000c0c0c0c000c0000f000f000f000f00
  | 0, 2 => 0xb0b0b0b0b0b0b0bf0f000f0f0f000f00f0000000f0000f0c00000f000000f000f0000000000c000c0000000000b0b0b0b0f0f0f0fc000c0c00000000
  | 0, 3 => 0xf0f0f000f0f0f00b0a0b0a0f0a0f0aa0a0a0a0f0f0a0a0030003000f000ff0000000f000000c0c0c000c0c0c0030303030f0f0f0f00f000f000f000f
  | 0, 4 => 0x3030c0c03030c0cf0f0f000f0f0000f000c000f000000c0c0f0c00000f00f0f0f0f00000000c0c0c0c0c0c0c0cf0f0c0c0f0f0000c0c000000000000
  | 0, 5 => 0xf0f0f000f0f0ff030f030f0f0f0f30003000f000f00f0c0c0c0f000000a0f0a0a0a0f0a0af0f00000f000000f0f000000000f0ff0f00030f0f000f
  | 0, 6 => 0xc0c0000000000f000c000f00000030f0f00030f0f80808080c0c0c0cf0f0c0c00000000c0c00000c0c000000f030f000f0f0ff0c0f0c0f000f00
  | 0, 7 => 0xc0c0c0000000000a0a0a0a0e0e0e0e30303030c0c0c0c30f030f0f0f0f0ff000f000f000f0f30300000f0f0000a0a0f0a0a0a0f0ac0c0f0f00000f0f
  | 0, 8 => 0xc0c0c0c0c0f0c0fc000c0c0c000c0cf0c0f000f000f00c0c0c0c03030303000000f0000000fa0a0a0a0b0b0b0bf0f0c000f0f0000a0b0a0b0a0f0a0f
  | 0, 9 => 0xb0b0b0b00000000f0f0f0f0f000f000000000000f000fc0f0c0f0c0f0c0f00000000f0f0f0ff0c0f0c0f0c0f0cf0c00000f0c0000c000c000c000c00
  | 0, 10 => 0xc000c000c000ca0a0a0a0f0f0f0ff0f0f0f03030303f0f0f0f0c0c0c0cf0c0c0c0f0c0c0cc0c0c0c0f0f0f0f303030300000000300030003000300
  | 0, 11 => 0x3030f0f0f0f00c000c00000000c0c0c0c0c000c00a0a0a0a0f0a0f0af0f0f0f0f0f000030f030f030f030fc0c0f0f0c0c0f0f0000c0c00000c0c
  | 0, 12 => 0xf0f0f0c0f0f0f00f0f0f0f03000300000030300000303f000f0f0f000f0f30303030303030300000000c0c0c0c000030300000f0ff0f0c000f0f0c00
  | 0, 13 => 0xc0000000c0000000000f0f000000000000f0000000f00c0c0f0c0c0c0f0cc0c0c0c00000c0c00000000f0f0c0c303000003030000f0c0f0c00000000
  | 0, 14 => 0xc0c0c0c0c0c0000f0f0c0c0c0c0c0cb0a0b0a0b0a0b0aa0a0a0a0a0a0f0fc0f0c0f000f000ff0f0c0c0f0f0c0cb0b0b0b0a0a0a0af0f00030f0f0003
  | 0, 15 => 0xf000f000f0f0fc0f0c0f00000000f0f0f0f000f0000c0c0c0c0c0c0c00f0f0f0f0f000000c0c0c0c0c000000f0f0f0f00000f0fc0c0c0c0f0c0f0c
  | 1, 0 => 0xf0f0f0f000f000ff0f00000c0c0000f0f0f0f0f0f0c0c000000003030303f0f0f0c0f0f0f0cf0f03030f0f0303f000f000f0f0f0fc00000000000000
  | 1, 1 => 0xf0ff030f030f030f03f0f0f0f0c000c00f0f00000f0f0f0f3030f0f03030f0f00000000f000f00f0000000000000000000000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x400063050400302000330201003
  | 4, 0, 0 => 0x212001c41408040041b041a004020b001940019180f40804170f41604001541413040040208121140810000f40e0d040040208040c4020b040040a0804004020809004080400074
  | 4, 0, 1 => 0x25042000402081e194290822004280804004020411184230800274140800194020810004261b040042125200040824000f42322000642108200041f1b001940208041e40208041d4
  | 4, 0, 2 => 0x20400364080400354020804344330b320040204003143012000f40208240041f04002f4020817194022e002d4022c120040208042b40211191840200191842a0400184020804174
  | 4, 0, 3 => 0x2080442402080400402083e194411b040040208044041b043f0040208043e42504000f40208003d40209001840230003c4023b040040208113a40804390f4083800374020834194
  | 4, 0, 4 => 0x2305220040208440041b0400434020811194020800194
  | 5, 0, 0 => 0x3014080400521020800195021322004d521082220005330822000f502084c0400502080d04005020822174b500020b04004000400180f4234a494800502131b0400523020847005080420000f5230846000f502450804005
  | 5, 0, 1 => 0x822560f4b5230208221150230132200555020822175232a132200523020817515540804000f523530832005001f1b04004020852004b50208001951523020817505230208224f5230208223954e0204001851f021b04005
  | 5, 0, 2 => 0x23085d000f50208130019500140804004230208225c55b0e08040050208041a00502300400185020804111952302001918523024a005a5230225220052302080417502140804005230859005850208040057523020822425
  | 5, 0, 3 => 0x2081b001950804000f375230222171850264080400500210820004020800636251f0208001950208040061523601b22005020822344b5232a08220050208220417521020820005020822005f5020804005e502083804005
  | 5, 0, 4 => 0x2302222b185024a48004b5020400181552302520018526020804005330208220052302084817566020800635080432000f5080412000f502085204005230208460055b0e2200185231b22004354a0804000f502080400655
  | 5, 0, 5 => 0x200191840208046f005020804002d50804000f6e5026808320050208200019500020804174236422006d5020063184b523086c000f5230b22000f523086b000f5020822006a502080400695024a684800567020804005
  | 5, 0, 6 => 0x20817634b554020800195790804000f5550200631852302087800523020d770057602080400521020812005230208756350208040062523020d006352302082274502730400185720208040052302087163523700822005
  | 5, 0, 7 => 0x2087e22005210e08040057d02082200555020817635020804005a502040063185020d22004b5020804003c572020800195020804002f52302087c0057b020804005020800192d5230800510f52302087a005021b0412005
  | 5, 0, 8 => 0x55020822005230208005153302080063521080420005020d22040050208520062502080480005080400180f50208041763523020d04005300804000f5022c0804005230a08220052308220007523020871515230222007f5
  | 5, 0, 9 => 0x23820800695230208111950208043f005020e04001852302080019502040019185021b0400185022e08001951f020400185020800190f523022504005230208041154a490804005022e080400502810804005231b221a005
  | 5, 0, 10 => 0x2860804005230400180f5020804006350208135d0050208040043500020811194231f1b006350002080019485020804005231f22002f5230063180f50002080411402080400155020804008458302080400533020804005
  | 5, 0, 11 => 0x16020400185230208223e502080019635231f1b04005
  | 6, 0, 0 => 0x1f020804005020822004b62600020852004b5872302220018672020822004b6000208130400523020832006362383020822006230208220058623330208220060023020400185004e0213220052302080420006230822000f6d623024a08006362372020b22006
  | 6, 0, 1 => 0x23020822008a68523020822006542302220018623022a08220062372020804006024a68082200602082232004b6230208892200623020822564b6020822004b88623082200630f6000208040019523020822001560002081b0400554230208040062302082200846
  | 6, 0, 2 => 0x237202084800600230800630f500330208220052302080432006000002040018423020800630f62372022200186000208042000523020822004368d23020822006238c02082200623081b22320067202082204006236002082200623020822008b600232a0822005
  | 6, 0, 3 => 0x23020804000f623020822008f6230e0822000f623081b22000f6231f0822000f60072020804005230286082200623024a0848006230253082200600020822564b5230222320018623082204000f60054020804005020822043200623024a220018623028e0800636
  | 6, 0, 4 => 0x230208221a0060055020822005002302080051500020804000f5230208220019600231f1b22005231f021b2200623023008040062302084c2200600232200180f523022200180f623020822005162372082232006231602220018623210208220065523020822006
  | 6, 0, 5 => 0x2302081b00636231f020800636000002080019423020822002f600020800634b523020804004b623020804006365502082200636230822000f6e6002302082217555230208006360002300804005002302080019523020800634b623020822200062302640822006
  | 6, 0, 6 => 0x230208040019654230208006362302081b04006231f0208040060002080400635
  | 7, 0, 0 => 0x23020822000f600000208040045423020822006002302220018500230208040052302081b22006231f02082200623020813220062302082204006002302080063523020822006365b23020822006
  | 8, 0, 0 => 0x23020822005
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
  | 0, 0 => 0xf00400000fffffe93c015bfffffc3fea4000148354
  | 0, 1 => 0xf007fc000ff0ff948354ff0ffbfc3fea4f007fc3fe
  | 0, 2 => 0x5b0ddbfffff000003fc3feff0002900005b0ffa93c01
  | 0, 3 => 0xff0ff96c3fe520ff800000ff0ffa903985b0ff803c01
  | 0, 4 => 0x5bf19ffc3feff0ffa93c01fff00693f99fffffe90000
  | 0, 5 => 0xf007fc3fe5b0ffbfffff520d53fc3feff0003fc3fe
  | 0, 6 => 0xf00403c0100f00400398fff0069039800f007fffff
  | 0, 7 => 0xa40001483dc5b0e616ffffff0ff96c3fe520d5293c01
  | 0, 8 => 0xa4fe6693f99ff0ffa93c6700f00548376ff0ff948354
  | 0, 9 => 0x5b0003fffff00000293f99000ffbfffffff0ffa90398
  | 0, 10 => 0xf005483fefff19ffff99fffffe93fff5b00016c066
  | 0, 11 => 0xff803c01a4fe65483fefffffd6fc67a4fe6403c01
  | 0, 12 => 0xffffffffc67000003fffff5b019800398000003fc3fe
  | 0, 13 => 0xa40e6003c0100000293f99a4f004003fe5b019bffc01
  | 0, 14 => 0xa4fe67fff995b0dd948354a4f007fffff5b0d53fc3fe
  | 0, 15 => 0xf00693c01fff00693f99fffffe93f99fff00693fff
  | 1, 0 => 0xfff007fc398fffffc00066fffffffc3feff0ffa90000
  | 1, 1 => 0x3fc3fefffe67fc3fe5bf19c003feff0000003fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x77078ff1fec0380793a0023a07be23e0dc5f8748b54
  | 0, 1 => 0x7707fe2200c7480348bf5c44863e2380e4ee031d21e
  | 0, 2 => 0xdb3ddbe2fe138878382200c7480311200db3fff11a00
  | 0, 3 => 0xffcffb4cb5ed22fd0605e1c00803933981b17fce2de1
  | 0, 4 => 0x1c61e7ff3e0c448039fa1efff80393b99fcef8382200
  | 0, 5 => 0x3ff7ff7d7ff03007b93a00faafd3e2200f8887fe27e1
  | 0, 6 => 0x46000e29e01f71ff00b99fce803823803bb7ff9fa1e
  | 0, 7 => 0xe4c80348bdd1b1664eedffc7487c601e0d76d7b9fe1f
  | 0, 8 => 0xe4efe711a19e7c87b93a6600300748b76fccf8368ff5
  | 0, 9 => 0xdb3803ffe1e000787f3ff90007ff9fb9fe08e0311218
  | 0, 10 => 0x20a60748bfffff99bfff99e4ee6793bff1b10000c006
  | 0, 11 => 0x317fc82800e4e86348b5effff80eede7e7fe7c11819
  | 0, 12 => 0xffeffbffe0603101b1de1f1b11980019903107ff33f8
  | 0, 13 => 0xc008001dc0007407b9fb9fe4e864001f91801839fa00
  | 0, 14 => 0xe4ee03f3b99d32d5b48b5ffcff87f3bf9db3d53e27e0
  | 0, 15 => 0x38b7fff3e00ffff8393b98fff80393a00fff87f93b9f
  | 1, 0 => 0xffff87e2380ffffe400066ffefffee7e6c74fff00200
  | 1, 1 => 0x7f7d67efff863e23ff1f71fc0001ec00800001e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 144 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 144 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 144 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 144 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 79
  | 5 => 190
  | 6 => 94
  | 7 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9b3670cb1c62c9b1
  | 4, 0 => 0x9680bc7b9156c1bc9088c36190486f07855885ce7ea15e537e6df6fc725422386f35a50b65a738f063a8170e606396e15faf5c9356f9d88f55cad9a455c60315554392ee546219ba5225d008517785204f32d2e24db6c3c84d4f4b6c4bec03d548e17ffc48b81e3946216c7341f6cb9a40fc1a9c3f9ec7ba3f7035e2383e891d34e90df934aede812d4e9fe42cf0336c2ceac8a62c8982d02991bffb289bd1de289aa232288c595a25a314ae2310a897215c1bd71eb07f9a1b109ac11a9fbee018ee41c31820bf5e16f47bfd12d8f58f0f0c1ae50d8e21e60cbadb640bff399d0b9b52f70b669d560b16b57f0737e00901caf22b0128a60900b7b96b00b2e2dc
  | 4, 1 => 0xf733f4a2e6df891dcefc0573cbb2fcaecac50e64c2fdc985b84f5debaf969dbbae8b7798aaaaa8a5aa90075fa4a1e333a1ccac339c46aaf59a08494b
  | 5, 0 => 0x213a63951dcda7cc1d7ba9d71c9b14801c30686f1a9b3e061899090e1869285c185e294b185952bc179bac55176675c2172a77821725a0f3172147ca171c713b16e7a7f516dc88f713ea86e0134e4f6812c9993c12b8520112ae9a23112f08e01009626d0f350b180f0260ba0ed760770e91b0060e36ea7e0e1c83710e1b53c50dd0c2a50db4d2390d8e21e60b9b52f70b027a3b0a537f9e09fdbc3d098d22220932601808d7541207f5e53007191dcc069c7a9b067edab1064a7b96055e0e79055937ea0544cb87053ff4f804e2a7a004289bb003cba63e03470145033776bf02fcea3502e2091802e0d96c0285a36402654cc600d10d680086f02700821998
  | 5, 1 => 0x7081f1586f74e4666f17bb796b824e836718b20066924ac66484daab623e14e26183fb345e59535b5bafac8c5bac680f5ba2618d5a49cab557afc60d563e4cc5560e6c134ea09c1f4c61705c4bec03d54a97e0cf493f84eb47a7d6834297c0f742228c3940fc1a9c40ec44fc40677a1a3f74e8293e7cd04d3e30e43e3db7d4b93c47532f3c427ca03bb7db1d3b8cae9039ce784a38ccf40535ef6362353fd471343a6dd0338667e6334d83b931ebfe9b2f4314522ddd0acc2dd20bbb2dcd352c2d9279ac2d6585362c90ba5d2bb312fa2b60dfd62b066c5a2a0105b929722d922838f37a278d028727882bf82388f2472359119522979162228b7e27213b9341
  | 5, 2 => 0xf945d06af27324c9e4c3e8c2e2cc5e3dde864e29d9758b01d3320e65d32a7f77d3048906d03aee04cff94cfbca319b63c69075ecc012fe95bba08cb3ba553c17b539fbe1b1732310b02508a3ae378173aba36134ab2c945eaa9f1c25aa77fe47a35f3807a35c853da07524f9a04f2e889d43f27d9cc8eb909c778deb9c41149d9a00f86e9947a54495c2677195853bc0955f454f92540944917a95df9113e5438e1446098d16bbcd8c55b5768aff1b728a69f71a8a65208b88ff47d786cd322d86537b7c85c5f5b4858e1bfe8469bcaa81e50c077ea3bda27ea15e537d78a4367bf4df697b10c93c7763580275205e6473967d5871e0a146
  | 6, 0 => 0x5dd032dd5a1c091957d4d3cb56fd873c53660379518fca975015487e4bc13e3c494e4b3548d48d6a4260f15b3e70bac73dffed743d56226339802031383e891d37bc70d8378eeb79372e3fdf34c550773483af6e305ed37a2f4c6a262f41e18b2eea463f2d4e9fe42d2ec19c2b1ad85f2b11d46e29dfe903251f794d249d6108240c3dc1240767321eda70191c30686f1c2d5a561c2b91e01a2f901419e4fef419c45e5419b8168018e33fa515862d3b1090bc160fb6f6d10fab96dd0f63a6900f0260ba0e5af45c0bbb60490a8b09b90911589f090c821007e99a7a06edc34e06c5ef2406b977e606b7b4f006b4a157065753ff04d990fb04bbada401ce54f0
  | 6, 1 => 0xf19c9dd4eaddddefe662237bdf9b2bafde5ad10ed50c53cbd3ff46d9c60e5da7b32afe92a30732c0a017110391d90257903d756d8841fb158715e09a81729c497eb9f28778a83abe7522eb457493c4e07361c2ea71f69db76dbcc28b6d61b6856d380ad06b7825c16af3e39b69e870ec69e39a5d5e119dbf
  | 7, 0 => 0xcf7e460ebc5f363e9cc8eb9089a9dbc07d6da21843cbfcf30f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x91804000015091030c0000000180710000091048c0300000006000440000544c0008c00000298003180000c002806300001a820814600003140c028c00002a122601800009504841300002a260014600005404d028c0000a8988061800001130006300002886481860000058c0028c0000489800318000085210c03000022a460186000014450030c00000a21a4298000015244c0300002a2041806000032412030c00000a21a4218000051140c0300000208211a60000058c0018c03204a9800320016416244c0400
  | 1 => 0x48980400000010c10480000001a0031000000021484200000008408240000254c0028c0000608246018000051100c0300000aa091806000035481300c0000429080618000151210c03000012264018600000300a018c00008a81c0118000014134063000028a6481860000144c0028c0000a20126018000095144c03000002a42180600003440c028c0000a211a06180000c130006300002a060014600000590c104c00000b12260180000553000a300002a06000c6000054402038c00006a880601800005530006300
  | 2 => 0x4200000001203080000000a26010000000140c0200000002681c4000000041018800000018003100000003240220000000640184000000008300800000010a6010000000240c0200000004881840000000c10288000000218409000000034402200000004080c40000000c503080000001a00110000000210c0200000000911a4000000009200800000020026900000000000e1000000004980400000000e0288000000018051000000000000000000006280440000000c0028800000020046900000000440e200
  | 3 => 0x11820000000002104000000000060800000000085100000008690a4000000051028800000020846900000003144c20000000068184000000040300800000010806100000002140c200000002881c4000000101230800000009a05100000003100c200000002418040000000c10088000000018031000000003806200000000700440000000d0028800000010260100000000080e200000006098040000000c9230800000009a06100000002340a200000006880c400000000a01880000000a2061000000040484200
  | 4 => 0x12040000000004008000000000c1100000000001a20000000000284000000000260800000000041100000000000c200000000020440000000002008000000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x100
  | 4, 0 => 0x1c151b1a191817151516150f14131211100f0e0d0c0b0a090807060504030202
  | 4, 1 => 0x340c3332183130152f2e2d2c2b2a290f28272625240423222113201d1f1e041d
  | 4, 2 => 0x3a390c381f181f1f3736341f2c3524
  | 5, 0 => 0x53525147504f4e4d4c454b4a474948474746464544434241403f3f3e3d3c3b3b
  | 5, 1 => 0x3f5960595f1f5d5e4245415d56565c5c5b5a595857441f565544444254453f3f
  | 5, 2 => 0x4d4d40424a5e663e653c54644e1f42425e411f1b543e4e63446262615e42423f
  | 5, 3 => 0x421d5f1f541b5d4467446b3f1b6a505d5e42505e6968655e401f423b4e674850
  | 5, 4 => 0x1f59731b5d1f4c55446272711f705050596d6f441f6e6d6c1f446b42443e3c1f
  | 5, 5 => 0x67594c7b1b55671f4c1b557a7767677942791f5478597759765f5e757444
  | 6, 0 => 0x8080835f485f807d868580837d837d44448483825f5f81807d487f487d7e7d7c
  | 6, 1 => 0x885f808386837d5f44447d83445f807d447e82447c44487d7d808587485f7d44
  | 6, 2 => 0x7d8a80867d864888868886445f82865f4480827c447d7e86488080828289
  | 7, 0 => 0x4444444444444444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 69 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 69 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 180 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 180 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 101 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 101 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(36, 4), (24, 8), (25, 9), (28, 12), (44, 12), (29, 13), (24, 16), (25, 17), (28, 20), (52, 20), (29, 21), (29, 61), (36, 32), (36, 37), (44, 40), (56, 40), (57, 41), (44, 45), (52, 48), (56, 48), (57, 49), (52, 53), (57, 61), (60, 61)]
def r1sG : List Nat := [36, 24, 25, 28, 44, 29, 24, 25, 28, 52, 29, 29, 36, 36, 44, 56, 57, 44, 52, 56, 57, 52, 57, 60]
def r2sG : List Nat := [4, 8, 9, 12, 12, 13, 16, 17, 20, 20, 21, 61, 32, 37, 40, 40, 41, 45, 48, 48, 49, 53, 61, 61]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9cc0a7c5
  | 4, 0 => 0xe4cf753b1d279a62
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000c0c0c0c0c0c0c0c3333000033330000cc00cc00cc00cc03300000033000000c0c0c0c000000002222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xca848c84
  | 5, 0, 0 => 0x68e85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff211a67f39fd8feedbcdfed98deea67211510ca4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff800e22f39fc0fc0c3c83ec00800e22800f32ca4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(34, 2), (36, 4), (38, 6), (24, 8), (26, 10), (28, 12), (44, 12), (30, 14), (24, 16), (26, 18), (28, 20), (52, 20), (30, 22), (34, 32), (36, 32), (34, 42), (34, 50), (38, 46), (38, 54), (44, 40), (56, 40), (58, 42), (44, 46), (62, 46), (52, 48), (56, 48), (58, 50), (52, 54), (62, 54)]
def r1sG : List Nat := [34, 36, 38, 24, 26, 28, 44, 30, 24, 26, 28, 52, 30, 34, 36, 34, 34, 38, 38, 44, 56, 58, 44, 62, 52, 56, 58, 52, 62]
def r2sG : List Nat := [2, 4, 6, 8, 10, 12, 12, 14, 16, 18, 20, 20, 22, 32, 32, 42, 50, 46, 54, 40, 40, 42, 46, 46, 48, 48, 50, 54, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 33
  | 5 => 194
  | 6 => 144
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x421a012400a77722
  | 4, 0 => 0xfbc7d744d75d2708d3a52139d0425e6fbe25c24ba9906e158b6f01178ac4a4db730c9754726855b7693f892961e2da9a5e8ab6d55da61f285c68162558b7d066509803cb4ccbb19a4a2d040d41f5939b3c1162b93b0afa3f3ad5ec4731a6b74e30c5a8bb2369dd5b204adee71a340f8a131d329a1064c25b0fc43a420c401e770b5143ed
  | 5, 0 => 0x35312ffe34d732b333bd75e83393a43d3204634e31cca9f43043b96c2e6cdc322e345f442e2480bb2c8ff2f92bf9fc472ba9bf092b3f0d572b178ed22a685aec2a1beedf28442205282f5d6b27cbf7972755477b26f81098255adc7524d84d8124cd970724573027233f3a982229de0f212ffa8e1fdcef291cf0ddb31ac42e3f19672b1d1935679418086c4c15fd85d815c556d415a3d981130d38c8117fa3d5114b183010fb392810766f6a0f066df00ef75dc40e311d910d4243070d397a5d0d3254bb0d146ac60ce714fe0c12a68f0a97b53a09a4218e0651ea1404d4737d04834add03f375cc037d894602e40694021ca8e101eddcd001cbdcec00037caf
  | 5, 1 => 0x8ad5003e8ab338328a791d118a42ac8389f341f788fb9ec386914224842a13d5829fc5f67d915c997b68c39d7a940d23786c19b3785864b7745954d172fa960072ec911372aa591a6f8b14026e105eb76bed62dc690648bd68cfb52868b992cf65354bb864e9d73b6470538662e4af66614413c86113fd4e611079bd60b3d6b8603208f35e33a5fa5df997295d3a2cd05a3862225815664757e9520e56d595ca54140ee15364a29c5345dd7e4fb0e2604cfad8264b2ee4b8489c8e6a4837852f480c515a4802599047d98351476b00834392812f3f6de0e93ecd30613bd8e5cb3b845ada3932d90a389adb953760653a363813183636cf3c36152b5635bb2f67
  | 5, 2 => 0xf01b29aaef7eb60cedf3363ae9c80e6ee94ceda8e786c630e5569bbee219fb64de56d1afddceb740ddaf1bacdc0cefd6da77e40fda29c5d9d7a932b2d75d2708d530cd1bd380b3b0d3325707ce9ea68ece94997aca68b2c1c9c80239c84d10e4c7eddfbdc3b47915c250c8d0bf049784bea9c8f6bd10e228b4f4fd70b43381eeb30ef4ffb2d95b93b266fdecb24750a9b2043094b0a96842b00030ecadb489fcabbf2f9fa8a81ed1a787b90aa6210e6ca5406aa1a2924915a026ed839cfd5be69cf260769b7599ee9b4ffc8499e52f6197a4610d95bd7503959fd6a294f78bfa934d38a791ec58429046c04c90349c718e6c59458e36d7658d0d9a748bba403e
  | 5, 3 => 0xfba648f5f0fcf9e1
  | 6, 0 => 0x582b078f581a250b57a83da8558e072352d24921512dd5fe4eddb08a4cdf4d914c93db9b4a70dfc04a5d770a49310f4347fdffd5456314314234885741add2ab41682c4a3f2ed2b23bba20ad3b4d48c638eb2da838289a4e36c831cd364db46034f5143733f562683392251531c95a622e345f442deafb612d4f1bbe2cdb1c992bcc83902b28e93b29fd525229186e5428d6cd9d272af6b72470867523777857229f32e521bfbc862078518b1e20ac6f1b5608241943b97d17f6f5f717b655ee15b533ea15437603143eac4b133c174a133a5a3912a146701110da7010c692c60f9f7bc20f0569e00d603d620b1203990838bf6e0812d2b4064671b60095fe58
  | 6, 1 => 0xd2f8d1adcf61b1a7ced17497ceaa3ac2ce9ea68eccad6bd0cc76b31ec68117e6c66252c8c51ec452bff7fc47be66fc16bd851c5cbcda4e93bb28c6a4b849ed96b413402cb29a675cb2043094b199e6d8afb786ceadf05bd0abd77041a2d63845a02e17639e9f8adb9c8a7a119c421e9a9b89bde9985b0f3a9850b4ea93dd575c93787a5492d7c9cc915cd8778a42ac838a016f898973a60388e1cc1e86b9d3308634cdb6862d93e3861b12ef82e759e98176b9757db42a847d1800dc7b5fe0e67b57183c7aa9ae6b7881bafb6d4e52e86c0304246936b51668e5567068cf341767ee39f267ae6a496787a0be6505d2936304fc685e0f38715a72549f586bdc58
  | 6, 2 => 0xf89ee378f67be79df29f1d63eff19a92ef7eb60cebaefa78ea4e3e79e3fe4f6be276f2b0e12916b5dc4a21ccdbd60819da3f6721da29c5d9da0b00bbd7c1ea25
  | 7, 0 => 0xf438b0ceef945754d1229a47b88e7d9fa4e5cfac9e7b792b9c0899408159b5297d2307bf616ad6cd4a86810843894f772e159a2620b8053b1a3d9d9101faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa00015401540154000002222222222222222550000005500000088888800888888015510000155100002a2a2a2a000000004400440044004400
  | 0, 1 => 0x88888888000000011111111110011002aaa2aaa2a802a805400540000000000aaa8a8a80000000155540000000155568282828282828285500550055005500
  | 0, 2 => 0x222222220000000044444444444444468282a2a000000005554000055000000aaa8a8a8aa00000001540154015401540002aaa80002aaad454505000000000
  | 0, 3 => 0x88882222888822235151515150000002aa82828000000005544444455444444aa00a800aa00a8000404040555555556aa22aa22aa22aa25054505400000000
  | 0, 4 => 0x22222222888888895401100154011002a2a2a2a2a2a2a2a4444000044440000aa0000aaaa0000ab5151515110011002aaaaa802aaaaa805555555500000000
  | 0, 5 => 0xaaaa8888aaaa00011111111111100002828282828a8a8a8d511111155111111aaaa0000aa0000015151514151515142222222208888888c444444455555555
  | 0, 6 => 0xaa888888aa000001555555555554000222222222aa22aa2000000005555555502020202020202035555555554015402a802a80000000005050505055555555
  | 0, 7 => 0xa8a8a8a8a8a0a8a15151414141414142aaa8000000000005500550055005555a8a8a8a8a8a800015141514151415142aaaaaaa88888888d555555544440000
  | 0, 8 => 0xaaaaaaaa88888889515151514141414088888888888aaaa8000000000005555aa880000aa0000015401544554015446aaaaaaa808080808101010100000000
  | 0, 9 => 0x20202020a0a0a0b4141515141415152aaaaaaaaa800000555455540000000022222222aaaaaaaa0000015400000156aa828282aa828285555444455554444
  | 0, 10 => 0xa8a8a0a0a8a8a0a15555515155555152a2a00002a2a0000000011110000111102020a0a02020a0b515151515555555622200002aaaaaaad050505050505555
  | 0, 11 => 0x22002200220022015555515155540002aaa2a2a2aaa2a2a444400000000000000000000888888895555540000000000000000008888888d054505450545054
  | 0, 12 => 0xaaaaaaaaa8a8a8a95550000155500002a002a002a002a000000000000555555aaaaaaaa8800880000015554000154022222222220000005511551155115511
  | 0, 13 => 0x2222222222220001111111111111100282828282aa82aa85450545000000000a8a8a8a8a8a8a0a15554000155555556aaa2aaa2aaa2aaa5050505054545454
  | 0, 14 => 0xaa000000aaaaaaaa004444440044444402a8022002a80220000000011551155aa00aa00aaaaaaaa0000000154015402222222222222aaad555555544444400
  | 0, 15 => 0xaaaa8888000000000001540000015402aaa8888aaaa8888c40044000000000000008888000088880000000151515152aa22222000000000005050500050505
  | 1, 0 => 0xaaaaaa88aaaaaa8800015554000000000000000002a802ad555550055550000aa88aa00aa88aa015555555555555402aaaaaaaaaa22aa25544554444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4010330201003
  | 4, 0, 0 => 0x719010040718051240708011740701161240708150541408010540713080540708010340105121140708100f40708010e4070d0c054070b080540a0809054020801054070601054
  | 4, 0, 1 => 0x708051a4200425034070b1c0840708012840708092742026252442023090540708220542104010540708161a42008091f407081e054071d080f4071c08014071b0105408051a114
  | 4, 0, 2 => 0x70809294
  | 5, 0, 0 => 0x2007370809536070801055070809353452008053311532310905115070825051a5200708300f5202f0809245200706092e5202104250552008090e1152007082d0552008010511520072c08095202b09051252007082a055
  | 5, 0, 1 => 0x202104090f5380708091652007083a0f52026090524500080105114202b082505520071d0805539070809175070804010550708250f345380708092e5320731090e52008092e115200208091652007060916507083016345
  | 5, 0, 2 => 0x3d08090544502080905345204308090f520074209055070609053454107082505520091612115070809280f5200708054052007083f0e5320731091652007083e0f5363d060905520073c090552007083b05520070801165
  | 5, 0, 3 => 0x74c0825055070801053450708094b1750708010533507080105115200409054a52007460f1250007080116420070809285200749081652019020900548070801055470708460f520080917115202b08090f520070809455
  | 5, 0, 4 => 0x8250105115200708055352008094b11507085205345070809055150905121134507080533345200709281252007085005520082516115200708054f52007084e0550708090e34536070809175201909001154d070825055
  | 5, 0, 5 => 0x205a040905520040905035070809173450708090f5954707090f12507091612345200758051252007570512520560855055080928113450825051134520070825285200809245454d0708090f52008300511507490805345
  | 5, 0, 6 => 0x20075d1c0852007250f1252007080f4f5470708250f507082516345070852283450719090034508090f11345202f08095c520084605115070801051a5200726250552007083016521070801055070809285b507082501165
  | 5, 0, 7 => 0x70809056456307082505520080905625200708090e520020905125073005123452007080961507080105005200760095f5200708461655e0708010550708094b345071c0809345200726090f5202104091652007083a165
  | 5, 0, 8 => 0x708302834520070852055076908010550708010c05507084605345070868053456707080105538070905125470708090e5470708010552066082505507080165055210409053454d07080961507083a0534541070805335
  | 5, 0, 9 => 0x20075d0805532073125055360708092850708300f345200708091750708310105507086d05345200708464b5200708250e50708090f1752007086c0554d0708091652007086b0556a070809285630708090f5203d0609055
  | 5, 0, 10 => 0x773090572520070825175200749080f5200708094b50708460f34520090f121152007080f335320731090f520070809715200708051a52007082503570070809055200708096f52007085228520250512115200708096e5
  | 5, 0, 11 => 0x200708254b50708090f34520071c0825520070868055070825057a5200779080952007080578507087709055200719250052007080976520070905755070809057450708010516507080928345470708094b5000708051a4
  | 5, 0, 12 => 0x708252834520070830285
  | 6, 0, 0 => 0x20070825050062048080905116004d0708090552007080409166202f0708090f6200708090559620070825050f620070809057b64720070905126362007080916607080905123462007090524126070809053472620210708090f636200708092e64d20070809056
  | 6, 0, 1 => 0x20070809055b6200708090f0063220080905116360708090534620080905117e667200708250562007080905546472007082505600200708460f5200708256505620070809054a62008090511346207d0708091666a07080905346200708090f7c60020080916115
  | 6, 0, 2 => 0x2007260905581200708090560020072505125200780080905647200708090f62019020809056200708091634620070809050e636320708090562007080916116207f07080905600080905113450020070809285204807080916607080409053462007690825056
  | 6, 0, 3 => 0x200709051612620073d090512620070831090f663200708090562007830809056002007090f125205a070809056200708090503600470708090f50007080916345202108090511600200708570554807080905346822007080905620070831250562019080905116
  | 6, 0, 4 => 0x708300534520070809054b620071c0809056206a070809056200708250516600630708090552007190905006200809050f11620070809058662007083005346200708090585600200708250f52021070809166200708090517620840708090563920070809056
  | 6, 0, 5 => 0x200905121150020070805335003207310905500200708090e520080905117b6207d070809056002007080105520070809165f60708092805346364707080905620070809001662007082505126200708090f166322007310905621070809053460020070609055
  | 6, 0, 6 => 0x36200708090f620070831091660020070809175200708090f4b620070905121164707080905346204807190809620070804250560708090500346362007082505600000708010540020074908055070809050f346200708090f12632202b08090564720070809166
  | 6, 0, 7 => 0x20480708090f60020070830055000708250105520070846050f600200708094b507083109053460020071c080952007080928346200708250534620070825053360020070825165322007090512620480708250560020071909005200708250105620070804090f6
  | 6, 0, 8 => 0x47070809050f6070809051634620210708250562007080916176000708090f34500200708460553920070809166208707080905600202104090552008090511866202f070809056200708090f34620070809280560007080928345000708250534507080905345b6
  | 7, 0, 0 => 0x200708090500620070809050f620210708090560007080905345200708090534600200708091652048070809056200708040905636200708090562007080905126200708090516600200708090f50020070825055200708310905600200709051254720070809056
  | 8, 0, 0 => 0x20070809055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd80fdc5be05fe294f652b6b017b8a5009485ac05ee3bdfd08f4a01290
  | 0, 1 => 0xa53d002d29eca57fffffff4e80040ffff423fec0200339cb9cd6f817f8
  | 0, 2 => 0x5ac24212d6135ab39fd08ffb01fb8fffffffa41fa01c09fc08fdee4846
  | 0, 3 => 0xa74296977bffbdfffc908d6b7b7bdb7c0bfc08405ee2dff6ffb9cfe847
  | 0, 4 => 0x5ac2d695ac05ee3bdffdef4a01290b5bfbdff7bfeb5fff03ff1fffe847
  | 0, 5 => 0xfdbdfded29eca5739cbbddff85ffafd80fdc77b97bda94f4a5b4a7b7bd
  | 0, 6 => 0xb5bdbdefffffffe94f6f7a00017b810800847ffffffedf000819ce5ffe
  | 0, 7 => 0xef7ff7bf7b9739bf6010016f817f8ef7ff7bf7b97bdbfffdadfffffad7
  | 0, 8 => 0xffffd6bf7bff39d6b09ad40000000b580bdc5be15febfffd29e2100000
  | 0, 9 => 0x108018c673ff39fffffffffffe8475ac2ffd001f801fffcbffdfb7bfbd
  | 0, 10 => 0xef72f7b7fffffffb403d600484042108d084f7bffffe9402f719ce5ce6
  | 0, 11 => 0x12c02b47ffffffffffffff4a0000000009487fe021000000a519cffce7
  | 0, 12 => 0xfffff7bfec07ee29d02de00000000ffffd6b813f811e94f652bff85ffa
  | 0, 13 => 0x5ac26b5529eca5739cbffddee4846ef7ff7bfec07ee3fffffff9ce5ef6
  | 0, 14 => 0xb580bdc2521210920f500a0000528b7c0bfc00005ee294f652bffffad7
  | 0, 15 => 0xfdbd40281200103ff0bff54a00000003d00280005ac2d6f400a001a001
  | 1, 0 => 0xfffdffe813f811c0000001ff81ff8b7c0bfc7ffffffffffffff6ffb2d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf828f8003ea00039cf252a0000000e73c948701448039cf00000e28090
  | 0, 1 => 0xe73c000739e02439ff01f00e28000e73c0007c1403ff18c39cc0fa80f8
  | 0, 2 => 0x18c30000c61b5ab1cd0001c050000e73c0007c15fc1c1f5c1ffcc70000
  | 0, 3 => 0xe0eb935739e000318c0001ce7929507140780c61ffff9ff25fbcc70000
  | 0, 4 => 0x18c394a838a02439cf3defc0512000003003f39e0243fff3ff1fffe000
  | 0, 5 => 0xff3cf80739e480318c3bdc3186d6af828000739e7bdb9cf1ad5ce79fff
  | 0, 6 => 0xe73c0007ffffc039cf25fa0001fff18c30847fff83e01f500018c61fff
  | 0, 7 => 0xe73ce7b731c739be0a00000fa80ffe73cf00639a73dbfffdad5ffff200
  | 0, 8 => 0xffff94af39e7398630dbfe00000ffe02800003eb83ebfffc2103186000
  | 0, 9 => 0x18c318ce39a73dffffc001cff800018c3fff8001801f18c39cdfe79f95
  | 0, 10 => 0xe638f737f9e7fdf80a3c00018606a19c708cf39e7fff80a3fff8c61cff
  | 0, 11 => 0xc00347f9e7c039cf3defc050000000094afffe00000001ad5cc71ee7
  | 0, 12 => 0xfffff7bf01478001c501e00001fffffff04803eb83e39cf00003faedfa
  | 0, 13 => 0x18c3680739e4a4318c39fd8e68000e73cf737c147fff9ff3dff8c61ef7
  | 0, 14 => 0xfff8c61b5abe0a3e0a0001f6f07d4fff800003e39cf25ffffff290
  | 0, 15 => 0xff3c00003ea03e3e3afed40e28000071404a80007bdf9cf0000739e319
  | 1, 0 => 0xfffcffe83eb80000003e0ffff9f00e7fc97c7fffffe3fffe5fbcff9295
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 43
  | 5 => 187
  | 6 => 139
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc991007d6ed817cd69ac4c5c35695b3bffe3563be0561dab9cf6e0da45f30aba39a3d3aa0fba0469c8a7a1192c7c2d4923ecaba874dee567f5d259e7d7042fa7b84433c79dfd85d79a967cf75f7fd7068b4dab967bf20036137a72a5e9009955929f435549c07044cb58f41429d96033c5532f137403e9d32f00ac32e6cdc32261d0f321a7e4a1e19cf1638179618b715e6492f15c556d413cc3c840f43aa750e4d5f7508cde66905a61b9c
  | 5, 0 => 0x40e74bdf4094914a3f10c3253c897b8237e0ff3437dcbfbb35dc274b35c723a534c9cf7d3331ed5e320b92fc316c3c9e300ad86e2ecc07262e159a262def36912cebe3572c23c3b82b41498529737ac12851e8f426d50a9d262eed1925b46fac24ba2bed2446d08623752fe222f8e061229f32e521e332d21fd04bf71dd2c6541d2639a31b333edc1a8fa4871a3d9d9119d4c67b1977ec9f19640d9e18e1198a17f23f00157cfb5d14d0b6f7143eac4b12fb23570e910dd50df9f5cd0d8767bb0d0f63510c99170a0a3b8a4e09f26c9d075db14305c9133005c1ad0402a1158502794a43023bc3ba01c93a4d01b1090d0145c85e012ae32a008de236004ab143
  | 5, 1 => 0x86d370a8851f25f6830576278279f918802e5d23801bd7e47f85ba5b7f2633377f0950ca7e6759967b5fe0e67b57183c79a967cf78e8753378a42ebf7857526e76bc23f3723474fc721ffa4071d192f771ce493f70dd74c170b87c596f4405546f3687ad6d5f90896d1ae5d06ce913a66b3104a86a1069b76936b51669091138685c750b6616f5f16600b9dc6505d2936426a18a62c562405d2fc4f05cb50e345c4fe5185b4bc15159c64a4b596cacad59568a54587b12695835ef63580b67545754f53e571dee3f56ee5c0a556108ad515f08b45137034b4e968eae4b856dae48b25dcc4835faca47d297a4470ef8f445b18fe144f4c26f43894f7741682c4a
  | 5, 2 => 0xfa8224bcf961e1d2f790758bf7798e00f1bc4c91f13f24feeffcb9a4ea1c87f1e92639b5e8572463e7033ddadd61a333d9b4f9c5d6d75628d37ab27ed08fd201cf92e45dcf61b1a7cecfd944cc76b31ecbb0dd18cb4d62cfcb3cc365cac6bd5ec35b0d56c34e9ebfc26bec06c25f8cf9bfd2048bbe350009be0561daba31fa72b88e7d9fb7a82f47b5e7d332b1b2ae18b0d10a65adcdb762ace1ede3aa5cb3e7a834c077a7b0a8e2a379fb78a2548ec4a100a2249e7b792b9c8a7a1198985bec987a5e0a944c8af892cee96f8dc23ded8c6ad4e98c1114268a73df3988e1cc1e87de0d0b87c1ca8687b77036
  | 6, 0 => 0x4e4b6a1e4c8498174bd84eaf4a8681084a7d491045093d4043ba822d4236b40841782dc64137513d4082b7d03f087e6b3ea55e613d28e4263b0dd7453a05754b39178515389af75a36fc7e4e3369aa4f3330c95132f00ac3316c3c9e3011d43a2e5c8bc229a42bec27dd5e9b26448e612633abdd244abdba22dd9ca4226651e721cc15b120995310205b18572051a90c1f475cd01dec134319b565d918c456a216a637331539161d1355d8d112461eb011b6feb81102bcb9106662df0fda308c0fcbd32f0df60a700de22c090cbc72200c99170a0b5e997d0b281df306c6225405ae739b04ef2b3004e11b64040787cf01dd3755018fa1c000ec874e005183e9
  | 6, 1 => 0xddb90294d54d5e5cd4191629d0c273b1cff6be27cea83d2ccb5264adc34e9ebfbd4a6355bc7c23c6bb3a59e8b9d7929eb89ae6efaf9bf0daae1cb33dad0c9604ace0a7a0ac1b3a35a90a14a1a5170262a4e5cfac9f91547c9f2d73bc9e8d53559560467f944c8af89409aec990cb0ee88f166cc68efe3bb08c26b56e8c218fa68be7ff488b03fdee88ff4a6a889565868185187680a3dd057d543a757b4d420b7a3986847800731177c6a69975d049fd6f59a69c6db4f8616cd73de56c89c30b65eb532361920126616ad6cd604830345dce554d5d17c2825d0ee82a5c4358d95afa388459fb86ad58e115185520dbb954687809528e11455129108150d64eda
  | 6, 2 => 0xfc7971e2f64e657ff36c5c33f0e624fbefc58a0aec84f775ead57825e718df22e02c2911e01bad91defb12a0
  | 7, 0 => 0xf9219bcde8572463b9f5ec8ea92b75243ee011902957f7c71a38d81412ad22850c99170a02274ca8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6a2024218030412300c00aa60080601510080e3006001403180500d1214c01a809180601403240630060a0062980500c5018c02a0628146015130040300a01a242180000c1300802884098060108400c5300609800318024490300c01aa42180600163000a3000018007100000c0008802906298060016400c9300a40a260180300d0008c000060014400d5400c53002a82464980000123008010a42180600d130080300
  | 1 => 0x1a242900000c5008800000500c40000314c4200001800310000000038400000101c40000000021000019260100000d0204800008018a40000410812000002007100000c0100800000301c400003140a20000210209000010432480000408044000030406200000140710000000000000000881c40000140c0200001a22010000000300400004898040000244022000018a0310000000000008000000000351210c0300
  | 2 => 0x4008000000320400000010820000000c91000000005080000002044000000082200000000610000000608800008530080000409804000034484200001820710000084300800006481c40000304022000021062900000c9304800004290840000324022000018a6490000101210800004881c4000010440200001a005100000123148000068004400003440220000188601000000201880000010144000034480200
  | 3 => 0x6208000000100400000018a2000000085100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x305cb130428a942648890043c705043460b14284880e182840608080
  | 4, 1 => 0x80f9e3a28e1b2468c85
  | 5, 0 => 0x68cd931548582f5c896a142b122b54a8129509d32544911a24289121
  | 5, 1 => 0x24ee14144491407e85f2a7a8553c76e90a224d5cb570a9bb64c85535
  | 5, 2 => 0x1485aa644c62c924b95480a2c2a18eba32a768629284aa243449c5a1
  | 5, 3 => 0x55390aa54853029b310ba6af114b52850b86a2a2b97ac1e2104090ca
  | 5, 4 => 0xaa9a6824cad52989511d3052a9374209ca69145d508a985b54d09dcf
  | 5, 5 => 0x9aa12aca9154424953973122a68ee9d02429550b5299c22
  | 6, 0 => 0x42893584d76e5b54850aa5485122b08555a5565d58aea95214285521
  | 6, 1 => 0x4361c38708532a7485522b761c224d6ac26b6995264286c38bd610db
  | 6, 2 => 0xb6e10a154eae3870aad267182c5c756ec264576e21bd7ee3ab085321
  | 6, 3 => 0xaee9c38c489338c6a9c3a7085d5dc0e10ba75810d774e9c62c28533a
  | 6, 4 => 0x9aba64c9953a70e9326
  | 7, 0 => 0x152a54a952a54a952a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 194 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 194 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 144 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(34, 2), (36, 4), (38, 6), (24, 8), (25, 9), (26, 10), (27, 11), (28, 12), (44, 12), (29, 13), (30, 14), (31, 15), (24, 16), (25, 17), (26, 18), (27, 19), (28, 20), (52, 20), (29, 21), (30, 22), (31, 23), (27, 59), (29, 61), (31, 63), (34, 32), (36, 32), (34, 35), (34, 42), (34, 50), (36, 37), (38, 39), (38, 46), (38, 54), (44, 40), (56, 40), (57, 41), (58, 42), (44, 45), (44, 46), (62, 46), (52, 48), (56, 48), (57, 49), (58, 50), (52, 53), (52, 54), (62, 54), (57, 59), (57, 61), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [34, 36, 38, 24, 25, 26, 27, 28, 44, 29, 30, 31, 24, 25, 26, 27, 28, 52, 29, 30, 31, 27, 29, 31, 34, 36, 34, 34, 34, 36, 38, 38, 38, 44, 56, 57, 58, 44, 44, 62, 52, 56, 57, 58, 52, 52, 62, 57, 57, 58, 60, 62]
def r2sG : List Nat := [2, 4, 6, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 21, 22, 23, 59, 61, 63, 32, 32, 35, 42, 50, 37, 39, 46, 54, 40, 40, 41, 42, 45, 46, 46, 48, 48, 49, 50, 53, 54, 54, 59, 61, 59, 61, 63]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 26
  | 5 => 245
  | 6 => 1315
  | 7 => 1311
  | 8 => 261
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9e69fbff7e3e349f5e8847adad60b56d39cc0f0d196c8dcbd32f94894f282be906298327d352276799fc38773d1d99d6e1541926d6f7aca57f53bbb57ab79ea522751d12e1b09ce263f38541f2311ec1727aa59169bfcf10efaedd30d5cba770c708202020fdae1
  | 5, 0 => 0x25ed1513243488c523499d4c228453852189008d20f294b820aa6150205f94691ffec4531e4fbcab1e37f3c71df872d91df3cfd91daee2f31cbea7e51c85c46e1b45007f1a9e663019fbcdd519bad50f1945701f18f78ef718efb9e918ec8d1618c9285918a822ec17b1b25c178f90a41692bc8b144472491418d00613d6a09812c252c112918a6712493fd7117ddd0c10bf4b7f0ecf85a70e9754f80e5d866c0e23ead90d15cf140c91d1410c784fd10bae7f200b9cd51d0b28cf7b09139f03081016db0805966207b11bb206d1e2cf06b3a5960697e9f00542b66504f40e2904db733d04d027920448e71c035adc5e0249416202474759020f0d9a005d2db1
  | 5, 1 => 0x64d7329d63583a28633095c56028d8135b8b0ea5596c9f28594072a958a03eb3584bc6a656b135d955802c4355040de553bf9d045296f1e151f56b0551d64f6e4eed7b194e577c024e06ce154d2b956a4a3704804a1b14aa49b3244e485381c547bd492d47ae874845ed4a0f459b0083454861a444f42518439cfba0424ded13413f0e4a40e187c53e46fe913bfb98b83b30add23a8518473a4beeaf3a00dfbb385daf373825e69d375fb4b036e3149236152650355918443521a90834b572ab331d9789321ee00e31e7a4283177952e316c862530798d073034ecd02e9e99af2d9b363d2d9a318f2cbf3e8f2c97b8e52c6b9892285d188d27bed57126f26b0f
  | 5, 2 => 0xa1fbf5eba01c9acb9fc8f4ce9eebe39b9d154d299c2951279c0d522d9b9b540f9b9686669b4a7047987cba69922d4f6790eb8ae08fcaec598f76b2de8eeb8ead8c7fa9ee8c622d5d8903dd2587d242d186e93adf869eb0b785b5a2bc851b7ae3842c182d8225db987fd7a1fd7cad00bc7b97f2c87b68ec407a03690f79bc04c979842b3c78a012a1782d83ce7782c55a7774dbb977673b8175adc6fd74fd13bc73c1348c72b1a2cc7250e4a57191423a7120e61670c8f3cd7082c79b6fa21a396d6bd5216c5143db6b4e960e6adf445f6ac03f1069f45749696ae14269590f1467cec6b76763735766f138976643ab6765e64de16584ec316569bbd864df2569
  | 5, 3 => 0xfeb0a75ef802a23ef6326a1af6136510f25172d9f246e452f0d1c74aefd33989ef538de8ed8efba4ed582f19eceff81aec6deba7ec0a0d3fea63b0f5e7f139dce7820f6fe67c3bf1e60ebb16e5ae40e1dacec8dad4f62589d3db54c9d386344fd2dc4a42ccb3d8eecc6024cacb0c6b8fc9248b16c6a3837fc445a2b6c128d185c0c09a86bac1879bba4e92c1b9f751c2b62c30d6b2175dbcb1fcb0f9b0e9cea9afb1c8feade27483addc5993aaf029deaac1ab11aa09d2d8a8d54175a7192deca6acc88ca602807da4d4f16aa4d2cf78a216c712
  | 6, 0 => 0x816020a079e450a07947bff073c541207360e0b072c384a072024ad06ac9b8a06a5c52f068bac970686a81406845f9e067f2d25065cf8b7064baaaa063f30460618aa2205f030eb05cd310b05a80029057c5de60561a7a404ff306704f970a504ebe836048579b304657887045bf41a0457d096044ae99e0448e71c0412d9ca04017be003e7fa7003c263e803b9be3a03b51b5003b28b9f039b6fe40386c86d037424f803285e40031fd4a2031f4f7a031cb1a1030c7fbc02d6e9d802c42a5202b7187b02a448bd02797554025879690243688c020f0d9a01b6d1e5017e1a920165e668014fd64c01342f08010342d100d3d682005c07840047fcea0022772d
  | 6, 1 => 0xf45a2e00f34b1e10f33e8070f2602ec0f215cfb0f0891870f02c98c0f001b4f0eff3b430efa88ef0ee83b820ebf89520ebdb4ea0e97e0270dc0f8820d79e9760d38a36b0d36dbb10d12733e0cecdcb30ce636120cbe613e0cb7cdd50c8127b60c800cfe0c7b96ee0c4940b50c3df3c70c273ccb0c1f53730bb47f430bb41ce80b9cd51d0b887aa50b8832a50b464b370b353e120a9854f50a917e9a0a6c679e0a28b5450a17b7bc09ea9b3709dfc42a09d332f109c9d85809a781be09a5b3df098e8183094cea00093fcf1f093b0d160927c234090c8e4908f80c4308f0e25908ed87ab088a8453087b1dd208621779085d874a08523a5c084f98e1084e16d8
  | 6, 2 => 0x1741e051173da0ac17375bcb16dc889c16c58bc416c2234816ad323415f0e71415bf674a15b1b11a15a896d31574234e15681d78155f618b150dae73150a53e814e6fd701477140e146938f8143823851408424513f56f0d13f414e213f2816513f061b913d70bcd13506eec134f05fd134b452b131fa1721303d76c12f0cf3112d1d3e712b42d541297d03012802717127d9dcf12493fd71242b0af11691b4911681b5d112a7fae11010d5410bd468810ba0ec210b51abe1091a6fb107c2a8b107bb03510673996105f6488104c6a1a104b26871038d2f81022f8db1017cd8b0ffe87470ffb2aab0ff756980fc78b5f0f9f78de0f9ba5ac0f813cca0f79d92b
  | 6, 3 => 0x1f6f36c31f6942c71f48b5e61f41e2141f277cf41f0b8b6e1ef0161a1ebf45f51eb0279a1e7e9ce71e7949b71e6215ae1e518df61ddf073c1daedb1b1d8b34c41d7bda081d5cbfb21d08aa7c1cb934791cae29861c7c2d981c73b03a1c5f93e61c5040581c3bad711c3a1c291bd8fb411bd1af411bd029021bc598b91bb52b541b993f671b6b32ee1b4c0cfb1b469dec1b41ce0a1b35d4bc1b342d6e1b06fe9b1af9cfd81ac765a21ab947eb19a31a5c199319ec19838a39194d80aa194b1af6191ab36a18f8ab2c18e9095718d2c38f18cd0ffa18ba9347189f0844189975f9186a8c9018623f571852d10618302bb41820529e181a9bed17cf3f08176c58c9
  | 6, 4 => 0x271ae1632716b92e27097ca1270813ec26d4cfb426b38c0c26a145a226851bd02673f7962637923425e985ea25b4a993259e38b425919d93258907502574b9f82548bf7c251e0d66251d2fb9251157f125101a452509dc2e250041fc24f378ff249f613a24861e072483ed6f2476ad952468afe924495d5a242a52fe2402ce3323fa63eb23cf260923b228af239cc9f6236798cf234808ac233b5fde232d9b7f231dc33622fba5af22dbcf8522c3854722b58c372274ecac2252e52a22493e392191846c2168b2072163abc021340ee020d11dff20bf5e9e20aa615020a80c4d205d435d205631db204d00c42037918c20238f851fec3fef1fc66f441fa52428
  | 6, 5 => 0x2f7c760e2f561c062f2198fb2f11ae742ed2365b2e98b8a22e61fb842e48a35e2e2c02922df9ae502dcd420a2d84d0ef2d72543a2d5f64402d2903f82cc8c2e32cc4ae692cb843a02ca8a5c42c9153a72c833a132c7a0aaa2c48d1f82c251d4a2b95392a2b505fe22b3f021e2b38bd3d2b28dcdd2b1d63962b0ea4a62ac5fb872ab7a9282aa508a62a9bcaec2a959c722a8d42282a6dac032a63cde92a4fd5112a42f8da2a1df59129def72c29d6239a299c4860298e8aad297290e6296e0a3a292dc13a291a5526290c64aa290660872900552a28c9634d28add1182883c46828668f78285d5fbe2836c6062826d40727ee879e274b1549274276fb2740587b
  | 6, 6 => 0x39d97f2939d90d4a39bd97b239bc61df393333243906f73139062d5738fd63c938f71ee838d6c04338aeb8e938accf213891cea23842614038133939380d5bcb37ccea0737bf0323377a1fa6375fb4b0375c35b2375b4aaf3750d53b372558c936ae29d336aa79b13649e78c35d0a87435b024d635aeed12351b3dc6351aebb73500d8a6349384673484daeb342ae9a8341acd9833f2889e33b726b0336490763360d8373360c6d3332d684f3307212732ded39932a058713275aad9324a541632263801320dc8b031bb994e31a2a53a319b0b2831708a5a3132dafd3108535b30e6907b30780a7f3065c41530499a433001bf192ffe43a12ff7e36c2feaef72
  | 6, 7 => 0x41ffeb2741ece13d41aaea3441857df2416cd293413298e0411425a140e5d75c40c744b240b8024b4097d1144039eedc40340c84402eb1c63fe55fbe3fc67ac73fc32c643f75a4123f3b5a573f31a6db3ef3b0d83ef1a0e33eed97de3ebd2ec13e8995463e36bb703e335f5b3e28ead03e0127d23da9511d3d6659ce3d617cb13d52e4ae3d43908d3d411a1e3cf1e6c23cef15413cdb4aad3cd4ebf93cc6c1b83cc6a3b93cc314813ca8ee0b3c9515b03c8ce7be3c7aa1543c73081e3c6eefda3c6a15803c63cfb73bec771d3b7faf513b4c76bb3b4041c63b3cbb1b3b3b60993b0e56ed3b0ca63f3b06d78d3ab04bab3aae714f3a84a9683a16a9a43a00dfbb
  | 6, 8 => 0x4d2b956a4cdac46a4cdab0d24c7d8b924c0e9f594beaa9084b423d644ab0e2554a8f507c4a713a1b4a61ea1f4a5e369d49f3303949f2727d49d9a3f449d7f79d49979c2b498af93a490ad8664906c40148f9c24448b5a3a248982e9e48918b454886d9cd485366b8483bc52d483a5f604823afc8480ecf6747f43d9847c01a7347babfe647307054470de64b46bec49e46b0a7e846990a3a4639a67e460df2c145d811fa45d13f1e45bcac8345a03228458770a4456b637b455976f5454bab3d452ef744451e524b450f4b4c44f1ecbb44dc1d9e44b86f9d449b400944296e5a43dee2c7436ba25b42bba74f425ef4864247b1f542394dd2422a0afd421df473
  | 6, 9 => 0x55bdebb3557614025561e234555943c55511476e55009dcc54fda1ed54f4389a54efa8e654b8c240547f448754289475541020c0540b0d1e54004f7b53dd72cf53a5f823538f1f5a52d0343a52b8cc8c52a6bbec52a360df5285dbc4525609b85233fede52086b6351feddd351f9195751e022af51d64f6e5182116b5114bc4b510999d450f4eec750dc49c750c5489c50b2939c50adbbf45075d349505437e85038cd0a5037c9f6502a0b4c4f63e2e34f1b04cc4ef1c9204ef0bc364eeca47a4edffd384ebca1424ea882544e96a3bf4e862ad34e7b09e74e750c014e20e0784e1ba2aa4e06ce154dcd331b4dc744ca4d67a2194d6785c64d537b584d4d04b5
  | 6, 10 => 0x625578d2620773776205b8a861dfa11b61914873617e3f0861127f2c60ceb413602339e25ff87a885faf886c5fa7f8725f9043895f8d18095f38ae4c5ed31df65ed198095e7592365e65c9b75e60e3365e1578255dddf8b85da58f085d9abeea5d67c4ba5d3ac65a5cf40d6c5cd966775cd488955c930bcd5c46dd3c5c17f7755c113e405bfe97505bb9e9785b758a0a5b6201575b4e96185acff3265ac99c475ac7e4c75ab8d5cb5ab3d0aa5a7a822b5a4ac1b259c016b55981062f595b1228590b2aa658d5ff6c58a2f3a7583440d45825890e582584d557d43baf57ccca0057789362570dc8fe56ecdb3c56e6882056c14a4956080d7855e13ac455d83a3b
  | 6, 11 => 0x6d1a68df6c2e87316c19f7456be0e6b06bdd06d96bdaf6096b7fa13e6b78afb16b60b24c6b5ffe7a6b4546206ab81cac6a9e907a6a8a479b6a5f57726a158d666a01f02769fa881369e7b85569d9ab2d69d817b069ba6c47699ec5646954c1fc6933ebb569189f4368c3e63368b0684468330ea0682e3dda680d5a90680c2c6667d9f6986733c201669175c66641352a6630bcd2660441d165fbfeea65dcece365b3fb8f659ea5e4658bdc5765695603653d3e95651ebc0b651cc60764d7b7a764b958ea64b3f50e64acbbd763ff2d1063fe3aee63f63a2d63cb053363abc47963a7a86a63a68ecd6393dabc62f42ad162be40ad62ad4d9d62a70c3c6267721a
  | 6, 12 => 0x7b4b721c7b387b417a55348879e5b9c2797723eb7921adef78c40e70784d4f377805b847779f786b779dddc07787a4db776c2cfb773db877771db68876f39ac076e86f9676d37d4076c30e5e76abd48176778c5a7641bd34763b396a75fc959475eb7e2675d1d63a759f747c755daba475385c4074b1ae0b74a51df774806dd3746195cc73079d6772d896df72a1b7ed7287fcaa727256b972591f1d7224a759722183d071f78d1371925fc371907f66718f8e7d710633b670faba6e70f3d5db706b4f8a7038df206fe9a4866f9d2e6d6f92cc226f1df08d6ef26ff96ee486586ed6e6206e8412f76e1867de6de6417e6da625b26d8981f36d665a1d6d51ef14
  | 6, 13 => 0x861d5c398609c5c785ac6cc1855bd7b58547cf5a853d4e4785214c4f848615fa8473d303846feff1844cc77b8443fa0883def22283913ce28378f17d832d577882dbef3a82afec18829901848258a09e820efd9f81e90573815d9e8380f7f5c980ce8938809a5c8f80938f99808664a9800389767fd3e3c57fb380147f8c713e7f3d77f07f08e7157f04c4dc7ef2df9b7ee0d3477ed5620c7ed2e31c7ecfe73d7ecebd157eb57b177ea3e5e37e9ba30a7e9642677e8382ca7e58e57e7e26157c7e0e5b567e0c6a527dfdb1ad7db76aee7d783d737d6b7dd27d40bc457ce6de657cd2fc517c9a9fe37c8b25827c333ec17bdd9d837bc838887b9bc2cc7b7fd9d2
  | 6, 14 => 0x930055e392ba1ae692a9a8b992801d96922f4aad922e519c9217e697920553f091c61a9d91aea03391473e3191405e299137532890f7137890e8116d90e0827f9069c34690296c318fec65088fd687218fce443a8fc4e8768fbf15748f8d658f8f70eb348f187f878f14b5fd8efe03b98ebb9ee38e863a5e8de006628dd37f638d9d4a838d78d41d8d351d4b8cefef118ce8be428c79518c8c29bcde8bf621418bd969c58bd7fdf88bab1b348b77682b8b4e77fd8ae4c47c8acf46798a0cc5db89f57f32897a3dc289683772895c36cf88ff8edc8868645687d6b5b18794ff9a87883b85873a96f8873a0a0a8710d161870d0baa86eabf3c86adb4ad869ba583
  | 6, 15 => 0xa127d3afa0b1560aa0af1c39a07b2ba8a044ec149ff1f6db9fe419569fbcafe99f89f1829e88d88b9e81f6869e7dc4e99e0bc3ee9dec442c9cfa97769cd992099ca866c09ca28a099c928e1b9c7a27989c449c099bf3c9209be321799bdc650a9bc9d2639bb0dbbb9b8da0af9a2c0fbc9a07146e99e81e89997c57a1996ba08a996511729947c66b98eb5e3898e9a77f9896d1e7984bc2f39835d209980fd4319797fdd69743f5bf9742cf45971e740c96b23858965901eb964030f095af4c29959de838954a6e279549eadc94f09b0494a50ef794828d50947d4195945a749e9407bd8c93e7d2b69394edc8937c57f69378f8af933016cd930631059300f4c4
  | 6, 16 => 0xb026894eb00f2a53afd4faddafbfacacae6bc51dae5ffad4ade27483ad9bdb75ad4f6babacf2c12dac8b1308ac0ad98dabf6daf7ab6154a0ab1081b7a9f43016a99fa572a9837ba0a94c6519a921b017a90ee3f6a8914a10a8911c54a887c067a87e5bdba8597948a8428593a828939ca8149eeba808a65fa7deafa2a7dd134da7c5b8faa789b03ea766f06ba721739da7175b65a6d53f65a6c4c678a64a919aa602807da5afe2d3a59a7dd8a5916f50a589fb36a5521f22a52d7c28a4d75f6ba4d4f16aa4b3c504a48489b6a46dd93da429a597a41fb26fa3b7ff12a390c47aa2ee7c7ea29aa480a265ca66a23155b0a1dca289a1746048a139e4fea128945d
  | 6, 17 => 0xc2691737c22dc702c21e0843c2081759c1c8e205c18a05c0c151c580c0b32888c04c2f52c046feb0c0127640bfe6633fbfc30088bf97b85fbf8678abbf621cefbf3eda5abeb664fabe4e2dfbbe26e209bdd96940bd4e9d46bd2d9389bc1028d6bb53b778bab2c7cfba3c0896b9915ac4b94b8451b8e5d0ffb8a1ade8b89928c9b86ca788b7dc729db7ca31e6b74ce0cbb6eb21ebb64df7cdb59b6398b54f7278b5316b58b4fc1911b4a60f9bb49e4b49b48d01fab470d462b45c0edfb45be9a9b45b2623b4431efab4089d63b3df0b2bb3a3ea3ab36423e5b34ba630b347fa13b32ab0efb2bdab8db281c272b257c47eb231323ab1e7d8afb166fc61b077626c
  | 6, 18 => 0xd68637bbd604550bd5bfbef1d5711411d55ae135d55326f2d520d62fd509dfeed4e421fcd4baf857d48e34c8d46f481ed4691915d407111fd357e39bd2f3f567d250a12bd2475e7fd23e7379d1e64c6bd19dd96bd185cfced13ac0dad0e18a6dd09366fcd081868bd0419b02cf56e001cf3865c7cf2f2ed7cf0f8b4bce3c4b5acd0bcf90ccb6918bcc880382cc68a8a6cc27537fcc1d54f1cb4aff68cb3ea8dacb150d8ecaf5deeeca4d70f8c9997946c95c36d2c939db66c8ff8ac0c8e9a661c8e80f6cc87ae36dc812ac6ec7d53232c7b8d11fc6b0e673c68cdf79c674cf59c60e9232c5d5d6e8c566ae1dc5571508c48d3d33c40dcde6c32215d5c31002c4
  | 6, 19 => 0xedda6ccced617d86ecf45b25ecdaece4ecc9e3f9ebd14c59eb9b2755eae33ba0ea65de35ea194400e9b68ef1e8785a3ae81e3fd1e6860e9de66ab368e5de81ede5ce91cae5cd9103e408ed61e39cff13e3665e1be32fdcb2e311889de30e3dbde2b4278fe276fb65e1689eebe135b36ee11d809ee0c60fa5e0bd7f1fe09a224ee01ade8edfe6a526dfcfa9f2dfbeba3edf81e4c1df6ef10fdf2f9c1edef1ba0eddebe690ddc973f5dd73879ddd1deb80dcfe107adca6b83fdbf6ab28db58683ddb4f0f3fdb2ec5a5da617105da33875cda0eccb4d9f01e98d9d3f08cd9112f75d861013dd8324024d759022bd71a8909d70f3595d705d657d6f900acd6b75215
  | 6, 20 => 0xfff46c03ffe73637ffbe0d89ffbc455dff654a18ff256c42feb6674cfe13f31ffd10cea8fc8e6499fbe816c8fbb891bbfb505abcfae060fbfa7b0c6cfa481b78f9dfe35ff97d42dff9171f37f9093864f8f1ad5ef6326a1af54306b8f44f5993f39b9b05f38a7a62f21748b0f1fde3b2f18b166ff17a5b6bf0832bc3efd33989ef7b3b5aef35203aef105688
  | 7, 0 => 0x67f5423067a7105065e04c6062f5fc6061ada3505a5b1d605914ac60588a65a05623e9d055de4cd054d7f99053daab904f3277104b80ce504821ddd045bb6ee045b01ae0434f8930433b6550427787403f0d25503da8ac103b51b5003a90ba403a44c36038a9b9f0386c86d037cca6e03474e9c031fd4a2031cb1a10312ecb8031125ad0310e3ae030c7fbc030096a102ff00f402d14a22029ca41d028571c1022f20ca02037e8701b9de7201a652eb019cecef018816fe01814c0a01722b620151a7730135f8eb01172c5d0114ab7b010d96c10108962d00f92b2400e587b800e17ae500df4bc100b8c26200b0044a009b2d340097226f0018d2f7001714eb
  | 7, 1 => 0xe1aa0e30e14bb830e0465c10db1ca2e0d99a68f0d7e3cad0d71299c0d6e044c0d4b2c940d38a36b0d1841720cfa64f70ce3cded0cb476aa0cb1a89a0c4940b50c3df3c70c39d0430c396a650bdc828b0bdc68c60bcdd53e0b6329f90b622c040b600c580b337d770b227e8c0b1625e60acd14a00acbec790a9854f50a7482bd0a3c035d09b8ea7609a0dca30993b99409897f460972a073094b3c8b092013a408f576a908d7c5fc085d8943084e16d80811de8c07c0e18707ba581707a0e13d079e450a0792a37a0773d4c0076883d90767013707347ee807336962070b08e506f8164206d0987306cc74ef06b54d7f06a2d1e6069670260690a21c068d68cb
  | 7, 2 => 0x1678289b160b0c5a16064694159afb221553d4c815510a2f150ae26d15008eff14a8fff3148e6121147a9d641478551b1438238514358f3d141a845b140eb24613a4e2e0137d61181373f22f136d45ab1369e6bc13573e6e1349eea413494519132913f0131f27fc12e92e8112c171b512b705ba12a6cce112a3d80d128328591276a93a122fb7741221a8b211eecd7211c66782119d83991188c0e211855ffa117f196c11757fac1172c20c10b559d910a2a7b61089fdd7106750591026032a1016cd9a0ff3de390fe29e060fb1c00e0f9fd6530f9f78de0f9ec8b90f57d5800f3305970f20f77d0f1573e00f0663670ec245a40eb7a5e40e78c1b70e4a42ea
  | 7, 3 => 0x1efe0bc01eee01f31ead05741e46539a1e44cd5b1e166e5c1e0de3c01dd52f451dd45e7b1db90d3c1da1f48c1d9a3d391d6e74311d673b481d453b431d39bef71d0dc38c1ce464971cbe7cfa1c7775bd1c5645fb1c34b06a1c08bb781bf887e21be92f8d1b4d3f551b31d6cb1b2d99bc1b2315361b098e3f1af789091acc83231a94f6f71a8a71081a6027b119ea819d19c2c6fa19a713481995312e195fdcb9194b1af6193e208f19220a211920aa4e18fac2b118ec486a18dcaee318d85ca6187f0fd81875ffcf186a7936181ad03c17e0483417ccedfc17933a2417780738176185ea175fab9a172dad1d170f767d16e1f1df16dc889c16942ac61678f51d
  | 7, 4 => 0x2710669227097ca126cc139d26a145a2269b2fa826929b7d26819d64262262e226116e4f2608e6f12606910a25d3dde0255364a6253d2c41252d766f2528411e24fc0c6b24fc04b024f6553e24d27e192498ae97243216092427ee3f241a274d2418506323b5361423b3aeee23b228af2390dd4c237ca80a236798cf234a854e234739392345c258232d9b7f22ff0a5d22dbcf8522b3fd1422918cb12278c202224755ed2235a6262226dcd821e4d11121bf7fb021a4c6a72140ef162135e7f421306edc2115a01921100d9d20f34e9520de3c4c20ddb4d92099e2f11fd4e8f81fc4848a1f8222ea1f50f2f71f397a6b1f26afa41f23dffe1f1588a21f154c08
  | 7, 5 => 0x2f77051d2f6348a62f611e1c2f521c1e2f34ef302f2476a82f1496482f13e79c2edf3ab42ed00c812ebc3b382eb60a952e93e8dd2dfe0b262df8a3902df494572db9a3e62dacd0112da0e3fc2d87a40e2d8348ff2d6f9d582d5a60a52d0a40cb2cf27a232cf219f22ce241a92cd0bd6b2cd0b3be2c90fbfa2c7333d72c4731422c17da192c032f062be4680c2bdefa432bbeda2c2b48ca822b26d14f2b1d283f2ae43e1f2ad183582ab7cd082a959c722a03a34e2922a0cb29124fd92906608728ebfb67284d4e0a28160c6927ebb26927e61d562791d4122784be9e27780acd276574f327621c94275c2e082755802127510078274fb3372732f2a4271f02e7
  | 7, 6 => 0x3867712937d6ab113763eca2371d71e436ccaa4736625d11362b9cfc35f9821b35a378b6358c715235522f26352c52cc34fccb1234d76d8934d0c36334a8d189349c27fe347e9c00346b376c3463c3ea345ebfe03444969834364e58340e48ad33e2b2bd338a1ca73385e179336bb9673360c6d3335c21bc3347cfe3330d5266330b4ed332f6f55e32ded39932b493be32967aa33278ee3332751cf632345cc93221de31321ff64a31fc944f31f454073173268d31708a5a313c442c30f269fd30c173bb30b06e9330a2ddc330780a7f306e52a93065c415304b7899304775692ffbe7302fda60662fd408992fcd80922fcd65642fa3b7da2f8768882f82e3d8
  | 7, 7 => 0x4007d93d3feadf753fe2afd53fcd27d83fc311573f9283b83f87ff323f8096a63ec9ff3d3ebc2a8e3ea877003e9c05163e49595e3e4689dc3e2e6f3d3e2dce493e1baa9d3e0a7d053df6c3483dc4c6b53db004f23da9511d3d2983be3d2023213cf1e6c23cf16d4c3ce2d8533cdfe3df3cdacc003c748b5a3c56dbfb3c0ed2893bf6f66a3be25dd13bc112c23b9918f93b870d6e3b4e8d663b2a5e623b17551c3b0958f53aaf1e1d3aa8c61c3a74ed063a4df5853a47448e3a418e603a2b51ee3a1186e139f1096239e912ea39e596d439ca8b4939bc61df39b8bec439710e09396f95c6391f1e0a3906f73138ef834a38e1a3e9388d58c638739c423868ecf2
  | 7, 8 => 0x4a7583b04a2fa15c4a28772b4a0263b049f330394929df744923384749179598491122084910c39548e5964248c7d70948b9f3ff484f5e01483150dc47d5f00147b5b95547a77495479beaad478b528c478145c747733bd04740b98147398098471883e6470b04d146dc8edc469e2a3b4689ca454664bce24649bb0d462c4be1451e524b44ffdf0c44e488c544d74cb844d0f1d544bcdad944a968334483809644739c9044673c4744189b09440f71d44388c9fa437958984348f90a43232af7431d6046431065df42fc4cd142e3b17442b270d042714d94426bbb4942208cf44201c8a441ece13d41d5a9174147a23c413e9e19412366f640bb2ff7402d52cc
  | 7, 9 => 0x567023ee564848a85638058f5603c3b355ea1f6955d5082055bc0b8755741b00554790235518053854fa738154e5346654ced13e54caae11549586405489ee78547d0fbc5463b80b5453ada2543ff15353f5064f538960a45379804453783aca5353513853162f4252ca2a5c52be40b752b3077a5282e3d3518b1123515046e8510537f450f0b0ce50cf834450b0ff0350716d47505761204f7578d94f6bf41c4f63e2e34efa866e4eeec6e04ece803d4e7b09e74e5c85db4e5632bf4e20efc34e05b19f4d910fdc4d6c28f04d65b9384d50e5634ca2b2264c72686c4c46c6294c2601414bb9cae44b94a2d34b6e669d4b062f9e4a9278764a8d71754a7fae6a
  | 7, 10 => 0x636a6b8e6300ef1262f1785162cfa919628cff1762887c90623b32426235f8ba61f8c03661e6531c619148736147dc956147c24f613d11d560fa7ac26073bc85605bce5960064cf95fc8ba1e5f826a265f7dd6485ef2ef285ec01ea55eb21f315e50e6fc5e4f78d75e4a17645e214bdb5e08f0c15e0120655ded12e85dc4cdee5dc33a715d5d06d95d4c97825d1a15335cbf660b5c48e8f65c401e005bf87d515bc5debc5b6de58d5ad86ab25ad1c6605abdf96e5a655c0d5a5d54bc5a4f553d5a4097f95a1bdf935a012c3959c80fa459809cea59358df6592861565924616e58f6bbf858a47bab5892feb05876b3cf5791b18e574c9e225729fbf356fcc2a8
  | 7, 11 => 0x71c4df277187fea57028b0ef6fc8c0446faee6616f612cdf6f4573046f38a4ab6f256cf66ef74f7a6ec4320b6ea337256e581a356e500f816e4239d06e17dcc16de6417e6dd158ec6d9086186d5b28c56d2cc1056d221cb26cf6877d6cf187d06c8e507e6c548d066c19f7456bf018726b7ea86f6b04b31c6b04926d6b02b10d6ad0e5256acc0aee6abe90186a7795d16a5a7aa86a5768d269e7b85569bcf8fb691e8a7268d5c6136895170b688e6fde683f17b967f264f667d06b7467b9875a66ac768966990708667ac676664ce6a46629ad3e656e54b9653a1636651cc60764deb8b264d7b7a764a7dbef649ce92564968de263f6673a63f2e361639b41d7
  | 7, 12 => 0x7d1a24a57ce874927c60a1387c5e4f267bf69b8a7bcc30807bb3a4a77b7c92507b735e467b56fc2a7b538db47b2842937b215b757b1919e97ab814647a9cffc57a978dec7a8344537a1f96b779b3de8b792a9e8278fcbb2778cd75ec78cad40378a0c58d789fd840786ff7e2784d4f37783e33d777dd24c677c898117773341577719d0877636cd876e69b2576bb05f0765fa8b57652cef1761b365b75e5e41475d161f175d0b1a1756d5c4c7566e823754aea50754326e2751a029574eaa35274db287174b066e4748ad6997483bd4a742bf2db73bf068673b732447323f61f72fc24c472dff3e3729a1c59728474867273ef4a71f78d1371ed7ac771d112ec
  | 7, 13 => 0x894b2f68893ca1a388fd51d188de8d8188d76a3488c8994f88c71310889ab849889367f888824c3d8868645688002bd387db361187ccdf0186ac03b9869fd63486977ac486882a2685ed95d685b6d0dd85a1fbd185868536850b341a84ecc10684c6dac584a454bf848615fa8417fd9a8401a2aa83f5e0d783cea40983bf9d3083aa3835831739e3830adab882fb090282c8abd68299d2e28287561e822de8b88228246d81f419f981c15bc981b94a2d8163f6de814ad8b2811f7aaf80d7e211801413d6800a4adf7f8d28227f4660507f36b05c7f34eb877ef7e6247ea826957e9f3bb87e6e72bd7e67cb907e343e857e2cf9a07e16b79e7e04413e7dbfefbc
  | 7, 14 => 0x949e503e9449db21942daa409428c5b593f0135093cccd6393abf78193aa5d00937711fd9365b3d2932269db92c7874f929c4b019268e7aa924b2b7a921fa29c920209e891f2180c9134befa91180d1690b7710a9069c346900a9ec68ff4d19e8fe1daac8fe1cd298fce443a8f7e52208f70eb348f21ba9d8eef0b578ee33cd28edd89158eb824e88e9e61378e7933f28e5000ad8e4ca2518e244ec88e21e2f78dd8f0db8dafcc178d9e4cf58c6045a38bf746218bd52f658bd0db288bcfac438bb8986c8ba662238b75944a8b3d8b9f8b1077ea8b0326d88ad9d1cb8a9fc16c8a94acb58a88e7678a64324b8a415fe48a05e07689f57f328981b003897d8e7d
  | 7, 15 => 0xa1f28db5a128405aa10ece78a0e9d39ca0b32d7da0b16519a000f4afa000c6f39fd848429fbc48a09fb230329eb5ed729e3471179ded93189dd987859da308f09d8977949c5cc2e29c56b9d69c534a499c449c099c353fbf9bf3c9209bc9d2639bb0dbbb9b6154919b4b3c089b39ec789b3070669b2588669b1fcf319acca1039aa5533f9a7db0719a375a559a0e22469a0a4f1f999b0594993f1fb898cf8ca098c83c3798c2822c98a98f9d9880e1c0984bc2f39823f082981ec6d897e636dd97cd75ab97a78e0e9797fdd69724346496ecae2f968574bb965e1c71965c770f96333bf895f2389695ed6f88958a0197956683d49512f6709504e8a194ae8465
  | 7, 16 => 0xafd4faddafbfdb26afa2759baf8112a2af67e94eaf646a9faf4ca1cbaf0f9397aedbfcd1ae81442eae4e7469ad7c7d85accd4e52ac599b6eac1ed55bac0df5e8abcb9448abb28551ab489365ab1394d9ab10edb5ab09d0e3ab034c36aafc64c0aad34cebaad32c17aa3ca22baa0a44e7a9edbf6ea9e11e55a9c76f1da9c23e57a9be6924a9a62915a8fbc58da8aecd3da8324aa7a824872ca80f2231a7fe9f8fa7e70d0ba70139f3a6a541a1a69e49f0a6869de2a66ce533a625bdaaa60ee697a5db6fbca580cb5aa5521f22a509a7d6a4b1bb1aa4a0f4c9a48489b6a447a4f5a4295c5fa40374c2a3d50c7ba3d2a0b9a3ca413aa377a8a7a2c71f92a2aabcc0
  | 7, 17 => 0xbdd7fb41bd8d2633bd7e3cd1bd276c28bcf1e2dfbcd29b33bcb0acefbc6a89bfbc190613bc0252c0bbfce7d2bb5a466dbb2d960ebaa0d00cba6f1ff9ba452132ba3c0896ba271f1cb99d71a1b99d538fb977e06cb8f9b05fb8f3ffedb8dd537db8b58222b8a806dcb8926231b870a687b822d327b81570d2b7e895cdb7cbe967b7b6fa8ab74b53aab742025db732ab27b6cdd1a6b6c240dcb6731478b66be34eb6416465b5f0ac52b5abaf15b5a32078b5887553b537be74b5316b58b4d56c28b4cead42b48f4924b29ade9fb2995860b265ad48b214cb30b1c31e02b1c2ff36b1a905c7b1744821b146f8d2b13ab043b112330fb103afc4b04792cab030f32f
  | 7, 18 => 0xd3233cd3d2b11a38d2048ff7d106f1c0d0e18a6dd0708f40d01e7ce4d0060af8cf4b55adceb6af2fce56cf06cda751cbcda31571cd9c868acd53717bcd217d36cc9080cecc453f00cbeaee52cbca0804cbc4d305cb742f19cb36777ecb1d9a19ca24d819c9aae1b2c986c06fc95c36d2c8e973b2c8a61b18c85fca76c8543bd6c7ee26e2c7e580c7c751a4a6c7362773c6cf7709c6ac10cdc6a81066c5ae568fc5a1fadcc5176eb3c4f21481c4ee48e5c427d01bc29a8187c294c77cc2691737c21e0843c13e943cc0ea4967c057ba0bc03061c1c015c5b7c0127640bfec5478bfd999aebfcaa35fbf702d88bed72df1be9e740bbe72d990be44956dbe0ba659
  | 7, 19 => 0xeda1d723ed617d86ed0b0514ecf45b25ecd6099eecc1e576eb0b45a4eadf66b0eab21be9ea7b33c8ea79a748ea3f7745ea13408be9b8a88fe8c0d921e7f347a4e7ddeba9e7b31aaae7aa4091e79e89a1e78b10a5e605f8cbe56b8d90e3f9646ce3c4cc07e2ac7e6be28edd40e1fb8feee1ac1795e19e2eb7e0bd673be0572030dfa211f9df3e90d1dece5e61de7ec2d7de4b1294ddf5b93cddb8ba2ddd963e89dcafc8cadca82bb5dc7a61c5dc4894e5dbfd0c14dbb6610adaf0ca65da57ad9cda03387fd9a7402dd8e93893d8a55e0dd7d40d9bd7af06bad5fed1c1d5d5e635d4fae6a4d439e4d9d40ecd18d4021e93d3edb5ead3d1c016d3b363a5d36655c7
  | 7, 20 => 0xff920441ff55dcfcfe7b08bafe418d6efe2ca2b5fe13d806fdd9566ffd804870fc8e6499fc565bc2fbcccc53fbc427e7fbb891bbfadff9fafa481b78f9dfe35ff9258c86f72db828f71cc33ff5467469f403f5b8f33b7e3cf2500b9af1eab70bf17afa05f14f8f18f01fbaafefd33989ef809bdfee1a9423ee0fcbae
  | 8, 0 => 0x2732f2a4269fb67f2459756a230f996921a4c6a7214e8c0c1fcf8acd1ecf60e01e762a731dd63b081d6150f01d0dc38c1ca951811b4d3f551aff720d19f1ffff1908cf1f1735a80f16d3935a147474a81411bc9513a53d6b11e4b93411e47d9c11855ffa1147ecda10cf875810a0301510172fd20ff3de390f0e37f70ec4e3590eb8ce0b0eb7a5e40d0bcd0f0ce130140cd76b2b0cc37f670c6122900c39d0430b7e5ce50acd14a00a9ff33e0a8682e5099997f40931741d08ebb1c0089e5611082eedda0820b1fe07baa29c079005a10787f53e076984ea076883d906a3543f0697c630061ada3505babcd80588a65a055de4cd050064e6038a9b9f01036433
  | 8, 1 => 0x5c7785ed5c4762465c099a345b9905c75aac02b65a8553de5a38096558e62cec5892feb057558e4f5741e2a85532e510516f2ac7514e06205137ba43510537f450dbc1f150738af24e2bbaba4d1807a84ce1deb94cd14fad4cb10b1a4bdbdedc4b97dca04b41f4464ae7e56949a72e4848d0511048be5f6647e029104774836547242b20469e2a3b44dbd38f411819463e60a6713cfb59403cbb73d13c93b7053c7912313c71d06c3c532a943bc112c23a74ed0638948af437341bcb3727e7be366fe84f360bafb5337321f3334360813247f56c30cdfb14305fae1b2f3483ed2d0a40cb2cf219f22cacef0c2c3b72f42bf4ef9d2ab7cd082a8e0ef628c867cf
  | 8, 2 => 0x97b886ce9762cb68974650c596be7f7a94d4f65d949e503e92675c5b9211a0f591c4aa468f4d25cb8eef0b578e7a213f8e68d3328c8b35178c737fd38bb8986c8b0f572589d8924987db361187957fc186676df980dc6fe97e4f550c7cf7e8ac7ce874927ce1451c7c854cca7947be2978fcbddf78a0c58d77aabff177974a1f7691704276190b7972e308e572ace9057259957e7216c93c70855e686fcd5ef96ea337256deae0596d1b3e5a6cb5f6c46ca0d72b6b03143769bd24c56952dbf66764cc516707e96a66b51da3646bfa526413d3b06346a562633095c562f1635a623b324261b53a8e60dd09a260b814905eeadc2a5ea9b2d95dd0b3515d3dfeb7
  | 8, 3 => 0xf1f54038f1b7c617edfa156be7aa4091e36bbea0e19e2eb7e1864986dfc2f1a2df5abaa3ddfe634cdc77dcd8dc1be486d9321f3bd8ae4221d820b9b9d7b780c1d62807fed584caa1d4195d03d2ce0addd22cdd31d1d0e4dfd0708f40d058e332d01bf624cedbed26ce56cf06cd90563ccc9964e2cc20cb57cbc4d305c5d0f67dc4f21481c4099fa5c2a1d1f0c21e0843c14bd24ac03061c1bd50a77dbcf4af2bbcb0acefb9997950b812f2dcb7b6fa8ab700d2a3b4d56c28b1c31e02b0f4c0c9b069c014ad91e280ad6bfae3abb70c28a87a6be5a840b80da6a53011a525d304a05d83d29fd4a8919d914bd69ce6e84e9c0fa9ed9b9bd112984bc2f398147f20
  | 8, 4 => 0xfd3fa9eaf83a0ba7f59c4d54f4a3e523f37d2702
  | 9, 0 => 0xf7629b8ce5e062f9e1e5382ce1893fdadb956352d5895178c6b92d9ec17b78fda17d05419c2bdace8649cb3d8265440070706f8b6106611b5aa0406456dc861b
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc0000ffcc0000fcfcfcfc00000000cc00cc00cc00cc00aaaaaaaa00000000ffff0000ffff0000f0f0f0f000000000cc33cc3300ff00ffaaaaaaaaaaaaaaaa
  | 0, 1 => 0x333333ff333333ff5555555555555555ff00ff00ff00ff00fcfc03030000ffffccccccccccccccccff00cc00ff00cc00cccc0000cccc000003030303ffffffff
  | 0, 2 => 0xa8a8a8a800000000ff0000ffff0000ffcccccccc00000000a8a8a8a8a8a8a8a8cccccc00cccccc0000ff33ff00ff33ffcccccc00cccc0000ff000000ff000000
  | 0, 3 => 0xff00ff00ff00ffeeeeeeaaeeeeeeaa00ffffff00ffffffcccccc000000000000ffff0000ffff00ffcccc00ffcccc000303fcfcffff0000cc33cc33cc33cc33
  | 0, 4 => 0xfffcfcfcff000000fc00fc0000000000ffffffff00000000f0f0f0f0f0f0f0f03333333333333333fffffcfcffff0000fcfc000000000000ffccccccffcccccc
  | 0, 5 => 0xffffff0000000000aaaaaaaaffffffffcfcccfccffccffcc3330333033303330ffffff00ff00ff00cfcfcfcfccccccccff00fc00ff0000000000ffff0000ffff
  | 0, 6 => 0xff00ff03ff00ff03ffffff00ffffff00ffff0003ffff00ffffccffccffccffccffff00000000ffffcccccccc3333333333333333ffffffffaaaaababaaaaffff
  | 0, 7 => 0xffff0000ffff00ff33333333cccccccc00000000ffffffffcccccccccc00cc00cccccccc0000ccccfcfcfcfcfcfcfcfcababababababababcccccccccccc0000
  | 0, 8 => 0xffff0000ffcc0000abaaabaaabaaabaaffcccccc00000000ff00fc00ff00fc00fcfc0000fcfc00003333333333330000aaaaaaaaaaaaffff3333330033333300
  | 0, 9 => 0xfcfffcff00ff00ff00fc00fc00000000ff00ff33ff00ff33cccc3333cccc3333ababababffffffffff0000ccff0000ccfcfcfc000000000033cc33cc33cc33cc
  | 0, 10 => 0x3ffff00fffffffcf0fcfc00000000ababababaaaaaaaaff00ff0000ff00ff00ff03ff00ff03ffaaaaaaaaeeeeeeeeeeeeeeeeffffffff0000ffffffff0000
  | 0, 11 => 0x3000300ff00ff00fcfcfcfc03030303ff00ffffff00ffff0000ff000000ff00ffccccccccccccccccccccccffffffffffff0000ff000000fffcfffcff00ff00
  | 0, 12 => 0x303fcfc0303fcfc3333333300000000ff00ff000000000000ff00fc00ff0000fcfcfcfcf0f0f0f00000ffff0000ff00fffc0000fffc0000ff03ff03ffffffff
  | 0, 13 => 0xc0c0c0c0ccccccccf0fcf0fc00000000ababaaaaffffaaaaff00ff00ff000000030f030fffffffffa8a8a8a8fcfcfcfcf0f0f0f0f0fff0ffccccccccccccffff
  | 0, 14 => 0xfffc0000ff000000aaaaaaaaffaaffaa000000ff000000ff0000fffc0000fffcabababab00000000fffcff00fffcff000000ffff00ffffffabaaabaaffaaffaa
  | 0, 15 => 0x303030303030303cccc33330000fffffc03fc03fc03fc03cccfcccfccffccfffcfcfcf00000000003ff03ffffffffffeeeeeeee00000000ffffccccffffcccc
  | 1, 0 => 0x3030000ffffaaaaaaaabbbbbbbb00cccccc00ccccccaaaaaaaafefefefefffffcfc00000000f0f0f0f0f3f3f3f3fcf0fcf000000000ccccccccccc0ccc0
  | 1, 1 => 0xfffffc00ffff000000ff00ffff00ff00ccccccccccffccffffff000000000000fcfcfcfcfc00fc00cfcfcccccfcfcccc3333333330303030cccccccccfcfcfcf
  | 1, 2 => 0x3333303033330000ff0000ffff000000aaaaaaaaaaffaaffccffccffccffccff00cc00cc00cc00ccccccccffccccccfff0f0f0f0cccccccc0000333300003333
  | 1, 3 => 0xaaaaababaaaaababcccccccccc000000cccccccccccccc00fcfcfc00fcfcfc0003030000ffff0000fcfcf0f000000000ccccccccffccffcc0000ffcc0000ffcc
  | 1, 4 => 0xcccfcccfcccfcccfaaaaaaaaababababff00ff00ff00fc00cccccc00cc00cc00ff00ff00ff00ffff333333333333ffffffccff00ffccff00fcf0fcf0fcf0fcf0
  | 1, 5 => 0xff00ff00ff00cc00000000000000fffffcfcfcfcfcf0fcf0fffcfffc00000000fcfcfcfcf3f3f3f303030303fcfcfcfcff333333ff3333330033333300333333
  | 1, 6 => 0xfcfc0000fcfcffffffffff0000003333333300003333ffffffffffff000000000000fcfcfcfc00000000ffff0000fcfcf0f0fffffffff0f0f0f0ffffffff
  | 1, 7 => 0xfffcfffcfffcfffcffffffffffccffccf0fcf0fcf0fcf0fcffff0000cccc0000030303030f0f0f0fffff0033ffff0000ffffffffff00ff00ffccccccff000000
  | 1, 8 => 0xfcfcfcfcfcfcf0f0ffffffff00ff00ff00ff00ff00000000f0f0f0f0fffcfffcfcfcfcfcf0fcf0fccccccccc00cc00cc3333ffff3333ffffffffff00ffff0000
  | 1, 9 => 0xffff000000000000ffffffffffff33333333ff33ff33ccccccccccffffffccccccccff00ff00ffcc0000ffff0000ffffffffcccccccc00ff00ff00ff0000
  | 1, 10 => 0xccccccccffffccccffffff00fffffffffffff0f000000000aaaaaaaaffffaaaa00000000ccccccccfcfcfcfcfcfffcfffffffcfcfffffcfc0000fcfc00000000
  | 1, 11 => 0xffff3333ffff3333333300003333000000ff00ff00fffffffc00fc00fc00fc000033003300330033ffffcc00cc00cc00ff00cc00ff00000003030f0fffffffff
  | 1, 12 => 0xfcf0f0f000000000cccc0000ffffffffcfcccfcccfcccfcc03030f0f03030f0fcccccccc0000fffffcf0fcfcfcf0fcfcababaaaaababaaaafc00000000000000
  | 1, 13 => 0xfcfcfcfc0000fcfcffffffff03000300ffff00ffffff00ff00ff000000ff000000000000ff00ff003333333333003300fcfcf0f0fcfcf0f0ffffcccc00000000
  | 1, 14 => 0x33333333ffffccccffff0000ffffccccffffffffcccc0000ffff0000fcfcfcfcfcfcfc00ffcc0000ff00000000ff00cc00ff00ccfcfcfcfccc00cc00
  | 1, 15 => 0x33ffff0033ffff3333333333ff33ff00ff00fffffffffffffc0000fff00000aaaaaaaaeeaaeeaa030f030f030f030fff00ff00fffffffffcfcf0f0fffff0f0
  | 2, 0 => 0xffff0303ffffffffffaaffaa000000000303ffff0303fffffffffcfcfffff0f0fcfc0000f0f00000fffffffffcfcfcfcffccff00ff00ff00ffff0000ffffffff
  | 2, 1 => 0x303fffffffffcfffcff00000000fffff0f0fffffffff0f00000ffff0000f0f0f0f0fffff0f0f0f0f0f0fcfcf0f0fcfcfcfcfffcfffcf0f0f0f0f0f0ffff
  | 2, 2 => 0xfcfcffff0000ffffaaeeaaaaaaeeaaaafcfcfcfcfffffffffcfcfcfc00fc00fc000000ffffffffff00000000ff000000ffff00ccffff00ccfcfcfcf0fcfcfcf0
  | 2, 3 => 0xff00000000000000fffffffffc00fc00fcf0f0f0fcf0f0f0fcfcfcfcfffffcfcf0f0f0f0f0f0f0ffcccc000000000000ccccffffccccfffffffffcfcfcfcfcfc
  | 2, 4 => 0xffff0033ffff0033ff00ff00ff00ff33f0f0f0f0fffffcfcffffffff0000ffff0000cccc0000ccccffffffffcc00cc00fffcfcfcfffcfcfcf8f8f8f8fcfcfcfc
  | 2, 5 => 0xffffffffffffff000303030303000300fffffffcfffffffc0303030300000000cfcf0303cfcf0303ffccffccff00ff00cc00cc0000000000f0f0f0f0fff0fff0
  | 2, 6 => 0xfcf00000fcf00000ffff3333ffff00003333000000000000ffffffffffffccccffffffff33333333fcfcfcfcfc00000003030000030300000000030300000303
  | 2, 7 => 0xf0f0f0f03030303ffffffff00000303ffff0033ffff00ffffccffcc00000000ffffffff030303030f0f0f0f000f000f003300ff003300fffffffcf0fffffcf0
  | 2, 8 => 0xffccffccffcc0000000000ff00ff00ffff03ff03ff03ff030300030003000300aaaaaaaaccccccccf0f0fcfcf0f0f0f0f0f0fcfcf0f0fcfcffffffccffffffcc
  | 2, 9 => 0xfffffffffcfcf0f055555555111111113030303033333333cfcfcfcf03030303f0f0f0f0fcfcfcfcffffffffcccc00000033ffff00ffffffaa00aa00ff00ff00
  | 2, 10 => 0x30f030f0f0f0f0ff0f0f0f0f3f3fffffcfcfffffcfcffff0000000033ff33ff0000000000ff00ffffffffff0000ff000f030f030f030f03aaaaaaaaffaaaaaa
  | 2, 11 => 0xffffffff00cc00000033003300ff00fffcf0fcf0f0f0f0f0ffccffccccccccccaaaaaaaaff00ff00ffffaaaaffffffffaaaa0000ffff0000fcfcf0f0fcfcfcfc
  | 2, 12 => 0xccccccccffff0000f0f0fcfc00000000ccffccccccffccccffff0000fcfc00000303030303ff03ffffffff00ff000000ffff00ffffff0000fffffffc00000000
  | 2, 13 => 0xffccff0000000000000000cc000000ccff33ff33ff33ff333300330033003300fcfcfcfcfcfc0000aaaaaaaaffffeeee000033330000fffffcf0fcf0fcf00000
  | 2, 14 => 0x3030f0f00000000ccccccccffccccccfffcfcfc0000000000000000ffffff00f0f0f0f0f0ffffff555555550055005500000000fffffcfcf0f0f0f0f0f3f0f3
  | 2, 15 => 0x333330303333303033333333ffff0000aaaaaaaaffffffaaffffff33ffffff33fcfffcfffcfffcff00fc00fc00fc00fcffffffff33003300f0f0f0f0fffffff0
  | 3, 0 => 0xfffffffffffffcfc88888888cccccccc3333333333333300000000ff000000000000ffff0000ffccccccccccccccccffffffffff00cc00ccffff0303ffff0303
  | 3, 1 => 0xf000f000ff00ff000000000000fffffff0f0fcf0f0f0fcf0aaaaaaaaaaaabbbb0000000003030303f0f0f0f0ff00ff00ababababafafafaffcfcf0f0f0f0f0f0
  | 3, 2 => 0xf0f0f0f0fff0f0f003030303030f030fccccffff0000ffff0000cccc000000000000ffcc0000ff0000000000ffccffccaaaaaaaabbbbfffffff0fff0ffffffff
  | 3, 3 => 0xcccccccc00cc00000303030f0303030faaaaaaaaaaaaaaff0303ffffffffffff0303030303030f0ffffffffcffffff00aaaaaaaaaaffffffccccccccffffffcc
  | 3, 4 => 0xffffccccffffcc00cc00cc00ccccccccffffff00cccccc00030f0f0f030f0f0ffc000000fc000000ff00ff00cc00cc00333333333300000030303030fcfcfcfc
  | 3, 5 => 0xffccffccffccff0000ffffff00000000ffccffccffffffffffffccccccccccccff00ffccff00ffccccffccff00000000cc000000cc00000033ff33ff33ff33ff
  | 3, 6 => 0xff00ff0033003300cc00cc00ff00ff00ff00ff00ff33ff33ffff33330000000000cc00cc00000000ffff0000ffffff00cc00ff00cc00ff00ffffcc00ffffcc00
  | 3, 7 => 0xffffffccffffcccc33003300ff00ff00ffccff00cccc0000ffffffff3333000000003333ffffffffffffffff0000ccccffffccccffcccccc0000000000003333
  | 3, 8 => 0xffffffffffcccccc33ff33ff00000000ffffcc00ffff000000cc000000cc0000ffccffccffccccccffffffffffffcc00ccccffffccccccccffffffff00330033
  | 3, 9 => 0xffff0000ccccff000000ffffffffffffff00ffccff00ff00ffff00000000ccccffccccccffccff33ff00ff33ff00ffffffff000000ff0033003333333333
  | 3, 10 => 0xffff0000ffffccccffffffffffffffccffffffccffff000000ff000000000000330000003300000000000000cccc0000ffffffffcccccc00ccffccffcccccccc
  | 3, 11 => 0xffffffffcc000000ff00ff00ffffff000000003300000033ff33ff33ff00ff00ff00ffffff00ff00ffff000000ff0000ffffffcc00000000ffffffffffcc0000
  | 3, 12 => 0xff0033003300000000ff000000ffff0000ffffffccffffff00cccc00cccccc00cc3300330000000000ffffffcccccccccc00ff00ff00cc00cc
  | 3, 13 => 0xff330000ff330000ffffffffff00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x80182617408018261440b018160040181830004038180a1740b0082a004038180a14408018260440302400124080182200408018000f405018120e406830160040502400084038180a0440180802004
  | 4, 0, 1 => 0x80183c0040304c001d4080183800408018260e40302c001b40804c0008401054001b4038280c0040d0400c0040682c00194
  | 5, 0, 0 => 0x182816000428344832000a140e06058003ea030681800315018340c0b1828bc2024058b94060d1680010a0306818002c5158400c0b00280c1a2a00021406200681800a290302c002850189c4c0b0028942c240008d4440d1082c00a0310018001f5
  | 5, 0, 1 => 0x6890003e1428407413000f54060d0302c72a0d0302c5c2850183478000428340c3b000a144a101d0001ea030302c721f511034420011a8340c38000a1406370302c00a36100400c0051a8340c0b00281c1a0605801406340280010a330689000235
  | 5, 0, 2 => 0x12928480b0028400c490580144a071200090a470681816005018340c0b23280c8a0d03001488062182c00a290308416005018340c0021280c1a060590540e0d0300046a03068180040512840741100280c0c130007d41a100304c00a3f0681816005
  | 5, 0, 3 => 0x18340c51172834484c000f540007030140080d120540050503000461f14280c0c0b000494060d0592c10a3608018260050689070002828d80c0b000754064f058009ca03038180a00512934484c0028947409000494060b258203ea03100280c005
  | 5, 0, 4 => 0x19340c0b00280c1a062d0b94480b0006c7aa590682c000852c09816001428340c0b0015d41a560580050a030682caa08501950481500280c0c0b0014d4060d2588c10a0a1d0181200501834165204289016000f94144a240012050a34038180a005
  | 5, 0, 5 => 0x2c9940c0b00280c52061c0014060605800c8a250818c260050681816003129841a0b0002141a061e00050a0306818b400506890002328280cc00b0017d406541202c00a03069781600501818b4000fa9740c0b001714065b0681800a340301400285
  | 5, 0, 6 => 0x199b0480b0028287409000f544a0d1213000a03148181600506818164b142894484c0007d4060d0a800d6a0306818166a50189000481ea8940e0602801406543482c00a3306890d000512834160033a8002006098010400d0310c00a0303000cc1f5
  | 5, 0, 7 => 0x801816003aa8340c0b001d14060d0302c00a030682ce6085018344c0b25a9c8200605801406290300046a03068187600501950483c0028340c0b001c54060d0302ce0a0306818de00501834dc1500280c1a0b3682144a240a80036a030689064005
  | 5, 0, 8 => 0x1280cfa0b0028cc1a3a058014d8060580050a0306818f800501834f61500280cb00b001e94060d1d1e45ca2508018260051289000230da80c1a061708d4f0070681800a2505090980053b83416000428942c3a058014060d0302ceca25018e830005
  | 5, 0, 9 => 0x18340c8a00280c1a06168014060d030a800a0306818008951b0400c0011a80c1a06440014ee650302c00a0d1082c0087501834483243280c1a06002154060d05a1010a832210c1600501835043200280c1a814000144a0702800fea2506890fc005
  | 5, 0, 10 => 0x14818860b0028940e0a1d001406541202d2aa250d0407400501819280049a80c1a06490014060d4885400a030681816865068181200482a3c2006058014ee060581400a591202c008e5018340c8d00280c1406048015186c1202c82a5932a2c16005
  | 5, 0, 11 => 0x18340c0b2aa80c1a062588d4060d0302ca4a030682c720852c994480b17280cb0261e0014060d4d02c5ca0d1d02c00505018340c990028340c0b002614400d0302400a250804c007f5018801a000429100c0b000a14060d030012ea254b09016005
  | 5, 0, 12 => 0x6800460814289406a00c0014b20d0300046a0306818169f5308340c0b00280c1a064f0014060d0327400a2f080181600501835023800280cd8061c001420064e02c00a030682c969b50682c00081429641a06058014060d0980010a0b000203e285
  | 5, 0, 13 => 0x1834166a0428400c0b098014060d0302ce6a0306800cc085018340ca4002858480b000f544a3a0580036a03068183800501834b4000428cd4624058014060d1d0c800a030698c6400505018860b00280c1a06002894c20d0300046aa10801816005
  | 5, 0, 14 => 0x18340c005428407406098014060d0580010a251d04c001d52a0901600142894203a0e00144a103187000a250b0902a005110a4420b00280c1a060003d4060d058b810a03068194e005018340c0b53280c1a15000214060d0302d08a035281816005
  | 5, 0, 15 => 0x306aac640051b04016000428942c24058014060d0580154a03548340c005
  | 6, 0, 0 => 0x1298c2a000f8a184a070698c16006018347415002cd84a033602c007f646034480b172c9800220688416005129641a8b058018060d5882c003d601834ca242d0b98060d032c0160061280d5e241c001918a31202c00ae61280c1a820a801806100302c0a0061280d5a0b0007d9580d1d02c00286
  | 6, 0, 1 => 0x1280c6e3a0580184a361004074006129641a242d00184a03578902a0061280c1a24468018063a2d0003e3d63c0340c0b000a18060d03098160061280c1a240aa1984a1012054380062c834480b000f584a3a0a8003e2865a2301a240a80184a07068e8160061100c1a061c0018060d1d01870006
  | 6, 0, 2 => 0x18356000330f584a03069a4002361280c740b1c87d8068c0302c001f64603420060580184a035c034740065a2301a24058b984a035c034c6006068181600142dd84a0d1d0e0002865b00cca3a058018060d1d02c5cb361280c1a241e0b984a0d120016a2860000c400d030014060d05800105f6
  | 6, 0, 3 => 0x1afc1a0b000218060d1d168003d65f00cca241e0018060d32a2c1600601834c65a000f58060d1d018162e6019b04838000f584a034102c001f601af416000f8f584abc5789016006128342a005d8a18060d2a0901600612ae81a24058019720306818002360181c1a060580184a0d1d0ec00286
  | 6, 0, 4 => 0x18901600640f584a031202d0c1f61280d8e0b0007d8060d12274003d6018804805000f585e101202c003d65c80cca690580198c031200046c5612834740b170a184a0306b10160061280d86c20007d8f00d12001823d61289012000fa418063a058003eb3660040480b000f584a03120f0001f6
  | 6, 0, 5 => 0x1c1a060580144a0d080e826006019b0480b170f584a3f068e8160061100c0c0b0007d84a0306a0816006018357a0b000f584aca06890b4006018344852118f58060d121a0003d60189c1a060580184a0306891980061280c1a24658019940d1202c003d6648340c0b000a18066c12054003d6
  | 6, 0, 6 => 0x1280c1a2405a1984a0306b4816006688340c430580184a101202c38006018340c0b0034181a24058b850b26018340c0b0007581a060580050cf6128d014240480184a63058003e286128344809002418060d1d02c00b3601834489e000f581a24058019cae6018344800668f584a031d04c001f6
  | 6, 0, 7 => 0x1a01c1a06058018b20d12000463d60189016950f8f584a0d58000462861281c1a3a0008d84a8c6c8902a0061280c1a0b003619920306ac02a0061280c1a3a001018060d1235c5c3d6128901613000759ac101202c003d66a80c1ab00580184a0d1202400a860689016d4140f58060d12168a4d36
  | 6, 0, 8 => 0x38901605000f584a0322834740061291074430580184a0305800101f61283416005d8a184a03068e8004260181816000f8a184a03068e8164161280c1adc058e584a590689000666068400c0b000a184a031206000db61280c14240008d8060d0309800236019601a0b0002184ada0809016006
  | 6, 0, 9 => 0x5c80cca244680184a036182c001f63c0356009000f584a030682dc27f6018340ce0058018000306818163951280c1a69468018060d580545c3d601819b80b0007d84a47068e816006648344800188a184adf12001bc1f61280db224000c584a03068e8164665a230480b0037584a101202d48006
  | 6, 0, 10 => 0x1834481573001942101202c003d6128d820241e00184a030682c000861280c1ae5001fd84a031002874006128341600720a181a0605800503d6018340c0b1c9fd8060d1d000cc3d65c80ccaad0580184a0306891c600612835c40b000a18060d1202d2a3d6018340c0b1e001806246b8003e3d6
  | 6, 0, 11 => 0x1ac0162e0f8f586c101d01816006018e80c001187d8060d1235c003d6018356038000f584ae805090120061280c1a820008d8060d1d02cd43d6128d8740b0007584a0d058e4fe28601a301a060008d80006058003e2851280c0e3a02801806b00a8003e3d61280c1ae7058019688c12000461f6
  | 6, 0, 12 => 0x1835e0060580184a3a0008c3e2861280c1aef05801992031d054001f612a31b224058019dc03068e816006768901600760f58060d12001443d66480cc6150007d84a031d02c0012601834740011acd800030681826005018344815173ad8060d12001d43d6128d8203a0980181ae905800503d6
  | 6, 0, 13 => 0x46034480b170a184a0306bcc16006068900031140f5992f2068902a006128901600788a18440306818002365c80c1a061e00181a0605800fe28601834485a0a8b984a03069a478006000940e3a0280144a0d12054009861280d5e240008d84ad912054002861280c1a244308d8060d58054003d6
  | 6, 0, 14 => 0x12bf01a630a80184a03068e8a22e61a0340c0b000a18060d1202df63d61288048090007d84a0d31800462861283416007d0a1806f95802c00eb6018345206058018060d7c168003d66480c1a15002ed8060d4105400f761280c1a244c8b984a0306ac0b42e612bd848090007d9ea0d123d0003d6
  | 6, 0, 15 => 0x12b441a0b0041584b0406c0c2a00601960ca060580184a5912054001f6018347415170f5a04030682c0008601890b4150007d8060d318545c3d612c0420240a801a000d1202da8b26018344815433dd84a34038e80a006128344815003fd9060d1d02c002861283448007f0a1972031205400fd6
  | 6, 1, 0 => 0x1280c1b08059058060d0337000236128cc1a240580184a03568f0001f601834ca240a8b984a030682ce67f60000c1a0b2582144a590689070006019741a06058018f00d1d024003d61280c1a0011821a0e030682c00086018340c00118a1972651d02c002861280d605a0007d8070606890162e6
  | 6, 1, 1 => 0x1280c480b2907d84b0d06c30160061280c1ab02d0018060d8582c5cb2612834480b0026184ad91202c0028601836140b000f584a59068902a006018e82a000f8f58060d0580010d3601834485a0a8018068c06890164160198c2a000f8f59688c06b1c700061280c1b090580184a0d8402c00286
  | 6, 1, 2 => 0x1835600b3b0f59688c050901600601834480b1744984b111202c00ec6129641a24058b984a031d02c00536018e8162e0f8f584a0d8802c0028601836160b6a0f584a0a1202400906018347438000f584a03050907800601834740b0043d8060d120016a3d61289016000fbfd8070e1d02c001f6
  | 6, 1, 3 => 0x196074260580184a03120e000c86018347415000f58060d8a818b40061280c880b001fd84a035e854001f601834c615000f58060d0a801763d6128881a210580184a038a02c001f612840480b0044d806061082c001f61280c1ad2468019e40d12054003d6068400c21058018000d0300046285
  | 6, 1, 4 => 0x12c101b030580184a2f080902a00612828740b000a184a591202c001f6018362e060580184a0d8a968002861280c400d030018060d3182c5c3d61280c480b8b07d84ac0080902a0065a23068240280181b1505800503d6018361c3a058018060a1d0181600601835602e118f584afc0698c16006
  | 6, 1, 5 => 0x18363a0b000f58060d8e02c003d61280c1b1b058018060d32890162e61280c9a3a058019ec0d12468003d6018d07406028018060d0302c00ae612ae01a2404801806f91d02c00eb612b7c1a248c8018060d2182c000861280c48150032184a03068e8b42e6019600c0b02801a30030681816006
  | 6, 1, 6 => 0x129e0d82404801a44030681816006019c81a060580184a032d834740061280c1a8205a1980663058003e3d600034480b0014144a341d0140028612c841a430580184a0306ac4160061b041600b000f5806b00008c3e3d6018902a003307d8060d9002c5c3d6018363e24058b9a3c030681816006
  | 6, 1, 7 => 0x12834480011a619e40d1202c003d61280c489d0007d9688c578901600668834860b000f581a248c802463d601834485a6a0f584a7812001821f612840480b0003d8060d120b846eb65a2301a241e00184a031d168001f6460344838002b98060d121685cb267680c0c0b0007d84a5d1d02c005c6
  | 6, 1, 8 => 0x80901613000f584a0312278001f612834743c000a197e0d0302c002861280c48006687d84a03068e8b40065a1b0480b0033984a030698cb4006018361299000f584a035e82c001f601834c60b000f58060d05801763d61281c1a060580184a03121a0001f6460344815002b984a0306ac000666
  | 6, 1, 9 => 0x1834742e118f58060d03168003d612a8420240a80184a0d1200046ff606a801600140f58060d05801c83d69200c1a0605801972031200046fd61280d47080580184a031202c00c861280c1a240aa558060d1d02cec3d6128bc20240580184a0d1d02c0062601835605a0034d97259328902a006
  | 6, 1, 10 => 0x1834480b17339a4e0d1202c003d612835d215000a1800032a090160050181816000f93984a0706890003161280e4c240580184a361202c001b61280c1a06058e58060d328905c23612af0d8240580191824058003eae60183416393f8f584a6c1202c00cf61296448001187d8060d9282c003d6
  | 6, 1, 11 => 0x6ca01600140f584a06058003e2861280c74003307d9180d1202c00ae6018340c0b002cd84a5906890002361280c480b4a87d86c101d02c003d6018e800230f8f584a20050901200612964ca3a0580184aed1205400ec612b5820240580184a780689098006018340c0b001d58060d74968003d6
  | 6, 1, 12 => 0x129e01ab00480180025080e8260055c9641a060580184a59069a41600601829600b000f58062405801e23d6128d820244e80184a0306ac02a2e61280c1b2b0580184a20068e8860065c80c1a9a0580186c030302c001f612ca9e4249480186c0d08018160066300c1a2405a558000306818b4005
  | 6, 1, 13 => 0x12ba416000f8a184a2405824001261280c1a630019984a030689016956018340c0b004c1a440d12054002869780c1a060580181a0b001fc503d6018400cdc0580184a031235c001f61280c1a0b004b984a0306818260061280d7a001187d8060d31800463d69680c1a06058018060d2d002583d6
  | 6, 1, 14 => 0x1280c1a3a059a984a031200046c865a164ca240580184a0358054001f6128bc20240008d9462405800503d61280c1b320580184a3412014009861280c1a0b1ccb184ac008090002365a00c1a9a0580184a36080913c0061280c48007507d84a03068e8006661280c1a0b1ccc5a006c1202c003d6
  | 6, 1, 15 => 0x18340c0b0017184a030689000ea612cd81a24004d5a68bc068902a006998344800330a184a24000c43e2861280d600b1707d8060d8a9685c3d65b230ca240580180e0d12168003d61280c1ab01c00196c2f080901600601834745a0034d806ac068e82a0060183474060592d806ac0698c2a006
  | 6, 2, 0 => 0x1296414240580184a0d12000622861280c1a0b258218060d8802c003d601c54b4000f8f581b0b05800503d61280c523a058019a2032201816006018340c0b004b184a341201400ff6018340c0b004c584a101202c0139601836100b000f584b3806cdc160065c80cca244e801992030689064006
  | 6, 2, 1 => 0x9f00c1a3a0580184b3d068902a0065f00e7824028018060d0302c00c569d80c1a3a058e581a242d0b8503d60000c1a060019944a0306be0b4006129641aad058019180d1200046ae692034480b170a184a0d058025828612bd41a247a0018060d7c02c003d6129641a24468018060d05802743d6
  | 6, 2, 2 => 0x1280e8a0b00511806ac0698c1600601828740b000f584a03068912a2361280c1a3a0a8b984a030689098006810340c0b000a184a030698c2a2e601834480ba18f58073c06818160065c80c483c003f584a0da1054002865c964ca240008d84a0da0c640123612d000e24028018060d058027e3d6
  | 6, 2, 3 => 0xc520605801406651202c5d4866480c1a24000f984a03a38900a0065c80cca2405a5584a101202c014665b194480b000a186c03068180023612168001f140f584a780509000c16019601a260580184aa1080900023601ab01a3a0580184a59120f0001f6128340c00118a1806340337016006
  | 6, 2, 4 => 0x12b441a430a8018060d0302c00b76018340c0b0026d9680d1d02c00ce612bb4480011bb181a242d000503d6110340c430580184a0d1d02c007161280c1a24002d58002506890980050183448156a0f5a760d1d02c002863c00c1a06048018060d8a82c00b3612835d200118a184a780682400e46
  | 6, 2, 5 => 0x5c80cca24003a984b3d0689016006129c8203a058018f00d74824003d62c83474060580184a0d1202c005065a2f01a240a80184af612468001f601ab01adc058018060d8a818160061281c1aa00580184af2068902a0061280c1ab0059d981b4b05800503d6a50344815000a184a0d1205401496
  | 6, 2, 6 => 0x189016d40f8f580624058b9fa1f61280cd8c71c0018007806818120051280c1a2a0580180624058b83eb265a230d8241c00184a030698c162e6128404815098018066508090162e612836840b000a184a0d8a82c00286068e81600040a18000306890640051280c400d001fd84a0306ac05c236
  | 6, 2, 7 => 0x1280c1a151c9fda000d8582c00b264780c1a060580184a03068911a956128d820b0058018060d8a800cc3d6018341600a68f59688c1202c00c861280c1b20058b984ad12182c001f61289232000fc8d84a0d5005400286019600c260580184a0306800627f61280c1a150039184a0306d30007f6
  | 6, 2, 8 => 0x128d8203a0a80184a070682c007f6128d820630a80184a0306890b4d46a9034480b0033d84a0305802a21f601834480ba80f584b27068902a00601835d215000f5a9e0306a681600601af01a060580180003068187000501834480ba70f5806ac068e800236018340c0b170f599207068902a006
  | 6, 2, 9 => 0x1280c1a0b005459720332ac01600600094480b0006d4060d58264003d601834ca0b000218000306818162e55c80e782402801806541202c0153612834740b001d184a0306c2532006068900066140f58060d94168003d6018344899173ad8c20d1d018160063c00c1a060008d8060d7482c5c3d6
  | 6, 2, 10 => 0x12ae01a248d0018060dac02c003d61280c1a062d00184a7803834740061280c1a150055d84a03068907895612c9c480b0007d84a0306d581600601834b4003f8f58060d120b8623d606d540c0b000a184a03068e816766128342a003f8a18000306890003e512840740b001d58060d1205401546
  | 6, 2, 11 => 0x1280c1b080a8018060d05800feb3603834480b170f584a0306ba4b400612c9c1a24058018068c1202c5c1f6018340023a68f584a036c89070006038344815000f597203328e82a006648902a000f8a18060d5802ca43d65c80cca630a80199203068180023680034485a002c984a03068e85c236
  | 6, 2, 12 => 0x12b441a430008d8b20d5802c003d61280c1af0058019688c0689000a26018340c0b0041599247068902a006018362a6f000f584a0d9402c0028612834480060a418060d12350463d61280c48007f07d8060d1202eb63d6129b0740b000a184a0b001fc3e286ad034480bac8f584a360818c16006
  | 6, 2, 13 => 0x1280c1a0b0055d84b00360901600601d701a060580184a0306968012c61280c1a0011aed81a240a8b8503d60389016000f8f58060d080180023668a0c1a43058018060d05802583d60183416050002184a030684c007f612bc81a240008d84a03052c016006018344800188f58060d0302c007f6
  | 6, 2, 14 => 0x128354000118a1848150007c503d603834480b000f584a030680046e46018340c00118f584b2712000461f612d00202409801972033298c16006018347499000f584a03050e82a00612a8c480b000a184a030518c2a006018362a15000f584a038402c001f61284048130008d84a035189016416
  | 6, 2, 15 => 0x68907600140f598c031d02c00c561280c1b08058018060d1d05400f761202c5c1f140f584a0dae85400286128d00ea0028018060d3185400f76068907000140f58003608018160051280c48180280184a0306c54b42e61280c1a060019984a0706890b400612b7c1424058018060d8a82c5c3d6
  | 6, 3, 0 => 0x12834485a170a1abe031202c001f65a2301a3a1c00184a03068e85400601836965a000f584a030682c013a61280c1a3a0022584a36080e8002361280c1a3a440019dc030682c007f61280c1ae90019981a240a800503d612c9c1a240008d84a03124a4015e601834740b290f58060d74800463d6
  | 6, 3, 1 => 0x12890b4000f8a184a03068e91a0061280c143a0480184b611202c00ec66480c1a15001fd8b20d1d02c003d61280c1a2405d0d8f00d123d0003d61f834480b000f58060d8a82c003d61280c1a0b004fd84a031481816006000940624001216c003068e8160067c8901600143ad84a03068e914006
  | 6, 3, 2 => 0x1ab01a060580184a0312594009361281c1a240019984a7874824001f601835d29a0a80184a0d4582c002861280c1a241900180e0d12000463d601d901a060580197203328e80023612836ba0b000a184a030682c016361280c68240012184a59068913a00612d882024058018060d4581816006
  | 6, 3, 3 => 0x1280c1a061c00184a651202c00716018340c9c058018060d94054003d66300df2240580184a0306da01600612836960b000a184a0d121680028623834480b000f584a03068902ad46129641a244f001806bf0302c001f6018344967000f584a0db302c00286129e01a060480184a360844016006
  | 6, 3, 4 => 0x1280c1a3a490018060d8a800463d61780c1a06058018060d1202ed43d61280c480b6a07d8060d0302c00db66000c1a060580184b271a0900a006018342a003f8f586c24058003a3d61280c1a3a05a1984a0d1202401696068905c23140f58060d9402c5c3d6128347409002418c20d1d02c003d6
  | 6, 3, 5 => 0x18901600090f584a101202c016e69980c1a242d001806580302c001f612964d8240580181a0605800102861280c1b150019984a030682c014d601db44800b60f58060d058b8fe3d6800344815002c9a5e593289016006129641a2405a5584a0d4d02c002861280c74940024d84a0db582c00286
  | 6, 3, 6 => 0x1cf01a242d00180606058003e93612dbc2024058019180d121a000ae6018340c0b0021d84a03069b816006018362a5a0034d84a0306890003e66300c0c0b0007d84a24001983e2861280c1a2405d39a000d1202c5cb260681a320b000a1848001187c503d61280c1a06058b9a940306a6816006
  | 6, 3, 7 => 0x9203448150033d84a0712054001f61280c1a15004b18060d1d02c017161280c1ab04c8018680712014003d63b83474060580184a0d12000cc2861280c480b0c0018060d581682a0061280c1b282d0018060d36018160061280c1b700580184a590689000ea601835600b173ad84a0306ba4162e6
  | 6, 3, 8 => 0x1281c1a240a80184a0306ac01652601a841a06058018060d1202c5d746018344879058b9a000d1202c00b268000c1a060580184a0306dcc1600601afc1a060008d84a441d02c002861280c1a5a001fd81a242d00050d361280c1a24170c5972030682c0008601834480bb90f58060d0302c00936
  | 6, 3, 9 => 0x1280c1b153780184a0306891a823612d0416000f8a184b2a790900a00601dd41a3a0580184b5a068901759601834cab0058b9a4824058003ecf601836ba15000f584a0706890162e6461b0480b002b984a03068e8164b65b00cca240a80184a0306800474d6018341600118218060d4882c003d6
  | 6, 3, 10 => 0x1834485a170f58060d1302c00086128801a3a0480184a0d120545c2861281c480b0007d84a360801816006018365000118f5a480306890162e61280c1a0b004b181a06058140028601cf01a24001998060da5854003d601834740b422cd84a5906ac016006112301a3a05801a7603068e82a006
  | 6, 3, 11 => 0x1a0900a00140f584a0d1d02c00986068900031330a184a59068e82a006128fc1a240a8018060d1d1682a006129641a630a80184a0306c542a00601834c65a0a80184a030682c017761289070000f8a18060d120c800f7601834740b173ad8060d125d8003d612835020b000a18060da582c5c3d6
  | 6, 3, 12 => 0x1836ba0b000f5806653482c015361280ef60b005e996c030681816006561841a3a05801af203068900066680034480011ac984a033609000a260000c1a060592d44a0306c54162e68380c1a06058018060dbc02c003d612c9c48050036d8062006818160061280c1a3a4c80184a241d8003e286
  | 6, 3, 13 => 0x1280c1b4b2d001806062182c001f612828480b0048d84a03069ec16006068907800140f58060d12168003d601834480bbe8f584b7c08090160069d80c1a3a0580184a0d12308002865a0cc1a240580184a3608090003165c80cca06058018060d0302c00d3601835160b000f584a24058b83e286
  | 6, 3, 14 => 0x128d84815000758060d120b8cc3d61280c1a3a005fda76030682c727f6129641a3a0580184a3f06890160061281c48001187d84a590698c160061280c1b15058018060d1d02c00086129841a3a0a8019720332ba416006128881a43058018060d328e8162e61280c1a24005f984a03068e816556
  | 6, 3, 15 => 0x5b00cca240008d8060d058001028601c841a060580186c1012168003d61280cd83a1c00184a7806824007f61289016000e9d5806ac0682c007f62c994480b000f584a101d2701600601835340b000f5a040306818002365c80cca24000c584a471202c001f61280c48002107d84a031202c821f6
  | 6, 4, 0 => 0x1641a060580144a0d1202c01836018344800330f584a03068a8012c601cf01a24058b984a03068e0007f61280c1b280a801a760d05800fe28601950ca24058018060d0302c00f761280c1a24c100184a2f080e816006c080c48150007d84ac0080e816006c000c1a060580184b360689000de6
  | 6, 4, 1 => 0x183474001182184a0306890176a61286820240580184a03068e8169f6018340c0b0980197265120540028601836aa060580184a035189070006000341600040a144a0d120b8462861280c1b28058b99722f08090160066480c1a240a8b984a61068e8160061289016006e8a18060da5800463d6
  | 6, 4, 2 => 0x1280c1a630ae2584a030685712bb6128371015000a18f00d120245c3d646034740b002b9806610681816006c380c1a060580184a030682c5c7f6018344851c30f584a59068e800236068181609000a18060da596800d361280c1a240061584a3f06890002361280c1b150008d84a101202c01846
  | 6, 4, 3 => 0x18801a3a0300181ab02d000503d6018344815170f584a0306890178c6018340c0b0062d8060dc502c003d6001841a060580144aa1080e816006018344838170f58060d1235da83d612bb4ba240580184a0d74824009061281c14240580197259328e8160065c8fcca24058018060d1200062f76
  | 6, 4, 4 => 0x128fc1a244680181a2405948503d612834c600188a184a0306a44160065a0340c0b000a184a030698c1789601834740b420f584a030682f12bb6128371a0b000a181a240a80050f76128d848001187580606058003eec61282874430580184a20068e800286129841a3a0008d9720d0302c00286
  | 6, 4, 5 => 0x1280c1a060592d84a7806a68120061280c1a2405e4584a78080902600601834483b000f584a0306a2c2a006648d820240a8018060d6381870006018344838000f581a2405800e23d61281c1a241e0018060d0302c00de601e431e0b000f584a0d1d0006228601994480b0063981a060580046286
  | 6, 4, 6 => 0x1280c1a0b0065984af2068e82a00612bc81a630a8018060d1d018163961283449950065184a0306de0160061291c6824028018060d94264003d6129b0480b0033984a0306d2c162e61280c1a242d0b984a0306ca0002361283448150064d8060d1216801926018355a060580184a360802c007f6
  | 6, 4, 7 => 0x12834483c000a18f0031a0340c0061280c1a242d00184a0306890177d61b040480b170f58060d03250160061d01816000f8a18060d0300046de6018372e0b000f581a2434000503d61280c1a8b0580186c1012054003d6460340c0b000a184a59328902a0065c80cca0b001fd84a24058003e626
  | 6, 4, 8 => 0x18340c5a0580184af2068e81600612bc81a630580184a0d2182c01306018344998000f58060d58000623d65a034480b0014184a03068905c666018340c0b003ad8060d0580010b361280c1a2a001fd84a0d0b090160069d80c1a06058018060d1d018260060809016003a8f584a0d1202c01936
  | 6, 4, 9 => 0x6891ae00140f59920306a082a00601834740b25821a76030682c012c61280c1a8b0008d80669058003e3d612840740b0980186c030682c0008612858480b001d584a03068e816736128d820242d0018d82405800503d612964ca240580184a59068181600601834485a1734d84a030689017996
  | 6, 4, 10 => 0x1280c1a2428e1984a6106818160061280d4a3a0580180620068e8003d6128d82c240580197265120f0002865c80cca242d0018060d1216800d36129641a24000c58060d05800112c601834485a000c599203068902a866018363e06058019720332a2c1600612b4488430580184a030682cab2c6
  | 6, 4, 11 => 0x128d820240019984a03068e0019b61b0404800118f584a59328900023601836960b290f59600b0007c503d6018340c0b0019984a0d120540071601834485a290f58060d0300046086cd00c1a06058018060d1d000623d61280c1a9a0008d8060d31800623d6018362a5a0a80184a7806890122e6
  | 6, 4, 12 => 0x128355a3c000a184a030682c019e6018355a0b000f58060d1202c5d9263c00c1a0b000218b20d12168003d61780c1a24058b984a0306890179d601994480b4ad4d84a0306e28160061280c1b4c0a8018060d0302c019c6018358e38000f584a03a082c001f60183448320a80196c593289016006
  | 6, 4, 13 => 0x6480c1a0b000218060d1d02c723d606818420b000a196c03328913c0061280c499f0007d84a108802c2600606c5c0c0b000a184a03068e94e0061280c1a3a05a99a000d1235c00b265c80cca240019984a03068e8168461280cd8e90580184a8c3609070006018340c0b0033996824058003ece6
  | 6, 4, 14 => 0x128bc480b000758060d1d04c003d61280c1a242d219a760306854007f601834480b430f584a1012054007561d02c001f140f58060d1d16800b361280c48380037581a2404801203d61280c1a822d0018060d03000466661280c1b4c058018060d4102c003d601834480b190019940d12168003d6
  | 6, 4, 15 => 0x18340c4905801a76030682c007f612840480b001d58060d41000463d61285820240580184a030689001a16128d82024058b984a0d1200046716018341600040f584a0d121a0002861280c1a3a002a184a03068e801a06978bc20240580197c03068181600601834200b000218060d1d018b4006
  | 6, 5, 0 => 0x128404800119d58b0770681816006000942c24058014072a12014003d6018344815290f586c030681826006018347451170f58060d1d0180066601835605a170f584a030689330006018341600041fd84a0306ac0003160000c1a0b000214060d12218463d61280c1a0b2a9fd99259068902a006
  | 6, 5, 1 => 0x1834745a170f584a030682c01a4612ac016000f8a184a0306890b45261280c1a3aa600184a200809026006018344815003dd8000306800460851280c400d1d00184a0310034c6006018801a10030018060d0368c160065c80c1a06058018060d58168003d6018340c0b2582184a07d109016006
  | 6, 5, 2 => 0x4a03068e82a39612e94202405801a80030681816006
  | 7, 0, 0 => 0x1280c1a630a80050e25018d04805000f5d9225068e8160014389406240aca4001f7129e1420d1202400e25018902a000fa4dd682501834740011b80c1a24058007af7700094060d638e000c2501834480018999c060d12000463d69b894060d31c0c2a0071280d180d3182c00e005a2301a241c0018060d1200062231eb894060d3609070007
  | 7, 0, 1 => 0x941ab00580050c250189016000fa41c002503834740b003095be0d1202c002871280c1a3a6e05400e250183420241e001c4a03069b04815003894060d1202c00c87128bc0624058003ee2517834202405801c4a03068e82a00143895f20d1202c002871280c480b0007db6e2501834485a003ddc4a0306c54b40b00389580031202c001f7
  | 7, 0, 2 => 0x12834480b000a1d6e251246416000f8a1c0025018355a0b003094060d1d02c001d712834740b000a19ee0306994485a000f5c002501834488d0032d04a0d1202c00ce75a00d1824058003ee001280c14240580180003068184c0b003094072a1202c001f712834ca240a80050e002c834480b000f5800b44603448150033184a03068902a007
  | 7, 0, 3 => 0x2e406651200046c2501834480b00649d682501836100b0038960003068902a007128bc060d1202c00e0306840740605801c4a030698c16005db894060d1202c00db701834480b098007ae256000c1a2405801c4ae801834480011b894ba2405814002871280c1a240a802a6e8c0689016001eac9c4ad1068e8860b003894066c1202c00ae7
  | 7, 0, 4 => 0xc1a3a2d0007ac25018e816000f8a1d688c0689016001eb894072a068901600712834203a0580050e2506890b40b000a1c4a031a028480b0038004a0d1d054002861280c1a240480120e03068e816001eacdc4a030689078001eb8946807068e816007000941a630a80050d2f129641a2405801c4a2201834740b003834480b04800503d7
  | 7, 0, 5 => 0x1834485a001987ae001280c1a3a058e58060d1d01816001eb800068c068181600601834480bd30007ae2503834480b02801c4a03068901600543894ca24058003e287002d11824058003ec25018e9b80b0007dc4a362c834480b0038004a03120f0001f612c00060d1202c5ce2501a841a240a801c1a240580051231eb80c1a24058bb0c3d7
  | 7, 0, 6 => 0xc1a3a0580166c001280c1a241e00186c03068e816001eb896000d08090160076300c1a2405802a6e256b00c1a2405801c4a0d1202c016c1438941a3a05800503d71280c1a3a058e4feeb92c834ca2405801c00031d01816000fb094060d3182c002871280c480b0007d26e250189016000fd4dc002501835040b003094060d31c0c16007
  | 7, 0, 7 => 0x12bd8060d120e000f4a01834ca2405801c060d121680a001eb89406240008c3edb71280d4224058003ee001280d5e240580184a0d120540a00143895420d08090160073c00c1ab0058007ae001280c1a2405a1984a0346034740011b80c1a240008c7af7700094740b0007c50c257b00c48150007de5e2501834489d0038004a0d1202400906
  | 7, 0, 8 => 0x18362ab0058007ae258000c1a2405801c4a031a034483c0038974e03068901600700094060d1d04c00c001280c14240008d8060d5863c16001eb895be030689000de7068901600140f564e001100c1a060580184adf0689000231438004a0312250009365c834480b000a07ae2501834480b0054dc4a3601834489d0038946c2f0809016007
  | 7, 0, 9 => 0x12834740b001fc50e251780c1a240008dc4a0306890b4f4003ad01a2405800503d79d894060d05800fee2501834480011b6dc4a0310034481500389406a1068901600701834480b7a0007ae257400c142405801c4ac001834480011b80c1a3a0302c007f70189016000fbb07aeb4460d01a2405801c00250698c160014309406240a800621f7
  | 7, 0, 10 => 0x5a00d180d1200046e2501ca81a240008dc4a03126a816000fb8941a2405800cc2875c89406f91202c00ec901835600b000f5c4a2405814001f143ad84a03068902a00701834480bd48007ae0306890a20b170f5c060d1202c00de1eb80c1a2405803503d7018d01a3a0302c00e0d1202c0023140f5d722501834743c003894ca101202c12007
  | 7, 0, 11 => 0x1280c1a060582400e250183744240a801c4a037482c12000fb894060d1202c013970000c1a066e02c00c258200c1a630a801d7225019944815003b184a0312000461f700095be0d12001bcc03068901600760f5d72c001994480b003894680d1d02c0028700094060d0580010c25068923200118a1c4a03d5834480b003800060d0302c00286
  | 7, 0, 12 => 0x1280f5a0d1202c00e2501834d8240008dc4bac068901600143894060d5802c001f701be41a240a8007ae25019741a3a05801c4a03068e800231438941a240008ed82871280c4024058003ee250183449aa05801c4a782c834480b003af84a0706890160071280c48001187d26e000183448d7000f584a0306890162e69b895ec031202c001f7
  | 7, 0, 13 => 0x18344815000f5d6e250189016000fb4dc4af6018344809003894062405800621f701be41a24058b87ae0306841600b000f5c4a03068901600d73800000d0302c002850000c1ab00a8007ac030689016e6000f5d6c250189016000fb8941a6512000462876480c1a651205400ec61280c1a240008dc4a07068901615003894060d1d37000237
  | 7, 0, 14 => 0x5b094060d1202c00e00128347400118a1800c901834741500300c1a24058b87aeb700324060d3185400c2501ebc1a241c001c4b0001834480011b894060d3282c007f701891280b0007c7ae25018801a2405801c4a035c0344815003800060d5802c5c3d60000c1a3a0300046c7801834740b000f5c4ad10183416003fb894060d1200047537
  | 7, 0, 15 => 0x1834480011b787ae2501834480b17565d7225018340c0b003894060d12264003d71280c1ab02d0007ae2501834480b00261d180d1202c00281eb80c1b151d02c003d75c80cca2405802a6e037c89016000f8f5c4bb00189016000fb89406a1068900023701834485a0a8007af0d01835600b000f5c4a03069a41600a9bb244a590689016007
  | 7, 1, 0 => 0x12836820b000a246ec901834740b000f5c4a03068e8420b003894060d1205400f771280c682402801b6e258c00c1a3a05801c002510034480900300c1a244a02c003d71280c1a2400199bce25068900023330a1c060d12168162e1eb894060a1202c009071280c1a24058028ce0001ac016000f8f584b0401834c60b0038004a03950900a006
  | 7, 1, 1 => 0x1890b40b0007c7ae03069944815000f5c00252c834481500337c060d1202c003d70000c1a242d05400c251202c2a000f8a1c4a0306818160011b894060d1202ca43d71280df20d1216800f1e1280c1a3a05801d722501835d20b003800060d1202c5ceb61280c1a3a058015ce037c834480b000f5d8c2501890160062b8941a2405ec400287
  | 7, 1, 2 => 0x5a095180d120e000e2501834485a003adc4a035c034480b003af84a0d1202c0028712bb4063a058003ee25d900c1a2405801e442501834740b0038941a24058e0002871280ce40d1d02c00e2501964480b0007dc00250183448990030004a0306ac0b40061280e8a0d05800fee251b080202405801c00250689016004c30941a240280046287
  | 7, 1, 3 => 0x128d01a240580130e00018347415000f584a031202c001f7bb800060d31854003d61283448150480050e030689016761ebadc4bb401834480b003894060d05814007f701836160b000f564e25018902a000fecdd722501834480018b8941a24058ec002875a094060d7482c00eb6128d8202405801d7c2523834480b00380c1a651202c5c3d7
  | 7, 1, 4 => 0xc1a3a058b87ac251b00c1ab005801c00250689016007fb094060d030981600700094060d1202ca4c030689016001ec49c4a590689016001eb894f003360901600701834203a058007ae25018801a240008dc060d1216b6c001eb89407b5068901600701afc1a3a0302c00e005c80c480b003f58060d1216816001eb894060d1223401537
  | 7, 1, 5 => 0x7a80c1a242d0007ae2501834745a000f5c4a0306e88480011b8946c030698c2a007128d01a2405801fee250189016130007de482501834740b0038941a101202c260075c89406651200046eb91281c1a2405801c4a030689016007bb800060d32890162e612a30ca101202c00eb61280c1a240008dc4abf068e816001438004a591202c001f6
  | 7, 1, 6 => 0x1be41a240008c7ae2501834ca242d001c4a24058003e2891b894060d1202c01b87018363e24058007ae03068902a05000f5d68254609016000fb80c1a651202c003d71280c1bb71200046e00129641a2405801800031d02c001f1eb4d04a0d1202c0028712b0006101202c00e250183420244f001c4a03080902b290038946c03068e82a007
  | 7, 1, 7 => 0x5a0941a241c00050eb901834485a000f5d7c039e034480b00380c1a24058145c3d7dd094060d1202c00e00018356000118f580003068902a0033337c060d12000463d712ee4060d1202c00eb9128344815000a1c0658068e80c0b0038940e0d1202c002371280c1a240580080eb41281c1a2405801c4a03460340c0b003ad1180d3609016007
  | 7, 1, 8 => 0x5f324060d1205400e25018902a000fbb1c4a03068e8160059b8004a035e82c001f6018344800118f5d6e0001834c60b000f584a031202c001f78b896800706890160071280c8a0d1202c00e256f80c1a2400199c060d12168003d593894060d1202c004271280c480b0007f66e2501834483c0054dc4a031d01816000fb894060d1d02c00757
  | 7, 1, 9 => 0x5c8947e0d1202c00e2501834481500379c002517840480b0030941a240a8004628712ed0060d1200046e2501835b2240a801c060d1d02c007f1eb8004a780689000c160009580101202c00c251b00c740b0007dd6825068902a001438946c0d080e8160071280c1a24058bb0ce001280c1a3a2d0018060d1202ca43d69b8004a033609070006
  | 7, 1, 10 => 0x1280c1a240a801d8e2532840480b000a1c068c0689016005738004a0306af4160061280c1a3a0580260f2f1280c1a3a05801c4a03080e9b80b003894060d121680066712cb4060d1d02c00e2501880142405801c4a22018340c0b00380c1a2405800cc3d70009406240580190cb9129641a3a05801c060d1216800231eb8004a03068913a006
  | 7, 1, 11 => 0x6480c480b0a8003ee2501834485a02801c4a36080901613003894f00306ac0160071280c1a240008deee2b01834480b000f5c4a0308090160049b8004a03068913c006128d8060d3182c00e25018341615001fdc4a0346034480018b894060d1202c01bb71280c0e240581400e5d068901600140f5c4a03a3834480b003ae44a24058003e287
  | 7, 1, 12 => 0x1280c1ae905801c8e250689016007e8a1c4a0306c55600b003894060d328900066712ec0060a1202c00e0046034480b002b984a0306819b80b003894060d5863c160071280c1a3a05800b8e03069944800118f5c00252c834480011b2e44a4706890160075c80c1a651d02c00e251202c00230f8a1c4a03068181600143eb0060d1202c003d7
  | 7, 1, 13 => 0x1280c48940a8003ee2501834480011909d6825068901600143895a203220e816007de094060d1202c00e2501834740b004b1d6825018344800213894f003068e82a0075a094060d1202c82e253c00c1a630a801c4a030689000232038940624058003eec7000940e240581400d5212834480b000a1c060d1202c00ce1eb894060d1d02c01317
  | 7, 1, 14 => 0x12a301a240a80050e25a0034480b000a1c4a340389016050038004a0d0302c002861280c1ab00a8007ae001280c1a3a001999922501835600b003895da031202c00ec700094060d1202d2ac25018344851058b9c0003068e800231eb09407bd068901600712d00060d1204c00e25068901200118a1c4a03068901600c7380172593289016006
  | 7, 1, 15 => 0x810941a3a0580050e78068901609000f5c4a03068912815003894060d12000622871280e780d1d02c00e2501835600b170f5c4a03068e80c0011b80c1a240008ccc3d7068901600140f55ce03068901615170f5c4a101202c0a001438006c0306818160060009542101202c00d0201834740605801c4a03068e8160062bd3c4a0306ba416007
  | 7, 2, 0 => 0x94060d5805400c2501834480b73001c4bbf01834480b003834480b0007c503d70189016150007c7ae0012bb4480b003b1800250183448005130946c03068e8002371280c1a0a1d02c00e001280c1a24003a984a0d126542a0014389406341d37016007000941ae90580050cc91280c1a3a0a801d922501834c615003894060d1200063be7
  | 7, 2, 1 => 0x941a24000c450c001280c1ab0058b984a032e994480b003894f003068e8120075f00c1a24058007ae250189001a81187dd7225068900023143ae59203068902a007129e0060d3182c00e25018344815003adc060d1202c70001eb894060d12014006671280d600b0007c7ae250183420b005801c060d1201400231ebae4073c0689016007
  | 7, 2, 2 => 0x8000c1ab0058007ae25018362a3a05801f782501834480011b89406f91202c001f75c894060d05800fee2501834203a0a801c4a0306890b4150038961a0306ac0160071289016000e87c50e250183420630a801f802501834480b00380c1a2405854003d71280c48001187dd8e253c034ca2404801c4a0306890162e75b894060d1d02c00b77
  | 7, 2, 3 => 0x1280c1a240008dd8e251b00c1b1005801c00253c0347409003094060d4102c00f770000d580d1d02c00c0306890b400140f5c4a0306890b40b17380df2101202c003d70183474062182c00e035f834740b000f5c4adf0189016000fb800060d8a968003d612b7c1a101202c00e2506893820b000a1e480d1202c00281ebad04a0d1200046287
  | 7, 2, 4 => 0x1280c4919058003ee25018363e240a801c0078018340c0b003095da0d1202c120071280c1a3a058b87ae2501834480b433ddc062405824001f1eb834202405824003d71280cb60d1202c00e251a0901605000a1eb40306890162e1eb894060d1d054003d71280c1a630a8007ae2501834ca241c001f842501834480b003b244a030698c16007
  | 7, 2, 5 => 0x1280c1a242d02c00e253c00c1a3a0008dc4a0306840c60b003ae4060d1202c5c3d71280c1a810581400e001280c1a15002ed968030689070001eb89407c3360901600700095e40d1205400c2501834ca24058b9c4af601834491a003ae4060d12054003d700034485a000a07ac2501af01a3a05801c0025018347438003094068c06a8016007
  | 7, 2, 6 => 0x19942024058007ae2506d54740b000a1c4a031a688480b0038004af6068923400612a301a240008c50e25018356000118f5c4a03068902a003338019203068181600612b44060d2182c00e36068901600140f5c4a031202c00c57638004a03068e8162e60183448150008c7ae25018347415001fdc060d1202c01231eb8941a24058f000287
  | 7, 2, 7 => 0x128ac060d1205400e2501835d20b0007dc060d5802c003d69b80c480b003f43e3d712bd4060d1216800e2501dbc1a2405801c4a0306891280011bc00060d1d02c003d77a80c1a24058007ae031202c001f1eac9c4adf0189000230fb894ba0d120540028712b7c1a101200046e2501834c60b000f5c060d1202c5c231eb8004a0306c7416006
  | 7, 2, 8 => 0x1280c1a240008dd6e001280c1a0b002ed84a031202c001fe23800060d08018160065c8941a241e00050eb91280c1a242d001c002579034480b003094060d1202c0a2e700094060d5800046c0012b441a4305801972030689016001eb8975803068902a0070000c1a2405b507ac256000cd82405801d722501835160b003b244a03068e800237
  | 7, 2, 9 => 0xc1a06058007ac25018900023b607dc4a0306840740011b894060d1216800237018344899000f5d6e251580c480b0007dc4b2701834480b0038004a101202c260061280c1a24058038ce2501834740b00415c4bc50183448150038019203068900031612974480b0007c50eb912834480b00189c4a031a0e816000fb894060d1205400ce7
  | 7, 2, 10 => 0x1280c1a2405a56a6f0201834740b000f5c060d12168160069b8004a030682c727f612834480b0017246e2503834480b0007df8e2501834480b003ad84a59068901600712834480b04800b8e25d600c480b0007dd9203068902a00143895180d1202c00ae7a000c1a24058007ae2501d701a3a05801c002506a8016001430004a030682c00e46
  | 7, 2, 11 => 0x1280c1b1f1200046e251b00c1a0605801c4a0d12054001f1438004a36080e8160061280c1adc05800fefc91280c1a2405801c4bac01834480b00380d7eac068e8160071280c1a240580390e78068901600140f5c002593834480b003094060d05800fe2871280c1a3a0008c7ae0001835d20b000f584aed4609016000fbae44a593289016007
  | 7, 2, 12 => 0xa5094060d7482c00e001283416003f8a184a3601835d20b0038004a030698c002369a094f00d1202400eb91280c1a2400199c4b271a034480b003800060d12000623d65f094060d1205400e00018340c0b001fd972030689000231eb8978a0306890160070181c1a24058007ae03068e816001eb4dc068c1202c001f1eb801920d1205400286
  | 7, 2, 13 => 0x18347443058007ae0d1202c0028678f5c4a5d06890002314380c1a24058b8503d7128d8060d1200062f341280c1a241c001c00070689016001eb0017203328e8160061280d7e0d1d05400e2501f281a2405801c060d1205400281eb894060d1202c2a2e7920941a240a80050ec9068901600140f5c4b3801835400b003ad84a03068913c007
  | 7, 2, 14 => 0x344815000a07ac256f834480b00241c68070689016001eb8940764068e8160071280c1b152d0007ae25018344815005a5c4a03950347415003897980d1202c002871280e540d3185400e2506840481504801c002501836100b003094060d1d22c1600712ca9e40d1205400f2212834480b000a1c4a0d1272c160014380c1a24058003a3d7
  | 7, 2, 15 => 0x1280c1a3a4e02c00e258000c1ab005801c4a030689000236738001a24058b8503d69a095780d1202c00e2576834480b000a1c0000018340c0011a8979a030689016007128d80e0d1202c00e2501afc740b0007dc002501836200b0032f84a0306890160071280d580d1d02c00e25d600c1a240008dc1a101202c00281ebc904a24058003e287
  | 7, 3, 0 => 0x1280c1a3a05801b6e256000c1a3a05801c4a0332840481500380c1a3a0302c0008712834480b000a0c4e001202c001f140f586c0306890b4001eb8946c0d12054002871280c1a242d00050e2506890b400140f5c0025018362a5a00300c1bce1202c003d71289016000f8a0eae00018362a0b000f5972253c0344809003894f0030681816007
  | 7, 3, 1 => 0x1280c480b0007e46e25a01e01a2404801c4a03068901600b4b894072a068e81600712834480b000a0eae2501ca81a6305801d7225018344838003ae44a0d1202c0071712a301a2405800b8e2501835413705801c4a2f01834740b003896b40306890162e7129e0060d7482c00e25953c81a2405801d68253c034480900389407ca0689000237
  | 7, 3, 2 => 0x94f00d7482400cb91280c1a24058b9c4a031d02c001f49b89406a31202c00ae7129e0060d1200062e251b09016000f8a1d722f01834480b0038941a240008c3e2875c894060d1205400e251b040480b0a801d688c06994480b0038004a0d121680028663094063a058003eec91280c1a0605801c4a0306994483c0038941a3a8c82c00287
  | 7, 3, 3 => 0xa50941a240580050e251b034480b000a1c4a24058003e282e38941a651d02c002871280c1a2405b507ae2593834480b0036dc4a03069b0740b0038941a240580051cf70000d7e0d0302c00cc91280c1ae905801c680d1202c00281eb80c1a240ac68003d7978941a240580050e2501834480b00611d7c2501834480011b80c1a651d01816007
  | 7, 3, 4 => 0x81094060d1d05400e2501835600b0034dd72033289016150038960003068e81600764894060d1200062e25018344800330a1c4a035f834740011b80cba0d1202c003d75a095780d1202c00e03068900023140f5c4a0306890162e11b8946807068900a0071280c1a100302c00e25a000c1a240a801d682506890160067baf972033289016007
  | 7, 3, 5 => 0xc1b28058007ad0001834480b002c9c4a0306893a00b003c001a24058007ab27998941a240580050eb446034480b02801cf00306890b4001eb8941a1012024002371280c1a06058007ae253c0344815000a1c4a031d02c001fbd389406a3068901600700094060d1202da8c001280c1ae90a80184a24058003ec514389406a1068e816007
  | 7, 3, 6 => 0xc1a0b001fc7ac25068e81605000a1c060d5802c003d75bad2000d1202c003d71280c1ae9058007ae25018342024000c5c4a0d1202c00c514380c1a2405c68003d70183474060581400e250181c1a240a801c00250689000661435484a030689016007648940e0d1202c00fd11280c1a2405801d69ac46034480b0038001a240008c503d6
  | 7, 3, 7 => 0x1280c1a240008fa6e25018340c0b001fdc4a360689000231438941a0a1202c00287648d8060d1205400e0306891320b000f5c060d5816816001eb80c1a24058007aae76480c1a242d0007ae030689016001ef49c01000689016005933244a0d120540028712d00060d1202c00e253c09016000f8a1c0122018344815003096780d1202c00287
  | 7, 3, 8 => 0x129e01a240580050e250183449950a801c060d1202c2a007bb802660306890006661280c1a240a8003af2201834480b000f5c4a0d12054002867b8940620068e8160075c8946c101202c00e253c00c1a2409801c4a0332840480011b894060d1202c0154712f54060d1202c00e001281c1a240a80184a030689000311eb8940624058003fd47
  | 7, 3, 9 => 0x998941a240008c50e25018d01ae905801c060d32ac016001eb8946c101202c002371283420240a80050e2503834480b000f5fac2501834480b003ae44a03328e81600764894480b0007c50eb4129b0480b000a1c4a34038344815003ad84a03068e816007128d01a240280050e251b00c1a0b001fdc060d1202c003dba3894060da082c00287
  | 7, 3, 10 => 0x9200c1a24058007af0001a301a2405801fb02503834480b003894060d05800ff2c71280c7443058003ee0001834485a170f584b401b040480b003894060d05800ff317004901a24058019ec25018344838000a1c00250389016000fb2d1180d1202c7000700094060d0580258dd701834480b000f5c002501834480018b00c1a1012168003d7
  | 7, 3, 11 => 0x12834480b000a19ee2501834480b170a1c4a0d1202c5c281eb8942024058003e28712d00060d1200046e00128902a000f8a18060d1d02c003d75b8004a030681800236128d00e24058003ee2576834480b001d5c6c03068902a001eb894060d1205401be71280c1a244682c00e008100c1a060580184a0d1205400281ebb244a470689016007
  | 7, 3, 12 => 0x129e01a240008c50ec93c00c1a240a801c013b01834740b0030004a0306ba400236000941a241d80050c03068e8b40b000f5c060d1202c00751eb894060d8a82c003d712f64060d1202c00e25068e81615000a1e042501834740011b8941a6305854002875c80cca240580046e005b00cca240580186c0306890162e1ebad172033289016007
  | 7, 3, 13 => 0x129e0060d05800fee250181c1a240008dd72590689016001eb894072a328902a0071280c1a3a05801eee0012834480b170a1a7603068e816003fb8d81a101202c003d701835600b028007ae0001836960b000f584b8001834740b003894b20d32890160070000c1a242d0007ac251202c001f140f5c4a0390834740b00389622031202c001f7
  | 7, 3, 14 => 0x128d8060d1216800e0306994740b000f5c4a0306f38480b003b24073c068901600700094b20d1d02c00c25ed834480b000a1c00251f834480b0030004a0306c54160060000c1a3a0580010c251a0344815000a1d7225018355a0b00389407da1202c001f712834480b0480120eb41280c1ac71c001e5e030689016001ebae44a03068911a007
  | 7, 3, 15 => 0x3c00c1a240a8007aec901af01a240a801c4a031205634000fb894060d12000461d7128344800118a19eec91280c1a0b001fdc4a0330834740b003e1c4a03068e8160071280d7e0d0302c00e2501be4480b0054dc4a0d1d02c1200143894065d068902a0071280c1b551d02c00e2501891280b0024dd9225068900023143894060d1224816007
  | 7, 4, 0 => 0x1280c1a3a0580316e25238d01a2405801c002530834740b00300c1a24058018a3d71280c1a2405803bae2501835d29a05801c00030689000661eb09407dc06890006671283420240008c50ec90183420240a801cf00306890162e1eb894072a328901600701835600b378007ae251a01c1a240008de66030689016001eb894b20d1202c0a007
  | 7, 4, 1 => 0x1280c68071201400e001289000230f8a186c030689000231eb80fbc0d1202c003d701835600b0a8007ae25068900023140f5c4a0306ca016001ebb24060d12054003d75c8941a3a0580050e2501834200b001fdc0025018342a003fb00e780d1202c003d701834740b028007ae00128d8480b0007597203068e80c0b003894f00d12024001f7
  | 7, 4, 2 => 0x12834740b0008c50e78018344809000f5d7203328901600143ad04a0d1d02c0028791094060d1205400e2501ca81a24000c5c060d1202c5d481eb894060d05800fe3d71280c480b8d0003ee0d1202c00281eb4dc4a030689070000fb80c1a3a0302c002371280d180a1202c00ec901834480b170f5c4a031d02c001f7638946c030689000667
  | 7, 4, 3 => 0xc1a240a8b87ac2501835600b003ade6625018344800333894400d1202c1200712ba01a240580050e03068e80c2605801c4a03068901600f038004a34038900a0069980c1a240008c7ae250189016000fab9c060d080902a001eb8004a0306ca01600612c001a240580164e253c00c1a242d001fbe2501834480b003894060d1d02c00de7
  | 7, 4, 4 => 0x1280c1a242d0b87ae25019741a240008dc4a0306891320b003894060d581681600764894060d1216800e252c834480b0a801d92030689016001eb80c1a242d02c2a00712f84060d1202c00e2501834496505801c4a0350835d20b003894680d120004628712b01180d1202c00e003c0344809000f597c252c834480b00380c1a101202c5c3d7
  | 7, 4, 5 => 0xc1a240a8007ac2501834480033789c4a039e0344805003895180d1d02c0028781094060d0302c00e2501f301a2405801e94253c0344809003894060d1205400757128d8f00d1202400e03068e81615000f5c002501836ba15003094060d1202c0174701834c60b0a8007ae035e034480b000f5c00030689070001eb4884a030689016007
  | 7, 4, 6 => 0x94060d121685ccb901835600b000f5c4a78018d01a3a003894062405f8c001f75b09406651202c00e2501834749405801c4bd701834480b0038946c0d080902a0071280c1a101216800f2f1280c1a241c001c4a78018344800333894060d32ac0160071280c1a3a0008dbce2546034d82405801e48250189016000fb9e0060d12000463d7
  | 7, 4, 7 => 0x6480c1a240008c7ae25f200c1a240a801c4a03068e8160075b894060da582c003d78000c1a242d0007ae00128d04805000a184a0306890b4001eb894060d328e82a00712834202405800eae2501834ca630a801e762501834740b003cbc5e03068901600797894060d1205400f4a1280c1a241c001c4a36018344838003ae44a59068902a007
  | 7, 4, 8 => 0x94060d1216800c2501f701a2405801e442501834480011b894060d1d168160071280c1a2405800eae2501834740b00021c002501835160b00300c1a3a0302c002871280cd824058e000eb901834ca240a801c002501836ba0b0030946c0306890162e764894060d12000cce2501834480b00799c060df289016001eb80c1ab005800463d7
  | 7, 4, 9 => 0x129641a240580046eb901834740b000f5c4be401834480b003ad04a59068901600712bd81a240a80050e2501cf01a240a801c4a0306c7c740b003800060d120b8463d61280c1a2405803cee2501834481500315e5e2501834480b003894060d08090006670183420240008c7ae2501835600b02801c002501836960b0030004a0d120f000286
  | 7, 4, 10 => 0x1280c1a3a05800cce25018344800119d5c060da582c003d69b80c1a3a05800463d7129e0060d1205400e0306890b4001eb4dd6825019b04838003b244a7806890120075c894060d1227400e001b040480b000f5992039503448150038004a5932890160061280c1a24001987ae00018340c0b0002184a360809016003ab8004a0306a6816006
  | 7, 4, 11 => 0x12e94060d1202c00fe81280c1a2405801c4a0306ac01615003cbc4a0306890002370000c1a242d001a6c2501cf01a2405801d72252c834480011be044a031202c001f764894060d120e000e251b03420240008dc0025018344800333094f00306890162e71280c480b003043ee2501835600b37801c4a03ee034480011bcbc4a360809016007
  | 7, 4, 12 => 0x1280c1a101202c5ce001280c1a240a8b980003068181605003094060d1d000466677c834480b000a07ae0306c54b40b000f5c4a0dd10901600143ae46c0332890160071280c1a244a001b6e25018344815170f5e5eb901994480b00389407e9068900023701835600b000a07ae03950344815000f5d922501834480b173894060d1d02c00ce7
  | 7, 4, 13 => 0x81094060d05800fee25018341615002edc002506890160038b094f034068901200712bc81a240585400ebe1280c1a3a05801c4a363c040480b00380e540d1202c003d75a094060d1200144e030689016001ee49c00030689000313330bc060d1202c003d71280c1a0b02801f4e030689016006d8f5c4a0306890002362b8941a101202c00cf7
  | 7, 4, 14 => 0x1280c1ab00580046e0350834480b000f5d922501834480011bccc060d1202c00f775c894060d3185400e2501f6c1a2405801c4a0d080e81609003ae44a0306ac016007648946c101202c00e25018d01a241c001c060d3609016001ebb58060d1202c003d701834740b000a07ae253c00c1a240008dc002501834483b003094060d1200047e27
  | 7, 4, 15 => 0x1280cca101d02c00e009d80c1a0b001fd84a030681816000438004a101202c007566480c1a240a801eee0306890162e1eb4dc4a3601834741300380c1a240a8007ad375cb2406651202c00eb901834ca241e001c6c03068e80c0b00380c1a240a800623d71280c1a241708c7ae00128d820240a80184a78740344809003ae44a03068e82a007
  | 7, 5, 0 => 0xc1ab02d0007ac2501834480b0044dc4b4001834740b003ad0f08c06890160071280c1a242d001a6e03068901600188f5d6c030689016001eb894062006840740071280c1a3ad182c00e0310034480b000f5d722501834c60b00380c1ae905824003d700000060d0580010a001280c1a241708d84a033609016001438946c101202c003d7
  | 7, 5, 1 => 0x128d820240008d99203068e80c0b0038d8060d5802c003d700094060d1d00062c00018340c0b0008d800030689016521eb0004a030698c0031664894060d1202d0ce00018344815003dd84a2f018344815003894060d3185400bb71280c1a240a801b6e001280c400d1d0019922501835040b00380172030681816006
  | 8, 0, 0 => 0x5a094060d1202c70008000941a248c82c002871280c1a651202c00288002d0068c06890160075c894060d1202c2a0081280d180d1202c0a00800094072a0689016007000004a031a0900a006128ac068c0689016008000945e0306890160075f2e44a03068901600800094060d1202c00db7000958003068901600700094060d1205652007000004a03050901600600094068c068e816007
  | 8, 0, 1 => 0x94060d1202c0093700094060d1202c01537000941a651202c0028700001688c0689016006003184a03068901600700094060d1d3701600700094060d3609016007000004a03068907800600094060d1d02c00287000940624058003e937128d8060d1202c2600812c00060d1202c003d81280c1a24058003eec81280c680d1202c00db8003184a031202c001f712eb0068c0689016008
  | 8, 0, 2 => 0x1280c1a24058007ad38000941a2405814002871280d180d1202c2a0085a094060d1202c1200800094060d12054003175b094060d08090160081280c400d08090160081280c1a2405814002880009406a106890160075c894060d1202c12008000004a0d1d02c0028600095ec03068902a00764894060dd109016008000960003068901600700000060d1d0181600600094060d1202e52007
  | 8, 0, 3 => 0xc1a242d02c003d7000941a2405854002870000c1a24058007aeb700000060d5802c003d60000df20d1202c003d71280c1a24058540028800094060dd109016007002e44a03328901600700094060d1202c00d3700094060d1202c003175c894060d1202c00238002d84a0306890160075a2e44a030689016008000940620068901600764894060d1202c00f7800094060d7482c12007
  | 8, 0, 4 => 0x5a094060d1202c00288000946c03068e81600700094060d1d018160075c894060d1202c00288128d8060d328901600800000060d1d02c003d6000941a24058240028700094060d1202c260070000c1a651202c003d7000004a5906890160061280d180d1202c002381280c1a2405800512385a094068c068901600800094060d1202c00f7791094060d1202c0a0085c894068c0689016008
  | 8, 0, 5 => 0x64894060d32890160080000c1a2405854003d700094f003068e816007129e0060d328901600800094060d1202c00ec700094060d1202f5200700094060d1202c00de700094060d1202c01a87000941a240580046287128d8060d1202c0a00800324060d1202c2a007002d04a0d1202c00287000940624058003eec7002e44a0d1202c002870000c1a2405814003d71280c1a240580046288
  | 8, 0, 6 => 0x4a03068e82a006000004a030698c2a00600094060d1202c00eb700094060d328902a007000004a0306ac01600600095be0306890160075a094060d1202c00ae8128d8060d1202c2a0081280c1a242d02c003d8129e0060d1202c0a008003244a03068e81600700094060d122501600700094060d1200046de71280c1a24058007aeb800095180d1202c0028700094060d5802c003d7
  | 8, 0, 7 => 0xc1a2405800463d700094060d1d02c007f797ae44a0306890160081280c1a2405814003d8129e0060d1202c2a0081280c680d3289016008000004a030698c1600600095be030689000237002e4060d1202c003d700094060d8f8901600700094060d120540a00700094060d1d02c003d71280c1a651202c003d864894060d1202c0a00800094060d080e81600700094060d1216816007
  | 8, 0, 8 => 0x1280c1a24058003e2881280c1a101202c2a008000004a03068e800236129e0060d1202c1200800094060d1202c00ce712d006c030689016008000000003068181600500094060d32890002370009758030689016007128d8060d1202c002389a094f003068901600864894060d1202c2a0085f3244a03068901600800094ba0d1202c002875c8946c03068901600800094060d1202c00667
  | 8, 0, 9 => 0x64894060d1202c00238000941a101202c120070009406bf068e8160075cb244a0306890160080000c1a2405800503d712d00f0030689016008129e0060d1202c002385a094f0030689016008002f84a03068901600700094060d1202c7000700094060d1201400237000941a24058003e2875c894f00306890160081280c1a2405854003d800094f00d1202c1200700094060d1200046667
  | 8, 0, 10 => 0x4a0306ba416006004084a03068e8160070009680030689016007000004a030681816006129e0060d1202c002881280c1a2405800463d800094066508090160075c894060d1202c003d8000946c0d1202c002871280c1a101202c0023800094060d1205400237002d04a0306890700075c894060d0809016008002e44a03068902a007000001a2405800503d6128d8060d1202c00288
  | 8, 0, 11 => 0x4a0d1205400286000946807068901600712ec0060d1202c0a0081280c1a2405800503d800094060d1202c001d7000941a240580050cf700094060d12054002871280c68070689016008003244a0d1202c002871280c1a240580050cf8000004a030689000316002e44a03068900023700094060706890160071280e540d1202c2a00864894060d1202c0028800094f00d1202c00287
  | 8, 0, 12 => 0x4a030682c007f6000004a0d1200046286000019203068902a006001e0060d1202c003d700094065d068901600700094060d12000462875a094060d360901600800094680d1202c00287978946c0306890160081280c680d1202c00288000004a24058003e286000d8060d1202c003d7000941a2405800503d7128d8060d1202c0075800000060d12168003d6000941a101202c00287
  | 8, 0, 13 => 0x4bc4a030689016007002e44a590689016007000946c0d0809016007000004a0306890b4006128d8060d1202c003d800094060d1202c00757128d8060d0809016008000946c03068902a00700094060d12168003d700000060d1202c5c3d60000c1a101202c003d700000060d12054003d6648946c030689016008004884a03068901600700324060d1202c003d7128d8f0030689016008
  | 8, 0, 14 => 0x64894060d1202c003d800094f00306890120071280c693c0689016008000946c03068900023764894060d0809016008003244a03068902a00700094073c068901600700094060d1d02c0a007129e0060d1202c003d800094060d1202c00c57000004a03068900066600000060d12000463d6004cc4a030689016007129e0060d080901600800094f003068902a00764894f0030689016008
  | 8, 0, 15 => 0x94060d12000463d7002e44a03068e81600700094060d0809000237003244a030689000237000004a0306890162e600094f0030689000237128d85e03068901600800094060d1d02c2a00700094060d3182c2a00700094060d1202c5c3d71280c1a101202c003d800094060d12054003d7129e006340689016008004cc4a03068900023700094060d080902a0071280c1a240580046de8
  | 8, 1, 0 => 0x1280d180d32890160081280c1a24058004666800094060d1d02c002370000c1a24058007ad37000004a360809016006
  | 9, 0, 0 => 0x94060d1200046c2501834480b000f5c4a0306840480b0038004a03068902a00664894060d1202c00e253c00c1a2405801c4a3601834480b003800060d1202c003d6000941a240580050c2501834480b000a1c4a0306890160011bae44a0306890160071280c1a240585400e2501834480b02801c002501834740b003094060d3289016007
  | 10, 0, 0 => 0x4a030689016006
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
  | 0, 0 => 0xfce9c00fdfef8e79f3ff020107a489000b8cc601840800000000fff9c00fffef8c71e3e2020106a7990220200021840800f4aa50
  | 0, 1 => 0x5b76fff47339fe7bf7ff0b55affcefe00fdfff8e799000020000a4891ddb8cc65fce9c00fdfef8a489000b8cc601860c00fdfef8
  | 0, 2 => 0xfce9dfffdfeffa4891dd0000050000000f48a40a489000b8cc6003163ff020107a489000b8cc60fce9c00fdfef8
  | 0, 3 => 0x3101ff020007bcc9800fcee7003163ff020107a4890000000000316200020100fce9c00fdfef81866ffffdffffa799022bacc62
  | 0, 4 => 0xfffffffffffffe48f200000100fffffff020107c71e3e2df0f865b76e2247339afffffffffffffe799000020000fce9dddfdfefd
  | 0, 5 => 0xffffe000201001840800fdfef8bce9dddfdfefd5b76e2247339affffe00fffff8bce9dddb8cc65fcefe00fdfff800063ff000107
  | 0, 6 => 0xfcefe00fdfff8ffffe00fffff8fff9c00fffef8fceffddfdfffdfff9c00020000a4891dd45329d5b76e22fffffa1840800f4aa50
  | 0, 7 => 0xfff9c00fffef85b76e22bacd620000000fdfef8a4891ddb8cc65a4891dd000005e79f3ffffcfe71860c00f4ba58a4891ddb8cc65
  | 0, 8 => 0xfff9c00fffef81860c00f4ba58fce9ddd000005fcefe00fdfff8e799000ffcee05b76e2247339a1840800f4aa505b76e00473398
  | 0, 9 => 0xe79f3ff02010703101ff020007fcefe22fdfffaa48f222b8cd621860c00fdfef8fce9dddfdfefde79f2000201005866fdd45339d
  | 0, 10 => 0x63ff000107e79f3ff0201071860c00f4aa50fcefe0000010003101ff0200071840800fcee70bcc99ddfdfefd00063fffdffff
  | 0, 11 => 0x1860c00fdfef8e79f3ff02311ffcefffffdffff0006200000100fce9dddb8cc65a4891ddfdfefdfff9c00fffef8fffffffffffff
  | 0, 12 => 0x1866fff00311f5b76e22020102fcefe0000010003101ff020007e79f3ffdf0f8700063ff000107fff9c00fffef8fcefe00fdfff8
  | 0, 13 => 0x84081c0b8cc64c71e3ff0201071860c00fdfef8fcefe00fdfff81860c1dfdfef90000000fdcee0c71e3e2df0f86a4891ddb8cc65
  | 0, 14 => 0xfff9c00fffef81840800fdfef800001ff00000700063ff0001071860c00000000ffffe00fffff800063ff0001071860c00fdfef8
  | 0, 15 => 0x1860c00003018a48f222000102e48f200fdcfe0a4891ddb8cc65e79f3e20201061b70dfffffeffbcc99dd000005fff9dddfffefd
  | 1, 0 => 0x1840800f5bad800001dd0000051840800fdeef0fffffff020107c71e3e2df3f9ee79f3e2020106a4891ddb8cc65
  | 1, 1 => 0xffffe00fffff803101fffffeffa4891ddb8cc65fff9c00020000e79f3ffffcfe7bce9dddb8fc7d5b76e22470382a4891ddb8fc7d
  | 1, 2 => 0x5b76e2247339afce9dfffdfeff1840800f4aa50a7991ffbacc6700001dd000005a4891ffb8cc67c71e3e2bacd660006222000102
  | 1, 3 => 0x1840800f4aa50a4891ddb8cc65a4891ddb8cc65e79f200ffcfe01860c00fdfef8e79f3e2020106a4891ddfdfefd00063dd000105
  | 1, 4 => 0xa4891ddb8cc651840800f4ba58fcefe00fdfff8a489000b8cc60fcefe00fdfff85b76e2247339afcefe00fdfff8e79f3e2ffcfe6
  | 1, 5 => 0xfcefe00fdfff80000000000000e79f3ffffcfe7fffffff020107e79f3ffdf3f9f1860c00fdcee0ffffe22fffffa0316222020102
  | 1, 6 => 0x63ff000107fffffffffffff5b76e22020102fffffffffffff0000000fdcee00000000fdfef8e79f3e2fffffec71e3e2fffffe
  | 1, 7 => 0xffffffffffffffffffffffffffc71e3ffdf0f87fff9c00bacc601860c0020f078fff9c22fffefaffffffffffffffce9dddfdfefd
  | 1, 8 => 0xe79f3ffffcfe7fffffff02010703101ff020007c71e3e2fffffee79f3ffdf0f87a4891dd0000055b76fff47339fffffe00fffff8
  | 1, 9 => 0x63ff00010700063fffdffff5b76e22fffffaa4891ddb8cc65a4891ddfdfefdfce9c00fdfef8fffffffbacd6703101ff020007
  | 1, 10 => 0xa4891ddfdfefdffffe00fffff8fffffe20201061840800fdfef80000000b8cc60e79f3ffffcfe7fffffffffffff00063ff000107
  | 1, 11 => 0xffffe22fffffa5b70c0047329803101ff020007e48f200fdcfe00310022020002fff9c00bacc60fce9c00fdfef81860c1dfdfef9
  | 1, 12 => 0xe79f3e2020106a489000fdfef8bce9dddb8fc7d1860c1d003019a4891dd000005e79f3ffffcfe71860c00f4ba58e489000000000
  | 1, 13 => 0xe79f3ff020107fffffff02311ffff9dfffffeff03100000200000000000fdfef85b76e2247339ae79f3e2ffcfe6fff9ddd020005
  | 1, 14 => 0x453298fff9dddfffefdfff9dddfffefda489000fdfef8e79f3ffffcfe7fce9c00fdfef803101dd020005e79f3ffbacd67
  | 1, 15 => 0x3163ff0201075b76e2247339a03101fffffefffff9c00fffef81840800fcee701860c1d003019fcefe00fdfff8e79f3e2fffffe
  | 2, 0 => 0xfff9c00fffef8fcefe000001001866fff00311ffffffffffffffe799000df0e80fffffffffcfe7fcefe00fdfff8fff9c00fffef8
  | 2, 1 => 0xfdfef8e79f3ff020107fffffe2fffffec718000fffef8c71e3e2fffffec71e3e2ffcfe6e79f3ffffffffc71e3e2df0f86
  | 2, 2 => 0xe79f3ff0201071840800f4aa50e79f3ffffffffe79f3ff02010700001fffdfeff0000000fdfef8fff9dddfffefde79f3e2ffcfe6
  | 2, 3 => 0xfce9c00000000fffffffffcfe7e79f3e2ffcfe6e79f3ffffffffc71e3e2df0f86a489000000000a48f3ffb8cd67fffffffffcfe7
  | 2, 4 => 0xfff9c22fffefafcefe00fdfff8c71e3e2fffffefffffff02010700001dd000005fffffffbacd67fffffffffffffc71e3e2ffcfe6
  | 2, 5 => 0xfffffffffffff1860c00003018fffffffffffff1860c00000000bce9c00b8fc78fceffddfdfffda489000000000c71e3e2fffffe
  | 2, 6 => 0xe799000ffcee0ffffe22fffffa5b70c00020000ffffffffffffffffffff47339fe79f3ffffcfe71860c000030180000000000000
  | 2, 7 => 0x38e1c1d003019fffffff020107fff9c22fffefafceffdd000105fffffff02311f38e1c1d00000103101ff020007fffffe2fffffe
  | 2, 8 => 0xfceffddfdfffd00001ff000007fcefe00fdfff81860c000030181840800b8cc60c71e3ffdf0f87c71e3ffdf0f87fffffddfffffd
  | 2, 9 => 0xfffffffffcfe7e7bf7ff03118f431622247339abce9ddd00301dc71e3e2ffcfe6fffffffbacd6703163ff0201071840800fdfef8
  | 2, 10 => 0x1860c1d20f079c71e3e2df3f9ee79f3ffffcfe700000004532980000000000000fffffff02010738e1c0020f0781840800fdfef8
  | 2, 11 => 0xfffffff0201070310022020002e79f3e2df0f86fceffddb8cd651840800fdfef8fff9c00fffef81840800fdfef8e79f3e2ffcfe6
  | 2, 12 => 0xa4891ddfdfefdc71e3ff020107a7991ddbacc65fff9c00ffcee01860c00003018ffffe00fffff8fff9dfffffefffffffff020107
  | 2, 13 => 0xfcefe0000010000001dd000005ffffe22fffffa5866e00453398e79f3ffffcfe71840800fdfef80006222000102e79f3e2ffcfe6
  | 2, 14 => 0x1860c1d000001a4891ddfdfefdfffffff0201070000000fdfef8c71e3e2df0f86e7bf7ff0201070000000fdfef8c71e3e2df0f86
  | 2, 15 => 0x5b76e2247339a5b76e22fffffa1840800fdfef8ffffe22fffffae79f3ffffcfe703101ff020007fffffff47339fc71e3e2fffffe
  | 3, 0 => 0xfffffffffffff0000000b8cc605b76e2247339a00001ff00000700063ff000107a4891ddb8cc65fffffff020107fff9c00fffef8
  | 3, 1 => 0xc40e200fdfff80000000000000c71e3e2df0f861840800f4aa500000000003018c71e3e2fffffe1860c00f4fa78e79f3e2df0f86
  | 3, 2 => 0xc71e3e2fffffe1860c00003018a48f3ff00010700001dd00000500063dd0001050000000fdfef81840800f5bad8fffffe2fffffe
  | 3, 3 => 0xa4891dd0000051860c1d0030191840800f4aa501866ffffdffff1860c00003018fffffffffffff1840800f4aa50a4891ddfdfefd
  | 3, 4 => 0xfff9dddfffefda489000b8cc60ffffe00bacd601860c1d003019e489000fdcee0fcefe00b8cd605b76e2247339a4316222ffcfe2
  | 3, 5 => 0xfceffddfdfffd03163ff020107fceffddfdfffdfff9dddbacc65fceffddfdfffda7991ff020007a489000b8cc605b76fff47339f
  | 3, 6 => 0xfcefe00453398a489000fdfef8fcefe00fdfff8ffffe2202010200001dd000005fff9c00fffef8a48f200b8cd60fff9c00fffef8
  | 3, 7 => 0xfffffddfffffd5866e00fdfff8fcefe00b8cd60fffffff47339f0006222fdfffafffffff020107fff9dddfffefd0000000000000
  | 3, 8 => 0xfffffffffffff5b76fff020107fff9c00fffef80000000000000fceffddfdfffdfffffffffffffa48f3ffb8cd67fffffff020107
  | 3, 9 => 0x63ff000107fce9c00fdfef8ffffe00fffff8fceffff000107a48f3ddb8cd65ffffe00fffff8fffffff020107031002247329a
  | 3, 10 => 0xfff9c00fffef8ffffffffffffffffffddfffffd03100000200005860c004532980000000b8cc60fffffffbacd67a7991ffbacc67
  | 3, 11 => 0xfffffffbacd67fcefe00fdfff80000022000002ffffe22fffffafcefffffdfffffff9c00020000fffffdd020105fffffffffffff
  | 3, 12 => 0x310022020002fce9c00fdfef8fffffddfffffda4891ddb8cc655866e00000100fffffddbacd6503101ff020007
  | 3, 13 => 0xfff9c00fffef8fffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe80110f8c000ff8f1fce00000a80d088a00c60f942864e00000fff0110fff000d70e1e0c00000a97d0abbff007f942864f4aa50
  | 0, 1 => 0x5172e6747339f06bd79b0b55aff80fe88e00ff8ff80f13e00fffae8d1dcb8cc65f80d088e00c60ae80110b8c0000070e031fffff
  | 0, 2 => 0xf902064e00000f800067e00007ae8d1dca00000f902064f48a40ae8d198b8cc6007f2f771ff39fae8d198b8c000f800000e00000
  | 0, 3 => 0x7f01771ff007ffcf9fcfcee7007fffff1fffffae8d198a0000007fff981ffff8fe8d198f8cc60007f0ec1ff000a97d0aba73c62
  | 0, 4 => 0xff8f1fce00000f80f088e00000fffffffe00000d70e1e0df0f865172e2347339affff1fcfff000ff80110e00000fe8d1dcf8cc65
  | 0, 5 => 0xfffff98e00000f942864ffffffae8dfdcb8cffd5102e2047039afffff98e00ff8aefdfdfb8cc65f80f088e00000000feef000fff
  | 0, 6 => 0xf80fe8be00ff8fffff98fffff8fff0113fff007fe8ffdcf8cffdfff0110e00fffae8d1dca7339a5172e235ffffff942e67f4afff
  | 0, 7 => 0xfff0110fff0075172e2358cc6500000001fffffae8d1dca00c60ae8d1dca00c65ff8f1fcffcfe7f972e67f4ba58ae8d1dcb8c000
  | 0, 8 => 0xfff0110f8c000f942e64f4aa58fe8d1dce00000f80f088e00fe0ff80110ffc0005172e23473000f942864f4afff5172e00473398
  | 0, 9 => 0xffff1fffff0070780174000000f80feabe00ffaae82f33b8c39af972e67fffffff800044e00005ff8f198e000005682f5458c39d
  | 0, 10 => 0x7feef1fffffff0f1ece00000f972e67f4aa50f80fe88fff00707f0f771ff01ff942864fcee75ffcf9fcffffff000feef1ff000
  | 0, 11 => 0xe00000ff8ff8f1fce03018f80feefe00fff000fe88000ff8fe8d1dcf8cc65ae8d1dcbffffffff0110e00000ff8fffce00ff8
  | 0, 12 => 0x7f0ec003fe75172e23400000f80fe88e0000007f01741ff000ff8f1fcff0f86000feef000ff8ff80110ffc000f87fe8bffffff
  | 0, 13 => 0x860c1c098cc65d78e1f4c00000f972864fffa50f80fe88e0000000f0e171ffffff902064ffcfe7d70e1e0dfff87ae8d1dcb8cfff
  | 0, 14 => 0xff80110e00000f942864f4aff80000067000007000feec000ffff972e67e00000ff8ff98ffcff8000feef1ffffff942e64f4aff8
  | 0, 15 => 0x70e03003018ae82f33a00ffff87f08be03fe0aefd1dfbffc67ff8f1f8e0000007f0f771fffffffcf9fce00000fffd1dcfffc65
  | 1, 0 => 0xe03000ffff942864f7bbda068d1dc18cc65f942864ffeff7ffff1fce00000d70e1e0df3f9eff0f1e8e00000ae8d1dcb80c64
  | 1, 1 => 0xffff198fff00007f0177000ff8ae8d1dcbffc67fff0110e00000ff8f1fce00fe0aefd1dcb8fc655172e23470382ae8d1dcb8fc7d
  | 1, 2 => 0x5172020473000f800067e00000f942864fffa57affd1ffbffc67068015418c005ae8d1ffb8cc67d70e1e0d8cc650002e2300039a
  | 1, 3 => 0xf942e67f4aa58ae8d1dca00000ae8d1dcb8cc60ff8f198ffcfe000700001ff000ff8e1f0e00000ae8d1dcb8cffd000fecc000ffd
  | 1, 4 => 0xaefd1dfb8fc65f942864f4ba58f80fe88e00fe0ae8d198a00c60f80fe88e00fff5172e23473ffffe8ff98f8cff8ff0f1e8ff0fe6
  | 1, 5 => 0xf80fe88e00c600000000000fffff8f1fcff0fe6ff8fffce00000ff8f1fcff3f9e0070e031fcfe7f972e23e7339a0172e2307339a
  | 1, 6 => 0xf0ec000fe7fffffffe000005172e2340039affffffffff00000000001fcfe700000001ff000ff8e1f0ffffffd70e1e0dfffff
  | 1, 7 => 0xff8fffcffcfffffffffff8cffdd78e1f4dfcf87fff0110f8c0000070e0300f079fff0133fff000fffffffe00ff8fe8d1dce00000
  | 1, 8 => 0xff8f1fcffcf86ffffffffff00707f0177000000d70e1e0dfcfffff8f1fcffcf87ae8d1dcb8c005517feef473ffffffff98fff000
  | 1, 9 => 0xfeef000000000feef1fffff5172e23473ffaae8d1dcbfffffae8d1dca00ff8fe80110fff000ffffffff8cc6507f01771ff000
  | 1, 10 => 0xae8d1dcbffc65fffff98fffffffffe1f0e00000f942864fffa50000000018cc65ff8f1fcffffe7ffff1fcffffe7000f0ec000000
  | 1, 11 => 0xfff2f33fff39a517000047300007f01771ffffff80f088e00fe00170023073002fffd198e00c60f80d088e000000071e0f1fffff
  | 1, 12 => 0xff0e1e0e00000ae80110bfffffae8dfdcb8cc7d0071e0f003079ae8d1dca00fffff0f1ecff0fe7f972864f4ba50f800000e00000
  | 1, 13 => 0xff8f1fce00fe7fffffffe00018fff0177fff00707f01101ff0000000000000ff85172e23400398ff8e1f0ffcf86fffd1dce00000
  | 1, 14 => 0x7339afffd1dcfff000fffd1dcffffffae80110bff000ff8f1fcffcfe0fe80110e0000007f01541ff005ff8f1fce00c60
  | 1, 15 => 0x17feef073fff5172e235ff39f07f01771fffffff80110ff0000f942864f4ae7000f0e1700f019f80fe88ffffffff8e1f0ffff86
  | 2, 0 => 0xfff0f13fffffff94feece00000007feef003fffffff1fcffff86ff80110ff0000fffffffffcfe7fe8ff98e00ff8fff0110ffffff
  | 2, 1 => 0xe031fffffffff1ffe00000fffe1f0ffffffd700100dff000d70e1e0dfff86d70e1e0dfcf86ff8f1fcffcfffd70e1e0df0fff
  | 2, 2 => 0xff8ffffe00fffffc2974fcea50ff8f1fcffffffff8f1fcffc00700000671fffff0000000000000fff0154fff005ff8f1f8ffcfe6
  | 2, 3 => 0xf800000e00000fffffffe00fe0ff0e1e0ff0f86ff8f1fcffffe7d70e1e0df0f87ae80110a00000ae8ffffb8cfffffff1fcffcfe7
  | 2, 4 => 0xfff0133fff002f80fe88e00ffad70e1e0dfffe7fffffffe00fff000d0cc000c65fffffffe00c60ff8f1fcffcfe7ff0e1e4ffcfe7
  | 2, 5 => 0xffffffffffff80070e03000018ffffffcffffff0070e03000000aef0f13b8f018fe8ffdce00ff8a80d088a00000d70e1e0df0ffe
  | 2, 6 => 0xff00100ff0000fff2f33fff0005170000400000ffffffffffc65fffffffe7339aff8f1fce0000000700000030000000e03000018
  | 2, 7 => 0x28f1e1f203018fffffffe00018fff0133fff007fe8ffdce00000fffffffe0301828f1e1f20f0010170067073007ffff1f8ffffe6
  | 2, 8 => 0xfe8ffdcf8c00000000671ff007f87fe8be03ff80000e00000018f942864f8cc65d70f1ecdf0f86d70f1ecdf0fe7fffffdcfffffd
  | 2, 9 => 0xfffffffffcf8606bd79b03118a510202047339aaefdfdfa03018d70e1e0dfcfe7ffffffff8c000017feef1ffffff802800e00ff8
  | 2, 10 => 0xf0e1700f079d70e1e0df3fffff8ffffffcfff00000001ff39f00000001ff007fffffffe00ff82871e0b203078f942864f4aa50
  | 2, 11 => 0xffffffff8c00001700231ff007ff0f1e8ff0f86fe8ffdcf8cc65f942864e00ff8fff2974fffffff940000fff000ff8e1f0ffcfe7
  | 2, 12 => 0xae8d1dcbff000d70f1ecc00000affd1dcbffc65fff0110ffc0000070e031ff01ffffff98e00000fff0177fff000ffffffce00000
  | 2, 13 => 0xfe8ff98e000000000044000005f97feabe73ffa5002e00400398ff8f1fcffc000f942864fffe750002e23000fffff0f1e8ff0000
  | 2, 14 => 0x71e0f000000ae8d1dcb8cc65ff8f1fce0000000000001ffff8d70e1e0dfffff06bd79b0b500700000001fffe7d70e1e0df3f86
  | 2, 15 => 0x51720204733825172e235ff000f942864fffff8fffffbbfffffaffff1ffffffe707801741fc007fffffffe00398d70e1e0dffffe
  | 3, 0 => 0xfffffffffffe7a800044b8cc655172e234733980000067000000000feef000ffdae8d1dcb8cc67ffffffff8c005fff0f13fff018
  | 3, 1 => 0xd00e080c00ff800000001fffffd70f1e8df0fe6f942864f4abda0000000003018d70e1e0c00ff8f972e67f4fa79ff8e1f0ff0f86
  | 3, 2 => 0xd70e1e0df0f860070e0300f019ae8ffffa00fff000d0cc000000000fecc000ff8000000018cffdf942864f7bfffff0ffe8ffffff
  | 3, 3 => 0xae8d1dcb8c0000070e07003019f942864f4aa57007feef1fffff0070e03003079ffffffcfffff8f942864ffffffae8d1dcbffffd
  | 3, 4 => 0xfffd1dcfffc60a80d088b8cc65fffff98f8cc6000f1e1f00f079f800000e00000f80fe88e00c605172e2340000051020205fcfe7
  | 3, 5 => 0xfe8ffdcf8cff807fffff000000fe8ffdcfffffffffd1dcf8cc65f80fecce00ffdaffd1ffa00000a800000a0000057f2f775ff39f
  | 3, 6 => 0xf80fe88e00398a80d088a00ff8f80fe88e73ffafff2f33e000000680154000000fff0110fffff8a80fe88a00ff8fffd198fffc60
  | 3, 7 => 0xfffffdcfffc655002e00400ff8fe8ff98f8c000fffffffe730000002e231ffffffffffffe00c65fffd1dcf8cc65000000000039a
  | 3, 8 => 0xffffffff8cc6557f2f77400000fffd198fff000068011018c000fe8ffdcf8cc65ffffffffffc60ae8ffffb8cc65fffffffe73002
  | 3, 9 => 0xfeef000c65f800000fffffffffff98f8cff8f80feefe00000ae8ffdcb8cffdf97fe88e73ff8fffffffe00007017002307339a
  | 3, 10 => 0xfff0110fffc65ffffffffffffdfffffdcfff00007f01100000005000000400000000000018c000ffffffff8cc60affd1ffb8cc65
  | 3, 11 => 0xfffffffe00000f80fe88fffff80000023000002f97feabe00ff8f80feefe00ff8fff0110fff000fffffdce00000ffffffff8c000
  | 3, 12 => 0x70170023000000f800000fff000fffffdcfffff8ae80154b8c0055002e00400000fffffdcf8cc6507f017718c005
  | 3, 13 => 0xf970000e73000fffffffe00c60
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 490 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 490 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 490 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 490 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 352
  | 6 => 2027
  | 7 => 2489
  | 8 => 489
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd8187e6844f4251823499d4c
  | 5, 0 => 0x16e5e2dd1676649a1670ba261646869a1627ee0f15de4f9b1574234e156fb6ae146811f5140daf0f133af7dc12cb7b68126976ec114f5955111f256f0fe8d0950fdbfba00fa146640f8400580f8159ff0f6a9e3a0e9b9eae0e5641540e4743d40e0ba7900df1fd050def488c0d432ab30d293e380c41c2060beb35590bafa4db0b5a88620afe5bcb0a88cd10094adc5f0884c164087959ea08215ea207e5f503077174bb0745602e06f2bba706a448800670237c05a8ab2003e02ca103b6f9a703b3d73403af929803510d6702f6151102e6296402bec82102ac09e6025c024f023e5b4401d856aa01adc3e0016a01ee0157106a0141e4b8013b9fd7013206bc
  | 5, 1 => 0x38f4858b384f63d5372db2cb36baac093683536836527a20351dbc5e33269ba132d77f8f30ecc21f3093b5373038e4db2fc2b3222f608b342e15502e2e052d612dcf14c02d0596e22c4b6b512c48d1f82bba6b3e2b2c10ba2ad546a22ac5cb4d2993c7e3296eb6912916f7832674666826138fc4258ab46d2574b9f824ca644224c6e62a24891294247ed7f8232d760b2327c471230a353b22cb42b22227d6592211354721f00e6d21837e7620931e8d208699662083d9dd1f864e611eef509c1eb0ee0e1e5e1d161da5a9151cb3cfe11c227c031bff6c331b32f2631aeb2bfd1ac534a31ab947eb1a5110ec1a4e0d811a13a77a19fe8df9195fdcb918302bb4
  | 5, 2 => 0x5bb9e9785b4e96185ab673335a2058675a1381a1596c17525897e5125791d0915713e3bf570b8e0656e68820559f2dee54e4ce665486e33054526e7d53c31c4e52b8cc8c518a17a55116193a50687c5d505a1a5b4efff4304ef15f314e6d6af54cdbca234cc6ce1d4c57e5e24c577a7b4bb479894abf73044a1fc1bd4996fc704914500848867cb047e4468247ae3f0f47388872470de03946d30c6c46ab002d4639a67e45b9f08344e4ce7044e0ce2e4451d7d343c45ac1436716f741dd2b5841582ed94148830140f915054048738c40476e31400d6cd63c6aade63c63cfb73bffb3313be466bb3bdfb1423bd0f53f3afd34243ab6d7a83a7a89a238f7416a
  | 5, 3 => 0x8b6e89908a433f1989edb5dd89529ab487646afb86ec6c978628d7a485f9a0de85d4e25985c43ca585b51fc7852f1b9184e0a89f84c1187c82c7fa768231019c81ffb18b819681117eb3391a7e5bb8077c6a1c557c43f6c27ae544ed79729c1a78bc7f307854786d77e6e17077411aa8771455e3757908d675175b0374f3704a7253617b718f8e7d7178c0be714b2d2c70c52ba26f7e9a656f4573046f25905b6eb1b33b6eac7e2a6e65ec836b5ffe7a6b41843c6942914d68de944068a559af689a5105688e6d2068073ca365c3581765667d396528f3556503ab6f64c1de06649457cd646423e762bea8fe62275851619b8007617bca80603ffd9c5c930bcd
  | 5, 4 => 0xd9808fd9d8fa1e3fd3b2a5efd38ac6c4d245b5f5d10b38cecfe2c5f9cf882907cd22a65bc92c518cc746ba5bc22ab836c08b23dbbe431f66bd718d21bc5cb045bbeb4a37bb91c62bbaa17126ba2a32bdb84f6250b6aa2b43b3fd8eceb29831d2b05be08eafae67c0ae1211f2adfd494eac702723ab56098ca6b64b3ea41df610a36403c0a1a054b5a00b9ce99fc2692e9ebd290b9c3e020a9b1072f79a3db2ff9a2acd5a97dc343497a54435970959399457e3699407bd8c93d73031939aee019374869392e0a80292acdc96927d715f920e4a4a920cd80291c9fd0691026adf90567af88f4a95988f2965338e6b29c28dfbd6208ca13a038c1450588b92268f
  | 5, 5 => 0xfe9b0804fde1a96efbe816c8fa2c999af5e53511f274f20bf2691f12f24a99edf19bcfb6f1564a5ef108af9befd7324ced6fcbd2ecf96c08ec35840ceb5c61b7e7b835ace77ebb25e6e44604e51a75ede50efb7ee2b51ed6e178c7ade027ab9cdfbf749ddf594ed0de478323dd6e60cedc1b8cbcdb1547a5da273404d9f94ecb
  | 6, 0 => 0x68c05510668b59a066270b9065c533f063a8d50060b494d05e5b31305e561b005a0adf1057d2ab105741486055c790a054bb089054121880527594204ffb3ce04ee7a1404eb463a04c5612304c558b304b2d55204a8954904a61849047d6d900449f9ec03feb4f503fa04eb03c827bc03b16ca503ac956c038a9b9f036afc0203670a1703617ec503186e34031125ad02ff013e02faa7f602d477000286c16f0273842a0271ffac0269fd29026868ba02416415021cf20901fbdd8301f01d440170ca3b015e0019014c9505014698de0141658c0118d6b5010b86c100f5c91a00e27f9e00e17ae500bf6a56009f66570097226f00765fdd000e4b8000036d52
  | 6, 1 => 0xc03d05c0c02b43b0bd7bc940bcd5c810ba9f6880ba157610b8f56550b31e65f0b1cf1a30aeee6700ac1b5020aba478d0ab9356c0a9d22490a73a5120a5bdce70a4e2a240a4a33d30a3f373a0a29539b0a1cdbac0a08133509f37bb509c0c7a709b8ea7609a890aa09a0ecc4099d719509991489099747560993b994099386160904d97f08f679d708bf03f4087c02970875d80a0871501e08607b0f084ac4b4083c30be0838c35f0813f75907efc77607d9735107d2609907c6ed1807ac866807abc05a07ab44c9078d42b3074d3830074ba63f073607770710f103070b08e506eabaa906d1e2cf06c0306b06b470c406a3543f06a2d1e6069ee2d40697c351
  | 6, 2 => 0x113cf11f1128aff4111ec115111b1b1a11066f1d10fef14810f920b410eaf7f810d61b7410cf875810a382ad1079742a10776144107697ed104a08ea10489394103f459b10306157100420670fdeb8f70fc82a580faee2ce0f9fd6530f9b5e460f79f3310f379f540f298ece0f20f77d0f1a235e0f102efc0f0e37f70f0663670ead131b0e98fa820e89d7260e875d6e0e46ad010e2f35750de064c50dce2e5e0d9798ae0d94d7020d7e3cad0d6d5b680d56057c0cf4c9d80cf202f50cee84f70ce3616c0ce130140cda93a40cd90d650cb7c9420c8e7d850c66d73d0c5480350c53c2a80c5168a40c4c5cbb0c39d0430c367e1f0c20ba780c0ca8c60c0556fb
  | 6, 3 => 0x17f3847c17bf908517906bfe178afbb0172cbef016ec461c16e76ef216c76dc616bf3c5016854d961677fdfd16762a3716657bdb165f5107164e7bf816475f261618fea8161480de1609265f15db4b6f15daf68d15cdc7b5158144b9156e74fb154ba45e152a02f61526fe0015141968151235ca14fe63aa14ad1cb514a9ab4514a98fc414797932144da09e1435c25514288e39140eb24613e60d6913e219ba13cd6ce213aca07413707988136d0f1d1362156f12ff97e812fbb37612ed4e1f12c747b412b9d67c1289af9912727d3d124fef4f122d453d121f08d0121e3a9c1215986911f5989211af2a2711a539e1119652021182bb90116e389811554484
  | 6, 4 => 0x1d10e1c21d0583f81d023e751ce376c01cbe7cfa1c9ebf061c9b14041c9454771c8de9f71c87ab891c7961021c5645fb1c3f320b1c34371c1c05b84f1bcf2d521bbac95c1b5b417f1b4f7cea1b48c2e71b30dddb1b2d99bc1b1ed92b1b0e4fb91aed2e671ae003de1abade371aa5ca2b1aa577911a976f101a9318241a79dfda1a67fc381a44d00b1a32e1e91a194eb31a13a77a1a0ec5451a003a4919f4dfca19c8be0d19a1836e199eef351997f771198ee2d7198ca8cb198c1e73198bac941972e642195fdcb9195fb90c193b70931912b76b1908b5bd18e8422318e0ad0418c07f4418a8346e18a125851883ca23184b5b5e183b7afe181a343a180adc95
  | 6, 5 => 0x2279c2ca226d197f224804d8223331d6222ddbe72201ef2a21ffcf1f21f9c68f21ef675621e4d11121ba20ec21a971912183523a217d71b3211f71dd2107c8d82103728220e5382a20e107a820be6d032099e2f1208c7bd32087d97620710c262069cb452022ac5c201af715200c3b851ffb1c861fdbe48b1fd765701fc7f5831f8556c71f8452eb1f70bc791f3e5c721f255edb1f23dffe1f2066d11f154c081f10da9d1eb0ee0e1e9183961e8915de1e80f9761e4a4a941e49968f1e2966811e28db941e219ee31df788b01dda8ad91dda82551dc407661da840761da3b7fe1d8aa8a01d84a07b1d83e38d1d7c18bd1d5259731d4d5f081d3d98431d30929f
  | 6, 6 => 0x27703e14276836712760e72b274fb33727325dc12702bcf427020ba626fe242426f5df8326ebab6b26d035d326c9c6a226af772626a64e1126a32b6026a1ddce268f266e266b2451266a8a87266073ad2639010c261bf6da26138fc42609bd0925ee5c7025c3c0ea25bf79e025b1731925b02a782582af752552d172253ebf5f2535b73f250fce9f24d56fdb24d0f19524b56eaf247ed7f824754181246c624624622029244b7fbd2448011324468403241ae1c0240281c723bb15f023b3aeee23afe06123a1d3c1238c74ed2374da3b237419eb236f45a2235c75e4232a15dd230f996922e3469522dca25a22da820322c7ab37229ea568229ac837227f90a0
  | 6, 7 => 0x2d1f41f32d0a573a2d061aa22cfb52e42cf219f22ce1d5282cce946d2c8d66fd2c7b82142c69438b2c4444fc2c16b5c12c0b70c82bd3ebae2b98324a2b96415f2b96237f2b929fff2b8fe9722b6e71432b5aa06b2b36cccb2b34b8ce2b14ddda2b13c5f32afcad4d2afa190d2af4dcae2ae6aae32ac434962aa7ef5f2a9f45772a9646402a6582cf2a5579bb2a472a2e2a41efc62a304f732a2c098729aeb3a1299c97a7299be3e3298c433e293d7dd32925cffd2912031828ebfb6728d9c66128cab47628aa3cd42885dacd2874a60d28630b4b284acde828468a3c28215c8928160c6928110c89280e150227fdc85e27ee3b3227e61d5627c8847027c2e9cc
  | 6, 8 => 0x326db02932647cf2325bd532324e352e32345cc9322682473221de31321d0a04320d054c320b08af320339af31eebbbf31ebe2e031ea344131e99f1031d5af5e31c4b62331be2d9031abb8a13192c1f93189723331896b7831849d0a317a75d63174544f315f8803312faaf33124abde311f7d8030d5725530cdfb1430c40aed30b58e8e308977123088c920308871b33088341a3067c3b3305cde523054fcf63049b94e2fc6add62faa0b922f7153232f41d4932f2476a82f17ca252f1496482ef3b9e72ef17f992ecb31b92ec0c6e32eb0a42f2ea59ca82ea4686a2e8190202e5ba8832e4537012e2da9312e1f4f442da1b0c42da0552a2d9c764d2d79e414
  | 6, 9 => 0x37a1ee9d3796af5137933dd2378007c4377d17753762373b374ae367373a2033370f3bd93702614836e5e2ae36dff69c36ca5d4c36c8371f36b7b9b5369c0e8c36930da6367bf98f366a38993616ed3c360f5d723608c36f35fb280135f9821b35ec172f35e8bd6a35db343435b0c12235b06f8e35aeb63d3586c493357fb875357e91cc35596b3b351c241635128d2434f1343c34d786a3346cf8f03463c3ea3429c5793428565d342701f53411cf3634117c8a3400484233fafa9533eb39ba33e4681f33deacff33da5885339c1da8337b967d336eed44334f5be13321f2d3331a14ef33156614330d526632d8412432cc004a32c9f61732b8271a32adcc45
  | 6, 10 => 0x3e7891763e49595e3e3054a93e1fe5ee3e00c01f3dfeac023de19fd33dd1edd53dc4c6b53db0d32e3d7a8c793d66d6093cef37673cc467f73c9f1f803c960c0e3c8e748a3c8727df3c7e94383c724ab83c5e968d3c5e89e23c4ecb713c2e18ea3c29945f3c26505d3c0ed2893bf07fec3bc182723bbe195e3bae1d833b957bc13b64ddd03b4365923b3405603b1ba84c3b1b9bf23aa40f883a9c15723a8926f03a740c903a666ff43a5967f53a4df5853a342c833a00331139c71ea839b3f8c7397e45d6396b71e0394cd5f73948a154393c13d23922b9b738b2357f38aad37e38a6a82a388ac79938830e1a38716e1938437aa4383266dc38115c8937b9e3d5
  | 6, 11 => 0x436db95e43613672435e63c34358c4d74342c449432424284322e36c431d60464315d80a430db5e342eef45a42ec66cb42a81f3242993017427e4a0242714d94426bbb49426b269d425fece7424f460c421da0ae4206412041dc1f5f41cb60614191e2a8417358744162d4c7411bf4d640d608ff40d3ba4c40c33cf040a62803408f1a56408313944078a1294074da7a404a434d403c36174013a0e5400016f93fe859f63fe6c62e3fe5e1063fe2ffaa3fdda88a3fce1cfb3fb303543f880f533f83ca833f77731c3f7334b03f728e913f6227b63f4fcbc33f43103f3f2ab8223ef1a37e3eb5b2af3eb20bd63e9c05163e8712893e82e8a33e7f6d323e7d8ad8
  | 6, 12 => 0x4a277cbe4a00c9bb49ff733749de80d549c0402c49b3bc57499b0b634988a0d74971a654495895cd493bf18f49233f7b48e3c1f448c7d70948ba50b548b7db91488f164e4844fdf8483d913e47ca285d47c2fac247ae3f0f47a704824762cde5475972c94713f79e46fff63c46ebb2a446ea1f2746e5960246a7a694467ba4164662d2c4466109d04653fce945ecd02c458dee53457b25c74569166645614db8455038244543e844451f62074503232b45024db044ffdf0c44f43adf44f179d544f110ef44e4ce7044d3e397447c3c5a4431894d4424c1d4441d8e8d43f8ab1643ec43e143d27f9943cc95ec43c7908143c7251a43bda73e43b989ac43a7aa7d
  | 6, 13 => 0x500fe952500b465c500391314fceb3a54fbfebbe4fa032f44f73cb5a4f467ca64f3f3e9a4f035a9e4f017b304ee448804e88459c4e838e5e4e8003dc4e7b0f8b4e794e554e6dd60c4e5632bf4e43aabd4e3aa2454e0b7b284dfe9c5d4dedfbc04d98e0c84d8490404d6c28f04d619fe24d402bcf4d30d2154d2d93bb4d18b90b4ce1deb94cdd9fcf4cd869a94cc6ce1d4cc2268d4c83e2754c7513724bfd3d714bf68dcf4bd4347a4bcce3dc4bc2191c4bb5e1c84b9c317f4b942b034b8d95534b64acdd4b5f59084b32c6ed4b31a5344b1351964b10ae284afb21094add38504ac570054ab82d294ab64d1c4a7879c04a63f68b4a4f08814a4be4724a28772b
  | 6, 14 => 0x57ffee8157eb16c15791b18e57446806570d2634570b3b9b56c1c0f2563c59fd5621dc0256127b1255f6b9b455f45c7e55e7312655cc786855622ec2555213c65550cece5540dbfb54f636d254f1a79954bf9f7c549b0960543ff15353febbfe53fe6764537cb42153783aca535c7b585358270a5357174f533404b5531d1440530e9d0b52f04e9952e3ddb152c8263552be40b752b4817152ac0bb1529601c3524d655a524934dc5213ac0c520b8f7652097c6b5201ad6b51e4e84b51c0808251967e7751832c40512f41ea5122405d511df13c511ca64f50dbc1f150b4024a50af4ff5509119995075712450738af2505761205053f218503a9db65027ae1e
  | 6, 15 => 0x5ff35e485fe1bb695fcd6d515fbe0c015fb4e5265f8cc7f05f826a265f40f8355f3e1d105f0c09e25eeb9d275ee4d2745e9733005e8d340f5e8801565e5e121b5e3622145e2ed91b5e1e59aa5df947455dd4915f5dc33a715d4132945d32ce7b5d29bc795ce5eb3c5ce0d0855c7646855c2c8ca65c2993585c28693b5c04026c5bf87d515bc5a2b45bc1010f5b6ccda55b5bb7835b1f65295b1e71c95b1339345aeee7285ad1c6605aa040645a8e2b945a64334f5a3809655a1d2fc359fbfc5059c80fa4599702f059849a5c594d59f1592fbc9859286156590b1b2d58feaf1158f6bbf858b122ed58a8c6f358a47bab58992a525876adba586c57ba584afd75
  | 6, 16 => 0x67cd6e016793ea056723430e6701b62a66d6f49d66c370ab66b51da366a61a506681af28667386e06668515e6663c9626650d988661b214f65d3cf9e65bb616865b977fb65799983651f95c9651c1ce6651537f26503ab6f64ffb39864cb990d64a143d1649a42fc646e5ac2645b6c40644985866438b54463f90d4863e5217f63c7508963c6043d63be72a263997719635f198a63573893633095c56327ce6c63117a9262f5877a62d37ff462b5b4846278ed7a6271de916232df44619af585617433ed614daf396118b49060f898fe60d47cbb60d1a4a760b827fe60b23bec609ecbb7608a7732608402ac6082d5b7604e3edf603c7de9601c86a76009fba4
  | 6, 17 => 0x701109286fd2e86f6fc8c0446fbe5f7a6f9a3c8d6f8d006f6f8197486f4573046f2334c36f20c69b6f16c40e6effeeec6ee699e76ecb1ed16ea8d27b6ea628e76e8ab4ed6e84dcdf6e70d6a06e1a1b936dda32606dbd54f86dacfab06d79b99b6d2397fd6ce8b3756ce681e66cd11ceb6ca5f6726ca27b3a6c8705a26c8341e96c5239be6c4624706c3d6bed6c1cda046c13290b6c057dbc6be1ee536bc08cd86ba2ea406b9747656b6d1fe56b55d5746aa5d1f06a989c256a71bd686a64c1906a5f0f7d6a5d75da6a214d6b6a06daba69a8d2406999c1ce695ace8e6957098969560fd36949b86c690e63b568bad7cb6851b282683b2fb567e4c6b367e0375f
  | 6, 18 => 0x7686d06f7681377776767332767434b17648986876405832761c245d7586dcde752607e6752035ec7503ea8474f5eac774e596e674dc5b5174b0449f749c7ca4746cd4a274668fc1746470557444ae0674327adf74051cf073f9c20e73d9c6f473cf2d0173b3a161736d50b3736cb4a1736a2bda736508307347a385731c63e8731b87fc730e36df72fe6fca72cbb40f72c9663872ade447729a1c5972706524725c4803725a6fc77247d72771e97a3c71de4ed371d3226871b7ff4871aedfd37195a611718f490c716cee097135133571347308712bb819711730b570ec94e670e246b970e0d01570d3760070c1c927708e4bc0705fdf7a70391172702c29cf
  | 6, 19 => 0x7e91e4cc7e8f686d7e86d35c7e5c17367e59dc527e42dbef7e39db267df56cec7d33e7447d28cfc27cf3b2197ce0e25b7cdf28467cd141b67cc96c3d7cc64f257cb30def7c96d3647c819f4a7c78fcbc7c49dd757c3a53837c3630187c2b25be7b95e0f47b8fcc607b735e467b350f327afd5f657af0368c7ad90f4a7a978dec7a86479a7a77650e7a62a70b7a47b6747a3ec1317a37a51579fa700c79e0954879b4c45179aaf28d79a0ac3b799766e2795b20ce795143197908bf6279062bb078f528f078eeefd278d0e4be78aeb7df7897cfea7848b8357815f00d7812906777ebffe177aabff1777ef454770fb9d976c0196676afe51f769f4d79768a04f3
  | 6, 20 => 0x85b51fc785ac442185919a1b856b80bf856992a68551839a854accf7851aadd684f0b71984d7c07184d44bf88463f1c3841a3d26840f8242840b2a7083ac7f2b83aa3835834363c483387cca8326422883200d6d830e36d582d6416382c7fa7682b5b04f829d39dd8255ef4f824b99c58217c75f820ef520820d36a881e966e281d1b90981cf085f8172a7a9816fee8b8163f6de81467b978104266280dd80eb80c2455380bee28c8071726a804b191a804870b080338674801392e580119fd2800e9f4d800488bc7ff8074b7fec15b67fd701de7fc84f5c7fc2ac037fae7f327f9a8ecd7f822df27f62cac67f4b5b517f23141e7f1373dd7ec549807eb18072
  | 6, 21 => 0x8e67ce1f8e2e3aab8dff97208dfdb80b8dfc8c988df18b578dd0ddb48db650458db3f9e68dae9d638dab6e6c8d7a016d8d30128e8cf19a228ce48be08cc670218ca0eef68c6023248c4fcee48c3b753e8c30dcd88bf8222d8b46dad08b0f57258afee24d8af87a528aca44b38aa6c20b8aa3e9f78a964e898a0f5bc48a054e7689ed1bfe89b8910589b3b8b68983e1dd897df4e9894da4d488f5bf9a88a5c42988a4693788967c89888dd9fb8872157e8833cb798823d93987f09efa87deab1b87db34de87b57f1c87957fc1879301df87823030876f01c3870513cb86c14d8186ac03b9869b24d98687deaf866f650e865a648c862541248604d63685fed1f6
  | 6, 22 => 0x9573ea7f951b8a8d9512f67094e7695e94d19c99942d6923942373ac940e88f3940d506794052429940390ac93bb3cad93b56c2c93aa5d009372d0cd93689f969357938f933ebfda930d250792cd0dcb92c24ce192ac580392704ad7926ed8e09268e7aa9238d38c9213af3591ec5d4891e9a42d91d8bdeb91c7e71b91bf4b8891ad5d9e919a77f9918156ed9146753491441f4d912262c7910b64c390badabd9065a936906455ac905c35ce9046d84f90399aae902a01b6902007af900865df900004588fe1daac8fd28b188fcc26578fc34fdc8fc1c99d8f93c9e98f347c808f1b88888eef0b578eed1ac18ee4d1e68e7903d88e743dda8e73ae138e6b29c2
  | 6, 23 => 0x9dd428c79db67c769db490909d914bd69d802b489d3a22929cecef239cdb1baa9cd95d439cd1a37a9ca175fc9c84b8249c7770789c613a619c46367a9c34a3d49bfc9e0f9bedfcd69bebb8f49be4737e9b85c8739b73be4f9b6f91849b60bc129b3975739b180de29acfe3369a810e599a2ad3679a2a947a9a159c939a0d9ac49a0b56c299c0a28e999b05949997018e998356169968aeab990fff549901bae098f30beb98c2822c989aad809869fd3d9836784d97ff053a97d48a2397b886ce977d6810977314f2974602bb97389f6d970d579196ecae2f96c3612396a3623b967e8189967908ad962cd3aa96289eee9621cc62959c07b5957ef3029576bb8d
  | 6, 24 => 0xa66ce533a6493697a623b4e0a6203401a5f97fe9a5f92247a5ba9642a5b2953da581bc91a5682644a54c0432a51c1025a50ee75ba5048846a4e849a5a4e212d5a49046dba4901f8aa4448f3ba424b170a3f11173a3b08b8aa3acdb15a3a589aaa3994867a34ba561a3340905a2fe15a5a2c5b42ba2a6cb31a25fd47da24e5a47a22b26f3a21fda05a1da99efa162899da1080a8fa0dddf40a0d54198a0c9c35ea07cc9eaa07a3b33a069e10fa048b882a010e94fa003f7859ffd4f369f08ee539ed293cb9ea8dba69ea0b7d09e9b722a9e9007b59e828df79e7f48589e67185f9e6578679e58500e9e3483a19e2327899e1479939dfee1609dfae5bd9df22201
  | 6, 25 => 0xb19e270db1874950b17b208cb13029a4b104fb74b0c90d9eb0aff2ccb0a1075ab07ff9fdb07cda6eb069c014b05be08eb03c5b30afa4ca8aaf41c2f7af2d0134af0f9397aeb7c447aeaa9a72aea69148ae6463a1ae5f65d1ae21f777ad91e280ad7c7d85ad6bfae3ad31a07bacf88778aca2c8ecac4a13c8abbbac32ab8ffbedab8622e9ab44ecf9ab37518bab203e18ab0ab61baad9d40baabc268caaa41566aaa25db3aa90c992aa5112cbaa1a09c3aa131553a9f60e27a9f09884a99a94aca95938e0a952c681a9395af6a90cce0da902aa8ba8fad72ba897123ea88c4db7a83f60d7a837e34ea7ec71f8a7bf2867a72ce472a6e6c081a6a541a1a69bb18d
  | 6, 26 => 0xbbf7442bbbacc0e3baf4a817babb6e87baaf7b29baa17126ba8d88eaba3814b1ba086f23b9997950b995952cb9940eedb9497f0db9389a03b9142140b90f81bdb90f6e96b8d04909b8ce9e1fb8bdb5c3b8a73797b7face7ab7e64249b7b6fa8ab7adf971b7889595b77db3bcb75823d1b734dc5fb6b73af2b681bf95b67bc92fb6221434b5abaf15b5752f49b4fabf75b4f73246b4de30b8b4c1c9bcb4934aefb4437bcab3766673b356272db310e38cb30a110eb2fa1593b2d47850b2d1c668b2d013beb2c64ad5b2af8501b2a6e153b2a06338b2831b88b27e47c4b25f262cb2474e02b2382c39b21a1d1fb20dff86b2058f4db1ccffceb1be3d60b1b0f06b
  | 6, 27 => 0xc647aa53c6317bbdc606e924c5f149acc5c77399c5b909fec5b1416fc5ae568fc5aac196c5a1467bc59bfa5ac58ce380c5320b68c5065ce6c500d8b0c4fadf20c4f67c86c49250fac423838dc420329fc3a59816c3554eacc316fb3ec2fc8961c2d58735c2d40030c2afcaa5c294c77cc2881185c2814bd8c2101d49c19b8dd2c1854eddc17b78fdc1469c2fc0cda902c09bfc2bc094e23cc09435b5c05b7bc9c0364071c02bfeb6bffdd0b4bfec7105bf72eafcbee19ca5beb70e87be8fbd63be8e7b71be84577bbe5c00d3be4e9fb9be07604ebdc5cdaabdc349dfbd801d60bd3cf160bd3ae4e6bd22b03fbceb62dfbcd7d0ffbc949231bc832be0bc2aa33f
  | 6, 28 => 0xd3bdf535d38b375bd2df8d45d2c4be91d284f244d20e3388d20a289ed1f131f6d1f0b8c7d1abedead168f96ad1185a39d05c7a2ad01c46f5d00c3ef1cfc62b93cf24ba20cee8dd6fcea9a4bbce56cf06ce2f0694cdec549dcdebd19dcdd85411cdbe660fcd90563ccd8a5818cd0d5c9fccb3b2cacbdb6859cbb14ac8cb7ad70dcb22508ecaf649ddcaba9a48cab02490caa786e8caa28922ca8e9040ca244877c9e44bf1c9be9909c9bc1178c994fa9fc94fc225c8ef38a4c8c0b9d7c8a96f70c8a93de5c8a61b18c855fb6fc8543bd6c82a955ec7f54317c7a32d9bc7527098c72ddad1c7148619c7098556c6e5343dc6d4503bc6abc669c675b25bc6707e15
  | 6, 29 => 0xe36f002ee36bbea0e34e0f2ee306c815e3062654e245b96fe1d35b94e1cfbe46e1cf1211e1893fdae1425d9ee0bd673be0898042e0888e9be07be4d4dfd51677dfc864dcdf5c2f53df477499df065b22deee65c4dece5e61dea9bd47de572be8ddacf4a7dd1a5130dd187559dd057a14dc863db6dc7d95a2dc7a61c5dc6bbff1dbadfdcedb1bf219dadcd8acda273404d9ccdd27d9a7402dd92239ded8ff4684d8fa1e3fd8e93893d8e4b1bcd84da187d80b3fd3d7921b49d745f461d6c41028d6bc36b2d688623cd61b3fdbd5c7699dd59808ebd594157dd582f626d52f0a84d50996dbd4a4031cd47deb54d474a303d4670795d42fd3a7d42b3f9cd3cbfe21
  | 6, 30 => 0xf3bf39abf3a6b42cf3a520aff37d2702f1da638ff0c85497f0c529c0f0c41379f0b3ac9ef0839d05effdc5d1efab996defa9f5e2ef8d73bcef8b4f4eef809bdfef5e63e7eef02ac5eed8a236ee15ecdfede49b85ed5a9b0becc88d6aecb2a4dfec46b958eb9af590eb4dbe4deb20fd89eaf565ffeaecd602eae60ea4eac86125ea743e9fea6bd4b6e9ff26fbe9d8c9b1e9c11d78e9717d17e95a2108e95445e1e8e9e8f9e8cad995e8b8e8f7e860c0c1e7b10cc9e785499ce7800210e7687224e753876be7003b25e6d13d5de639475ee60ebb16e5e59aa3e5c6d0dbe5b5494fe545c921e5155e83e4fe15d2e4df7671e46916a7e4682cc5e3de53d0e3dd6683
  | 6, 31 => 0xff0a5ba6fee67153fea47739fe8c1e00fe418d6efe394ce5fe2ca2b5fe13d806fdce47dafdbd2c9dfd5f083bfd51b987fd30ffe6fd263c36fd1855bffc49b18afc2ecce2fba02c8dfb7c14edfb6c7a0ffafeac45fab99de5fa900db6fa2c999af9fe6c0bf9765ac5f9623272f8c6bb09f8b18f57f7bab803f783cf9df652cc7bf64e062df60ab2a3f5f7dac3f5aac975f5737ddcf564d87df551540df4cdcda0f4bf3e46f48cdf98f4682442
  | 7, 0 => 0x4792c5f0474240b044953d004430eef0426c446041736a20412892804095927040201b803fdc44103ccc69703c43ab603b4960a038b933e037c53650378a9f3035a89b9034d0a2a0318e4b502fedb6702fd249802f6151102d4d5e302a7b4b8029e5ba90297dd02028d7fe7027ffd780278fe4402669c5e0263fd8e024ff98d0237e28902340026022ae010022ad7e0021eb2720204f0430200d1f901fc0dbd01ef51c201eb64a501e75da401e21aa801cb878601bcf0b801a60e6b0198fe3a018f86ce017e3d360172f9ca0168092e0146891f0120970000ed43c900d9a7b800c7f9f3009d5f3e00725b41005c8cc5003b0adb002e01eb000e60f30003cc62
  | 7, 1 => 0x8f66f8308ebb1c008ea366808e2c15c08c4ef2308bbcdfe08756925086e2ee608433dcc083b7bbc0839a6e90820b1fe07facc8d07f9bbbc07f6ead407f6459607e57c6a07dcb82407cf2517079d0f2907780b7d075e155d07536cbc074d3830073978dd072c597806fd1fbe06eabaa906e9666506d239fc06bb6db006ba441006b192b30699396d0694ac760681796e066bb6e3064dcef20643eeb60634a84206239bf40615ab970610549a060a0b9f05e725fb05d424e605d1cf8e05bb83b805ae41d0057639c405576c420549b9840514cb0b050064e604fae78c04f60d3804f44f9804e1828504dd060704c161ea04a7ae25048a7b4904887fe704851d63
  | 7, 2 => 0xd1350380cecf4670cd76b2b0cc1dd220cb830ff0c961fdd0c8aecd10c6122900c5219bc0c4fefea0c367e1f0c27c5090c2693fa0c1e98c90c193a630c0ace360bfaf1b70bf467c20be923d10bd9664c0bbdf9710b8e3bd40b81b0990b7e5ce50b5e2e010b59cc1b0b550b380b4da98a0b4c095e0b4a44370b4577630b36a3b20b1c4b130affceb20af2a1ff0ad929ee0acbab5d0ac4ee090ac06ab50ab8cd390ab492ad0aae89de0aa7271b0a9e61f10a7e30000a73820b0a4e2a240a2da7620a27d4700a1369d009fe3e7709f7461509bfde5109a0daff098fad67097ebd9d096a0ffc096370c1095aff7e0955cb1209542c4e09491a730934081409013afc
  | 7, 3 => 0x113f3cb1113868ac1123093f110d9edb1109129210ea78a310da3e6210c7d43510c191bf10c0664b10aae5c710a3a20710a382ad10a0301510919241108b2438105a79f21059d75a1057d07a1038162610320863102e9895102d818c101e3666101d4a88101199770feed2e20fd255030fd0113e0fc69b350fac6d660fa5640d0f79a0070f69cedf0f33c4860f29a4670f00169d0ee9b3220ec867010ec5d2410ec4e3590eba8bab0eb8ce0b0eac24200ea600f80ea0a6270e82abcb0e68e1d60e5d59090e5bf0bb0e470fc20e40cae10e326eb00e1c02d40df1cd4b0dd7307d0db71a910daa3f170d8ca62f0d84d5430d8348e00d805a200d748da60d6d0fc2
  | 7, 4 => 0x1605caf8160347dd15f8c07d15e7bca515daa45115ca007815a986b515a96a7f159b10de1593336a158277e4156e74fb156aa85115496f7415345fa414c38a0f14bfc8c214b1ac0014a12c09148916911466c901145b70d3144d647e144d09fa143703d21435c25514313b4a141bd3b11411bc9513f7318b13f4f66613e4d2fb13deb1be1379219c1372c25013643aad1357a6a3134d9695134c93c2132e004d132cf4f8132a73fb1318aac112ff721112f3476e12ec154012ca5ad012aa329712a08fbc129e7667129e4e8712787c32126733081228b4f2121a118d120964a5120445b512008a111197e93b1195f88211835219116fc33c1153a27011488aa2
  | 7, 5 => 0x1a24bb501a0e50071a003a4919f76d0d19f4dfca19f498b919f1ffff19c8f67619c83b9919a3a8ac198df1bc198ab557198692d1196cfe24193f2056192f74ba191742be190f7713190add4a18f035f918ec3c8418c66c9a18b7ea3118975c071860ac3918609dc3185b68a3183ff81018349712182e17a21824ed1f17ffbfa017fb8c7817f9ad8717f8753a17e0b6c5178edbe81787f8a1177dae50177cafdd176f810d176ea95a176286c91752d5ce173efb4617315cd0172342e016d7ceab16d347d416bec2e616b6fda3169a56c716992b5316896db3167a2fa9166294c11652c794164f78d51643c67216427dd116312581162e40e1162411061618fea8
  | 7, 6 => 0x1f345b301f32946b1f29e86a1f0824ad1ee61cc01e9b5fa41e94db8d1e9183961e8af98e1e7b2fa21e762a731e54845f1e3971411e314b761e2935e21e1c997e1e11886d1e0b4b711de19bf01dd63b081dce49e71dc421431dbd1c4f1dad5ce21da9516e1d7765ff1d7652491d67a0f01d6554501d1b886e1d1657a91d12343e1d05fd111cd5774a1cad03591c9a06a91c94c9621c7f793e1c4e2e0c1c283ddd1c10ad941c08ee991be566f21be3d1621bdc0ce51bdacc291bc09ddd1bb097611ba3b6ef1b8f739a1b75b16c1b6d93771b5b10ab1b0127a91ad9c0981ad2c92c1acdab4a1abe125f1ab3821d1a9a99e71a8f81451a61f3671a431aa41a2f7fdd
  | 7, 7 => 0x2459756a244dfb28244ab970244103962440c87d2424f4992405a0de2400757423ccba2523a70eef239bd1bc238993d123886223236a067f235c75e42338201f23249db1230f996922efc46622e8ac3722c4e1f6229ca67f226cb2e1225a7d972246ca6e2245a9662241c703223ee58a222e0da822294b9c22107e8a2209d49a21bcf3ad21bb6faa21b9e8f421b79eb6219f6a9d219bb426219a7eaa216d3cff216722852136d87d21239fe92107a87720f13d6320dd9ce420d5982320cb153b20c5ab7120957a9c209228eb208082cd206c414e206973eb205b00811fda64c51fd032151fcf8acd1fba78871f80b7281f7a36b11f5f8f511f45c32c1f35e28c
  | 7, 8 => 0x29aea380299be3e329719f9129579d9929466c812908c9aa28ef669a28cc44c128ba2c7d2894567d287e069928581bb1284daed32849429928323d6e281a8c0b280bb66b27f81c5227ee3b3227e299a227c2deae27b963ed27b6f75f27a6908427a41e1c27878b27275aff0d270543a72703b90326da4a5a26aeff39269aed712673da602660b2cc2658d2ea2639988f263162d126223df62619c7132617d27c260b64152606dd3e25e2588725ba9bbb259ff6e7257a0f4a257515d42570057a252cfc2f25115b632508d0c52505cd4c24f5089b24ebe0dc24e7f77824e06d3724d0f19524b1cc7024a1c2b3247a01d924776e9c24721229245e7ac6245c077d
  | 7, 9 => 0x2f4659d62f3483ed2f2072392f00b44d2ee259932ee1ef002e8a52352e5b849b2e53c2c92e3a07eb2e2da9312e0a40cc2e02b8452df6655e2dd5a4392d9a6d0c2d7b937c2d6b837e2d68379a2d44b1a62d33c4152cfb673c2cedd21b2ce332562cb9de3c2ca3e6ba2c9e63792c981e982c95f63f2c89608d2c8390072c6dc28f2c69308b2c28d4872c166f692c0941f22bf097842be7978d2bdca38f2bb6a8c32bb2222c2b9970182b8ad0c92b7c1d292b6c6a2e2b5c5b432b583fd72b4c1d462afb56f02ac378332ab740f52ab6dc9b2ab5800d2a900ce12a8b07b22a8510b32a80367c2a40fe1c2a2ee33b2a1a794b29f52f6329f4a05c29eb184729d820b7
  | 7, 10 => 0x349df0ad349d0022346b773e3422d848342174ef341f1477340eca1f33dbc63733ce412c33b91ecf33a7a599339f367033993efe338bb35b3377955833733214335bc496335bbf9433561a5f3336dacd331c1c0c331a3d1c330aeaf432f387b432d3bf0032d034b132cf389232ce12fe32c8ce8c32bb196532b3e50d32b3103132a89e8a328e134e327cabc2326c7773324e211f32367bcf320b08af31f735c631f1902b31b8c46931b372bd31a4855631881690313f133d311b65b831070dc630beda0730bbabb530ae44dc309b681b30974189309005fd30737dac2fe118b82fe0dba12fd0c8bf2fc50ef12fb6dc102fb512072fa83e402fa1974b2f70014d
  | 7, 11 => 0x3a02a6a739cc732239c76a3239addbea39a615d7399a6fa8396cbcb3396b71e0396998f9390f9fd539054ae738cebb7b38aabfe838a7fd9a389aac51387e0dca384c3fa23843b1d6383395e03827734f381f0518381ce424381b22b5380774643804b40037e3304c37d6f32537cb8602379eb14e378aefdb3788321637765d70376ee3bf376d1d163760fa8537529f703743ba6e3702614836faa3d636f42ac036ecf95736b7b9b536979f0f3689e37e3687f68636705b9e366bfccc366b037a366673c7365d9158364a89b7363eec5e3637b24a361fbf873608c36f35f8346335ea576235d79c4b35b74d92351e4eae3506694334cf09bc34c84b4334c12bc0
  | 7, 12 => 0x3e1fe5ee3df8aa513debec7c3dd982293dbe46c03da35ba03d88c68e3d731b2d3d6c9b003d682b863d345abf3d1667973d1395f43d10a7fa3d0e73223cd245dd3cbbbbec3cbb73d13cabd8163c93b7053c7912313c60bb8e3c5e0d4b3c4920a63c3d6ca63c30769c3c0abe833bf32dcf3bf12e2e3bed73a63bebe6f93bae1d833ba133ec3b9d3a773b90129a3b7b5a543b6903c93b5bee803b5a2f653b5984673b515ebc3b4df0a63b49612c3b25e7c03b22fe0d3b09287e3b07b9423afbed9a3afaf5443adc6e213ad13ce83accad893ac8862d3ac6040b3a7d2b173a7061da3a64768a3a6067233a5e9ef93a5c116a3a494ac33a300ab93a2c1caa3a1d2174
  | 7, 13 => 0x430cd13a4303d5a2428bad50426b269d4257b44c420f75d8420d11a241ec798a41e4d91741beb32041b9e36641a8bbb7419aaced419a27e24198f2664175ff7f416b41bd41659641415b827f4157157141541f5c4150c3174144232b4136793c4100093e40e150f340bff72d40bed67040b0216240909ca74080547d407c73054068c75e404a434d401817853fe43dfa3fdeb2863fddf8f23fdb6baf3fad3bdd3f9c45c83f979fd73f81352c3f56eb463f4b87463f4436e83f39d2fc3f2faa393f2119cf3f1de9ae3edba7753ebd7bc93ea926813e9ff3e53e9418403e7371593e6524453e617e953e6108393e60a6713e5c52233e59c9c63e2fbf323e229e4b
  | 7, 14 => 0x4800c43847fb7b3247d0978f47bc02b247b56b1b47a8db3e47a5044047748365475eae83475972c9474259be473cc59c473c94f94730205047237510470fdd9347066f4846fb81d546f4c16a46b7a8a046a68bd7469835b94664e36d464ba65245e8f8f445e1c22145be16fb459e6aa345840a65456e46fc454e8e32452ac1f5450744814505399444f94d4544ea6bba44e8a4bf44d36cf944bf73b744a0ec9444981a264481eb894477e467446093e54456494644296525440e3c5143ebd06443d8584b43d27f9943b9d666439d0f55439629004375dac44373c8be435eee1b435e47fc434de121434be035433cf0e0432df20143258c67431ab5dd4312c746
  | 7, 15 => 0x4d75fe4a4d4b567b4d3ab8664d2ea2c84cf270744cf2576c4ce1deb94cd14fad4cd09dc64cccc8d64cc336414cbd05ad4c97276a4c6152384c6024044c577a7b4c53252e4c49b7504c2af66e4c1848104c1708cf4bf55e6a4bd18b054b97e3d44b90a9444b8d276b4b76c7774b6ac1a74b699a734b6606b44b65cd044b6216f84b59e4234b4399284b3714294b2812be4b043d514b041f904ab752664aa76ad44aa3620b4a7ecf724a2fd6ff49c60b8f49a72e48496eee08495b8717495492ea493bf18f492873334910367f491005b948e9178448dcca5a48d0511048c8761e48b848a948a8944448761d9f4872ea8a486807d3485896b3484ee3d7480fd781
  | 7, 16 => 0x52e4097b52d6956952a211fc5294416d5292932d5279c0ac526053605244edb152444a2f522506965215754552097c6b5203f71351f9951651f67f8451efcdd751cc898151cc5d4451c0808251b6357651769629516419625154b6065152a9c15150ae8c5148299a5122acee511df13c510abc1150fae03b50dbc1f15090647c508e97e250738af250687c5d5036dd115032f81c5032563a500b465c4fdc02594fd2da004f8225f54f44cd924f3eb92c4f31d25e4f1a6a094f0a70174eaeea2d4e809f2e4e794e554e7408034e530ccb4e4ddc384e316b914e2bbaba4e08a4704df4d91a4de36b164de0d0164dd63b7f4dbd98f64d98e0c84d8225b14d794a5b
  | 7, 17 => 0x596c175259499d1559421d91593ca64459319a115910135258e62cec58e1839158e1661658d94e275883b82e58598f50582390ff5812d4b657ffee8157e94cf757ced3a857ca1bdb57b8b9d7579840145768b03557558e4f5747310c573941f75711c50f56dc861b56a565ec568b5a645678ff185673f59f56545237564223105616d400561247ff5606dd9f55f81e3f55dcdb7a55d63b1155bd998555b754a455b5c14e55b32ce15551a5de5538b5985532e5105504078954ee18d554bf9f7c54bc537654948cc0548282335416914353bc301e53ac17e45387d51b53855c355376a2805363e13c534c76df53434632533a33155320e06f5319d37f5318b0d8
  | 7, 18 => 0x5e7ef6055e7e65655e702ca55e4a323e5e3d860f5e1e59aa5e07bcde5df947455df159c75dece5a45dd374015dd05bdc5dae0b875d7348df5d4132945d3dfeb75d32ce7b5d29229a5d1f99505d1e6ed75ce00cba5cd5855a5caae9675c95478d5c8a6c6a5c8510f25c84e2915c7785ed5c5e21df5c5288b15c4762465c3bdd215c38a07c5c10ee705c09ed9b5bd0e3475bbafdf75b9bae335b99b3315b807a345b674b445b3ee7ed5b3c499f5b2a7ae25b1ca3b15b1422c45b0e897c5b0b5c275b0921b85adf03c55ad3fabf5aa040645a8eff715a6e2e005a62b9775a0dbb6159fd541d59eb85e359e7980359e10af759d5310f59bf8bee59892160596f84b2
  | 7, 19 => 0x642661e664164b176413d3b0640685f663e61f2863bcc6c863949cbc6375157863723c7a635c3e1b635c0e4b6352a60d633095c5632c65bd62d4e5cc62b8d1c26290831d627b4b206278ed7a6270831c626ea2df6250d6786236ab6b620846c461ceba1c61c7aa4361a7eebf61a6b943619d130361735d1e616a4147613fb7c06133606d6131471b6106611b60d2c5a360d1a4a760be7b1a60b827fe60b7c8cd60a625336066a9586046f308603d48ca601ccf076013077f5ffef9ed5ffc78025ff8a6525ff5dc125fe795ff5fd0ad3b5fb2daa25fabaf995fa3282a5f84f7045f7108105f3ff02f5f3d71165f27f9ea5f0beed05ee4d2745eae10715ea9b2d9
  | 7, 20 => 0x69560fd36952dbf6694df972693d3cee693c458f6935c9d068e3c6c268e193a968cd77f768c57de168aff11b685c3f856851b2826850ba60681ec06267d6103f67c331f867b2cb1d67abc77967889d7a6780b3c7677639c267733f1a6770b51a676ae6ff674cd1c9673dd51a670e514f66d0109966a004566689c512667d6d6d66761dc4667246e6665d7c056652757e663ac970661754e666135669660f59486602bbec65f73bbe65cb0e2265ac318065771b826574da28652742e0652035f66516361e65150b5e64e9643a64e3c09c64db6dce64d4b21664bdd36464bd5d8964b0a99264843b296479db2e64795b4d646062936438de886438b5446437a15e
  | 7, 21 => 0x6fd2d5606fbf157c6fb37cfa6fae8cc16fa496ec6f8ef0866f8671c86f711b5a6f3f993b6f21a2976eac7c036ea628e76e9628ca6e94eacc6e90285f6e7a42c66e677c176e32d9356e1864946e029ff76dfbaa756deae0596de659826dcd7ad66daaa11b6daa36756da0db8b6d8bcefc6d8371ff6d7472066d6abd4f6d5b1f666d41b4566d032a9a6cf0e4306cb5f6c46c7ec19e6c5595ca6c4c05f06c2366c06bd179f16bbe5cc56baf96c36bab92546ba5aab16b8f1d006b66b0df6b6191766b4bdacd6b3d73b26b2308676b06a1006b0436336af0773c6ac774876abefd6f6a9e297d6a786d536a0f751869e1c16b69c814b369bee43069b3782e695eb7e7
  | 7, 22 => 0x74ebea0274e596e674df7d2274cd665974a89817749b3fec746247c67462134074363bdb7416e1c173fcc29373f1efb373b9881473a9b78e739ad05d738d8163736d50b3733baf7b732677b5730e36df72ff76ff72fbca0c72f7ca8972e308e572de385172c5838172c45c6a72b9686c729380cf72733b9a7262bc667259957e724e2a43723b82af72321c0d722ee6f3722c3225722611b472174348720127aa71fdcac471f17fef717a27af717509e5715067b471503fe7714eaa7a714c4bdb7140a6f6711dc1797117d9da71021ac770dd42ec70c2988670c0edb870bc647770b7db5270706f8b706315a4705428f1704789b270346276702319b26fe639b0
  | 7, 23 => 0x7af0368c7aee67107aeb8efc7aab06097a86479a7a7c59567a7621467a6d1b007a34713879ffbd9879f8e0e979f6751c79c599ee79bf7ada7999933d799766e279730d07796df86e7947be297924897878d4bbd8788c735d7852492c78393d9e783843ff7815f00d7802d36c77eeaa5c77d910c177a105f5778fb7e87786155f77814a71778014f577795b357760b80c774cb8d07747f07276ec0d6776cc204876b7d70276b6df4276a2e316766e666776585c797652773a76249add75f691fb75d2020475c4112875a4d7e075919021759146007582db38755cda7075466379753ca0e175319e5875295eab751dbfa675185e437516ccc87501f22574f0e52b
  | 7, 24 => 0x80df6b8480a984188089b01e8076f07f805d9fb4803af1a580156ec87fe968177fe784837fb976767fab33bc7fa880617f9ea93e7f8842657f587cbc7f4f4ad87f3be4d27f2529bb7ef646b87ebe86437ebbd1767ebaa8bd7e8818d97e7799a57e6ea0617e51168d7e0b50227dfbdb137dfa7e857df7f7887dd1014e7dca0f2b7dc9be347dc534f47d9c8daa7d8c26cf7d48e7d07d3b417d7d3652297d02776c7cf266307ceaf6287ce0e25b7cde80767cd563687cd3f9167cba77967c93bb497c927b1c7c4695f57c45693a7c1eee3a7c037f277bfd5fe57bdbc1bb7bd3f2bb7bb5fe627b9ea2947b9e4d777b8e41117b5a24847b58cf9c7b1c29ca7afbd954
  | 7, 25 => 0x8778107e87458e2f873d1db087125c2386ec1d6986c292c186b8308c86b3974686a2d5018691ab5b868cb118865e2054865befc18649cb3d8628f39e861697d9860dcd0485ff435e85fed1f685e7d68b85c711aa85a745778552f7248541afc085368ea3851a5edd8518f4ed84f30d5084e6681484c35dbe8490848c846144c184465d628410999584014cff83e492e483dbfba983cfcdc383ab5cd283821e1a83643eac835bfe23835ab1d783579a74833e93a9833d806b831f9f4182fc07ad82e8645182af1c3a828343a682654400820e7e6281a6d1048197b877818ec5bd818aff27817f06638172a7a9816a8564814a93d2813b63d681283ba481074819
  | 7, 26 => 0x8f4960d28f3e0cf78ed39a1e8e949c868e68d3328e4cb7ba8e4ba09d8e216c998e1599e68e0b23d88dc8ac8a8d98498d8d6a00898d6947e88d624c058d467da58d297de38d28bd1f8d1c25588cf39c788cc7b7a88cc086208c9949928c9666778c8c1a4f8c818bf68c7d610f8bfdf68f8bd80ef28bcfedad8bb411958baa704f8b92772a8b7e33928b733b4b8b5c2ddb8b2516cb8ae152da8aa6c20b8aa029168a90b0398a85cb618a52fbc78a5177848a0cef238a08a7d089d8924989d5295489b5fb0589b3b8b689a2f28b89872a768976929a895f0d408934b598891cfb2f8913c94b88ffd36787f09efa87d7267687cf518b87ceff408799ac5587957fc1
  | 7, 27 => 0x96230e99960fdfd495dbb94e95c633eb95bd52749592d2289581dc13956d09f39550d298952b1e9995154084950c82c195005d0c94f03bc494ddf0de94d4f65d9430e93593fe6a4493ea2b7493c8b2369385eba4937e54f293655f6c9339d75093294ed993156a6f92df3c2392d2234792b7dc28928901b59287b88192798c299274a8b19272fd9392675c5b920e4a4a91dd44c291a8558f91a1509b919fb351917bedc691679cc3914eb3a3914abf9791256e3091208bbd91150e9390abc17d90785fa090714580906d45619068efcb904c5d22903607e09034c2d09032d632903157c78fc8aa968fc03a118fbff93f8fa753848f74d3738f6f8f168f4bded3
  | 7, 28 => 0x9d045f129d01b6ab9cedcd4c9ce3baaf9ce1bff39cc820cb9ca182269c8c05c29c86d3249c3e0a9c9c383d0d9c2bdace9c0fa9ed9c039acf9bfcc0739b9cdc569b93e24f9b891da29b6ff28f9b6a8c989b3fcb0b9b04591a9aea02b89acdc3f79aa979c59a8728319a8467609a7833039a6f8cdf9a21855f9a1f96d19a0b56c299f754a599ee7faf99e9557799cc52af99bdee9699a51ab09990a4ca9970ec009952b6ab993559d5991d534699158c8598ea1f6598d7789298d2343c98aae84f98923e4e987c1feb9878ebe698693da8980fd74b98058d5f97e5eb0c97dc343497c32a3d9762cb689761daab97341aa3970afc1896e19eb296b8c7369692df99
  | 7, 29 => 0xa45b4383a454a5b1a437fd46a434ec5ba42b3694a405e777a3de746da3ce417fa3ccb55ca3b434d4a36878b4a33bf427a31cf206a2d806bfa2ba84fba29818bea25f6881a25adf5ca24308cea2016fd1a2007431a1f89570a1e2ad5fa1c0bd6aa1ab5611a19e1ee8a17d0541a16bc44ea1621986a1604323a139d792a127d839a115ad8ea0dddf40a0aefadea08a1c52a083d836a074f17fa06a81caa03f24d0a02aa1c99ffd7b009ff2605d9fa3e6ec9f9656789f8ab25e9f5ac9349f2ed3069f040d959edce2699ecc4d209ec23ae29e8706049e7c673e9e4f2a8d9e4edd599e02983c9dfc50de9dfa2d2a9dc831f09d73464c9d4a6a179d4348199d402c7d
  | 7, 30 => 0xaba5acabab835c8dab605dcdab4f5226ab44ecf9ab3d75acab3a6aecab36d6e8ab314902aaefb794aaa25db3aa9b0d12aa76de3faa0d36f5a9fbf602a9f3a2d3a9b8f417a96fbdcba9574677a94774daa9235f20a8e769faa8cb3f70a8ab7ef9a8909d1fa88748efa885975ca87a6be5a861adbda8542dd5a8499113a840b80da7674638a72541bda7038d6ea6b16d96a6889af0a669b69ea6481916a637896ba61b93e1a6150b95a60decc0a5fe32b6a5f92247a5e12feea5dde173a5d93fe5a5d791a5a5d5c477a56cb3c4a51768a9a4fb33eea4f01e35a4e2c0d8a4dcd29da4dc1533a4ce1ea4a4b038dea49fdba1a490fd2aa47fa0d1a47a89d9a4631037
  | 7, 31 => 0xb3e41e7ab3d793c6b3b82146b315abb3b2f6e630b2f51a70b2efa9cab2d09703b2bb1ba5b2b60688b2aaf7abb2826f8eb27addd8b254918db2142571b20011b2b1bcbe73b1b0f06bb15c7a80b1588674b1351bf9b12f2593b1128f85b0e8fb43b0cbfc68b0704e66b02fcb83b02abe4fafd3e63daf9956faaf55ece8af253c74af176966aebeb821aea73f4baea69148aea26363ae95694eae82ad2eae71d91fae3f084cae18f937ae18a2b2adfc7bb9adb15d4dad78b347ad76f6c5ad45ce84ad30845bacf88778acc2e315acb03bcbaca7e99cac7e8920ac6c445eac5c9731ac5961b4ac4ddb57ac464cd9ac3ffa27ac294ba4abfc6a4babd15ad1abc8b6a6
  | 7, 32 => 0xbdd5d5fcbdbf4c95bd6fc4b7bd3ae4e6bd37a4bcbd14d8e2bd073e8abce7afbfbcacb90abc949231bc7e9d53bc431250bc411e30bc1cb8a8bbf4ef93bbda6af3bbd31adcbb2a2e80bb0813edbb02114abaf7c995baf4a817baf2d10dbad67aa9ba5a4547ba3b5ba8b9997950b99773f6b97fc7e8b9420923b8f4f97cb8f17fa7b8e89321b8b646ceb8aa0e55b8a4aceeb88f76abb85b3496b85595ebb802d1dcb7ac8e84b7a1d600b77db3bcb722ae07b7196d1fb6d56ae3b6b9f7cbb6b73af2b68e662eb6733446b6422ebeb604789ab5c18144b5c04998b5a45397b4ebb7bbb4b1471eb4a5a8d2b4925adeb46ee289b46893d9b45810b1b455c2f0b3fbeda9
  | 7, 33 => 0xc622d272c606e924c5f25461c5e990f9c59ee966c56f21a6c542c93cc5166a2bc4e0b1ccc4cc52e3c4aeac9ac49030a6c47d073ec476ffddc40a4a29c4099fa5c4045b33c3fcd9cac3dc085cc3b673a9c3b14e54c373d15dc3601b2ac349bb04c2ec2709c2d4e66fc2d40030c27f70ebc27a94d4c26ac619c217777dc20cc750c1fee7edc1f48217c1ef612cc1d7d2afc1d526d7c17b78fdc14fad60c1479e6fc0eee2ddc0de5671c099b346c057897bc052e4a1c04e6e1ec0355850c0233046c021e8aac018e884c0130c9cc002265abfe22524bfaabf5cbf91fcd0bed6fc2cbeafd096beabaf57be6feb27be22e022be07a1eabdfbf387bdfbc5f9bdd5f8cd
  | 7, 34 => 0xcf405070cf3172fecf0747afcedf9dbdcedbed26ce90d156ce5bec60cd49773fcd384fd0cd160209cca65d58cc9dd17fcc9964e2cc5dec10cc4f847bcc43b551cbf5a2d3cbed95f3cbe4a06fcbe1d482cb83cb03cb706438cb5ba59ecb33a8d4cb04396fcaf6be9fcaf0e0b6cac5136dca9aec82ca84c866ca5e0c43ca10a338c9b49dfec994a066c97f383ec9706b7fc9550831c94ec4e5c92fa582c8e9d658c8a9f2b5c8819f59c852a191c839b02dc835e3a3c830c9f0c82a955ec81047cec7ed4154c7ec76acc7458b9cc735d632c731e226c6d6940ac6b92d9ec6afe152c6980f3ec69464bfc662e176c649b5c8c6419459c63ed8d1c6315a44c62c2dc0
  | 7, 35 => 0xd95e547ed949a687d90a05a5d8f659fed8d68af3d8cfbc24d8ae4221d8a41c30d8739871d872c94fd8673825d854f27ed84f70b0d7f6b1c1d782a14fd75d9241d720fa21d6b2884dd693223fd66464dcd6433e3cd640a27ad630dc30d61402eed5895178d54da247d474a303d4670795d4636210d44242f1d435bde3d3cf607ed3ce3b52d3af547fd374355ad2dd3f7ed2b9af4ad29d5a0fd2885d65d280e34ad25e9307d24577add23510d2d1f3036fd1e93b11d1b0f51fd16d6ef3d16cff6ad152eafad1179712d0ef471ed0e16f9fd0d6cd9bd0d12547d091e47dd058e332d0545c5bd03d9260d029320bcff0ac33cfde7734cf9efa22cf975113cf41084e
  | 7, 36 => 0xe4bc7377e426fe94e4122210e3de53d0e3c0e2b0e3915b9ae36bbea0e353f475e303244ee2f60a3ee2c3c4f7e27fd46ce2317988e2222272e20caecae1e5382ce1cfbe46e1893fdae17ed3d4e177fee7e16b4c3be12210b4e0dc448ee0c9cba7e0a7b033e028e34fdff4779edfc2f1a2df891486df5abaa3df4fac0edf477499def2760ddec3320adeb2374edea1f402de576c52de2bfd43de2a66acde13aa97ddfe634cddcac9d9ddc20f4edd5669a3dce7f103dccf8cb2dcbcf218dca44cc8dca40bb8dc801079dc6dc071dc1be486db956352db706c5ddb46503ddb1c24eedaf3300fdadeaacddabdb9cdda477606d9f2f735d9d0bd64d9b5640ed9a4bc36
  | 7, 37 => 0xf0b3cae2f057ae7bf036f8e8f019efa3ef8b4f4eef5d2f6aef41beebef3d31c3eeaf8b10ee96c37bee74e4eeee7251b6ee323decede4223aedcc0225ed37748ded05895bece076f6ecceceb1ecc7a2c1ecb42435ec97ac21ec517c2eec4cda24ec3d783fec19fe2cebdf0ca0ebd7cee1eb6f97e2eb4dbe4deb31b163eb14cb4eeb07534cea9483b1ea58e57cea5205c0ea079da0e9b8f611e95aafa8e936d034e920b7c6e860c0c1e85a3efce8534703e8371f55e83576efe8163850e7c2db0de719a081e6f8068ee6e71e32e6caea1ce6bda82fe6aa164fe698d9d7e68d375ae6557130e6253e57e6252838e616ee12e5e062f9e5a5602ce4eccdd8e4da593d
  | 7, 38 => 0xff66560fff34c234ff1fe797feafbadffea80b5dfe39c420fe35a760fdc3575cfd823488fd38a14bfc9703e1fc512d24fb504c98fb3f44bafab3b4effa95cf29fa95c62cfa56f087fa553ce3fa2c999af9eb7dc2f9eaf6f1f9e0df64f9718777f9127c03f8f55435f8cbf191f852e55cf83d3f84f836d029f8351cadf7e60a7cf7629b8cf7515a99f6906b1ff634017af6060938f5f58100f5bd33a2f59c4d54f5341655f4d0c6c4f4aa8d17f4a3e523f48cdf98f474ce72f461829ef31fe4f5f2596c2bf2294884f1fa8d85f1f54038f1d1719ff1054cf1f0fda704f0d83701f0b7798d
  | 8, 0 => 0x1be5dabe1b5222fe1b0674a31aaa7c511a8610321a84e4be18c72253188ce57418472a3e18391de9182f2deb16d7ceab16146e5d15ec437c1533ba4b152c7417151c1d8c150ec2aa14b69fc9147d4bac146ba58e1455233413655972131f7df1122c844c1207bc3f10f09dc5107fec2310124d650fa167560f2c21390eaa8def0e6f364f0ce4034d0cc835e60b6c7c7b0b1fa5300acdb5370ab8c1990a76f77f09d2df6609c074d008743952082ec85a07fe42930739549106ea94d2065255c904eb14c404c5612304b12887045c266a043e32af0419bb5603bd77c4039086ce038b837e0354f1a002cf878b02ba284d022beda2016e6ba100aa4bb90012e7ca
  | 8, 1 => 0x39b8e48e388d738837f559d337c9c3fb37c2c53c375eeb7f367e2d8c3622353a3597f577359595c535903ec135877dcc35489a2a347bbf6833e1b7943392d31f32276d6f320dc10c311f7d803083d803302e58b22ff5e1442fdc50ef2fafa8e02f8e8f4d2ee7105b2eb006fc2e6398882e42e6322d9138982d33f9752c0a27d92c0645762bce530d2b777c1a2b0e83a82a2e7ee628f9a021288b4b632792c85a2649f7a9262de707252291e82448920123bbeb80238cba0c23317c97230a1e7522252aac2215779e21535a5b20938af62083415920640ac42023f5f42013f7481fc7c6501f45f88c1f019f701e6170631de052241c4e11bd1c2bb17b1c040c07
  | 8, 2 => 0x5362eec65277639751f6229451b779945136fe93511df13c4edc839a4e95a9bd4e92dc5a4e9130f54ded082e4dd2bac44dceb5854d73fffa4d5aa7734d0962354cc6ce1d4b7151294a2d45d149ea2e4849a2776548ec4b33488997e3486da4f4482904174820d57c48097d0047f781f8478cc9ec473799a046b295b045b7ac424561b8ea453fd8c7448962ae446e740b4425aaaf43c9b25d43c7251a438f8170432ff053425f2ac441cbf2d740a4db71404c74f94034da1140108e7740036ad13fe011bb3fc10d1b3f7bcc053f72752a3f54bd343dd5d5d53da1af303cf1cf703c9e07e53c88bab03bfafa423adfe42b3a83587a3a7958593a2aa19239b97409
  | 8, 3 => 0x6b6c6d326b6b37b66b3e00636b37db916a9de1476a62e1f76901ef8968597328681178956802048267fe6b8d67db7a36679571d26794da4f66e2ed4a66a48b2d65602ca6652bc9b764b7f46264b5df4c6432ac7363b0c5166399af82633db730615360ba613f626661333fd560d1580f607177b66069e45f5fdc9bbc5fbc9cb25f9ab9845f7a3fc15ee842765df04c6d5dd0ddaa5d49daa85d285faf5d18de3b5c9b13dc5c1ffd945aed17a95a911f575a6b723f59ec566d59a30e0f599754415958886658e0a96457a7e989579ddafa575d5f3b573dc8ce567d201a565ba5dd561ca42055b9dcdd552a852755222a25551e629654e57e97549d42cf54898645
  | 8, 4 => 0x897df4e9896cfed48951ee388900634587f09efa87766dfb87730584870513cb86a2fee98649cb3d85d609e585c9ebd5856df3838552bf8485420d498527401084f8c50f83ffa38083df29bd8166f3aa816367b6813c9c597fe919507fe3fef07fbb106e7f88069e7f7a16fb7e91e4cc7d7ee0797ceaf6287bdbc1bb7bd049db7bc249377a97eedd79942a16796e0521791712e2790417ae77c71e6a776b2618775d16b1766bfb75759704627582db38756a292473b2ed3b7388183c738270077296cfd071d28de971a66edb7187b06b71774990712bb8196f70aff36ed989d16daa9d9b6d591b2f6cb26bb96c4220756c3d6bed6bf5ffd26b8c28b66b8a0c04
  | 8, 5 => 0xa7c2fbaca7167c76a70cbe18a6b0c5c6a6a63e66a6660099a52541ada41ffa6aa3403dbea31a4d9aa2f8ec46a27d0eeaa1b6e9d2a113b3fda0bce93ea024cf9d9fe78d0c9fc8d74b9f0bfbd39ed85f909e40400b9d2f2cc09d0e3bc09cfd7a789c96a1ba9c94bc229c32e4659c2bdace9baf65979b474f359af766289ab0d7649a279d9299d4fac399028b6a9885f15497cade5a9746b756974577479715f80b96c32980965df89c9561625093c8e8e9933170ce92e6c5f892c354ad91be052b90e0969f8ffdc2928f9601818e3e17e68e0dc23d8dc2da5e8da911578d66e20c8d4481ca8cfeab0d8be0b38a8b6c703c8b3a584b8afc93f58aa3e9f789c516a2
  | 8, 6 => 0xd54d1745d406a786d1e411f9d0a2edf1d0998ab2cfe750e5cf0747afcee9adf9cda086cfcbec4a2acb0c1ce2cab02490c9420fd4c79a7740c67d9e7dc4cc9260c4bc4808c47bbf15c4776e72c44c7708c3c999f5c39033e6c2e4561dc1d2ca17c0514c3bbff553e9bf6b07b4bee785d4beb0362ebd677566bc951576bc8a2178bb868077bb20f8f3bb1d04e7ba051b82ba017761b96c4a99b941d466b9105247b866e1d6b6f5c38eb5a232fdb409c199b3f56587b3d702d4b31c75bfb2b3fc0eb20dfb53b02e3511afe01254ae12d086adb6d834ad654d41ad2cf727ad1063e5ab64a9ecab07e8e5aaa25db3a991ac02a96a2274a90e2a22a890cb93a840e5b1
  | 8, 7 => 0xffda6a15fe394ce5fcaf20ecfc53289afa9cb574f9fb775bf94a11a8f678a2a8f65f4c12f615faa1f5658a6bf27c3805f224e6e1f08226a2f0269217f01a6f86efe909f5ee9ed7b0ee80f1eaedd6a083ebd12d3deb4dbe4deb3c7d5ae9317c5ce6291259e5e062f9e3dfa8a3e370b5f6e31f66aae2bad871e183165ee0f9ff72e0898042dcfed4a5dca2dc53dc4561bddbadfdceda0210d3d6aeffcbd5ceaf9bd566e6ac
  | 9, 0 => 0xeb4dbe4de6675ac6d474a303c9b9d25cc2d4d0bab77b56a7b2d2a895b0754439a98d55be972b607f8f3271f6894c8511812fa48b7af0368c6d0235a364559dca5e4e04b84d8e30d0246efac40617a70d00b358a7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x82034a418a8030d06914105008000aa0803180a70d5450414026e1328a082804c941016321007b04082c40201755181040e402e631282a088020065504018c05328c082052011058c20480402000320b2086020006904038c073820a2a64201731854250440100208070246020006904028c06020d22820a01415040280e401649900b208802194101643500400c610a82180a741a355044018aa302081c8051c10540325009926422820a01470410080a402ec10a0b1088020000104320802086428864a008000032104200
  | 1 => 0xe418a8201c8021e4604102900800c222a03180c70410380a40200208a2192603d943016435009328c08201201000000008c10000208030146020000000320403b08682c8620120518104804024ca080b21a8031c16415049008000d22820981720c505904401e41828a082804992611410500a38ac8826420176105059044010000c0b2086031c104020390093a8c0820120110588304c04020032a64208603cc2651410500a30ca8820720147059501094028c2322081c8040000010038810008201407180f610d0590c401
  | 2 => 0x86a302081c804d93611410500a384aa2820a01470414500240280a302081c804000000000000e2a8c08205201411180180a4018e9028a082805d54604120100b28caa08072008018c2550430120990a01928040041006038c07b26422820a01751094100e401ea1328201c803c0265141050082a8c082092017651425041402010348a0828040041504038c04008c0820918176508059094020000000208201d842416421009284aa0807200f541a1041240200230a221260299410163150079884a1082200b501a35504401
  | 3 => 0x86290a221a8031d26514105009b20d22820a014214c511094018e0b20a0148040041114018c07b08082c802010001541012301ec1920b1908051c1040a039009b84aa2820a0100188355043018ca0862014803c8354d44110042a8201409200f30814504140282034a62128031c1654043500b2a8c08209201000c8510c93018e0b20a01c8041e46041039009828c082602017310905904401eca000b202805cc42514105009b840a2820a01764c0058c14020032a82108603c83651410500a2a8c08240201704c845041402
  | 4 => 0xea192642088020041054048c060ac418a82200c7041501094026e12a0b208803d831416311005aa0d22820a01754c841084401001308201c6031946041009008006499082180800d8251043010030a642086020000000000000000000000002801182550430182992642088039546041039009b84aa108220080195410c4301ea9904a208803c843504039006128c08201201000c5410c4301002080b20a6020036104038c04328212809200b2104058c9401002080b21a603c4464d402900400ca208071808550541012401
  | 5 => 0x8ca0842014802952310431100400c621282180c70c932104401002086a108602dd420c8411006380d20807200c158c42504401eaa1a8a0828051d15104039007b28611882200f64c8058c9402ec9000b10280499230d4411007aa6422820a01724d9450414028e082a021a8050465085039007906ca0807200c0518104024028c13062988803d943016435007aa8422820a014651435041402002280b0826050d4604102900bb26402c64a00f6484058854010012a4a208603d945016105009ba8c082072010650405905401
  | 6 => 0x22a8a0826040046149314c04000d22a64181000004100a201002300b20860200000060488040086280869810011810402302002322a01460200064d4048c0a3a64a2820a01474c845041402ca82a030248020016016410c07aa64a2820a014541a45041402ec1920b190803d941016415004006c12a82180c60991040e402829b04aa08802d936104029007b2461a8822008798c25504401eca100b212802dd460410290083482a0807200f540603812401eaa30209808041e4100a03900400ca80c09180800d821504301
  | 7 => 0x2022aa00604000180e048c0400001aa82100800954210430100232a418260400354d4018c0400000000000100000059042010032a2081c6040000104038804002ca806498100108501093020000000000002004000e048c08008c88207181001854240630100310608246040042114104c08000501c091808001935012301000aa07024604004648c028c04004c1aa80181001190500a302002302081c6040006944424c04002aa0009181000d5450413020031086a186040026514104c080086a1801181000590590d302
  | 8 => 0x6a208402000280e048c08002ca80849810001a25504301000008620840200460c9320c08002c9288018100041520c130200034a421a6040045504210c04002a814091810009940080302000aa070246020016415048c0800ca980091810011810480302002100b2126020063109400c08002aa12091810000003812201001306a8826040061509420c04004090009181000594000e3020010a8201c6020032501320c080080804051810008005881302002300301c6020010402038c08004ca28031808004140500302
  | 9 => 0x1322080460400000060288040084a02841810008d4348c3020022a8a00c6020043402028c0800c421a071810010c0590d302000324a0246040005455048c0800ca10207181000d805904301001b0820146020060109048c0800461a8821808000041084201000342a024602004354c424c04000aa00091810008110480302002120b210604000005504880800001088210080105038123010012a8a0826040006514008c08000d0aa09180800d5350123010032a208246040025504038c0400c0918601810000005841202
  | 10 => 0x318848146040061149434c04000a8aa09180800414350c302000008200c4020045514038c0400c610a05180800415010930200034a61026040006904048c0400c4a1a86180801181548030200190a019260400324c8400c08002081c0918100055304c03020029aa2212602004100a048c04004c18260181000414001230200290a221a6020042416410c04002ca0009181001154500230200000a21924020040016404c08006ca2820981000c9454c83010023020814604002650c230c040000128091010001503812302
  | 11 => 0x23203024602000010541080400c029a8498100055400c03020021a8a082604006110d038c04008aa1064180800d54100a301002304a8826040046006048c040080a906098100095059043010032a86118604001540a048c0400208140918100000054062010032a461886020010509048c08008c9a805180801195308530100212a610a6020046055048c040086a12841810005920012302002326400c6020016416434c04008c90a42180800d8450413020013286118604006210d410c0400ca21a051808000015012201
  | 12 => 0x2100b212604004350c400c08008aa0040181001944340a30200034208246040015501400c08008c82c2098100180454c9302001820b180604000540e048c04006ca10641810000015412201002b22099060400460c5038c04000a882091810015810509302002300101c6040052140434c0800caa08091808000203812302000b20a0146040020501200c08002c9280918100188314c430100000208244040015509048c0400a0a9086981001094100e301003088a81c6020051544424c04002a804091810010045002302
  | 13 => 0x212a421a6040041016324c0400c610a031808001a5110d301000828a9026040006900028c08008aa08621808018c42508302002300b100604006214d404c080086902401810018c205003020022a208146040040540424c0800c022a64181000994100e301002188a082604004240e028c04006a9a80918100015424123020000062a084020043144424c04000021a821008018c42402302000b20b2026040000006038804008aa08071808000035012202000320b21a60400164c0028c080086a9060981000d905909301
  | 14 => 0xb20a01c604004154c214c0400c428286981000414500230200192640046040016540434c08008c992821808019442402302003022a8246040010402048c08008c80407181001154500e302001aa0b0826040043540424c0800c61020518100118058413020032a010246040045508320c080046a0805180800414040e30200232208246040063115214c0400c610240181001195310930200318a2a12602006510d018c04008c10a42180800190590d3010021a860146040041416410c04008c12a071808010145041302
  | 15 => 0x22a209006040041114028c040000218091010010532504301001a86a8146040025104038c04000d280869810010515412301000aa8a980604000180a038c040082a0805180801804340e30200034a418a6020026114104c080020a8264181000593000e3020012a4a00c602001050d038c08000a814091810010945002302002000501c60400464c4038c0400ca918601810010945041302000aa0302460200624d5410c0400c421a03180800c9058c8301001028a08260400000140488080064a282098100095230c0302
  | 16 => 0xb28a18060400450d4104c080062988091808014c5010930200082a62126040036504038c04008c80c0518080041530813020032a842086020036416424c08008c9a805181001094200e301000008a80c402005354c424c04008281407180800d821484301002326401c6040045104028c04008c900071810011805900302000b20a0246040042406038c040082a12821808001a4000e3020032a8002460400620c1300c08002082c801810005930002302002128a10a6020063109048c0800c421a09181001804540e302
  | 17 => 0x820244020005509048c04008c00409181000592000a302000342aa00604005154c424c040084a08091808018c25500302003188a9026040010540434c08000a8140918080184454c930100000a221a40200614d5410c0400c221a091808019443402302000008a1084020030514104c08002082a09181000000381220200082800146040015501048c080020a00071810018c20402302000b2800146040010509400c0800c62928298080055425003020000064a0840200620c5410c04000d22803180800c1104c0302
  | 18 => 0x31882a08602000000a04880400ca20a031808010c5110d3010012a4a0826040003854048c040080a988498100000434c4201000040501c6040023104028c040080a00051810010545085301001284a81c6020006948304c08004290807180800952500230200212050246020010540324c0800c421a861808005935080302001aa6a2006040026416314c04008002c20981000000541220100230030146020032416320c0800c6a12071810011425041302000820501c6040036095104c0800ca082091810010531504301
  | 19 => 0x232a62126020041006048c04008c10a031808001501812301000b24001c60400414c8410c04000d0aa60181000c130012302002128401c6040000114018804000d028091810001925012301003288481c6020036081200c08008082c8018100059059053010023220a006040010501048c080086a9880981001844240e301001908a08260400000164348080086a1882180801192501230100034208146040036095400c08008c98007181000d535041302000280a81c6040046494018c04008280c071808005505900302
  | 20 => 0x1024001c6040015454048c04008c8040918100184454c8301000828a9906040026416304c08008c99009181001854210430100000642084020006841038c08002ca00011810010945006301000348a9006040036455400c08008480c091808004142508302002300a8246040005505048c040080a0007181000854100a30100034a021260400104c9320c08006499009180800414240230200300868246040041504048c04006c82c4098100059300123020031884a1060200000c5310804008c9880918080119500c9302
  | 21 => 0x32a640246040043416430c04008280c09180801183140a30100212a221a6020015504048c04000d29884980801190381230200192640246040046041300c080084a08051808011935002302002302a98060400264d4410c04008c992091810010903812302002126298860200620c5048c04008c1aa05180801155308130200232208046040065109038c0800c021207181000190590130200318429086020000015048808008ca98409810005945080302002322a02460200460c5310c04004a12a071810018c20412302
  | 22 => 0x232620146020063505410c04006402c64980801084100e3010018a829886020041495410c04004c20805180800544100a301003288480c6020065406038c04008aa0805180800554100e301001328a0146020046481038c08008c81c09180801183250430100232a221a6020041016214c04006ca108218080015050123020022a070146040042016410c04008c8aa4018100194404023020032a820146020021416210c0400c2212091808018d4140e3010018a8a9886020025494400c08008c92a821808005945006301
  | 23 => 0x82808046040046540424c0800821080718080081058803020001c050246040032016324c08000d108071808000040012202000004aa084020043416430c0800c421a0718080195400c030200034a62126040032509320c04008480c0518080159105083020031280a0060400464d4104c08008482c8018100098314c43010012a82188602004354c214c040082a888698080194214123010000042a084020042508410c04006aa08091808011835406301002326a10060400464c8400c080020a1a0518100055424c0302
  | 24 => 0x232408246040021509210c040084a1003180800c9414c830100232640046040042508400c08006c882071810011920002302000b20b2126020063109048c04000002c809010011931412301001928a990604004240e028c08000a8a809180800c932006301000322a0246020045500038c08008c98803180801195010d302002302a81460200068c4048c04008c990821808018d4040e30200228a418a6020026406038c04008c99280181001094000e302000b24a0246020030515300c0800a4a80869810005545480302
  | 25 => 0x212800246040035104028c04008c28a6418080019059093020022a8a18a6020045402038c0800c6a1284181001090584130200202a021a6040046480048c08008c992011810010142500302002086201c6020036406038c0400ca208051808010d03812302000a82a8146020000016424804000c82c8298080119324c8302001880b18a602004250d430c04008a814071808010941508301000000000000c0000002048808002aa12401810010d5310930200202070246040006894048c08008c9aa209810000031006201
  | 26 => 0x2a6a8246040040415048c08002aa0805180801154000a30200318848146020043104038c04004aa2803180801193140a301002120b2106020060509400c08006c8820918100119250123020031a8481c6020065085038c04000a02a0518100015250123010022a0b082604006150d410c0400c291862180800c0058c130200132821086020006914314c04008aa9842980801150380a301002086a00c6020015501300c08008a80c071808010d4100e3010021a050246020026406048c040084a10011810010851109301
  | 27 => 0x2324aa0060400464c9048c04008202c861808000042104201001aa641006040040416104c08000002c8290080100050123020030284a10604004154c424c04004a91862180801150080a302003028480460400000944108040082a1082180800d94500e302003188480c6020050540434c08008c19082180800991040e302002326098060400460c9320c04008c82c429808010900812302000346a0246020043500038c0800808140718100104250123010032a8611860200001053108040086a98409810001542012301
  | 28 => 0x4001c404000010902880400002086210080000420c8201002326480c60200464c9320c04008202c6418080041454c9302001900b20860200001094108040040a124018100185325043010018a0b2086020046548434c080080804091810010832104301001b24a8826040046016320c08008c99009180801183544130200118821886020000144048804006482c8218080119050123020031282a086020061509410c04008201c051808010140012302000008a188402005354c424c08008680407181000d910500302
  | 29 => 0x4201c402000014042480800002808690100000450c9202000006aa00404000010942080800000aa60101000004340a2010000040004404000000e028808000019203100800000080e20200000800144040000148434808000022a621008000002812202000008482440200000c9320808000012807100800000590020200000a4a0a4020000101204808000012a209010000020480202000008a81c40200000d51048080000212841008000040500202000002a900404000010d028808000022820901000004350c202
  | 30 => 0xa4202404000008d230804000021a40901000004540e202000000b1804040000114008808000021203100800002550c2010000064100404000014c204808000008240101000004350920100000801804040000115314804000022a641010000032402202000008082440400000c4028804000022a0510080000230c4201000000b10a40200000164208040000028071010000025500202000000020820200000d4048804000011a05100800004548120200000a621240200001413208080000004051010000025402202
  | 31 => 0x8601440200000c502880400000820510100000254062010000020a004040000109400808000008286901000003000e20200000429084020000109008808000021a09101000003240e201000000002420200000c0028808000029884901000003140e201000004618040400001454208040000082071010000045441202000002a01c4020000148304808000012a09101000001540a201000008001c40400000d5200808000029062900800004040220200000641084020000149314804000029086900800003540a201
  | 32 => 0x209804040000140324808000020a0510080000058c8201000008a01c4020000015028808000012807101000001050c2020000084a0a4020000055400808000011a46101000004240a202000008419040400000c1300808000020a07100800004300e20100000a221240200000162308080000000030808000043406201000006481c40400001094308040000000420808000040002202000000b1084020000108048808000021a0110100000324c8201000000501c404000010d4308040000298429008000021406201
  | 33 => 0x82a18402000010d0388080000108091008000042100202000008601440400000d402880800000a80510080000450c8202000006081c40400000414248080000100091010000010481202000008600c40200000c50188040000082649010000032412201000008601c404000010c4008080000292609010000042012201000008481c402000014d4248080000212071010000010402202000008681c4020000115300808000010207101000000280e201000006401c40200000c8400808000002c841010000041406201
  | 34 => 0x4602440400000d5008808000012803100800000590d2010000020a02404000010c00880800001aa0510100000250412020000082824402000010c048804000022a40101000003241220200000640044040000055038804000008260901000003200e2020000060024404000010d400808000018a09100800004040a202000006201c402000001632080800001a820901000004500e202000004a81c4020000145320804000002c40901000004040e202000004281c40200000d420080800001a8011010000005880202
  | 35 => 0x84992402000014543480400001a80510080000454c920100000a6a12402000010920080800002284010100000450c020200000840144020000115028808000002c6490080000304122020000080100404000010d210804000002a07101000002540e202000006a80c402000010904880800002284290080000351002020000086824402000001643080800001020910100000104c820200000640244020000108008808000022a6410080000250022020000084a0240400001080288080000000620808000045484201
  | 36 => 0x8a1024040000114320804000022805101000002000a2020000060004404000010932080400001aa84101000003050020200000a620a4020000081028808000002c8610080000424c02020000086a104020000041420808000022a64901000002050020200000829924020000084018804000012880101000002300a202000008498a4020000108018804000002c621008000032500202000006a8244040000115008808000022805100800003201220200000a0a184040000016324808000012a861010000050509202
  | 37 => 0x8a98240400000d521080400002126490100000254c0202000004a02440200000c4048804000029a82900800000500a202000004a98840200000d421080400000008288080000450c9201000006aa1040200000d40188040000282841010000052501202000000002420400000c1008808000020a64100800000380a20100000a6202404000010120080800000004288080000435082020000040804404000010921480400001900310080000059092020000086a124040000101420808000020a629008000035412201
  | 38 => 0x18a202000000023440800000008688080000000c81010000000192204000000010440800000000708080000001081020000000190204000000042440800000008088100000000c01020000000182204000000002840400000004088100000000c910100000000042040000000400408000000040081000000010c102000000001c2040000000430404000000084880800000010810100000000142040000101320808000022a4290080000404c92020000084902404000010c2308080000212641010000021412201
  | 39 => 0x86881000000008c102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x800800
  | 5, 0 => 0x4004c0f81e03a0700d81a0320600b81602a0000a0130240440800f01c0340600b0140240400700c01402003
  | 5, 1 => 0x260e81c83806e0d8108350680cc190310600bc1702d0380001302c0560a81481c05009c1302504808c11021
  | 5, 2 => 0xa013c1884e09a1302583e0941241883e09011c23045088074218420821001f82607c0d81c02e07a0901e03b
  | 5, 3 => 0xc01783205e0c6188308600be178258540ba1701202b09a0742d85a0b21602084b0ae1582a85408814c29051
  | 5, 4 => 0x1022003f87e0fa0183e07b0f41e43c0770ec1d43a0700e61c8388700de1b83686c0d61a8348680ce19832852
  | 5, 5 => 0x1221e00c82a08e2404785211c2344608b114014150891101e00c08710c2140e08400c20c150490ec2083b014
  | 5, 6 => 0x140248518a21421e4150261401344f8950a62782689d1381284d8511342644c06705e0b84b89612a25049892
  | 5, 7 => 0x16604c590660d22c4188b014a2bc220a415c2b43d0ac1561a4550131522a02e0a714c098528a40261702e056
  | 5, 8 => 0x17e014028be08e0485e8050c0124238751780c45d8ba0560e85c80514e2e0258b70242d8350b50cc2a85a06e
  | 5, 9 => 0xcc110330ce0a63342683600c0742a03519832c00813040328648c818e3186281318830c030201841d8608c0
  | 5, 10 => 0xec354608c11a41e46a0d30ee14c6902c0c0090160cf0ce344238ce0963406703606c2d0160cf0b819860860
  | 6, 0 => 0x1243b4760eb1d43a4740e71cc394720e31c4384700df1bc3701c04a122374490dc1b62486d0311b23606b8d6
  | 6, 1 => 0x1e641882904206408809001243fc7f0fd1f82446c0ee1f63e87c8f81ee3d87a8f41b0390798f21e23c0778ee
  | 6, 2 => 0x2322488c11222e43c8b1152283f8491132244448810f1244388690c21628c1b0f61e63e07c90a2124208384a
  | 6, 3 => 0x25c4b49612b0124a8948310e84a0488dc0b40c47c12724c3d8928e424848c9112124047c8f11d1f24708d91a
  | 6, 4 => 0x2845047c09123a5009f8f327c4404884727a4f09d93a2724e09b93601c4d44910e0f04d0999322544c49812f
  | 6, 5 => 0x2ae558aa8f81d83e0aa1532a45446095029e4aca709229a530a594a292520a38f628c248881452883f0a1891
  | 6, 6 => 0x8e39c7f16a20639c419692d037c8191f1fc59cb31652c858cb11612c057caf15d2b8168ad8f32b4564ac127
  | 6, 7 => 0x1245f8a197d2f85ecbd1792f05dcbb1752e043c8b1742e65c8b88382a25c01096f2dc244b69032d82484916b
  | 6, 8 => 0x31e244b218e2b6364c69871ce630c5809314524c49433103d8c39861e636cc293b1c4610c1982302600bf924
  | 6, 9 => 0x346688d09a02fc67ca119e33a670cd99a3326608d05a2b665ccb1953284a8c98f91824ecad80e32464449190
  | 6, 10 => 0x206568ac9b3364454d88923600c4609af35c6b47e892122248d61ab35456cd01a93166a0d39a617a694a89a4
  | 6, 11 => 0x38870c239c2350448e09c01c4504df9be37a6f0a40f93766e8dc8470b46e0db8a736c248da95d12247cda091
  | 6, 12 => 0x370360bd1cf2f20c4b8143218738de9cd12a5c8e6091396664e51c9390084b79b322a4e07996338e49ce31c5
  | 6, 13 => 0x3c06a4c40912ee77c609de3ba39cee1433b6388ed047306764ec0922ec75c189d63aa750e99d23a22f4e8191
  | 6, 14 => 0x3e27c0f79ee3da7b0739eb3d47a46c1963d011cc39e73cc50cbd85a3ca37c291e40b478c7e8f331a7886d9e1
  | 6, 15 => 0x40a36102203404805001ff3627f8728363fa7f0fd9a03f47e4fc1f73ec3e0fa9f43b0128491ce10e7ccf9092
  | 6, 16 => 0x41e0e0e31e8234710dea0e2b6834801bd1fe6043d20c3d04044912712456d05a0a412821039f622081849199
  | 6, 17 => 0x1c27c90e21412486c48915434698ea9124328610ba1642a024918310f0851099ca38c435090d8218844b8a10
  | 6, 18 => 0x248991297644888c6c18b1ce888bb0924423d8492191c43e49185a0b45d91021f2ee878490d801c3e10e8f8
  | 6, 19 => 0x2803cc2d03646c8d51a23301c8c9189601b08c060a2f45c8b51622b3c84a9150921b68a41c2281f289c4914e
  | 6, 20 => 0x254391212411229011fa3e23a8f4e10363ec50cf923c4765a90c1f64747d4f98d84728e0491af3de7c851a37
  | 6, 21 => 0x2b6168489a6432515269c61ec9306d24b4947d4e01121f0925240f82b691d23245488248dc15d4862490b821
  | 6, 22 => 0x4c097c4925e4ba8512e2190b45c92da5a4b250d2c2572ec1e113a564aa950092534a4891082234a294127a4e
  | 6, 23 => 0x29c9b4c4a6c47690c250e5062619358e74d49a5208911249a133a6630236132a644c67c8a1a624c20384921d
  | 6, 24 => 0x7042d3b2750b439d3a14546a6e4a99944e64a879a722861e11884748897d3627114e9c0a290230e9bd371ab
  | 6, 25 => 0x4f83612215d1245f9408cd08e4212418706265073a804fe9f8739434fa7a079a7c47e9ed3d2790929e084277
  | 6, 26 => 0x2c0a38ce23f51aa3128a8b5144484910228640122119124a254411250ea0d4324a124a144883150839d41a82
  | 6, 27 => 0x1249754b8d852c39d4aa94444a4cd32921463dd48a132fc36d199cf52039c5389251e3e0d59a32b698849253
  | 6, 28 => 0x5409cd4814830ea7cf3a9e0623e418a6c1b4a7535a705382492da9b2c0a68a62992da11c6d1494760c47b298
  | 6, 29 => 0x5503d4d22a71e4a98d7a7c06237d52990298249382a44f83804a8d85465b44923f5441e8bf0915429d09c108
  | 6, 30 => 0x70abc892ae0f039c8915b55a2487995b4525255610852eaac4928955416879a833021694928233a82c6c2a9
  | 6, 31 => 0x576ae9152b9570adc900f33703fc9a27656cad418ab456636c6d25d2fc8fc798da5644788f8a35625f958118
  | 6, 32 => 0x200758a80e71feb1473ac4124b0c18ac258260c492c02803e15fabe57a8b0460f3124af14f2b93228b079958
  | 6, 33 => 0x5a2b4167ace59ab30eb149092514891c0490b2c492ca3c2124798f92f6888492c91dc49d1fa3e124b2163ac6
  | 6, 34 => 0x5b2b60798db3d0388bf1d60f45c04aad75ac8b8be2d51b0580492cb372b51571494ec1e07c1995a68dd63ad2
  | 6, 35 => 0x2866751619b1deb816f95b1243ad6f0da57c4416e88c0b4b715cadb2c49c4c79e1334770c61891e639cee2da
  | 6, 36 => 0x29292175aea3b4698890e7418b99748f83c2b19742e75cc6b572a7c5c88fc4915b240b8cefae239260d1fae1
  | 6, 37 => 0x51abe57c0361226ace02f75ecbd4918f85e8785798a35e4bc4a417a2c039d3e2f05debb879aed41abb0f09b4
  | 6, 38 => 0x1f237ca60da2e03cca48e7602c017fafe12a7a0ea2203a21b0bbafd3a03e0e7afc3a8becf80920b4a39002fa
  | 6, 39 => 0x1e6c29849933e821ce709246cc20f59e92a2360d609360eb7479b0645cc158221e60637d73b021243cc49150
  | 6, 40 => 0x6226e503878348c4018aa64366650b2045cc5dd000d84f8568e3190388c3d870e72a4c35862f74f87684930b
  | 6, 41 => 0x62c607021b62e1686fa162460c58b0e4012c598822e3126658ab1447ebd57d15b626c2ce025c45cc4879a0b
  | 6, 42 => 0x514700b03032404e51426b2fc9898332163a7019031f34a37c24b1e4c8c746d31c124c6d8d02743cc647c0f9
  | 6, 43 => 0x124cb04932b23a0859530f652ca11e94552a1251fb2709239d9332510ec9079a8446ec75262c0458c8c6c322
  | 6, 44 => 0x5147c44ab31294cc11c32f4cacb91d97e4b87a18826b45816843a4926e4d92331012424996a64484249358bd
  | 6, 45 => 0x3b6ce448b3828a9ed028d866e9e424a6014e56d3b33662e1691da5762c368a30492fc54d9a8f8668ccd28332
  | 6, 46 => 0x1e69dd1633c14e7c9452021d682d4815b4e483c188f25083ec4909263a168ed189676364490d863ace825296
  | 6, 47 => 0x6641d1a291e45ad1114b2d52c8eda1908684d05a033f0b4cf99585a4ec249358d867a29d331c023e9e08e984
  | 6, 48 => 0x6989053895b0f4be091b4b65a69da52f8370d25482b3232cbc490f80243d87c092690a1da38d8124249a3052
  | 6, 49 => 0x122421aa95b53ed51a999949cc0c493520b43d5a88bd574641098381b08ed099706a0d3da70f64865f84934d
  | 6, 50 => 0x6beaa1af35d024430d328d3c439c938316b8d6c73b0f6b4d64c835852a56d523426ae449ab1c02b6aa4ad9ac
  | 6, 51 => 0x6ced4159b661b01e8bcaa664ed94cd81269ad90738e5392d2cfa3631ced88e518c312519b08f30b4d8105aa9
  | 6, 52 => 0x64c248cd83122811d1a36a3846758185a6a43e0f62b717a4087c14b2006e15d17e1f03fdb4b6828a0c4490f9
  | 6, 53 => 0x6e28cdb836f6dc1506c3605988b09b93626a0c47990e40a249b692d4c0db0770f2538c3d6403158cc99b5921
  | 6, 54 => 0x286de06fb772e052c4905a6ec249bab741243e03d11f182664901d0408dcd41b6f6e43e4e014c336d8ca49c8
  | 6, 55 => 0x292e01bf95b2b6df8e83260628314e37d3626044937c300938491bc6f6de9bca3f1245cd1a20b1b0da8880c1
  | 6, 56 => 0x4362f46d2f8246e1018892400c084936f6306608d36f1be0c46c3835e8bcdc119107037dc093231c480cc8e3
  | 6, 57 => 0x70e770a91d64366f091831370694f8854062e197c0d82606a04923d70ac31ba999330631230d80b46c541994
  | 6, 58 => 0x47e3e0668f8634be06c0e50624c0239f95c4e2dc517e0a86657d13b712361248f35505f0f08f9710908f0078
  | 6, 59 => 0x3d07891713668036049392254a3c9320064c5f9c89777203cc9005471e1688938e0d8249c6b8c38436c490f8
  | 6, 60 => 0x38493189a9b1243e4e03943fe334ed8c11b4d1504a051b098060a3b1f0c98ec94647029c239f12b0e4d60895
  | 6, 61 => 0x34e9e424ab72a6add16b974e2e591d8914d661c79b261f2640c09c2636475240f84041b07cb951f20c51f95b
  | 6, 62 => 0x624ed848383aea55cd99945a73c53892182925098f849ca29cd031320e65218361823b520b984d63047995b
  | 6, 63 => 0x84188921f02487c8d83c47087c031
  | 7, 0 => 0x760ebdd71a61225f9d690c758245d5baa752ea1d3ba6122e95d2092122e8c2d3a2124e85d039f122e79ceb9c
  | 7, 1 => 0x786f09d73c1122ee49f3c077eef9debbc2fceec7985a770ee9dcbb876e3d879a82122ed9da891768ecdd93b1
  | 7, 2 => 0x64cf55debd4122f4de93d1760f1de83cf79cf347cbcc796f29e4bc747e2487cbc8124f1c493b2124f19e2bc4
  | 7, 3 => 0x7be24519bde7524a848bdd72c8b07985a740c81d63ba7b8249ed9e27b4e91df10c7b2f61d60f3254f5c6e3d6
  | 7, 4 => 0x7d8fadf50917d23f5f43e77cc3e46e3e57c2249f23e3742169d18f979a46df10927c2248d589212416848be0
  | 7, 5 => 0x2b6f8048bd678efd5fa0917e68fc9515b7e4fc4493f07de3e5f68f95f0fb879bed786ed1f51a654cbe0493ba
  | 7, 6 => 0x7fef65ff3bd7faff11fba01243e4490f378efedfd25e7d4fe5d73c1490e79ce3f87ee2451605a7ec505b13f0
  | 7, 7 => 0x792fb5d84061e648202bf12fcf9d244041f0eee01bba122a9a0111f124f64493c0802245d6bb474af9dd2400
  | 7, 8 => 0x62b045e8bca82103c48c0e2550344940c7b24fa05920815025f8bc68109784892a1e64fa038911e6fc5533b8
  | 7, 9 => 0x122fee0c3200b44308641782c2497c401125055dd3e11f22492f3b52550506e09275a8fe098f675904a01092
  | 7, 10 => 0x1e697a0b120236e89f13eb750ed0d30927ee16909c0d640eccca41d807070c3a2c836fea0d41380d0642d3f1
  | 7, 11 => 0x124ea4ca2f830f091dcc23845086100917f03d82d194802fcde23e50b4e84d20917f707e0f3c173a249de8dc
  | 7, 12 => 0x77d03c1c3a127d0a1f0c1481efdd2f0917fa5f87cbc854c8b048bcf7e0a9849427124e8de4bae84d0942d41a
  | 7, 13 => 0x8650c4a0bd97ef0c2178f8122ff0f13ea7fae7c953d91250044889285c43216ba0124e8448bff8590ae15429
  | 7, 14 => 0x82d0a61c2f781efb61bba8822371933a0772245e685a7470d9da13e748e5a1aba1760245f643486705a123f1
  | 7, 15 => 0x28256deb40f8363e5d0c3d8790ee1d05a21848200a131244a93b3b20b416a15bbe804ecdcb43387236a0b0f6
  | 7, 16 => 0x7484a9d009276710879ba412424a20c40768e91e40927eef5608c0f87e3e21f141758f686d428838e8d533f6
  | 7, 17 => 0x78ef58903fb78e16a0b4461e70a2013a1124f9d11b9e7e30d8ca42488a3ce11c441250e87b40177d10c8fc20
  | 7, 18 => 0x7f8fd879c4d89861e140f9218fb625af7750f95930da1b903d7c44a742ff04944989024a2389234c248493a1
  | 7, 19 => 0x34c248bf0918351482d0f98670a1534388a314227be71f313619bd68490647c05a34d139d73c17430c04940f
  | 7, 20 => 0x7804a9d10f31f2370d34414590042d3b30b42461e42f5f04a9e912a7b4ec1c1c18746c997c1e223647e29c11
  | 7, 21 => 0x7d247c490f38b861e2d92a81a24a2d4598b0eea2bc0312416a2b0927f7141e3c557581684941a8a8f7e0b3a6
  | 7, 22 => 0x8c6c986d1418306adf04628c23e1d84607f6f9e2f99465c244ca43c1230589545e2183cc7b2a678917621c11
  | 7, 23 => 0x7f63e6338918cd059c1a3f7f82442d1a68ca2451fbfc7a5119ed27678311dec8dc49069909c647ad1644939e
  | 7, 24 => 0x8b0f9e123a4766481dd44d0b4920492a674a6521295b1f11b2358f88d42452445e1f11a6343ed1223d95305a
  | 7, 25 => 0x34d155d092a7e2c55d3b7c466168d34128df1b8bf22c125105f5092768ff449403122a99e08dc7c81684946d
  | 7, 26 => 0x8e69da394161f2ecdfebed2190047b46d790979fea2c7650d98abc04471663625e328e0e3885a8e061e1abb4
  | 7, 27 => 0x1251622cbaf7871722f2138eafb6370f924061e3a40312515c2d3da898f19de89277c2482d40f2fcc9849438
  | 7, 28 => 0x8af1e5e18927c0a9879c780b4f16303f380865098213218651d08921ec3cdda41652ee923b8921ecff63b3f1
  | 7, 29 => 0x1244aa383f18cf1fde792a7b48fc48b7c8fd049bcbed8ed06e3347d8f8c99ed1201e71ede1b268f4481d0891
  | 7, 30 => 0x2b6e960e4590b4ea22a85a1e6e9479c8283509240c684911bc493c80b4e8620c807b824a0c8921251e13513e
  | 7, 31 => 0x73e24a350f81ed03c950922542488fba14470a079ba1328ed0a3c66356fedd698734d059d397e81102206c83
  | 7, 32 => 0x125058bf3b9254ee53b4288ea6a46d3a4218e85d8892124f1c6d05a427060a0bb2908f4c9f4127b4be1f61ab
  | 7, 33 => 0x825221f0bb954cf68490928091b47c8da77b004493fe27d21cca3dc768245f23d6748244b03f390ce85e3c85
  | 7, 34 => 0x21920a0f8f676c8fdd73c147f1fa0b43e30f04dfd4571251f1dabac7e4f0ca097e90e46e4548977d2002d484
  | 7, 35 => 0x78e5f92c3ff74a3cc493d62fcf85d748d7ca3e553092124f1124248918245daa8277b019d9994916eb1d2bb7
  | 7, 36 => 0x80d249d4c24124be07ca2c356f59fbbdc1f0504493c97da6a64898730f24109bdc91efc64740952eeb4f11a6
  | 7, 37 => 0x1e721611ba18e6369d6a7630e24a2da3f254a9879bda1b50c6433fa7cf0bddd42350505dfcb2692723090213
  | 7, 38 => 0x8432261ac0f45925d19bb82183ce4b1943291b60c85a12525600aa649061e48891774fbdf3be51229da4a05a
  | 7, 39 => 0x1252702d0911ed26d1f85a64ced1dac3278e8fe4d403933219cb3b577ae842d451850fe9fdc981245fa48c16
  | 7, 40 => 0x1f024612c9f7ab0c9f8c0b54c249f5408491079412488065fa18a8232927a4ea23122f261d9948ea651ed091
  | 7, 41 => 0x4ecf6a18c33426245d42f7942fcde840d73c84dd0ca052ee909505a7fb04c2d3db759035dd18775efe079bae
  | 7, 42 => 0x7430e51fbb67829da18c2034c8fc6d17e7f636a090921250587989182c169fb0928e2a0a51be0945091d0c20
  | 7, 43 => 0x3283e620ca5124e85ed3b41ece824ba3334d292433be8c83cdf2c22328248490f37864812445b1f10d5dd0f8
  | 7, 44 => 0x92ef6848ba3865004adbe85f0f1c7cb26124fb5d0c11864f444942d12500a1b3a1824be1f74a894ef9c48ca6
  | 7, 45 => 0x956ef61b97e0b4eb02d213772eddd0caa8a236a249ab1e710a112487d9105fb4a978ee59163b474929479a2c
  | 7, 46 => 0x8512b8798928403e21d8f9328244950da2c10647b23f125281fd891240fcdd085a82d012568f9958ed20b3a4
  | 7, 47 => 0x1e7082221a61f3192243a74ec249f3c498b6698bf45592e369dec57504249ecc6d840eb244920490fd9eb0f8
  | 7, 48 => 0x89712252be490e5f848a334ec3cdeb2f84ec7f5f64677d43cdd63a590f09079c8678e3e448be774a24a28a2c
  | 7, 49 => 0x7cf0a5eb2133292be34297834fedd423f77cea17b8f85f0fb1d790c80504a52a138cefb84944a742a99e3c49
  | 7, 50 => 0x2c061e4fa3f8a6fb637c85124e91933a812300e0209277ae846d4a47421686d4b04910a1532481e71422da13
  | 7, 51 => 0x8d0a99e5cb376515601a828f6246124b28d2c99dcbb68a90047cba4490168ca3be458eb8d317e1f2eb258987
  | 7, 52 => 0x1250a0c38f32408ce103cd0b478a5a85a74aeb25ac52124581533dc90aeb8d22f71f114e06b26968efa1b3c7
  | 7, 53 => 0x4908fdeb0da0b5094ca46c7c23cc4942874616879af781e2490997e1f224a242761ed0e5ed1a62fc3682d091
  | 7, 54 => 0x4592c9f3ba11ed282383a7808ed0c3c572409225b44a82c2461c8f8774f6a55af88a024a37c6065cf5d933a1
  | 7, 55 => 0x47e4a9ed0f89690a06d49d8c6f2d930929663e63a09178eedc2d3c7790f69534b782d282343e764cf70902f7
  | 7, 56 => 0x5f02453b0f31b4650903a1962f925c28277e24479c037b424a36ba50b49223c3a18a4f59d73d25eef99da3a4
  | 7, 57 => 0x12311a0b49285d0914b8910b43cc7ca2c458f85de2a64d4ee13b445933051e7c011b43e53b3bf872245ff8f3
  | 7, 58 => 0x7d4be25c19474b18479ba12c1049f88f99403e20245b72c3e47b465124a5ddd3e18e315601cba490f2119cb9
  | 7, 59 => 0xb43e0493fb77b02dee18782c3e2043b047e56e1db72743049d93cd7db2c048ba94905811622c1f2fb6424b7
  | 7, 60 => 0x97927d413ed77b241d2892910ec25da768dc9d93b3b954d21d7b8da7b8e85fdb9e1f28b2224af1242460b05a
  | 7, 61 => 0x1244825f14754c24a2acbd46711a57c732183e657bac7590aa4143775265048bb4786fc5d205a1e63d848bb4
  | 7, 62 => 0x8890b1fdbc32b7010ca3a582d244b00923283e24305a7e23cd3b4657e8249bc8f37de249e8c6c1f236848bae
  | 7, 63 => 0x8743e5d62a6848245e8af88b4ee8493e794a24a25c428083e5fd97e97ef0a2c9474590124240b77292249194
  | 7, 64 => 0x87afb1d2bae7c300dbe49d54c3e5ed28244665049326124e847b0f912521a6049877469a2d8f988878a52cbb
  | 7, 65 => 0x742169198f954ca987c8f3858f0e06ca77423cde80f8940f717c3ae7490f9244406f250657c9f7aaa09fe92a
  | 7, 66 => 0x30e249dd24890c8b1dcc227422458aba41243ce5dc198f8fb231c4b255011dd14796d04a590912fcde44939d
  | 7, 67 => 0x766fe9f29ab1f0a997c41e125059e7be28503e448bf18a9049fd8f3743059fabb380c249f8930490f44492a6
  | 7, 68 => 0x81f041d0bda742fc23e3fb64d0591fba0749195debac0b4249244288410f62a18774a24a608f37f058048892
  | 7, 69 => 0x1e69da57bac93b059d84b282d0d6184b61252ca0b10c2fd0c5354867503cdf41208091f1e1cae9592ca37092
  | 7, 70 => 0x95ec8261c423291047c2f87f8a5dd24918082482d2a6124248493267e2f921440912508a2a092810244bf4c2
  | 7, 71 => 0x964fa24f13074af0c493ac7432c9e89947e321a083ac8a700dd08928528fdd0c168e85807cbcf95e245d0891
  | 7, 72 => 0x4ed0a220c30122369fb89195e78a1792a54cef04917e75cbe0492f862a3cd3b3268770da28baf0b52be144c4
  | 7, 73 => 0x74907a4439681eeea578f91f0eb0953f375c789fdc847a2be1532f89463e55345b328248493c7835058bf120
  | 7, 74 => 0x4ec4a8494b4976248953ea7b43e1933c7254ebdd095b8d1279533c87f6482123a482c169db45345928079af8
  | 7, 75 => 0x8af316444161e6651de3f388aeba373c71e6e853b4381b49d9e38f84470f87b2488d0369530921243e5e1987
  | 7, 76 => 0x4ecf3cc3a7678ee861432664c24606bae30e24a1409298cfccf10f3748e85ed326240e91932a62fcf097c3be
  | 7, 77 => 0x3c27b458111c042b72bc79c657590a1e3a3f54cc99f23a178ee587c3d085a9d87cba1
  | 8, 0 => 0x78f026068929a52d66605a8c3346684cf81b2a479cce99a3e6664a98c332665ca99953242d4c898e3e657bc7
  | 8, 1 => 0x78f3426bcce96b32e63bf39acf1e30c0d7e7036658929912be6accb9a533a650f399f326694d29a92be65cd3
  | 8, 2 => 0x9933666685a99f36e66ccc9ad335e3c0d95f35e6ccc89b42466505a98f3266acd69b502657cd89b2f1e67cd8
  | 8, 3 => 0x9bb026674d312532e6e3c799d332674d59912bc4909181b32e6cccf96b31c7ccca98e3cde3cc899336204cc7
  | 8, 4 => 0x99735606cca9af33a6d4a97e63ce694c99b43e665cd899337a6cc091f3354493f378f362690f995efce6ccdb
  | 8, 5 => 0x81b0366c4619a2fcde3cd599334c488f399e2466cccc78f33e66cd698f33a69cd099f2be6cbc79ac3ce668f3
  | 8, 6 => 0x7e6fce57cc881b2d6654dd9b7336704ce9b332667cce0b52bc7c89195f37e30cd099d3687c85a81b35e6acce
  | 8, 7 => 0x9b534e70cb59b733e65cd99ad33668cd1124fce6b4cb95f37e6840d9a332e6e3c799733e06cc912531e6a4d9
  | 8, 8 => 0x95f3665acd381b3666bcce9990266a3f39b53666fcd79a13366c4dc9aaf1e67cb59b2fcc2d4c81e733e6b4ce
  | 8, 9 => 0x9b4fcde3caf81b3865ac0d95f33de3cd799d32e664d99a0fcdf9cdf99f33a6ccdc7e6f1e6a8f39ac3e479ccd
  | 8, 10 => 0x99b2d5f9cd699333665ccf78f38606cdf9ad3402d3f39b536230cdb9a5371f9bc799ef1e6d89199d35265caf
  | 8, 11 => 0x96b32a6bcce9983ce683f381b354494cc9bf33e6acdc7e6f1e63cdc9a135a69cdc99732e63ccb81b33e6ecd3
  | 8, 12 => 0x9ad36879cce96b37267bc71e732e06bc79bf3465a8927e63e66dcdc78f2be67cdf96b2be57cce9af33a6ccdc
  | 8, 13 => 0x997336684d39af31e57c0d9b534a6bcce9b718654caf9ab036673f399d03448cdb9b8f1e67ccf9a6fce57ccf
  | 8, 14 => 0x9b335a67bc79b533e068921f33566dcda1f32be5789295f342674a981336e57ccf9af33a57bc79af35606cdb
  | 8, 15 => 0x4db1f335e674af1f333c79cd5
  | 9, 0 => 0xf91f23e4798f31e63e47c8f31e63e4798f91e63cc7c8f91f23e47c8f3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 6 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 245 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 245 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240))))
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
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1315 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1315 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976))))) (range_split (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056))) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312)))))))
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
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1311 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1296 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1311 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960))))) (range_split (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))) (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296)))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 261 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 261 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (12173211835540963327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130355__k11_aux

theorem PEqualNP.Outside.V_meta_130355__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12173211835540963327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12173211835540963327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130355__k11_aux.upper, PEqualNP.Outside.V_meta_130355__k11_aux.lower⟩
